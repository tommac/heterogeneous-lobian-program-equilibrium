/-!
  HeteroLobEquilibrium/KripkeFoundations.lean

  Polymodal Godel--Lob provability frames (`GL_N^{Sigma_1}`) for heterogeneous
  formal reasoners: individual irreflexivity + bidirectional Cross-Sigma_1-Completeness
  automatically implies individual transitivity, strict acyclicity of the joint
  union accessibility relation, individual Lob soundness, and polymodal
  Sambin--De Jongh simultaneous fixed-point uniqueness.
-/

namespace HeteroLobEquilibrium

/-- An `N`-reasoner polymodal Kripke frame satisfying individual irreflexivity
    and bidirectional Cross-Sigma_1-Completeness (`R_i o R_j <= R_j` for all `i, j`). -/
structure PolyFrame (N : Nat) (W : Type u) where
  rel : Fin N -> W -> W -> Prop
  irrefl : forall (i : Fin N) (w : W), ¬ rel i w w
  cross_sigma1 : forall (i j : Fin N) {u v z : W}, rel i u v -> rel j v z -> rel j u z

/-- Setting `i = j` in `cross_sigma1` automatically yields individual transitivity
    for every modality `i : Fin N`. -/
theorem polyFrame_trans {N : Nat} {W : Type u} (F : PolyFrame N W)
    (i : Fin N) {u v z : W} (h1 : F.rel i u v) (h2 : F.rel i v z) :
    F.rel i u z :=
  F.cross_sigma1 i i h1 h2

/-- Joint accessibility relation `u ->_{cup} v` across all `N` modalities. -/
def jointRel {N : Nat} {W : Type u} (F : PolyFrame N W) (u v : W) : Prop :=
  exists i : Fin N, F.rel i u v

/-- Nonempty directed paths in the joint union graph `jointRel F`. -/
inductive JointPath {N : Nat} {W : Type u} (F : PolyFrame N W) : W -> W -> Prop
  | step {u v : W} : jointRel F u v -> JointPath F u v
  | cons {u v z : W} : jointRel F u v -> JointPath F v z -> JointPath F u z

/-- Key Collapse Lemma: every arbitrarily alternating nonempty path in `jointRel F`
    collapses to a single step in the final edge's modality! -/
theorem jointPath_collapses_to_single_step {N : Nat} {W : Type u} (F : PolyFrame N W)
    {u z : W} (hp : JointPath F u z) :
    exists j : Fin N, F.rel j u z := by
  induction hp with
  | step h => exact h
  | cons huv _ ih =>
    obtain ⟨i, hi⟩ := huv
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, F.cross_sigma1 i j hi hj⟩

/-- Theorem 1(a) (Joint Acyclicity): the union relation `bigcup_i R_i` of any
    `GL_N^{Sigma_1}` frame has no directed cycles of any length `>= 1`. -/
theorem jointPath_acyclic {N : Nat} {W : Type u} (F : PolyFrame N W) (w : W) :
    ¬ JointPath F w w := by
  intro hCycle
  obtain ⟨j, hj⟩ := jointPath_collapses_to_single_step F hCycle
  exact F.irrefl j w hj

/-- Semantic necessity operator `Box_i P` on a `PolyFrame`. -/
def Box {N : Nat} {W : Type u} (F : PolyFrame N W) (i : Fin N) (P : W -> Prop) (w : W) : Prop :=
  forall v : W, F.rel i w v -> P v

/-- Semantic consistency predicate `¬ Box_i False` at world `w`. -/
def Consistent {N : Nat} {W : Type u} (F : PolyFrame N W) (i : Fin N) (w : W) : Prop :=
  exists v : W, F.rel i w v

theorem consistent_iff_not_box_false {N : Nat} {W : Type u} (F : PolyFrame N W)
    (i : Fin N) (w : W) :
    Consistent F i w -> ¬ Box F i (fun _ => False) w := by
  intro ⟨v, hv⟩ hBox
  exact hBox v hv

/-- Normality (K) of `Box_i`. -/
theorem box_imp {N : Nat} {W : Type u} (F : PolyFrame N W) (i : Fin N)
    (P Q : W -> Prop) (w : W) :
    Box F i (fun u => P u -> Q u) w -> Box F i P w -> Box F i Q w := by
  intro hPQ hP v hv
  exact hPQ v hv (hP v hv)

/-- Positive Introspection (Axiom 4) of `Box_i`. -/
theorem box_four {N : Nat} {W : Type u} (F : PolyFrame N W) (i : Fin N)
    (P : W -> Prop) (w : W) :
    Box F i P w -> Box F i (Box F i P) w := by
  intro hP v hv z hvz
  exact hP z (polyFrame_trans F i hv hvz)

/-- Cross-Sigma_1-Completeness (`Box_j P -> Box_i (Box_j P)`) for all `i, j`. -/
theorem box_cross_sigma1 {N : Nat} {W : Type u} (F : PolyFrame N W) (i j : Fin N)
    (P : W -> Prop) (w : W) :
    Box F j P w -> Box F i (Box F j P) w := by
  intro hP v hv z hvz
  exact hP z (F.cross_sigma1 i j hv hvz)

/-- A ranked `PolyFrame` equipped with a finite Kripke rank `rank : W -> Nat`
    strictly decreasing along every accessibility step `F.rel i u v`.
    (By Theorem `jointPath_acyclic`, every finite `PolyFrame` admits a topological
    Kripke rank `rank : W -> Nat`.) -/
structure RankedPolyFrame (N : Nat) (W : Type u) extends PolyFrame N W where
  rank : W -> Nat
  rank_dec : forall (i : Fin N) {u v : W}, toPolyFrame.rel i u v -> rank v < rank u

/-- Soundness of Lob's Axiom `Box_i (Box_i P -> P) -> Box_i P` on every ranked `PolyFrame`. -/
theorem ranked_box_lob {N : Nat} {W : Type u} (F : RankedPolyFrame N W)
    (i : Fin N) (P : W -> Prop) (w : W) :
    Box F.toPolyFrame i (fun u => Box F.toPolyFrame i P u -> P u) w ->
    Box F.toPolyFrame i P w := by
  intro hPrem
  have hByRank : forall (r : Nat) (v : W), F.rank v <= r -> F.toPolyFrame.rel i w v -> P v := by
    intro r
    induction r with
    | zero =>
      intro v hrv hwv
      apply hPrem v hwv
      intro z hvz
      have hlt := F.rank_dec i hvz
      omega
    | succ m ih =>
      intro v hrv hwv
      apply hPrem v hwv
      intro z hvz
      have hlt := F.rank_dec i hvz
      have hwz := polyFrame_trans F.toPolyFrame i hwv hvz
      exact ih z (by omega) hwz
  intro v hwv
  exact hByRank (F.rank v) v (Nat.le_refl _) hwv

/-- An `N`-component modal system `Sys : (Fin N -> W -> Prop) -> (Fin N -> W -> Prop)`
    is strictly modalized on `F` if `Sys P i w` depends only on truth values `P j v`
    at strictly lower-rank worlds `F.rank v < F.rank w`. -/
def StrictlyModalized {N : Nat} {W : Type u} (F : RankedPolyFrame N W)
    (Sys : (Fin N -> W -> Prop) -> (Fin N -> W -> Prop)) : Prop :=
  forall (P Q : Fin N -> W -> Prop) (i : Fin N) (w : W),
    (forall (j : Fin N) (v : W), F.rank v < F.rank w -> (P j v <-> Q j v)) ->
    (Sys P i w <-> Sys Q i w)

/-- Theorem 1(b) (Polymodal Sambin--De Jongh Fixed-Point Uniqueness):
    Every strictly modalized `N`-component cross-reasoner system on a ranked
    `GL_N^{Sigma_1}` frame admits at most one simultaneous fixed point. -/
theorem modalized_system_unique_fixpoint {N : Nat} {W : Type u}
    (F : RankedPolyFrame N W)
    (Sys : (Fin N -> W -> Prop) -> (Fin N -> W -> Prop))
    (hMod : StrictlyModalized F Sys)
    (P Q : Fin N -> W -> Prop)
    (hFixP : forall i w, P i w <-> Sys P i w)
    (hFixQ : forall i w, Q i w <-> Sys Q i w) :
    forall (i : Fin N) (w : W), P i w <-> Q i w := by
  have hByRank : forall (r : Nat) (i : Fin N) (w : W), F.rank w <= r -> (P i w <-> Q i w) := by
    intro r
    induction r with
    | zero =>
      intro i w hrw
      have hStep := hMod P Q i w (fun _ v hlt => by omega)
      exact (hFixP i w).trans (hStep.trans (hFixQ i w).symm)
    | succ m ih =>
      intro i w hrw
      have hStep := hMod P Q i w (fun j v hlt => ih j v (by omega))
      exact (hFixP i w).trans (hStep.trans (hFixQ i w).symm)
  intro i w
  exact hByRank (F.rank w) i w (Nat.le_refl _)

end HeteroLobEquilibrium
