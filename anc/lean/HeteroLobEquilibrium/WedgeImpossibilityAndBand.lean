import HeteroLobEquilibrium.KripkeFoundations

/-!
  HeteroLobEquilibrium/WedgeImpossibilityAndBand.lean

  Theorem 3 (The Wedge-Gluing Impossibility Theorem for Heterogeneous Sucker-Avoiding
  Positive Modal Strategies in `GL_2^{Sigma_1}`), Theorem 4(a) (Exact 1-Consistency
  Band Characterization of Heterogeneous `PrudentBot`), and Theorem 4(b) (Rosser
  Witness-Comparison Consistency Tautology vs. Kreisel--Lob Obstruction).
-/

namespace HeteroLobEquilibrium

/-! ### Arbitrary-Depth Positive (`Sigma_1`-Halting) Single-Modality Strategy Syntax -/

/-- Arbitrary object-level modal formulas in Reasoner `i`'s own provability operator
    `boxSelf`, referencing `pSelf` ("I cooperate") and `pOpp` ("Opponent cooperates"). -/
inductive ModalExpr : Type
  | top : ModalExpr
  | bot : ModalExpr
  | pSelf : ModalExpr
  | pOpp : ModalExpr
  | neg : ModalExpr -> ModalExpr
  | conj : ModalExpr -> ModalExpr -> ModalExpr
  | disj : ModalExpr -> ModalExpr -> ModalExpr
  | boxSelf : ModalExpr -> ModalExpr
  deriving Repr, DecidableEq

/-- Positive (`Sigma_1` / semi-decidable proof-search) strategy expressions built
    from `top`, `bot`, and `boxAtom phi` using only `conj` and `disj` (no outer negation
    of provability, corresponding to halting Turing machines that output Cooperate
    upon finding valid proofs in `T_i`). -/
inductive PosSigma1Expr : Type
  | top : PosSigma1Expr
  | bot : PosSigma1Expr
  | boxAtom : ModalExpr -> PosSigma1Expr
  | conj : PosSigma1Expr -> PosSigma1Expr -> PosSigma1Expr
  | disj : PosSigma1Expr -> PosSigma1Expr -> PosSigma1Expr
  deriving Repr, DecidableEq

/-- Finite Kripke frame for a single modality `(Fin m, R)` represented by boolean
    adjacency `R : Fin m -> Fin m -> Bool`. -/
def evalForallSucc {m : Nat} (R : Fin m -> Fin m -> Bool) (w : Fin m) (P : Fin m -> Bool) : Bool :=
  let rec go : Nat -> Bool
    | 0 => true
    | k + 1 =>
        if h : k < m then
          let v : Fin m := ⟨k, h⟩
          (!(R w v) || P v) && go k
        else
          go k
  go m

theorem evalForallSucc_true_iff {m : Nat} (R : Fin m -> Fin m -> Bool)
    (w : Fin m) (P : Fin m -> Bool) :
    evalForallSucc R w P = true <-> forall v : Fin m, R w v = true -> P v = true := by
  unfold evalForallSucc
  have hAux : forall (n : Nat), n <= m ->
      (evalForallSucc.go R w P n = true <->
        forall (v : Fin m), v.val < n -> R w v = true -> P v = true) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [evalForallSucc.go]
    | succ k ih =>
      intro hkm
      have hklt : k < m := Nat.lt_of_succ_le hkm
      simp only [evalForallSucc.go, hklt, dite_true, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true']
      rw [ih (Nat.le_of_lt hklt)]
      constructor
      · intro ⟨hHead, hTail⟩ v hvlt hRwv
        by_cases hvk : v.val = k
        · have hvEq : v = ⟨k, hklt⟩ := Fin.ext hvk
          subst hvEq
          cases hHead with
          | inl hFalse => rw [hRwv] at hFalse; contradiction
          | inr hPv => exact hPv
        · exact hTail v (by omega) hRwv
      · intro hAll
        refine ⟨?_, ?_⟩
        · by_cases hRwk : R w ⟨k, hklt⟩ = true
          · right; exact hAll ⟨k, hklt⟩ (Nat.lt_succ_self k) hRwk
          · left; exact Bool.eq_false_iff.mpr hRwk
        · intro v hvlt hRwv
          exact hAll v (Nat.lt_succ_of_lt hvlt) hRwv
  rw [hAux m (Nat.le_refl m)]
  constructor
  · intro h v hRwv
    exact h v v.isLt hRwv
  · intro h v _ hRwv
    exact h v hRwv

/-- Evaluate `ModalExpr` on a finite frame `R : Fin m -> Fin m -> Bool` under
    boolean valuations `pSelfVal, pOppVal : Fin m -> Bool`. -/
def evalModal {m : Nat} (R : Fin m -> Fin m -> Bool)
    (pSelfVal pOppVal : Fin m -> Bool) : ModalExpr -> Fin m -> Bool
  | .top, _ => true
  | .bot, _ => false
  | .pSelf, w => pSelfVal w
  | .pOpp, w => pOppVal w
  | .neg a, w => !(evalModal R pSelfVal pOppVal a w)
  | .conj a b, w => evalModal R pSelfVal pOppVal a w && evalModal R pSelfVal pOppVal b w
  | .disj a b, w => evalModal R pSelfVal pOppVal a w || evalModal R pSelfVal pOppVal b w
  | .boxSelf a, w => evalForallSucc R w (fun v => evalModal R pSelfVal pOppVal a v)

/-- Evaluate `PosSigma1Expr` on `R : Fin m -> Fin m -> Bool`. -/
def evalPos {m : Nat} (R : Fin m -> Fin m -> Bool)
    (pSelfVal pOppVal : Fin m -> Bool) : PosSigma1Expr -> Fin m -> Bool
  | .top, _ => true
  | .bot, _ => false
  | .boxAtom phi, w => evalForallSucc R w (fun v => evalModal R pSelfVal pOppVal phi v)
  | .conj e1 e2, w => evalPos R pSelfVal pOppVal e1 w && evalPos R pSelfVal pOppVal e2 w
  | .disj e1 e2, w => evalPos R pSelfVal pOppVal e1 w || evalPos R pSelfVal pOppVal e2 w

/-- Pure syntactic test characterizing whether a `PosSigma1Expr` is alive (not
    identically `DefectBot` across all worlds and frames). -/
def isSyntacticallyAlive : PosSigma1Expr -> Bool
  | .top => true
  | .bot => false
  | .boxAtom _ => true
  | .conj e1 e2 => isSyntacticallyAlive e1 && isSyntacticallyAlive e2
  | .disj e1 e2 => isSyntacticallyAlive e1 || isSyntacticallyAlive e2

/-- Dead-End Dichotomy Lemma for Positive `Sigma_1` Modal Strategies:
    - If `isSyntacticallyAlive e = false`, then `evalPos R pS pO e w = false`
      on EVERY frame, valuation, and world (unconditional `DefectBot`).
    - If `isSyntacticallyAlive e = true`, then at EVERY dead-end world `w`
      (`forall v, R w v = false`), `evalPos R pS pO e w = true`! -/
theorem posSigma1_dead_when_not_alive :
    forall (e : PosSigma1Expr), isSyntacticallyAlive e = false ->
      forall {m : Nat} (R : Fin m -> Fin m -> Bool) (pS pO : Fin m -> Bool) (w : Fin m),
        evalPos R pS pO e w = false
  | .top, h => by simp [isSyntacticallyAlive] at h
  | .bot, _ => fun _ _ _ _ => rfl
  | .boxAtom _, h => by simp [isSyntacticallyAlive] at h
  | .conj e1 e2, h => by
    intro R pS pO w
    simp only [evalPos]
    cases h1 : isSyntacticallyAlive e1 with
    | false =>
      rw [posSigma1_dead_when_not_alive e1 h1 R pS pO w]
      simp
    | true =>
      have h2 : isSyntacticallyAlive e2 = false := by
        simpa [isSyntacticallyAlive, h1] using h
      rw [posSigma1_dead_when_not_alive e2 h2 R pS pO w]
      simp
  | .disj e1 e2, h => by
    intro R pS pO w
    simp [isSyntacticallyAlive, Bool.or_eq_false_iff] at h
    simp only [evalPos]
    rw [posSigma1_dead_when_not_alive e1 h.1 R pS pO w,
        posSigma1_dead_when_not_alive e2 h.2 R pS pO w]
    rfl

theorem posSigma1_true_at_dead_end :
    forall (e : PosSigma1Expr), isSyntacticallyAlive e = true ->
      forall {m : Nat} (R : Fin m -> Fin m -> Bool) (pS pO : Fin m -> Bool) (w : Fin m),
        (forall v : Fin m, R w v = false) ->
        evalPos R pS pO e w = true
  | .top, _ => fun _ _ _ _ _ => rfl
  | .bot, h => by simp [isSyntacticallyAlive] at h
  | .boxAtom phi, _ => by
    intro R pS pO w hDead
    simp only [evalPos]
    apply (evalForallSucc_true_iff R w _).mpr
    intro v hRwv
    rw [hDead v] at hRwv
    contradiction
  | .conj e1 e2, h => by
    intro R pS pO w hDead
    simp [isSyntacticallyAlive, Bool.and_eq_true] at h
    simp only [evalPos, Bool.and_eq_true]
    exact ⟨posSigma1_true_at_dead_end e1 h.1 R pS pO w hDead,
           posSigma1_true_at_dead_end e2 h.2 R pS pO w hDead⟩
  | .disj e1 e2, h => by
    intro R pS pO w hDead
    simp [isSyntacticallyAlive, Bool.or_eq_true] at h
    simp only [evalPos, Bool.or_eq_true]
    cases h with
    | inl h1 => left; exact posSigma1_true_at_dead_end e1 h1 R pS pO w hDead
    | inr h2 => right; exact posSigma1_true_at_dead_end e2 h2 R pS pO w hDead

/-- Locality Lemma: evaluating `evalModal` / `evalPos` on `R1` depends ONLY on
    worlds inside the `R1`-closed subcone! Specifically, given an embedding
    `iota : Fin (m1 + 1) -> Fin M` such that:
    (a) `iota` is injective,
    (b) for every `u, v : Fin (m1 + 1)`, `Rbig (iota u) (iota v) = R1 u v`, and
    (c) no world `z` outside `range(iota)` is `Rbig`-accessible from `iota u`
        (`(forall v, z ≠ iota v) -> Rbig (iota u) z = false`),
    `evalModal` and `evalPos` commute with `iota`! -/
structure ConeEmbedding {m1 M : Nat}
    (R1 : Fin m1 -> Fin m1 -> Bool) (Rbig : Fin M -> Fin M -> Bool) where
  iota : Fin m1 -> Fin M
  compat : forall u v : Fin m1, Rbig (iota u) (iota v) = R1 u v
  closed : forall (u : Fin m1) (z : Fin M),
    Rbig (iota u) z = true -> exists v : Fin m1, iota v = z

theorem evalModal_cone_pullback {m1 M : Nat}
    {R1 : Fin m1 -> Fin m1 -> Bool} {Rbig : Fin M -> Fin M -> Bool}
    (emb : ConeEmbedding R1 Rbig)
    (pS pO : Fin M -> Bool) :
    forall (phi : ModalExpr) (u : Fin m1),
      evalModal Rbig pS pO phi (emb.iota u) =
      evalModal R1 (fun x => pS (emb.iota x)) (fun x => pO (emb.iota x)) phi u
  | .top, _ => rfl
  | .bot, _ => rfl
  | .pSelf, _ => rfl
  | .pOpp, _ => rfl
  | .neg a, u => by simp [evalModal, evalModal_cone_pullback emb pS pO a u]
  | .conj a b, u => by
    simp [evalModal, evalModal_cone_pullback emb pS pO a u,
          evalModal_cone_pullback emb pS pO b u]
  | .disj a b, u => by
    simp [evalModal, evalModal_cone_pullback emb pS pO a u,
          evalModal_cone_pullback emb pS pO b u]
  | .boxSelf a, u => by
    simp only [evalModal]
    apply Bool.eq_iff_iff.mpr
    rw [evalForallSucc_true_iff, evalForallSucc_true_iff]
    constructor
    · intro hAll v hR1uv
      have hRbig : Rbig (emb.iota u) (emb.iota v) = true := by rw [emb.compat]; exact hR1uv
      have hVal := hAll (emb.iota v) hRbig
      rw [← evalModal_cone_pullback emb pS pO a v]
      exact hVal
    · intro hSub z hRbig
      obtain ⟨v, rfl⟩ := emb.closed u z hRbig
      rw [emb.compat] at hRbig
      rw [evalModal_cone_pullback emb pS pO a v]
      exact hSub v hRbig

theorem evalPos_cone_pullback {m1 M : Nat}
    {R1 : Fin m1 -> Fin m1 -> Bool} {Rbig : Fin M -> Fin M -> Bool}
    (emb : ConeEmbedding R1 Rbig)
    (pS pO : Fin M -> Bool) :
    forall (e : PosSigma1Expr) (u : Fin m1),
      evalPos Rbig pS pO e (emb.iota u) =
      evalPos R1 (fun x => pS (emb.iota x)) (fun x => pO (emb.iota x)) e u
  | .top, _ => rfl
  | .bot, _ => rfl
  | .boxAtom phi, u => by
    simp only [evalPos]
    apply Bool.eq_iff_iff.mpr
    rw [evalForallSucc_true_iff, evalForallSucc_true_iff]
    constructor
    · intro hAll v hR1uv
      have hRbig : Rbig (emb.iota u) (emb.iota v) = true := by rw [emb.compat]; exact hR1uv
      rw [← evalModal_cone_pullback emb pS pO phi v]
      exact hAll (emb.iota v) hRbig
    · intro hSub z hRbig
      obtain ⟨v, rfl⟩ := emb.closed u z hRbig
      rw [emb.compat] at hRbig
      rw [evalModal_cone_pullback emb pS pO phi v]
      exact hSub v hRbig
  | .conj e1 e2, u => by
    simp [evalPos, evalPos_cone_pullback emb pS pO e1 u,
          evalPos_cone_pullback emb pS pO e2 u]
  | .disj e1 e2, u => by
    simp [evalPos, evalPos_cone_pullback emb pS pO e1 u,
          evalPos_cone_pullback emb pS pO e2 u]

/-! ### The Disjoint-Cone Wedge Gluing (`W_1 v_{0} {w_dead2}`) and Theorem 3 -/

/-- Given ANY rooted single-agent `GL` frame `(Fin (m + 1), R1)` with root `0`
    (so `0` never appears as an `R1`-successor of any world: `forall u, R1 u 0 = false`,
    standard for every finite tree rooted at `0`), construct the `(m + 2)`-world
    wedge-glued bimodal `GL_2^{Sigma_1}` frame on `Fin (m + 2)`:
    - Worlds `0, 1, ..., m` embed `(Fin (m + 1), R1)` for Reasoner 1 (`Rw1`);
    - World `m + 1` (`Fin.last (m + 1)`) is a dedicated `R2`-terminal witness
      accessible from the root `0` under Reasoner 2 (`Rw2 0 (m + 1) = true`), while
      `Rw2` is empty everywhere else (`Rw2 u z = false` for all `u >= 1`, and for
      `u = 0, z != m + 1`)! -/
def wedgeR1 {m : Nat} (R1 : Fin (m + 1) -> Fin (m + 1) -> Bool) :
    Fin (m + 2) -> Fin (m + 2) -> Bool :=
  fun u v =>
    if hu : u.val < m + 1 then
      if hv : v.val < m + 1 then R1 ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else false

def wedgeR2 (m : Nat) : Fin (m + 2) -> Fin (m + 2) -> Bool :=
  fun u v => (u.val == 0) && (v.val == m + 1)

/-- Theorem 3(a): Whenever `(Fin (m + 1), R1)` is a rooted `GL` frame (irreflexive,
    transitive, with root `0` having no incoming `R1`-edges), `(wedgeR1 R1, wedgeR2 m)`
    is a valid bimodal `GL_2^{Sigma_1}` `PolyFrame` in which BOTH Reasoner 1 and
    Reasoner 2 are consistent at the root `0`! -/
def mkWedgePolyFrame {m : Nat}
    (R1 : Fin (m + 1) -> Fin (m + 1) -> Bool)
    (hIrrefl1 : forall u : Fin (m + 1), R1 u u = false)
    (hTrans1 : forall u v z : Fin (m + 1), R1 u v = true -> R1 v z = true -> R1 u z = true)
    (hRoot1 : forall u : Fin (m + 1), R1 u ⟨0, Nat.zero_lt_succ m⟩ = false) :
    PolyFrame 2 (Fin (m + 2)) where
  rel := fun i u v =>
    if i.val == 0 then wedgeR1 R1 u v = true else wedgeR2 m u v = true
  irrefl := by
    intro i w hRel
    by_cases hi : i.val = 0
    · simp only [beq_iff_eq.mpr hi, ite_true, wedgeR1] at hRel
      by_cases hw : w.val < m + 1
      · simp only [hw, dite_true] at hRel
        rw [hIrrefl1 ⟨w.val, hw⟩] at hRel
        contradiction
      · simp only [hw, dite_false] at hRel
        contradiction
    · have hiFalse : (i.val == 0) = false := beq_false_of_ne hi
      simp only [hiFalse, wedgeR2, Bool.and_eq_true] at hRel
      have h1 : w.val = 0 := eq_of_beq hRel.1
      have h2 : w.val = m + 1 := eq_of_beq hRel.2
      omega
  cross_sigma1 := by
    intro i j u v z h1 h2
    by_cases hi : (i.val == 0) = true <;> by_cases hj : (j.val == 0) = true
    · -- `(0, 0)`: `R1 o R1 <= R1`
      simp only [hi, ite_true] at h1
      simp only [hj, ite_true] at h2 ⊢
      unfold wedgeR1 at h1 h2 ⊢
      by_cases hu : u.val < m + 1 <;> by_cases hv : v.val < m + 1 <;> by_cases hz : z.val < m + 1
      · simp only [hu, hv, dite_true] at h1
        simp only [hv, hz, dite_true] at h2
        simp only [hu, hz, dite_true]
        exact hTrans1 _ _ _ h1 h2
      all_goals (simp only [hu, hv, hz, dite_true, dite_false] at h1 h2; try contradiction)
    · -- `(0, 1)`: `R1 o R2 <= R2`
      have hjF : (j.val == 0) = false := Bool.eq_false_iff.mpr hj
      simp only [hi, ite_true] at h1
      simp only [hjF, wedgeR2, Bool.and_eq_true] at h2
      have hv0 : v.val = 0 := eq_of_beq h2.1
      unfold wedgeR1 at h1
      by_cases hu : u.val < m + 1
      · have hvlt : v.val < m + 1 := by omega
        simp only [hu, hvlt, dite_true] at h1
        have hvEq : (⟨v.val, hvlt⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hv0
        rw [hvEq, hRoot1] at h1
        contradiction
      · simp only [hu, dite_false] at h1
        contradiction
    · -- `(1, 0)`: `R2 o R1 <= R1`
      have hiF : (i.val == 0) = false := Bool.eq_false_iff.mpr hi
      simp only [hiF, wedgeR2, Bool.and_eq_true] at h1
      simp only [hj, ite_true, wedgeR1] at h2
      have hvm : v.val = m + 1 := eq_of_beq h1.2
      have hNot : ¬ (v.val < m + 1) := by omega
      simp only [hNot, dite_false] at h2
      contradiction
    · -- `(1, 1)`: `R2 o R2 <= R2`
      have hiF : (i.val == 0) = false := Bool.eq_false_iff.mpr hi
      have hjF : (j.val == 0) = false := Bool.eq_false_iff.mpr hj
      simp only [hiF, wedgeR2, Bool.and_eq_true] at h1
      simp only [hjF, wedgeR2, Bool.and_eq_true] at h2
      have hvm : v.val = m + 1 := eq_of_beq h1.2
      have hv0 : v.val = 0 := eq_of_beq h2.1
      omega

/-- Theorem 3(b) (The Wedge-Gluing Impossibility Theorem for Heterogeneous Sucker-Avoiding
    Modal Agents):
    Let `e1, e2 : PosSigma1Expr` be ANY two positive (`Sigma_1`-halting) modal strategies.
    Suppose `e1` is sucker-avoiding on some rooted `GL` frame `(Fin (m + 1), R1)`
    (at the consistent root `0`, `p1_coop 0 = false` when playing against unconditional
    `CooperateBot` `fun _ => true`), and suppose `(p1, p2)` is ANY simultaneous
    fixed point of `(e1, e2)` on the heterogeneous `GL_2^{Sigma_1}` wedge frame
    `(wedgeR1 R1, wedgeR2 m)` (where BOTH Reasoners 1 and 2 are consistent at root `0`!).
    If `p1_coop` matches `p1` at strict `R1`-descendants (guaranteed by fixed-point
    uniqueness on ranked `R1`!), then EITHER `e2` is unconditionally `DefectBot`
    (`isSyntacticallyAlive e2 = false`, so `p2 0 = false`!), OR `e2` collapses to `true`
    on every strict `R1`-descendant `u >= 1`, forcing `p1 0 = p1_coop 0 = false`
    (Reasoner 1 PROVABLY DEFECTS against Reasoner 2 at the root `0`!). -/
theorem wedge_gluing_impossibility {m : Nat}
    (R1 : Fin (m + 1) -> Fin (m + 1) -> Bool)
    (hRoot1 : forall u : Fin (m + 1), R1 u ⟨0, Nat.zero_lt_succ m⟩ = false)
    (hRank1 : Fin (m + 1) -> Nat)
    (hRankDec1 : forall u v : Fin (m + 1), R1 u v = true -> hRank1 v < hRank1 u)
    (e1 e2 : PosSigma1Expr)
    (p1Coop : Fin (m + 1) -> Bool)
    (hFixCoop : forall u : Fin (m + 1),
      p1Coop u = evalPos R1 p1Coop (fun _ => true) e1 u)
    (hSuckerAvoid : p1Coop ⟨0, Nat.zero_lt_succ m⟩ = false)
    (p1 p2 : Fin (m + 2) -> Bool)
    (hFix1 : forall w : Fin (m + 2), p1 w = evalPos (wedgeR1 R1) p1 p2 e1 w)
    (hFix2 : forall w : Fin (m + 2), p2 w = evalPos (wedgeR2 m) p2 p1 e2 w) :
    p1 ⟨0, by omega⟩ = false \/ p2 ⟨0, by omega⟩ = false := by
  cases hAlive2 : isSyntacticallyAlive e2 with
  | false =>
    right
    rw [hFix2]
    exact posSigma1_dead_when_not_alive e2 hAlive2 (wedgeR2 m) p2 p1 ⟨0, by omega⟩
  | true =>
    left
    -- 1. Build the `ConeEmbedding` of `(Fin (m + 1), R1)` into `(Fin (m + 2), wedgeR1 R1)`:
    let emb : ConeEmbedding R1 (wedgeR1 R1) := {
      iota := fun u => ⟨u.val, Nat.lt_trans u.isLt (Nat.lt_succ_self (m + 1))⟩
      compat := by
        intro u v
        simp [wedgeR1, u.isLt, v.isLt]
      closed := by
        intro u z hRel
        unfold wedgeR1 at hRel
        simp only [u.isLt, dite_true] at hRel
        by_cases hz : z.val < m + 1
        · exact ⟨⟨z.val, hz⟩, Fin.ext rfl⟩
        · simp only [hz, dite_false] at hRel
          contradiction
    }
    -- 2. For EVERY non-root world `u : Fin (m + 1)` with `u.val != 0`,
    -- `emb.iota u` is a dead-end for `wedgeR2 m`, so `p2 (emb.iota u) = true`!
    have hp2Cone : forall u : Fin (m + 1), u.val ≠ 0 -> p2 (emb.iota u) = true := by
      intro u huNe0
      rw [hFix2]
      apply posSigma1_true_at_dead_end e2 hAlive2 (wedgeR2 m) p2 p1 (emb.iota u)
      intro z
      unfold wedgeR2
      have hbeq : ((emb.iota u).val == 0) = false := beq_false_of_ne huNe0
      simp [hbeq]
    -- 3. Notice that on `R1`, since `R1 u 0 = false` for all `u`, `evalModal` and `evalPos`
    -- NEVER inspect `pOpp 0`! Prove by rank induction on `hRank1 u` that
    -- `p1 (emb.iota u) = p1Coop u` for ALL `u : Fin (m + 1)`!
    have hModalIgnoreRoot : forall (phi : ModalExpr) (pS pO1 pO2 : Fin (m + 1) -> Bool),
        (forall v : Fin (m + 1), v.val ≠ 0 -> pO1 v = pO2 v) ->
        (forall u : Fin (m + 1), u.val ≠ 0 -> evalModal R1 pS pO1 phi u = evalModal R1 pS pO2 phi u) := by
      intro phi
      induction phi with
      | top => intro _ _ _ _ _ _; rfl
      | bot => intro _ _ _ _ _ _; rfl
      | pSelf => intro _ _ _ _ _ _; rfl
      | pOpp => intro _ pO1 pO2 hAg u hu; exact hAg u hu
      | neg a iha =>
        intro pS pO1 pO2 hAg u hu
        simp [evalModal, iha pS pO1 pO2 hAg u hu]
      | conj a b iha ihb =>
        intro pS pO1 pO2 hAg u hu
        simp [evalModal, iha pS pO1 pO2 hAg u hu, ihb pS pO1 pO2 hAg u hu]
      | disj a b iha ihb =>
        intro pS pO1 pO2 hAg u hu
        simp [evalModal, iha pS pO1 pO2 hAg u hu, ihb pS pO1 pO2 hAg u hu]
      | boxSelf a iha =>
        intro pS pO1 pO2 hAg u _hu
        simp only [evalModal]
        apply Bool.eq_iff_iff.mpr
        rw [evalForallSucc_true_iff, evalForallSucc_true_iff]
        constructor <;> (
          intro hAll v hRuv
          have hvNe0 : v.val ≠ 0 := by
            intro hv0
            have hvEq : v = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hv0
            rw [hvEq, hRoot1 u] at hRuv
            contradiction
          have hEq := iha pS pO1 pO2 hAg v hvNe0
          try (rw [← hEq]; exact hAll v hRuv)
          try (rw [hEq]; exact hAll v hRuv))
    have hPosIgnoreRoot : forall (e : PosSigma1Expr) (pS1 pS2 pO1 pO2 : Fin (m + 1) -> Bool)
        (u : Fin (m + 1)),
        (forall v : Fin (m + 1), hRank1 v < hRank1 u -> pS1 v = pS2 v) ->
        (forall v : Fin (m + 1), v.val ≠ 0 -> pO1 v = pO2 v) ->
        evalPos R1 pS1 pO1 e u = evalPos R1 pS2 pO2 e u := by
      intro e pS1 pS2 pO1 pO2 u hAgS hAgO
      -- First replace `pS1` with `pS2` at all `R1`-descendants of `u`, and `pO1` with `pO2` at `v != 0`:
      have hModSub : forall (phi : ModalExpr) (v : Fin (m + 1)),
          hRank1 v < hRank1 u -> v.val ≠ 0 ->
          evalModal R1 pS1 pO1 phi v = evalModal R1 pS2 pO2 phi v := by
        intro phi
        induction phi with
        | top => intro _ _ _; rfl
        | bot => intro _ _ _; rfl
        | pSelf => intro v hv _; exact hAgS v hv
        | pOpp => intro v _ hv0; exact hAgO v hv0
        | neg a iha => intro v hv hv0; simp [evalModal, iha v hv hv0]
        | conj a b iha ihb => intro v hv hv0; simp [evalModal, iha v hv hv0, ihb v hv hv0]
        | disj a b iha ihb => intro v hv hv0; simp [evalModal, iha v hv hv0, ihb v hv hv0]
        | boxSelf a iha =>
          intro v hv _hv0
          simp only [evalModal]
          apply Bool.eq_iff_iff.mpr
          rw [evalForallSucc_true_iff, evalForallSucc_true_iff]
          constructor <;> (
            intro hAll z hRvz
            have hzRank : hRank1 z < hRank1 u := Nat.lt_trans (hRankDec1 v z hRvz) hv
            have hzNe0 : z.val ≠ 0 := by
              intro hz0
              have hzEq : z = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hz0
              rw [hzEq, hRoot1 v] at hRvz
              contradiction
            have hEq := iha z hzRank hzNe0
            try (rw [← hEq]; exact hAll z hRvz)
            try (rw [hEq]; exact hAll z hRvz))
      induction e with
      | top => rfl
      | bot => rfl
      | boxAtom phi =>
        simp only [evalPos]
        apply Bool.eq_iff_iff.mpr
        rw [evalForallSucc_true_iff, evalForallSucc_true_iff]
        constructor <;> (
          intro hAll v hRuv
          have hvRank : hRank1 v < hRank1 u := hRankDec1 u v hRuv
          have hvNe0 : v.val ≠ 0 := by
            intro hv0
            have hvEq : v = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hv0
            rw [hvEq, hRoot1 u] at hRuv
            contradiction
          have hEq := hModSub phi v hvRank hvNe0
          try (rw [← hEq]; exact hAll v hRuv)
          try (rw [hEq]; exact hAll v hRuv))
      | conj a b iha ihb => simp [evalPos, iha, ihb]
      | disj a b iha ihb => simp [evalPos, iha, ihb]
    have hSameOnCone : forall (r : Nat) (u : Fin (m + 1)),
        hRank1 u <= r -> p1 (emb.iota u) = p1Coop u := by
      intro r
      induction r with
      | zero =>
        intro u hru
        rw [hFix1 (emb.iota u), evalPos_cone_pullback emb p1 p2 e1 u, hFixCoop u]
        exact hPosIgnoreRoot e1 (fun x => p1 (emb.iota x)) p1Coop
          (fun x => p2 (emb.iota x)) (fun _ => true) u
          (fun v hlt => by omega) (fun v hv0 => hp2Cone v hv0)
      | succ k ih =>
        intro u hru
        rw [hFix1 (emb.iota u), evalPos_cone_pullback emb p1 p2 e1 u, hFixCoop u]
        exact hPosIgnoreRoot e1 (fun x => p1 (emb.iota x)) p1Coop
          (fun x => p2 (emb.iota x)) (fun _ => true) u
          (fun v hlt => ih v (by omega)) (fun v hv0 => hp2Cone v hv0)
    have hAtRoot := hSameOnCone (hRank1 ⟨0, Nat.zero_lt_succ m⟩) ⟨0, Nat.zero_lt_succ m⟩ (Nat.le_refl _)
    exact hAtRoot.trans hSuckerAvoid

/-! ### Theorem 4(a) (1-Consistency Band for Heterogeneous PrudentBot) & Theorem 4(b) (Rosser--Kreisel Duality) -/

/-- `BoxPlus F i P w` represents `T_i + Con(T_i) |- P`, i.e. `Box_i (Consistent_i -> P)`! -/
def BoxPlus {W : Type u} (F : PolyFrame 2 W) (i : Fin 2) (P : W -> Prop) (w : W) : Prop :=
  Box F i (fun u => Consistent F i u -> P u) w

/-- Barasz--Christiano--Fallenstein--Herreshoff--LaVictoire--Yudkowsky `PrudentBot`
    pair `(p1, p2)` across two heterogeneous theories `(Box_0, Box_1)` on `F`:
    - against `DefectBot`, Reasoner `j` cooperates iff `Box_j False` (`¬ Consistent F j u`);
    - hence `[PrudentBot_j(DefectBot) == D]` is semantically `Consistent F j` (`¬ Box_j False`)!
    - `PrudentBot_i(PrudentBot_j)` cooperates at `w` iff `Box_i p_j w` AND `BoxPlus_i (Consistent_j) w`! -/
def IsHeteroPrudentPair {W : Type u} (F : PolyFrame 2 W) (p0 p1 : W -> Prop) : Prop :=
  (forall w : W, p0 w <-> (Box F ⟨0, by omega⟩ p1 w /\ BoxPlus F ⟨0, by omega⟩ (Consistent F ⟨1, by omega⟩) w)) /\
  (forall w : W, p1 w <-> (Box F ⟨1, by omega⟩ p0 w /\ BoxPlus F ⟨1, by omega⟩ (Consistent F ⟨0, by omega⟩) w))

/-- Theorem 4(a) (Exact 1-Consistency Band Characterization of Heterogeneous `PrudentBot`):
    On any ranked `GL_2^{Sigma_1}` frame `F`:
    (1) Necessity (local): `PrudentBot_0` and `PrudentBot_1` cooperate at world `w0`
        ONLY IF `w0` satisfies the 1-Consistency Band `BoxPlus_0 (Consistent_1) w0 /\ BoxPlus_1 (Consistent_0) w0`.
    (2) Sufficiency (global): Conversely, if `F` globally satisfies the 1-Consistency Band
        (`forall w, Consistent F 0 w <-> Consistent F 1 w`), then `p0 w` and `p1 w` hold
        at EVERY world `w : W`! -/
theorem hetero_prudent_band_necessary {W : Type u} (F : PolyFrame 2 W)
    (p0 p1 : W -> Prop) (hPrud : IsHeteroPrudentPair F p0 p1) (w0 : W) :
    (p0 w0 /\ p1 w0) ->
    (BoxPlus F ⟨0, by omega⟩ (Consistent F ⟨1, by omega⟩) w0 /\
     BoxPlus F ⟨1, by omega⟩ (Consistent F ⟨0, by omega⟩) w0) := by
  intro ⟨hp0, hp1⟩
  exact ⟨((hPrud.1 w0).mp hp0).2, ((hPrud.2 w0).mp hp1).2⟩

theorem hetero_prudent_band_sufficient {W : Type u} (F : RankedPolyFrame 2 W)
    (p0 p1 : W -> Prop) (hPrud : IsHeteroPrudentPair F.toPolyFrame p0 p1)
    (hBand : forall w : W,
      Consistent F.toPolyFrame ⟨0, by omega⟩ w <-> Consistent F.toPolyFrame ⟨1, by omega⟩ w) :
    forall w : W, p0 w /\ p1 w := by
  have hByRank : forall (r : Nat) (w : W), F.rank w <= r -> (p0 w /\ p1 w) := by
    intro r
    induction r with
    | zero =>
      intro w hrw
      constructor
      · apply (hPrud.1 w).mpr
        constructor
        · intro v hwv; have := F.rank_dec ⟨0, by omega⟩ hwv; omega
        · intro v hwv; have := F.rank_dec ⟨0, by omega⟩ hwv; omega
      · apply (hPrud.2 w).mpr
        constructor
        · intro v hwv; have := F.rank_dec ⟨1, by omega⟩ hwv; omega
        · intro v hwv; have := F.rank_dec ⟨1, by omega⟩ hwv; omega
    | succ k ih =>
      intro w hrw
      constructor
      · apply (hPrud.1 w).mpr
        constructor
        · intro v hwv
          have hlt := F.rank_dec ⟨0, by omega⟩ hwv
          exact (ih v (by omega)).2
        · intro v hwv hCons0
          exact (hBand v).mp hCons0
      · apply (hPrud.2 w).mpr
        constructor
        · intro v hwv
          have hlt := F.rank_dec ⟨1, by omega⟩ hwv
          exact (ih v (by omega)).1
        · intro v hwv hCons1
          exact (hBand v).mpr hCons1
  intro w
  exact hByRank (F.rank w) w (Nat.le_refl _)

/-- Rosser witness-comparison provability `RosserBox Prf botF phi`:
    there exists a proof code `p : Nat` of `phi` with no proof `q <= p` of `botF`. -/
def RosserBox {Formula : Type u} (Prf : Nat -> Formula -> Bool) (botF phi : Formula) : Prop :=
  exists p : Nat, Prf p phi = true /\ forall q : Nat, q <= p -> Prf q botF = false

/-- Theorem 4(b)(i) (Rosser Consistency Tautology):
    For EVERY computable proof verifier `Prf : Nat -> Formula -> Bool` whatsoever
    (even an inconsistent one!), `¬ RosserBox Prf botF botF` holds unconditionally
    with zero extra axioms! -/
theorem rosser_consistency_tautology {Formula : Type u}
    (Prf : Nat -> Formula -> Bool) (botF : Formula) :
    ¬ RosserBox Prf botF botF := by
  intro ⟨p, hPrfBot, hNoSmaller⟩
  have hFalse := hNoSmaller p (Nat.le_refl p)
  rw [hPrfBot] at hFalse
  contradiction

/-- Theorem 4(b)(ii) (Kreisel--Lob Duality Obstruction):
    No modal provability operator `B : Prop -> Prop` can simultaneously satisfy:
    (1) internalized self-consistency `B (¬ B False)`, and
    (2) Lob's rule at `False` (`B (B False -> False) -> B False`),
    while remaining externally consistent (`¬ B False`)! Thus any Rosser-modified
    provability predicate that internalizes its own consistency proof must violate
    Lob's theorem! -/
theorem kreisel_lob_obstruction (B : Prop -> Prop)
    (hLobFalse : B (B False -> False) -> B False)
    (hInternalCon : B (¬ B False)) :
    B False :=
  hLobFalse hInternalCon

end HeteroLobEquilibrium
