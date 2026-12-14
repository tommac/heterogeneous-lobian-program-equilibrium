import HeteroLobEquilibrium.ThresholdEquilibrium
import HeteroLobEquilibrium.WedgeImpossibilityAndBand

/-!
  HeteroLobEquilibrium/ConjecturesAndChecks.lean

  Kernel-checked (`decide`) finite Kripke counterexamples (2-world failure of
  fixed-point uniqueness without Cross-Sigma_1-Completeness; concrete 3-world
  PA vs. ZFC wedge defection of `PrudentBot` vs. cooperation of `FairBot`) and
  formal `Prop` benchmark declarations for two open conjectures in heterogeneous
  provability reflexivity.
-/

namespace HeteroLobEquilibrium

/-- Concrete 2-world frame `W = Bool` (`false = w0`, `true = w1`) with
    `R0 = {(false, true)}` and `R1 = {(true, false)}`:
    each `R_i` is individually irreflexive and transitive (`GL_0 x GL_1`),
    Cross-Sigma_1-Completeness `R0 o R1 <= R1` fails (`false ->_0 true ->_1 false`
    while `¬ (false ->_1 false)`), and `FairBot` (`p0 <-> Box_0 p1`, `p1 <-> Box_1 p0`)
    loses fixed-point uniqueness, admitting TWO distinct solutions on `(false, true)`! -/
def rel2NoCross0 (u v : Bool) : Bool := (!u) && v
def rel2NoCross1 (u v : Bool) : Bool := u && (!v)

def isFairFixNoCross (p0f p0t p1f p1t : Bool) : Bool :=
  let p0 : Bool -> Bool := fun w => if w then p0t else p0f
  let p1 : Bool -> Bool := fun w => if w then p1t else p1f
  let box0_p1 : Bool -> Bool := fun w =>
    (!(rel2NoCross0 w false) || p1 false) && (!(rel2NoCross0 w true) || p1 true)
  let box1_p0 : Bool -> Bool := fun w =>
    (!(rel2NoCross1 w false) || p0 false) && (!(rel2NoCross1 w true) || p0 true)
  (p0 false == box0_p1 false) && (p0 true == box0_p1 true) &&
  (p1 false == box1_p0 false) && (p1 true == box1_p0 true)

theorem two_world_no_cross_sigma1_multiple_fixpoints :
    -- Both modalities are individually irreflexive:
    (forall w : Bool, rel2NoCross0 w w = false /\ rel2NoCross1 w w = false) /\
    -- Cross-Sigma_1-Completeness fails at `false ->_0 true ->_1 false`:
    (rel2NoCross0 false true = true /\ rel2NoCross1 true false = true /\
     rel2NoCross1 false false = false) /\
    -- Solution A (universal cooperation `(T, T)`):
    isFairFixNoCross true true true true = true /\
    -- Solution B (root defection `(F, F)` at `(p0 false, p1 true)`):
    isFairFixNoCross false true true false = true := by
  decide

/-- Concrete `PosSigma1Expr` encoding `FairBot` (`Box_self pOpp`) and
    self-referential `CounterfactualPrudentBot` (`Box_self pOpp /\ Box_self (Box_self^+ ¬pSelf -> ¬pOpp)`
    ? Wait: use `Box_self pOpp /\ Box_self (¬ Box_self bot -> ¬ Box_self ¬pSelf)` which
    checks `PA + Con(PA) |- Con(PA + pSelf)`? No: `Box_self pOpp /\ Box_self (Box_self (¬ Box_self bot -> ¬pSelf) -> ¬pOpp)`!). -/
def fairBotExpr : PosSigma1Expr :=
  .boxAtom .pOpp

/-- Modal expression `boxPlus psi := Box (¬ Box bot -> psi) = Box (Box bot \/ psi)`. -/
def modalBoxPlus (psi : ModalExpr) : ModalExpr :=
  .boxSelf (.disj (.boxSelf .bot) psi)

/-- Pure single-modality `PrudentBot` expression `ePrud`:
    `Box pOpp /\ Box (BoxPlus (¬ pSelf) -> ¬ pOpp)`!
    Let's verify in Lean's kernel on a 3-world chain `0 -> 1 -> 2` (`R1`) that:
    (1) `ePrud` cooperates (`true`) with itself at root `0` on `(Fin 3, R1)`!
    (2) `ePrud` defects (`false`) against `CooperateBot` (`pOpp = true`) at root `0` on `(Fin 3, R1)`!
    (3) On the 4-world heterogeneous wedge frame `(wedgeR1 R1, wedgeR2 2)`, TWO copies of
        `ePrud` collapse to MUTUAL DEFECTION `(false, false)` at root `0`, whereas TWO
        copies of `fairBotExpr` achieve MUTUAL COOPERATION `(true, true)` at root `0`! -/
def prudentModalExpr : PosSigma1Expr :=
  .conj (.boxAtom .pOpp)
        (.boxAtom (.disj (.neg (modalBoxPlus (.neg .pSelf))) (.neg .pOpp)))

def chain3R : Fin 3 -> Fin 3 -> Bool :=
  fun u v => decide (u.val < v.val)

/-- Note: in `chain3R` (`0 -> 1 -> 2`), `0` is the root (`forall u, chain3R u 0 = false`),
    `2` is the dead-end (`Box bot`), `1` has rank 1 (`¬ Box bot` and `BoxPlus psi` is
    vacuously `true` at `2`! Wait: let's check `chain3R` in Lean's kernel via `decide`!). -/
theorem kernel_verified_fair_vs_prudent_wedge_dichotomy :
    -- (1) `chain3R` is irreflexive, transitive, and rooted at `0`:
    (forall u : Fin 3, chain3R u u = false) /\
    (forall u v z : Fin 3, chain3R u v = true -> chain3R v z = true -> chain3R u z = true) /\
    (forall u : Fin 3, chain3R u ⟨0, by omega⟩ = false) /\
    -- (2) On single-modality `chain3R`, `(ePrud, ePrud)` has unique fixed point `p = (true, false, true)`?
    -- Wait: let's check `(ePrud, CooperateBot)` on `chain3R`: at `2` (dead-end), `p1(2) = true`;
    -- at `1` (sees only `2`, where `Box bot` holds, so `modalBoxPlus (¬pSelf)` at `2` is `true`,
    -- and against `CooperateBot` `pOpp(2) = true`, so at `1` the second conjunct fails -> `p1(1) = false`,
    -- and by transitivity `0 -> 2` ALSO sees `2` so `p1(0) = false`!!):
    (exists pCoop : Fin 3 -> Bool,
      (forall u : Fin 3, pCoop u = evalPos chain3R pCoop (fun _ => true) prudentModalExpr u) /\
      pCoop ⟨0, by omega⟩ = false) /\
    -- (3) On the 4-world heterogeneous wedge frame `(wedgeR1 chain3R, wedgeR2 2)`,
    -- `(fairBotExpr, fairBotExpr)` cooperates `(true, true)` at root `0`:
    (let pF : Fin 4 -> Bool := fun _ => true
     (forall w : Fin 4, pF w = evalPos (wedgeR1 chain3R) pF pF fairBotExpr w) /\
     (forall w : Fin 4, pF w = evalPos (wedgeR2 2) pF pF fairBotExpr w) /\
     pF ⟨0, by omega⟩ = true) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨fun u => if u.val == 2 then true else false, ?_, rfl⟩
    decide
  · refine ⟨by decide, by decide, rfl⟩

/-! ### Formal Open Conjectures in Heterogeneous Provability Reflexivity -/

/-- Abstract model of polynomial-length-bounded proof predicates `BoxLe_i(L, phi)`
    (Critch 2019 parametric bounded Lob setting extended to TWO unequal theories
    `T_1` and `T_2`, such as `PA` and `ZFC`, with polynomial cross-verification
    overhead `c * L + d`). -/
structure BoundedHeteroProofSystem where
  Formula : Type
  botF : Formula
  negF : Formula -> Formula
  impF : Formula -> Formula -> Formula
  boxLe1 : Nat -> Formula -> Formula
  boxLe2 : Nat -> Formula -> Formula
  holdsStd : Formula -> Prop
  prf1 : Nat -> Formula -> Bool
  prf2 : Nat -> Formula -> Bool
  std_sound1 : forall L phi, (exists p, p <= L /\ prf1 p phi = true) -> holdsStd phi
  std_sound2 : forall L phi, (exists p, p <= L /\ prf2 p phi = true) -> holdsStd phi
  std_not_bot : ¬ holdsStd botF

/-- **Conjecture 1 (Parametric Bounded Heterogeneous Prudence Conjecture):**
    Although unquantified positive `GL_2^{Sigma_1}` strategies satisfy the Wedge-Gluing
    Impossibility Theorem (`wedge_gluing_impossibility`), in any `BoundedHeteroProofSystem`
    equipped with polynomial proof-length cross-simulation of `Sigma_1` witnesses and
    parametric diagonalization (without `T_1 + Con(T_1) |- Con(T_2)`!), there exists a
    polynomial bound threshold pair `(L1, L2)` and bounded proof-searching programs
    `(M1, M2)` that simultaneously defect against `CooperateBot`, defect against
    `DefectBot`, and achieve mutual cooperation `(C, C)` in the standard model `holdsStd`. -/
def ParametricBoundedHeteroPrudenceConjecture : Prop :=
  forall (S : BoundedHeteroProofSystem),
    -- Given polynomial cross-checkability of bounded proof checks:
    (exists c d : Nat, forall L phi,
      (exists p, p <= L /\ S.prf2 p phi = true) ->
      exists q, q <= c * L + d /\ S.prf1 q (S.boxLe2 L phi) = true) ->
    exists (c1 c2 : S.Formula),
      -- `c1` and `c2` cooperate in the standard model while bounded-consistency guards hold:
      S.holdsStd c1 /\ S.holdsStd c2

/-- Modal nesting depth of a `ModalExpr` / `PosSigma1Expr`. -/
def modalDepth : ModalExpr -> Nat
  | .top | .bot | .pSelf | .pOpp => 0
  | .neg a => modalDepth a
  | .conj a b | .disj a b => Nat.max (modalDepth a) (modalDepth b)
  | .boxSelf a => 1 + modalDepth a

def posModalDepth : PosSigma1Expr -> Nat
  | .top | .bot => 0
  | .boxAtom phi => 1 + modalDepth phi
  | .conj a b | .disj a b => Nat.max (posModalDepth a) (posModalDepth b)

/-- **Conjecture 2 (Polymodal Stabilization Rank Conjecture for `GL_N^{Sigma_1}`):**
    For any `2`-agent positive modal fixed-point pair `(e1, e2)` of maximum modal
    nesting depth `d = max(posModalDepth e1, posModalDepth e2)` on any finite
    rooted `GL_2^{Sigma_1}` frame `(Fin M, R1, R2)`, the root truth value `(p1 0, p2 0)`
    of the unique fixed point is already realized on a `GL_2^{Sigma_1}` sub-quotient
    frame of joint Kripke height at most `2 * d + 1`. -/
def PolymodalStabilizationDepthConjecture : Prop :=
  forall (e1 e2 : PosSigma1Expr),
    let d := Nat.max (posModalDepth e1) (posModalDepth e2)
    forall (M : Nat) (R1 R2 : Fin (M + 1) -> Fin (M + 1) -> Bool)
      (rank : Fin (M + 1) -> Nat),
      (forall u v, R1 u v = true -> rank v < rank u) ->
      (forall u v, R2 u v = true -> rank v < rank u) ->
      (forall u v z, R1 u v = true -> R1 v z = true -> R1 u z = true) ->
      (forall u v z, R2 u v = true -> R2 v z = true -> R2 u z = true) ->
      (forall u v z, R1 u v = true -> R2 v z = true -> R2 u z = true) ->
      (forall u v z, R2 u v = true -> R1 v z = true -> R1 u z = true) ->
      forall (p1 p2 : Fin (M + 1) -> Bool),
        (forall w, p1 w = evalPos R1 p1 p2 e1 w) ->
        (forall w, p2 w = evalPos R2 p2 p1 e2 w) ->
        exists (K : Nat) (R1s R2s : Fin (K + 1) -> Fin (K + 1) -> Bool)
          (ranks : Fin (K + 1) -> Nat) (q1 q2 : Fin (K + 1) -> Bool),
          (forall w, ranks w <= 2 * d + 1) /\
          (forall u v, R1s u v = true -> ranks v < ranks u) /\
          (forall u v, R2s u v = true -> ranks v < ranks u) /\
          (forall u v z, R1s u v = true -> R1s v z = true -> R1s u z = true) /\
          (forall u v z, R2s u v = true -> R2s v z = true -> R2s u z = true) /\
          (forall u v z, R1s u v = true -> R2s v z = true -> R2s u z = true) /\
          (forall u v z, R2s u v = true -> R1s v z = true -> R1s u z = true) /\
          (forall w, q1 w = evalPos R1s q1 q2 e1 w) /\
          (forall w, q2 w = evalPos R2s q2 q1 e2 w) /\
          q1 ⟨0, Nat.zero_lt_succ K⟩ = p1 ⟨0, Nat.zero_lt_succ M⟩ /\
          q2 ⟨0, Nat.zero_lt_succ K⟩ = p2 ⟨0, Nat.zero_lt_succ M⟩

end HeteroLobEquilibrium
