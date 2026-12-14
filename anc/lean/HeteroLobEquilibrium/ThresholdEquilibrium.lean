import HeteroLobEquilibrium.KripkeFoundations

/-!
  HeteroLobEquilibrium/ThresholdEquilibrium.lean

  Theorem 2: Heterogeneous `k`-of-`N` Threshold Program Equilibrium across
  mutually untrusted `GL_N^{Sigma_1}` reasoners (`PA`, `ACA_0`, `ZFC`, etc.).
  - When `s >= k` players deploy `ThresholdFairBot_k` (and `N - s` deploy `DefectBot`),
    all `s` heterogeneous `ThresholdFairBot`s cooperate at EVERY world.
  - When `s < k`, EVERY consistent `ThresholdFairBot` defects in ONE step!
  - In the `k`-threshold public-goods / multiplayer Prisoner's Dilemma game,
    any critical coalition of size `s = k` forms a strict Nash program equilibrium.
-/

namespace HeteroLobEquilibrium

/-- Count how many indices `j : Fin N` satisfy a boolean predicate `B j`. -/
def countFin : (N : Nat) -> (Fin N -> Bool) -> Nat
  | 0, _ => 0
  | m + 1, B => (if B ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + countFin m (fun i => B i.succ)

theorem countFin_mono : forall (N : Nat) (A B : Fin N -> Bool),
    (forall j : Fin N, A j = true -> B j = true) ->
    countFin N A <= countFin N B
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, A, B, hAB => by
    simp only [countFin]
    have ih := countFin_mono m (fun i => A i.succ) (fun i => B i.succ) (fun i hi => hAB i.succ hi)
    have h0 := hAB ⟨0, Nat.zero_lt_succ m⟩
    cases hA : A ⟨0, Nat.zero_lt_succ m⟩ <;> cases hB : B ⟨0, Nat.zero_lt_succ m⟩
    · simp; omega
    · simp; omega
    · exfalso; have := h0 hA; rw [hB] at this; contradiction
    · simp; omega

/-- Decomposition of `countFin N B` at a chosen index `i : Fin N`:
    `countFin N B = (if B i then 1 else 0) + countFin N (fun j => !(j == i) && B j)`. -/
theorem countFin_split_at : forall (N : Nat) (B : Fin N -> Bool) (i : Fin N),
    countFin N B =
      (if B i then 1 else 0) + countFin N (fun j => !(j == i) && B j)
  | 0, _, i => Fin.elim0 i
  | m + 1, B, ⟨0, _⟩ => by
    simp only [countFin]
    have hTail : (fun t : Fin m => (!(t.succ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) && B t.succ)) =
        (fun t : Fin m => B t.succ) := by
      funext t
      have hne : t.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := by
        intro hEq
        have hv := congrArg Fin.val hEq
        simp [Fin.succ] at hv
      have hbeq : (t.succ == (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))) = false := beq_false_of_ne hne
      rw [hbeq]
      simp
    rw [hTail]
    simp
  | m + 1, B, ⟨r + 1, hr⟩ => by
    simp only [countFin]
    let iSub : Fin m := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    have ih := countFin_split_at m (fun t => B t.succ) iSub
    have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨r + 1, hr⟩ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp at hv
    have h0beq : ((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) == ⟨r + 1, hr⟩) = false :=
      beq_false_of_ne h0ne
    have hTail : (fun t : Fin m => !(t.succ == (⟨r + 1, hr⟩ : Fin (m + 1))) && B t.succ) =
        (fun t : Fin m => !(t == iSub) && B t.succ) := by
      funext t
      have hSame : (t.succ == (⟨r + 1, hr⟩ : Fin (m + 1))) = (t == iSub) := by
        by_cases h : t = iSub
        · subst h
          have : iSub.succ = (⟨r + 1, hr⟩ : Fin (m + 1)) := rfl
          rw [this, beq_self_eq_true, beq_self_eq_true]
        · have h1 : t.succ ≠ (⟨r + 1, hr⟩ : Fin (m + 1)) := by
            intro hEq
            apply h
            exact Fin.ext (Nat.succ.inj (congrArg Fin.val hEq))
          rw [beq_false_of_ne h1, beq_false_of_ne h]
      rw [hSame]
    have hBi : B ⟨r + 1, hr⟩ = B iSub.succ := rfl
    simp only [h0beq, hTail, hBi, ih]
    cases B ⟨0, Nat.zero_lt_succ m⟩ <;> simp <;> omega

theorem countFin_eq_zero : forall (N : Nat) (Z : Fin N -> Bool),
    (forall t : Fin N, Z t = false) -> countFin N Z = 0
  | 0, _, _ => rfl
  | m + 1, Z, hZ => by
    simp only [countFin, hZ ⟨0, Nat.zero_lt_succ m⟩]
    rw [countFin_eq_zero m (fun t => Z t.succ) (fun t => hZ t.succ)]
    rfl

/-- Number of OTHER players `j ≠ i` satisfying `P j v = true`. -/
def countOtherTrue {N : Nat} (state : Fin N -> Bool) (i : Fin N) : Nat :=
  countFin N (fun j => !(j == i) && state j)

/-- A boolean valuation `P : Fin N -> W -> Bool` satisfies the `k`-of-`N`
    heterogeneous `ThresholdFairBot` fixed-point specification for coalition
    `inCoalition : Fin N -> Bool` (with non-members playing `DefectBot`) on `F`:
    - if `inCoalition i = false`: `P i w = false`;
    - if `inCoalition i = true`: `P i w = true` iff for every `v` with `F.rel i w v`,
      `k <= 1 + countOtherTrue (fun j => P j v) i`. -/
def IsThresholdProfile {N : Nat} {W : Type u} (F : PolyFrame N W)
    (inCoalition : Fin N -> Bool) (k : Nat) (P : Fin N -> W -> Bool) : Prop :=
  forall (i : Fin N) (w : W),
    if inCoalition i then
      (P i w = true <-> forall v : W, F.rel i w v -> k <= 1 + countOtherTrue (fun j => P j v) i)
    else
      P i w = false

/-- Theorem 2(a) (Universal Super-Threshold Heterogeneous Cooperation):
    On ANY ranked `GL_N^{Sigma_1}` frame `F` (with zero cross-consistency axioms!),
    if the `ThresholdFairBot` coalition has size `s = countFin N inCoalition >= k`
    (with `k >= 1`), then EVERY coalition member cooperates (`P i w = true`) at
    EVERY world `w : W`. -/
theorem threshold_fairbot_superthreshold_cooperation {N : Nat} {W : Type u}
    (F : RankedPolyFrame N W)
    (inCoalition : Fin N -> Bool) (k : Nat)
    (hSuper : k <= countFin N inCoalition)
    (P : Fin N -> W -> Bool)
    (hProf : IsThresholdProfile F.toPolyFrame inCoalition k P) :
    forall (i : Fin N) (w : W), inCoalition i = true -> P i w = true := by
  have hByRank : forall (r : Nat) (i : Fin N) (w : W),
      F.rank w <= r -> inCoalition i = true -> P i w = true := by
    intro r
    induction r with
    | zero =>
      intro i w hrw hIn
      have hSpec := hProf i w
      simp [hIn] at hSpec
      apply hSpec.mpr
      intro v hwv
      have hlt := F.rank_dec i hwv
      omega
    | succ m ih =>
      intro i w hrw hIn
      have hSpec := hProf i w
      simp [hIn] at hSpec
      apply hSpec.mpr
      intro v hwv
      have hlt := F.rank_dec i hwv
      -- At world `v` (`rank v <= m`), every `j` with `inCoalition j = true` has `P j v = true`!
      have hMono : countFin N (fun j => !(j == i) && inCoalition j) <=
          countOtherTrue (fun j => P j v) i := by
        apply countFin_mono
        intro j hj
        simp [Bool.and_eq_true] at hj
        have hPjv : P j v = true := ih j v (by omega) hj.2
        simp [hj.1, hPjv]
      have hSplit := countFin_split_at N inCoalition i
      rw [hIn] at hSplit
      simp at hSplit
      omega
  intro i w hIn
  exact hByRank (F.rank w) i w (Nat.le_refl _) hIn

/-- Theorem 2(b) (One-Step Sub-Threshold Defection Guard):
    On ANY `GL_N^{Sigma_1}` frame `F` (ranked or not!), if `countFin N inCoalition < k`,
    then at EVERY world `w` where Player `i`'s theory `T_i` is consistent
    (`Consistent F i w`), Player `i` defects (`P i w = false`) — never exploited
    even if non-consistent worlds exist elsewhere in the frame! -/
theorem threshold_fairbot_subthreshold_defection {N : Nat} {W : Type u}
    (F : PolyFrame N W)
    (inCoalition : Fin N -> Bool) (k : Nat)
    (hSub : countFin N inCoalition < k)
    (P : Fin N -> W -> Bool)
    (hProf : IsThresholdProfile F inCoalition k P)
    (i : Fin N) (w : W) (hCons : Consistent F i w) :
    P i w = false := by
  by_cases hIn : inCoalition i = true
  · cases hPiw : P i w with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨v, hwv⟩ := hCons
      have hSpec := hProf i w
      simp [hIn] at hSpec
      have hAtV := hSpec.mp hPiw v hwv
      -- Bound `countOtherTrue (fun j => P j v) i <= countFin N (fun j => !(j == i) && inCoalition j)`:
      have hUpper : countOtherTrue (fun j => P j v) i <=
          countFin N (fun j => !(j == i) && inCoalition j) := by
        apply countFin_mono
        intro j hj
        simp [Bool.and_eq_true] at hj
        cases hInJ : inCoalition j with
        | true => simp [hj.1]
        | false =>
          have hDefJ := hProf j v
          simp [hInJ] at hDefJ
          rw [hDefJ] at hj
          simp at hj
      have hSplit := countFin_split_at N inCoalition i
      rw [hIn] at hSplit
      simp at hSplit
      omega
  · have hInF : inCoalition i = false := Bool.eq_false_iff.mpr hIn
    have hSpec := hProf i w
    simp [hInF] at hSpec
    exact hSpec

/-- Exact integer payoff of Player `i` in the `N`-player `k`-Threshold Public-Goods
    Dilemma: cooperating costs `cost`, and public reward `reward` (`reward > cost > 0`)
    is unlocked iff at least `k` players cooperate in total. -/
def thresholdGamePayoff {N : Nat} (reward cost k : Nat)
    (actions : Fin N -> Bool) (i : Fin N) : Int :=
  let totalCoop := countFin N actions
  let gain : Int := if k <= totalCoop then (reward : Int) else 0
  let paid : Int := if actions i then (cost : Int) else 0
  gain - paid

/-- Corollary 2(c) (Strict Heterogeneous Program Equilibrium at Critical Coalition `s = k`):
    At any world `w0` where all `N` players' theories are consistent (`forall j, Consistent F j w0`),
    let `inCoalition` have size `countFin N inCoalition = k` (`k >= 1`), and assume
    `0 < cost < reward`. If a coalition member `i` (`inCoalition i = true`) deviates
    from `ThresholdFairBot_k` to `DefectBot` (forming `inCoalition' j := !(j == i) && inCoalition j`),
    Player `i`'s realized payoff at `w0` strictly drops from `reward - cost > 0` to `0`! -/
theorem critical_coalition_strict_equilibrium {N : Nat} {W : Type u}
    (F : RankedPolyFrame N W)
    (inCoalition : Fin N -> Bool) (k reward cost : Nat)
    (hCrit : countFin N inCoalition = k)
    (_hCostPos : 0 < cost) (hProfit : cost < reward)
    (P P' : Fin N -> W -> Bool)
    (hProf : IsThresholdProfile F.toPolyFrame inCoalition k P)
    (i : Fin N) (hIn : inCoalition i = true)
    (hProfDev : IsThresholdProfile F.toPolyFrame (fun j => !(j == i) && inCoalition j) k P')
    (w0 : W) (hConsAll : forall j : Fin N, Consistent F.toPolyFrame j w0) :
    thresholdGamePayoff reward cost k (fun j => P' j w0) i <
    thresholdGamePayoff reward cost k (fun j => P j w0) i := by
  -- 1. Before deviation (`s = k >= k`): every coalition member cooperates, non-members defect!
  have hActBefore : (fun j => P j w0) = inCoalition := by
    funext j
    cases hCj : inCoalition j with
    | true =>
      exact threshold_fairbot_superthreshold_cooperation F inCoalition k (by omega) P hProf j w0 hCj
    | false =>
      have hSpec := hProf j w0
      simp [hCj] at hSpec
      exact hSpec
  -- 2. After `i` deviates to `DefectBot`, the new coalition has size `k - 1 < k`!
  let devCoalition : Fin N -> Bool := fun j => !(j == i) && inCoalition j
  have hSplit := countFin_split_at N inCoalition i
  rw [hIn] at hSplit
  simp at hSplit
  have hDevLt : countFin N devCoalition < k := by
    unfold devCoalition
    omega
  -- By Theorem 2(b), EVERY player `j` defects at `w0` after `i` deviates!
  have hAllDefect : forall j : Fin N, P' j w0 = false :=
    fun j => threshold_fairbot_subthreshold_defection F.toPolyFrame devCoalition k
      hDevLt P' hProfDev j w0 (hConsAll j)
  have hCountZero : countFin N (fun j => P' j w0) = 0 :=
    countFin_eq_zero N _ hAllDefect
  have hkPos : 1 <= k := by omega
  rw [hActBefore]
  unfold thresholdGamePayoff
  dsimp only
  simp [hCrit, hCountZero, hIn, hAllDefect i]
  omega

end HeteroLobEquilibrium
