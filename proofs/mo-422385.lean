import OMAStatements.S_mo_422385
import Mathlib

-- Problem: mo-422385
-- Upstream: https://mathoverflow.net/questions/422385
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_422385

theorem OMA.solution : type_of% @OMA.S_mo_422385.main := by
  have eqLim (W : CompletionTower) (x : W.X) (s : InvLim W) :
      toInvLim W x = s ↔ ∀ n, W.κ n x = s.val n :=
    ⟨fun h n => congrFun (congrArg Subtype.val h) n, fun h => Subtype.ext (funext h)⟩
  have vanish (A : ShiftedLieAlg) (x : A.L) (n : Nat) (hn : 2 ≤ n) :
      iterBr A x n = A.zero := by
    induction n, hn using Nat.le_induction with
    | base => exact A.no_3_torsion _ (A.jacobi x x x)
    | succ n _ ih => rw [iterBr, ih, A.br_zero_right]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨vanish, rfl, ?_, vanish freeSLieOne (1, 0)⟩, ?_, ?_⟩
  · intro W
    simp only [eqLim]
    exact Iff.rfl
  · intro W
    simp only [eqLim]
    exact Iff.rfl
  · intro W N inj surj proj
    refine ⟨fun x y h => inj x y ((eqLim W x _).mp h N), ?_⟩
    intro s
    obtain ⟨x, hx⟩ := surj (s.val N)
    refine ⟨x, (eqLim W x s).mpr ?_⟩
    intro n
    rcases le_total N n with h | h
    · induction n, h using Nat.le_induction with
      | base => exact hx
      | succ n hn ih =>
        apply proj n hn
        rw [W.compat, s.property, ih]
    · clear inj surj proj
      revert hx
      induction N, h using Nat.le_induction with
      | base => exact id
      | succ k _ ih =>
        intro hk
        apply ih
        rw [← W.compat k x, hk, s.property]
  · intro c hc B
    refine ⟨(B + 1).toNat, fun n hn => ?_⟩
    change B ≤ (n : Int) * (c + 1) - 1
    have := Int.mul_nonneg (Int.natCast_nonneg n) hc
    rw [mul_add, mul_one]
    omega
  · intro c
    constructor
    · intro h
      obtain ⟨N, hN⟩ := h 1
      specialize hN N le_rfl
      change 1 ≤ (N : Int) * c at hN
      by_contra hc
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg N) (show c ≤ 0 by omega)
      omega
    · intro hc B
      refine ⟨B.toNat, fun n hn => ?_⟩
      exact le_trans (show B ≤ (n : Int) by omega)
        (le_mul_of_one_le_right (Int.natCast_nonneg n) hc)
  · intro h
    exact Int.one_ne_zero (congrArg Prod.snd h)
  · intro x y h
    apply Subtype.ext
    funext k
    exact congrFun ((eqLim polyTruncTower x _).mp h (k + 1)) ⟨k, Nat.lt_succ_self k⟩
  · intro h
    obtain ⟨x, hx⟩ := h ⟨fun _ _ => 1, fun _ => rfl⟩
    obtain ⟨N, hN⟩ := x.property
    have he : x.val N = 1 :=
      congrFun ((eqLim polyTruncTower x _).mp hx (N + 1)) ⟨N, Nat.lt_succ_self N⟩
    exact Int.one_ne_zero (he.symm.trans (hN N le_rfl))
