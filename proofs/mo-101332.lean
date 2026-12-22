import OMAStatements.S_mo_101332
import Mathlib

-- Problem: mo-101332
-- Upstream: https://mathoverflow.net/questions/101332
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_101332
open OMA.S_mo_101332
variable {k : Type} [Field k]

lemma single (P Q : Nat → k) (n i : Nat) (hi : i ≤ n)
    (h : ∀ j ≤ n, j ≠ i → P j * Q (n - j) = 0) :
    polyMul P Q n = P i * Q (n - i) := by
  have eq (m : Nat) (f : Nat → k) : sumFin m f = ∑ j ∈ Finset.range m, f j := by
    induction m with
    | zero => simp [sumFin]
    | succ m ih => rw [sumFin, ih, Finset.sum_range_succ]
  unfold polyMul
  rw [eq, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  exact fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma mulOne (P : Nat → k) (n : Nat) : polyMul P (polyOne k) n = P n := by
  rw [single P _ n n le_rfl]
  · simp [polyOne]
  · intro j hj h
    simp [polyOne, show n - j ≠ 0 by omega]

lemma mulZero (P : Nat → k) (n : Nat) :
    polyMul P (polyDeriv (polyOne k)) n = 0 := by
  rw [single P _ n n le_rfl]
  · simp [polyDeriv, polyOne]
  · intros
    simp [polyDeriv, polyOne]

lemma leading (P Q : Nat → k) (d q : Nat) (hlt : q < d)
    (hp : HasDeg P d) (hq : HasDeg Q q) :
    wronskian P Q (d + q - 1) = ((d - q : Nat) : k) * (P d * Q q) := by
  have a : polyMul (polyDeriv P) Q (d + q - 1) = (d : k) * P d * Q q := by
    rw [single _ _ _ (d - 1) (by omega)]
    · simp only [polyDeriv, show d - 1 + 1 = d by omega,
        show d + q - 1 - (d - 1) = q by omega]
    · intro j hj h
      by_cases hjd : d < j + 1
      · simp [polyDeriv, hp.2 _ hjd]
      · rw [hq.2 _ (by omega), mul_zero]
  have b : polyMul P (polyDeriv Q) (d + q - 1) = P d * ((q : k) * Q q) := by
    cases q with
    | zero =>
      have hz : polyDeriv Q = polyDeriv (polyOne k) := by
        funext i
        simp [polyDeriv, polyOne, hq.2 (i + 1) (by omega)]
      simp [hz, mulZero]
    | succ q =>
      rw [single _ _ _ d (by omega)]
      · simp only [polyDeriv, show d + (q + 1) - 1 - d = q by omega]
      · intro j hj h
        by_cases hjd : d < j
        · rw [hp.2 _ hjd, zero_mul]
        · unfold polyDeriv
          rw [hq.2 _ (by omega), mul_zero, mul_zero]
  unfold wronskian polySub
  rw [a, b, Nat.cast_sub hlt.le]
  ring

end OMA.Aux_mo_101332

open OMA.S_mo_101332 OMA.Aux_mo_101332

theorem OMA.solution : type_of% @OMA.S_mo_101332.main := by
  refine ⟨fun _ _ => leading, ?_, ?_, ?_⟩
  · intro k inst p hc P Q d q hd hlt hp hq hw
    apply (hc.2 _).mp
    have h := hw.2 (d + q - 1) (by omega)
    rw [leading P Q d q hlt hp hq] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero hp.1 hq.1)
  · intro k inst p hc
    constructor
    · intro d hd hdiv
      have hz := (hc.2 d).mpr hdiv
      refine ⟨⟨by simp [polyZeroModP], ?_⟩, ⟨by simp [polyOne], ?_⟩, ?_, ?_⟩
      · intro i hi
        simp [polyZeroModP, hi.ne', show i ≠ 1 by omega]
      · intro i hi
        simp [polyOne, hi.ne']
      · simp [wronskian, polySub, mulOne, mulZero, polyDeriv, polyZeroModP]
      · intro i hi
        simp only [wronskian, polySub, mulOne, mulZero, sub_zero, polyDeriv]
        by_cases h : i + 1 = d
        · rw [h, hz, zero_mul]
        · simp [polyZeroModP, h, hi.ne']
    · intro d hd hdiv
      have ho : (d : k) = 1 := by
        have h := (hc.2 _).mpr hdiv
        rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at h
        exact h
      have hx : polyDeriv (polyX k) = polyOne k := by
        funext i
        cases i <;> simp [polyDeriv, polyX, polyOne]
      refine ⟨⟨by simp [polyOneModP], ?_⟩, ⟨by simp [polyX], ?_⟩, ?_, ?_, ?_⟩
      · intro i hi
        simp [polyOneModP, hi.ne', show i ≠ 0 by omega]
      · intro i hi
        simp [polyX, hi.ne']
      · simp [polyOneModP]
      · simp [wronskian, polySub, hx, polyOne, polyMul, sumFin, polyX, polyOneModP]
      · intro i hi
        unfold wronskian polySub
        rw [hx, mulOne, single _ _ _ (i - 1) (by omega)]
        · simp only [polyDeriv, show i - 1 + 1 = i by omega,
            show i - (i - 1) = 1 by omega]
          by_cases h : i = d
          · simp [h, ho, polyX]
          · simp [polyOneModP, h, hi.ne']
        · intro j hj h
          simp [polyX, show i - j ≠ 1 by omega]
  · intros
    omega
