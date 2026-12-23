import OMAStatements.S_mo_188670
import Mathlib

-- Problem: mo-188670
-- Upstream: https://mathoverflow.net/questions/188670
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_188670
open OMA.S_mo_188670 Module LinearMap

lemma bound {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (a : K) (ha : a ≠ 0) :
    finrank K (ker (g.comp f - a • LinearMap.id)) ≤
    finrank K (ker (f.comp g - a • LinearMap.id)) := by
  let F := (f.domRestrict (ker (g.comp f - a • LinearMap.id))).codRestrict
    (ker (f.comp g - a • LinearMap.id)) (by
      intro x
      have h := x.property
      simp only [mem_ker, LinearMap.sub_apply, comp_apply, LinearMap.smul_apply, id_apply, sub_eq_zero] at h
      simp only [mem_ker, LinearMap.sub_apply, comp_apply, LinearMap.smul_apply, id_apply, domRestrict_apply,
        h, map_smul, sub_self])
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  intro x y he
  have e : f x.val = f y.val := congrArg Subtype.val he
  have hx := x.property
  have hy := y.property
  simp only [mem_ker, LinearMap.sub_apply, comp_apply, LinearMap.smul_apply, id_apply, sub_eq_zero] at hx hy
  exact Subtype.ext (smul_right_injective _ ha (hx.symm.trans ((congrArg g e).trans hy)))

lemma sums (f : ℕ → ℤ) (n : ℕ) : intSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

lemma bits (n s : ℕ) : popcount n s ≤ n := by
  induction n generalizing s with
  | zero => simp [popcount]
  | succ n ih =>
    rw [popcount]
    have := ih (s / 2)
    omega

lemma pairs (f : ℕ → ℤ) (n : ℕ) :
    intSum f (n * 2) = ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [Nat.succ_mul, intSum, intSum, ih, Finset.sum_range_succ, mul_comm n 2, add_assoc]

end OMA.Aux_mo_188670

open OMA.S_mo_188670 OMA.Aux_mo_188670 Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_188670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ V W _ _ _ _ _ _ f g
    refine ⟨fun a ha => le_antisymm (bound f g a ha) (bound g f a ha), ?_⟩
    intro h
    have := f.finrank_range_add_finrank_ker
    have := g.finrank_range_add_finrank_ker
    omega
  · intro K _ n C _ _ _ d hd
    let R := fun i => (finrank K (range (d i)) : ℤ)
    let A := fun i => (-1 : ℤ)^i * (finrank K (C i) : ℤ)
    let B := fun i => (-1 : ℤ)^i * ((finrank K (ker (d i)) : ℤ) -
      (if i = 0 then 0 else R (i-1)))
    have aux (m : ℕ) : intSum A (m+1) = intSum B (m+1) + (-1 : ℤ)^m * R m := by
      induction m with
      | zero =>
        simp [intSum, A, B, R]
        rw [add_comm]
        exact_mod_cast (d 0).finrank_range_add_finrank_ker.symm
      | succ m ih =>
        rw [intSum, ih]
        conv_rhs => lhs; rw [intSum]
        have e : (finrank K (C (m+1)) : ℤ) = R (m+1) + finrank K (ker (d (m+1))) := by
          unfold R
          exact_mod_cast (d (m+1)).finrank_range_add_finrank_ker.symm
        simp only [A, B, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, e, pow_succ]
        ring
    change intSum A (n+1) = intSum B (n+1)
    rw [aux]
    simp [R, hd]
  · intro n c M q
    unfold khovanovGradDim kauffmanBracket
    simp only [sums, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have h : popcount n s < n+1 := Nat.lt_succ_of_le (bits n s)
    simp [mul_ite, Finset.mem_range, h, mul_assoc]
  · intro n c M q
    unfold kauffmanBracket
    rw [pow_succ 2, pairs, sums, sums, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : popcount (n+1) (2*i) = popcount n i := by rw [popcount, show 2*i / 2 = i by omega]; omega
    have ho : popcount (n+1) (2*i+1) = 1 + popcount n i := by rw [popcount, show (2*i+1) / 2 = i by omega]; omega
    rw [he, ho, add_assoc 1, pow_add, pow_add q 1]
    ring
