import OMAStatements.S_mo_230242
import Mathlib.RingTheory.PowerSeries.Inverse

open OMA.S_mo_230242

namespace OMA.P_mo_230242

open PowerSeries

variable {R : Type} [CommRing R]

abbrev cauchy (f g : ℕ → R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

theorem coeff_product (f g : PowerSeries R) (k : ℕ) :
    coeff k (f * g) = cauchy (coeff · f) (coeff · g) k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem mk_cauchy (f g : ℕ → R) : mk (cauchy f g) = mk f * mk g := by
  apply PowerSeries.ext
  intro k
  rw [coeff_mk, coeff_product]
  simp only [cauchy, coeff_mk]

theorem dual_product {f g : ℕ → R} (hf : f 0 = 1) (hg : g 0 = 1)
    (h : ∀ k, 1 ≤ k → cauchy f g k = 0) : mk f * mk g = 1 := by
  rw [← mk_cauchy]
  apply PowerSeries.ext
  intro k
  rw [coeff_mk, coeff_one]
  by_cases hk : k = 0
  · subst k
    simp [cauchy, hf, hg]
  · rw [if_neg hk, h k (by omega)]

theorem dual_recurrence {f g : ℕ → R} (hf : f 0 = 1)
    (h : ∀ k, 1 ≤ k → cauchy f g k = 0) (k : ℕ) (hk : 1 ≤ k) :
    g k = -(∑ i ∈ Finset.range k, f (i + 1) * g (k - (i + 1))) := by
  have hz := h k hk
  unfold cauchy at hz
  rw [Finset.sum_range_succ', hf, Nat.sub_zero, one_mul] at hz
  exact eq_neg_of_add_eq_zero_right hz

theorem dual_mem {f g : ℕ → R} (hf : f 0 = 1) (hg : g 0 = 1)
    (h : ∀ k, 1 ≤ k → cauchy f g k = 0) (S : Subring R) (k : ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ k → f i ∈ S) : g k ∈ S := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [hg]
      exact S.one_mem
    · rw [dual_recurrence hf h k (by omega)]
      apply S.neg_mem
      apply sum_mem
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact S.mul_mem (hs (i + 1) (by omega) (by omega))
        (ih (k - (i + 1)) (by omega) fun j hj hj' => hs j hj (by omega))

abbrev generators (f : ℕ → R) (n : ℕ) : Set R :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = f i}

theorem bounded_mem (f : ℕ → R) (n : ℕ) (hf : ∀ i, n < i → f i = 0)
    (i : ℕ) (hi : 1 ≤ i) : f i ∈ Subring.closure (generators f n) := by
  by_cases hin : i ≤ n
  · exact Subring.subset_closure ⟨i, hi, hin, rfl⟩
  · rw [hf i (by omega)]
    exact (Subring.closure (generators f n)).zero_mem

end OMA.P_mo_230242

open OMA.P_mo_230242 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw
    let q := invOfUnit (mk w) 1
    have hp : mk w * q = 1 := mul_invOfUnit _ _ (by simpa using hw)
    refine ⟨(coeff · q), ⟨?_, ?_⟩, ?_⟩
    · change coeff 0 q = 1
      rw [coeff_zero_eq_constantCoeff_apply]
      simp [q]
    · intro k hk
      have hc := congrArg (fun p : PowerSeries R => coeff k p) hp
      rw [coeff_product, coeff_one, if_neg (by omega : k ≠ 0)] at hc
      simpa only [cauchy, coeff_mk] using hc
    · intro g hg
      have hq := dual_product hw hg.1 hg.2
      have he : mk g = q := calc
        mk g = (mk w * q) * mk g := by rw [hp, one_mul]
        _ = (mk w * mk g) * q := by rw [mul_right_comm]
        _ = q := by rw [hq, one_mul]
      funext k
      simpa only [coeff_mk] using congrArg (fun p : PowerSeries R => coeff k p) he
  · intro R _ w g hw hg h
    have h' : ∀ k, 1 ≤ k → cauchy g w k = 0 := by
      intro k hk
      have hp := dual_product hw hg h
      rw [mul_comm, ← mk_cauchy] at hp
      simpa only [coeff_mk, coeff_one, if_neg (by omega : k ≠ 0)]
        using congrArg (fun p : PowerSeries R => coeff k p) hp
    refine ⟨?_, ?_, ?_⟩
    · exact fun k => dual_mem hw hg h _ k fun i hi hik =>
        Subring.subset_closure ⟨i, hi, hik, rfl⟩
    · exact fun k => dual_mem hg hw h' _ k fun i hi hik =>
        Subring.subset_closure ⟨i, hi, hik, rfl⟩
    · intro n m hn hm
      change Subring.closure (generators w n) = Subring.closure (generators g m) ∧
        Subring.closure (generators w n) = Subring.closure (generators w n ∪ generators g m)
      have he : Subring.closure (generators w n) = Subring.closure (generators g m) := by
        apply le_antisymm <;> apply Subring.closure_le.mpr
        · rintro _ ⟨k, _, _, rfl⟩
          exact dual_mem hg hw h' _ k fun i hi _ => bounded_mem g m hm i hi
        · rintro _ ⟨k, _, _, rfl⟩
          exact dual_mem hw hg h _ k fun i hi _ => bounded_mem w n hn i hi
      refine ⟨he, le_antisymm (Subring.closure_mono fun _ hx => Or.inl hx) ?_⟩
      apply Subring.closure_le.mpr
      rintro x (hx | hx)
      · exact Subring.subset_closure hx
      · rw [he]
        exact Subring.subset_closure hx
  · intro R _ n m w g hw _ hn h
    refine ⟨fun hz j hj _ => hz j (by omega), fun hz j => ?_⟩
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hjn : j ≤ m + n
      · exact hz j (by omega) hjn
      · rw [dual_recurrence hw h j (by omega), Finset.sum_eq_zero, neg_zero]
        intro i hi
        by_cases hin : i + 1 ≤ n
        · rw [ih (j - (i + 1)) (by omega) (by omega), mul_zero]
        · rw [hn (i + 1) (by omega), zero_mul]
  · intro R _ w₁ g₁ w₂ g₂ hw₁ hg₁ hw₂ hg₂ h₁ h₂
    refine ⟨by simp [hw₁, hw₂], by simp [hg₁, hg₂], ?_⟩
    intro k hk
    have hp : mk (cauchy w₁ w₂) * mk (cauchy g₁ g₂) = 1 := by
      rw [mk_cauchy, mk_cauchy, mul_mul_mul_comm, dual_product hw₁ hg₁ h₁,
        dual_product hw₂ hg₂ h₂, mul_one]
    change cauchy (cauchy w₁ w₂) (cauchy g₁ g₂) k = 0
    simpa only [← mk_cauchy, coeff_mk, coeff_one, if_neg (by omega : k ≠ 0)]
      using congrArg (fun p : PowerSeries R => coeff k p) hp
  · intro R _ x k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    change (∑ i ∈ Finset.range j, (0 : R) * (-x) ^ (j + 1 - (i + 1 + 1))) +
      x * (-x) ^ (j + 1 - (0 + 1)) + 1 * (-x) ^ (j + 1 - 0) = 0
    simp [pow_succ, mul_comm]
