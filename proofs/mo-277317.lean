import OMAStatements.S_mo_277317
import Mathlib

open OMA.S_mo_277317

namespace OMA.P_mo_277317

def inst (R : CommRingF2) : AddCommMonoid R.Carrier where
  add := R.add
  zero := R.zero
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  nsmul := fun n x => Nat.rec R.zero (fun _ acc => R.add acc x) n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

theorem sum_eq (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ n, sumUpToR R F n = @Finset.sum ℕ R.Carrier (inst R) (Finset.range (n + 1)) F
  | 0 => by
    rw [@Finset.sum_range_one]
    rfl
  | n + 1 => by
    rw [@Finset.sum_range_succ, ← sum_eq R F n]
    rfl

theorem mul_zero' (R : CommRingF2) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

theorem odd_zero (R : CommRingF2) (p : Nat → R.Carrier) (k : Nat) :
    polyMul R p p (2 * k + 1) = R.zero := by
  letI := inst R
  unfold polyMul
  rw [sum_eq]
  apply Finset.sum_involution (fun j _ => 2 * k + 1 - j)
  · intro j hj
    rw [Finset.mem_range] at hj
    have h1 : 2 * k + 1 - (2 * k + 1 - j) = j := by omega
    show R.add _ _ = R.zero
    simp only [h1]
    rw [R.mul_comm (p (2 * k + 1 - j)) (p j)]
    exact R.add_self _
  · intro j hj _
    omega
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega

theorem even_eq (R : CommRingF2) (p : Nat → R.Carrier) (k : Nat) :
    polyMul R p p (2 * k) = R.mul (p k) (p k) := by
  letI := inst R
  unfold polyMul
  rw [sum_eq]
  have hk : k ∈ Finset.range (2 * k + 1) := by
    rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ hk]
  have hz : ∑ x ∈ (Finset.range (2 * k + 1)).erase k,
      (fun j => R.mul (p j) (p (2 * k - j))) x = (0 : R.Carrier) := by
    apply Finset.sum_involution (fun j _ => 2 * k - j)
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have h1 : 2 * k - (2 * k - j) = j := by omega
      show R.add _ _ = R.zero
      simp only [h1]
      rw [R.mul_comm (p (2 * k - j)) (p j)]
      exact R.add_self _
    · intro j hj _
      rw [Finset.mem_erase, Finset.mem_range] at hj
      omega
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj ⊢
      omega
    · intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      omega
  rw [hz]
  have h2 : 2 * k - k = k := by omega
  show R.add (R.mul (p k) (p (2 * k - k))) R.zero = _
  rw [R.add_zero, h2]

theorem part2 (R : CommRingF2) (xs : List R.Carrier) :
    ∀ d, ¬ IsPow2 d → moorePoly R xs d = R.zero := by
  induction xs with
  | nil =>
    intro d hd
    have : d ≠ 1 := by
      rintro rfl
      exact hd ⟨0, rfl⟩
    simp only [moorePoly, if_neg this]
  | cons a xs ih =>
    intro d hd
    show R.add (polyMul R (moorePoly R xs) (moorePoly R xs) d) (R.mul a (moorePoly R xs d)) = R.zero
    rw [ih d hd, mul_zero']
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [even_eq]
      have hk : ¬ IsPow2 k := by
        rintro ⟨j, rfl⟩
        exact hd ⟨j + 1, by rw [pow_succ]; ring⟩
      rw [ih k hk, R.zero_mul, R.add_zero]
    · rw [odd_zero, R.add_zero]

theorem not_pow2_between (m d : Nat) (h1 : 2 ^ m < d) (h2 : d < 2 ^ (m + 1)) : ¬ IsPow2 d := by
  rintro ⟨j, rfl⟩
  have a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  have b := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
  omega

theorem part3a (R : CommRingF2) (r : Nat) (xs : List R.Carrier) (hl : xs.length = r + 1)
    (i : Nat) (h0 : 0 < i) (h1 : i < 2 ^ r) : swBlock R xs i = R.zero := by
  unfold swBlock
  rw [hl]
  apply part2
  have e : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  apply not_pow2_between r <;> omega

theorem part3b (R : CommRingF2) (r : Nat) (xs : List R.Carrier) (hl : xs.length = r + 1)
    (hr : 2 ≤ r) (i : Nat) (h0 : 2 ^ r < i) (h1 : i < 2 ^ r + 2 ^ (r - 1)) :
    swBlock R xs i = R.zero := by
  unfold swBlock
  rw [hl]
  apply part2
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have e1 : 2 ^ (s + 2 + 1) = 2 * 2 ^ (s + 2) := by rw [pow_succ]; ring
  have e2 : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [pow_succ]; ring
  have e3 : s + 2 - 1 = s + 1 := by omega
  rw [e3] at h1
  apply not_pow2_between (s + 1)
  · omega
  · rw [show s + 1 + 1 = s + 2 by omega]; omega

theorem sum_zero (R : CommRingF2) (F : Nat → R.Carrier) :
    ∀ n, (∀ k, k ≤ n → F k = R.zero) → sumUpToR R F n = R.zero
  | 0, h => h 0 (le_refl _)
  | n + 1, h => by
    show R.add (sumUpToR R F n) (F (n + 1)) = R.zero
    rw [sum_zero R F n (fun k hk => h k (by omega)), h (n + 1) (le_refl _), R.add_zero]

theorem part4 (R : CommRingF2) (r : Nat) (hr : 2 ≤ r) (blocks : List (List R.Carrier))
    (hb : ∀ xs ∈ blocks, xs.length = r + 1) :
    ∀ j, (0 < j ∧ j < 2 ^ r) ∨ (2 ^ r < j ∧ j < 2 ^ r + 2 ^ (r - 1)) →
      whitneyProd R (blocks.map (swBlock R)) j = R.zero := by
  have eA : 2 ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  induction blocks with
  | nil =>
    intro j hj
    have : j ≠ 0 := by omega
    simp only [List.map_nil, whitneyProd, if_neg this]
  | cons xs bs ih =>
    intro j hj
    have hx : xs.length = r + 1 := hb xs (List.mem_cons_self ..)
    have ih' := ih (fun ys hy => hb ys (List.mem_cons_of_mem _ hy))
    show sumUpToR R _ j = R.zero
    apply sum_zero
    intro k hk
    by_cases k0 : k = 0
    · subst k0
      rw [Nat.sub_zero, ih' j hj, mul_zero']
    by_cases k1 : k < 2 ^ r
    · rw [part3a R r xs hx k (by omega) k1, R.zero_mul]
    by_cases k2 : k = 2 ^ r
    · rw [ih' (j - k) (by omega), mul_zero']
    · rw [part3b R r xs hx hr k (by omega) (by omega), R.zero_mul]

end OMA.P_mo_277317

open OMA.P_mo_277317 in
theorem OMA.solution : type_of% @OMA.S_mo_277317.main := by
  refine ⟨fun R p k => ⟨odd_zero R p k, even_eq R p k⟩, fun R xs d hd => part2 R xs d hd,
    fun R r xs hl => ⟨part3a R r xs hl, part3b R r xs hl⟩, ?_⟩
  intro R r hr blocks hb i h1 h2
  have hW := part4 R r hr blocks hb i (Or.inr ⟨h1, h2⟩)
  exact ⟨hW, fun HX zX fstar inj hz wE hw => inj _ _ (hw.trans (hW.trans hz.symm))⟩
