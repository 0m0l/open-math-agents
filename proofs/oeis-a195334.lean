import OMAStatements.S_oeis_a195334
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A195334
open OMA.S_oeis_a195334

lemma even_sum_double (m : ℕ) : evenDivSum (2 * m) = 2 * ∑ d ∈ m.divisors, d := by
  unfold evenDivSum
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hset : (2 * m).divisors.filter Even = m.divisors.image (fun d => 2 * d) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, hev⟩
      obtain ⟨e, rfl⟩ := even_iff_two_dvd.mp hev
      exact ⟨e, ⟨(Nat.mul_dvd_mul_iff_left (by norm_num)).mp hd, by omega⟩, rfl⟩
    · rintro ⟨e, ⟨he, _⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, even_two_mul e⟩
  have hinj : ∀ x ∈ m.divisors, ∀ y ∈ m.divisors,
      (fun d => 2 * d) x = (fun d => 2 * d) y → x = y := by
    intro x _ y _ h
    have h' : 2 * x = 2 * y := h
    omega
  rw [hset, Finset.sum_image hinj, Finset.mul_sum]

lemma odd_sum (k : ℕ) (hk : k % 2 = 1) : evenDivSum k = 0 := by
  unfold evenDivSum
  apply Finset.sum_eq_zero
  intro d hd
  exfalso
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdk, _⟩, hev⟩ := hd
  have h2 : 2 ∣ k := (even_iff_two_dvd.mp hev).trans hdk
  omega

lemma in_range (k : ℕ) (h : InA195334 k) : k ∈ Set.range (fun m : ℕ => 2 * m) := by
  obtain ⟨q, hq, hsum⟩ := h
  by_cases hk : k % 2 = 1
  · rw [odd_sum k hk] at hsum
    have := hq.two_le
    omega
  · refine ⟨k / 2, ?_⟩
    show 2 * (k / 2) = k
    omega

lemma iff_double (m : ℕ) : InA195334 (2 * m) ↔ InA023194 m := by
  unfold InA195334 InA023194
  rw [even_sum_double]
  constructor
  · rintro ⟨q, hq, h⟩
    have e : ∑ d ∈ m.divisors, d = q := by omega
    rw [e]
    exact hq
  · intro h
    exact ⟨_, h, rfl⟩

lemma nth_eq (i : ℕ) : Nat.nth InA195334 i = 2 * Nat.nth InA023194 i := by
  have hfun : (fun m => InA195334 (2 * m)) = InA023194 := by
    funext m
    exact propext (iff_double m)
  have hmono : StrictMono (fun m : ℕ => 2 * m) := by
    intro x y h
    show 2 * x < 2 * y
    omega
  by_cases h : ∀ hfi : (Set.ofPred InA195334).Finite, i < hfi.toFinset.card
  · have key : 2 * Nat.nth (fun j => InA195334 (2 * j)) i = Nat.nth InA195334 i :=
      Nat.nth_comp_of_strictMono hmono in_range h
    rw [hfun] at key
    exact key.symm
  · push Not at h
    obtain ⟨hfi, hle⟩ := h
    rw [Nat.nth_of_card_le hfi hle]
    have hBfin : (Set.ofPred InA023194).Finite := by
      apply Set.Finite.of_injOn (f := fun m : ℕ => 2 * m) (t := Set.ofPred InA195334) _ _ hfi
      · intro m hm
        exact (iff_double m).mpr hm
      · intro x _ y _ hxy
        have h' : 2 * x = 2 * y := hxy
        omega
    have hcard : hBfin.toFinset.card ≤ hfi.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun m : ℕ => 2 * m)
      · intro m hm
        have hm' : InA023194 m := (Set.Finite.mem_toFinset hBfin).mp hm
        exact (Set.Finite.mem_toFinset hfi).mpr ((iff_double m).mpr hm')
      · intro x _ y _ hxy
        have h' : 2 * x = 2 * y := hxy
        omega
    rw [Nat.nth_of_card_le hBfin (le_trans hcard hle)]

end A195334

theorem OMA.solution : type_of% @OMA.S_oeis_a195334.main := by
  intro n _
  exact A195334.nth_eq (n - 1)
