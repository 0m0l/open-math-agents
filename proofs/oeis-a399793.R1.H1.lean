import OMAReductions.R_oeis_a399793_R1
import Mathlib

open OMA.S_oeis_a399793

namespace OMAH399793

def evens (m : ℕ) : Finset ℕ := (Finset.range m).image (fun i => 2 * i + 2)

lemma bad_of_mod (s : Finset ℕ) (hev : ∀ x ∈ s, 2 ∣ x)
    (hsum : (∑ x ∈ s, (x : ℤ)) % 4 = 2) : Bad s := by
  rintro ⟨f, hf, hle⟩
  have hdvd : (4 : ℤ) ∣ ∑ x ∈ s, ((x : ℤ) * f x - (x : ℤ)) := by
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨k, rfl⟩ := hev x hx
    rcases hf _ hx with h | h <;> rw [h]
    · exact ⟨-(k : ℤ), by push_cast; ring⟩
    · exact ⟨0, by ring⟩
  rw [Finset.sum_sub_distrib] at hdvd
  have h1 := abs_le.1 hle
  omega

lemma sum_evens (m : ℕ) :
    ∑ x ∈ evens m, (x : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  unfold evens
  rw [Finset.sum_image (fun a _ b _ h => by omega)]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma card_evens (m : ℕ) : (evens m).card = m := by
  unfold evens
  rw [Finset.card_image_of_injective _ (fun a b h => by simp at h; omega), Finset.card_range]

lemma evens_sub (m n : ℕ) (hm : 2 * m ≤ n) :
    evens m ⊆ Finset.Icc 1 n := by
  intro x hx
  unfold evens at hx
  simp only [Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [Finset.mem_Icc]
  omega

lemma evens_even (m : ℕ) : ∀ x ∈ evens m, 2 ∣ x := by
  intro x hx
  unfold evens at hx
  simp only [Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact ⟨i + 1, by ring⟩

lemma mod4 (m : ℕ) : ((m : ℤ) * ((m : ℤ) + 1)) % 4 = (((m % 4 : ℕ) : ℤ) * (((m % 4 : ℕ) : ℤ) + 1)) % 4 := by
  have : (m : ℤ) = 4 * ((m / 4 : ℕ) : ℤ) + ((m % 4 : ℕ) : ℤ) := by
    have := Nat.div_add_mod m 4
    exact_mod_cast this.symm
  rw [this]
  ring_nf
  omega

end OMAH399793

open OMAH399793 in
theorem OMA.solution : OMA.R_oeis_a399793_R1.H1 := by
  intro n hn
  set m := n / 2 with hm
  have hmn : 2 * m ≤ n := by omega
  have hmr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · have h' : m % 4 = 1 ∨ m % 4 = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    refine ⟨evens m, evens_sub m n hmn, ?_, card_evens m⟩
    apply bad_of_mod _ (evens_even m)
    rw [sum_evens, mod4]
    rcases h' with h' | h' <;> rw [h'] <;> norm_num
  · have h' : m % 4 = 0 ∨ m % 4 = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    have h2 : 2 ∈ evens m := by
      unfold evens
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨0, by omega, rfl⟩
    refine ⟨(evens m).erase 2,
      (Finset.erase_subset _ _).trans (evens_sub m n hmn), ?_, ?_⟩
    · apply bad_of_mod _ (fun x hx => evens_even m x (Finset.mem_of_mem_erase hx))
      rw [Finset.sum_erase_eq_sub h2, sum_evens]
      have := mod4 m
      rcases h' with h' | h' <;> rw [h'] at this <;> norm_num at this <;> omega
    · rw [Finset.card_erase_of_mem h2, card_evens]
