import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib

section

open Finset Erdos142

abbrev F {A : Set ℕ} := @OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.apFree_iff A 5 (by simp)

lemma U {N : ℕ} {T : Finset ℕ} (h : T ⊆ Icc 1 N) (f : (T : Set ℕ).IsAPOfLengthFree 5) : #T ≤ r 5 N :=
  le_csSup ⟨N, fun _ ⟨S, hS, _, e⟩ => e ▸ by simpa using card_le_card hS⟩ ⟨T, h, f, rfl⟩

lemma M (N : ℕ) : ∃ S, ∃ _ : S ⊆ Icc 1 N, ∃ _ : (S : Set ℕ).IsAPOfLengthFree 5, #S = r 5 N :=
  (Nat.sSup_mem ⟨0, ∅, by simp, F.2 fun ⟨_, _, _, h⟩ => by simpa using h 0 (by simp), rfl⟩ ⟨_, fun _ ⟨T, h, f, e⟩ => e ▸ U h f⟩ : r 5 N ∈ _)

lemma R (m n : ℕ) : r 5 (m + n) ≤ r 5 m + r 5 n := by
  obtain ⟨S, hS, hf, e⟩ := M (m + n)
  rw [← e, ← card_filter_add_card_filter_not (· ≤ m)]
  exact add_le_add (U ((filter_subset_filter _ hS).trans fun x => by simp; omega) fun t ht => hf t (ht.trans (filter_subset _ _))) ((card_image_of_injOn (f := (· - m)) fun x hx y hy e => by simp at hx hy e; omega).symm.trans_le (U (image_subset_iff.2 fun x hx => by simp at hx ⊢; have := mem_Icc.1 (hS hx.1); omega) (F.2 fun ⟨a, d, hd, h⟩ => F.1 hf ⟨a + m, d, hd, fun i hi => by obtain ⟨x, hx, e⟩ := mem_image.1 (h i hi); rw [mem_filter] at hx; exact (by omega : x = a + m + i * d) ▸ hx.1⟩)))

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨R, fun N hN => ?_⟩
  obtain ⟨S, hS, hf, e⟩ := M N
  obtain ⟨p, hp, h1, h2⟩ := Nat.bertrand (3 * N) (by omega)
  have c : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, (x + z : ZMod p) = y + y → x + z = y + y := by
    intro x hx z hz y hy h
    have := mem_Icc.1 (hS hx); have := mem_Icc.1 (hS hz); have := mem_Icc.1 (hS hy)
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by exact_mod_cast h)).eq_of_lt_of_lt (by omega) (by omega)
  refine ⟨p, hp, h1, by omega, S.image Nat.cast, (card_image_of_injOn fun x hx y hy e => by have := c x hx x hx y hy (by rw [e]); omega).trans e, ?_⟩
  rintro ⟨a, d, hd, h⟩
  simp only [mem_image] at h
  obtain ⟨x, hx, e⟩ := h 0 (by simp)
  obtain ⟨y, hy, f⟩ := h 1 (by simp)
  obtain ⟨z, hz, g⟩ := h 2 (by simp)
  obtain ⟨w, hw, j⟩ := h 3 (by simp)
  obtain ⟨v, hv, l⟩ := h 4 (by simp)
  have := c x hx z hz y hy (by linear_combination e + g - 2 * f)
  have := c y hy w hw z hz (by linear_combination f + j - 2 * g)
  have := c z hz v hv w hw (by linear_combination g + l - 2 * j)
  have : x ≠ y := fun h => hd (by subst h; linear_combination e - f)
  have : {x, y, z, w, v} ⊆ S := by simp [insert_subset_iff, *]
  exact F.1 hf ⟨min x v, y - x + (x - y), by omega, fun i hi => this (by interval_cases i <;> simp <;> omega)⟩

end
