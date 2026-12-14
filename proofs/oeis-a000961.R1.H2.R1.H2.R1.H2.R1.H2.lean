import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace A961Count

open Finset

/-- weight of a prime l: reciprocal of the square of max l H -/
def wt (H l : ℕ) : ℚ := if l ≤ H then 1 / (H : ℚ) ^ 2 else 1 / (l : ℚ) ^ 2

theorem wt_nonneg (H l : ℕ) : 0 ≤ wt H l := by
  unfold wt
  split_ifs <;> positivity

theorem tele (n : ℕ) (hn : 0 < n) :
    1 / ((n + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
  have h0 : (0 : ℚ) < n := by exact_mod_cast hn
  have e : 1 / (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) = 1 / ((n : ℚ) * ((n : ℚ) + 1)) := by
    push_cast
    field_simp
    ring
  rw [e]
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem tail (H : ℕ) (hH : 0 < H) (k : ℕ) :
    ∑ l ∈ Finset.Ioc H (H + k), 1 / (l : ℚ) ^ 2 ≤ 1 / (H : ℚ) - 1 / ((H + k : ℕ) : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have := tele (H + k) (by omega)
    linarith

theorem wsum (H : ℕ) (hH : 0 < H) (L : Finset ℕ) (hL : ∀ l ∈ L, 1 ≤ l) :
    ∑ l ∈ L, wt H l ≤ 2 / (H : ℚ) := by
  have h0 : (0 : ℚ) < H := by exact_mod_cast hH
  have hsub : L ⊆ Finset.Icc 1 H ∪ Finset.Ioc H (H + L.sup id) := by
    intro l hl
    have h1 := hL l hl
    have h2 : l ≤ L.sup id := Finset.le_sup (f := id) hl
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Ioc H (H + L.sup id)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hx'
    omega
  have hA : ∑ l ∈ Finset.Icc 1 H, wt H l ≤ 1 / (H : ℚ) := by
    rw [Finset.sum_congr rfl (fun l hl => by
      show wt H l = 1 / (H : ℚ) ^ 2
      unfold wt
      rw [if_pos (Finset.mem_Icc.mp hl).2])]
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    apply le_of_eq
    simp only [Nat.add_sub_cancel]
    field_simp
  have hB : ∑ l ∈ Finset.Ioc H (H + L.sup id), wt H l ≤ 1 / (H : ℚ) := by
    rw [Finset.sum_congr rfl (fun l hl => by
      show wt H l = 1 / (l : ℚ) ^ 2
      unfold wt
      rw [if_neg (not_le.mpr (Finset.mem_Ioc.mp hl).1)])]
    have h3 := tail H hH (L.sup id)
    have h4 : (0 : ℚ) ≤ 1 / ((H + L.sup id : ℕ) : ℚ) := by positivity
    linarith
  calc ∑ l ∈ L, wt H l ≤ ∑ l ∈ Finset.Icc 1 H ∪ Finset.Ioc H (H + L.sup id), wt H l :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => wt_nonneg H l)
    _ = ∑ l ∈ Finset.Icc 1 H, wt H l + ∑ l ∈ Finset.Ioc H (H + L.sup id), wt H l :=
        Finset.sum_union hdisj
    _ ≤ 1 / (H : ℚ) + 1 / (H : ℚ) := add_le_add hA hB
    _ = 2 / (H : ℚ) := by ring

theorem key (s avoid : Finset ℕ) (H M : ℕ) (hH : 0 < H) (h1 : ∀ p ∈ s, H ^ 2 ≤ p)
    (h2 : ∀ p ∈ s, ∃ l : ℕ, l.Prime ∧ l ∉ avoid ∧ l ∣ p - 1 ∧ l ^ 2 ≤ p)
    (h3 : 2 * (M : ℚ) / H < ∑ p ∈ s, 1 / (p : ℚ)) :
    ∃ l : ℕ, l.Prime ∧ l ∉ avoid ∧ M < (s.filter fun p => l ∣ p - 1).card := by
  classical
  by_contra hcon
  push_neg at hcon
  choose! f hf using h2
  have h0 : (0 : ℚ) < H := by exact_mod_cast hH
  have hsum : ∑ p ∈ s, 1 / (p : ℚ) =
      ∑ l ∈ s.image f, ∑ p ∈ s.filter (fun p => f p = l), 1 / (p : ℚ) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem f hp) _).symm
  have inner : ∀ l ∈ s.image f,
      ∑ p ∈ s.filter (fun p => f p = l), 1 / (p : ℚ) ≤ (M : ℚ) * wt H l := by
    intro l hl
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hl
    have hcard : (s.filter (fun p => f p = f p0)).card ≤ M := by
      refine le_trans (Finset.card_le_card ?_) (hcon (f p0) (hf p0 hp0).1 (hf p0 hp0).2.1)
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2 ▸ (hf p hp.1).2.2.1⟩
    have hterm : ∀ p ∈ s.filter (fun p => f p = f p0), 1 / (p : ℚ) ≤ wt H (f p0) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hl2 : (f p0) ^ 2 ≤ p := hp.2 ▸ (hf p hp.1).2.2.2
      have hH2 := h1 p hp.1
      have hlpos : 0 < f p0 := (hf p0 hp0).1.pos
      unfold wt
      split_ifs with hle
      · apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hH2
      · have : (0 : ℚ) < (f p0 : ℚ) := by exact_mod_cast hlpos
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast hl2
    calc ∑ p ∈ s.filter (fun p => f p = f p0), 1 / (p : ℚ)
        ≤ ∑ _p ∈ s.filter (fun p => f p = f p0), wt H (f p0) := Finset.sum_le_sum hterm
      _ = ((s.filter (fun p => f p = f p0)).card : ℚ) * wt H (f p0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℚ) * wt H (f p0) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (wt_nonneg _ _)
  have hL : ∀ l ∈ s.image f, 1 ≤ l := by
    intro l hl
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hl
    exact (hf p0 hp0).1.pos
  have hfin : ∑ p ∈ s, 1 / (p : ℚ) ≤ 2 * (M : ℚ) / H := by
    rw [hsum]
    calc ∑ l ∈ s.image f, ∑ p ∈ s.filter (fun p => f p = l), 1 / (p : ℚ)
        ≤ ∑ l ∈ s.image f, (M : ℚ) * wt H l := Finset.sum_le_sum inner
      _ = (M : ℚ) * ∑ l ∈ s.image f, wt H l := by rw [Finset.mul_sum]
      _ ≤ (M : ℚ) * (2 / (H : ℚ)) :=
          mul_le_mul_of_nonneg_left (wsum H hH _ hL) (by positivity)
      _ = 2 * (M : ℚ) / H := by ring
  linarith

end A961Count

open A961Count in
theorem OMA.solution : OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact fun s avoid H M hH h1 h2 h3 => key s avoid H M hH h1 h2 h3
