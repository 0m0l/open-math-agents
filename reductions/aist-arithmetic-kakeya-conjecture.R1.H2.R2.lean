import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R1
import Mathlib

/-!
# Katz–Tao Arithmetic Kakeya Conjecture: Reciprocal-Threshold Monotonicity, Translation Normalization, and Projection-Skew Split

Refines `aist-arithmetic-kakeya-conjecture.R1.H2` by proving unconditionally:
1. **Exponent monotonicity**: for every nonempty `G : Finset (ℤ × ℤ)`, every projection image
   has cardinality at least `1`, so `δ₁ ≤ δ₂` implies `card ^ (1 + δ₁) ≤ card ^ (1 + δ₂)`.
   Hence the continuum `0 < δ` reduces to the countable reciprocal sequence `δ = 1 / (m + 1)`.
2. **Translation invariance**: shifting `G` by `(-p₀.1, -p₀.2)` for any `p₀ ∈ G` places
   `(0, 0) ∈ G'` while preserving `G.card`, `|π_1(G)|`, `|π_2(G)|`, `|π_-(G)|`, and
   `|(G.image (p ↦ p.1 + r * p.2))|` for every `r : ℚ`.
3. **Degenerate-case elimination**: including slope `0` unconditionally discharges all sets with
   `|π_2(G)| = 1` (hence all `|G| ≤ 2` together with `|π_-(G)| ≤ |π_2(G)|`), all sets with
   `|π_1(G)| = 1`, and all sets with `|π_-(G)| ≤ |π_2(G)|`, leaving only normalized sets
   `(0, 0) ∈ G` with `3 ≤ G.card`, `2 ≤ |π_1(G)|`, `2 ≤ |π_2(G)|`, and `|π_2(G)| < |π_-(G)|`.

We split the remaining normalized Katz–Tao problem at reciprocal exponents `1 / (m + 1)` by
projection skew into `H1` (`|π_1(G)| ≤ |π_2(G)|`) and `H2` (`|π_2(G)| < |π_1(G)|`).
-/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2

private lemma card_image_translate_sub (G : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) :
    ((G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image fun p => p.1 - p.2).card =
      (G.image fun p => p.1 - p.2).card := by
  have hEq : (G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image (fun p => p.1 - p.2) =
      (G.image fun p => p.1 - p.2).image (fun z => z - (p₀.1 - p₀.2)) := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1 - p.2, ⟨p, hp, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1 - p₀.1, p.2 - p₀.2), ⟨p, hp, rfl⟩, by ring⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma card_image_translate_fst (G : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) :
    ((G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image Prod.fst).card =
      (G.image Prod.fst).card := by
  have hEq : (G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image Prod.fst =
      (G.image Prod.fst).image (fun z => z - p₀.1) := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1 - p₀.1, p.2 - p₀.2), ⟨p, hp, rfl⟩, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma card_image_translate_snd (G : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) :
    ((G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image Prod.snd).card =
      (G.image Prod.snd).card := by
  have hEq : (G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image Prod.snd =
      (G.image Prod.snd).image (fun z => z - p₀.2) := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(p.1 - p₀.1, p.2 - p₀.2), ⟨p, hp, rfl⟩, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma card_image_translate_slope (G : Finset (ℤ × ℤ)) (p₀ : ℤ × ℤ) (r : ℚ) :
    ((G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image
        fun p => (p.1 : ℚ) + r * (p.2 : ℚ)).card =
      (G.image fun p => (p.1 : ℚ) + r * (p.2 : ℚ)).card := by
  have hEq : (G.image fun p : ℤ × ℤ => (p.1 - p₀.1, p.2 - p₀.2)).image
        (fun p => (p.1 : ℚ) + r * (p.2 : ℚ)) =
      (G.image fun p => (p.1 : ℚ) + r * (p.2 : ℚ)).image
        (fun z => z - ((p₀.1 : ℚ) + r * (p₀.2 : ℚ))) := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(p.1 : ℚ) + r * (p.2 : ℚ), ⟨p, hp, rfl⟩, ?_⟩
      push_cast; ring
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(p.1 - p₀.1, p.2 - p₀.2), ⟨p, hp, rfl⟩, ?_⟩
      push_cast; ring
  rw [hEq, Finset.card_image_of_injective _ (sub_left_injective)]

private lemma card_le_rpow_of_le {a b : ℕ} {δ : ℝ} (hb : 1 ≤ b) (hδ : 0 ≤ δ) (hab : a ≤ b) :
    (a : ℝ) ≤ (b : ℝ) ^ (1 + δ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h2 : (b : ℝ) ^ (1 : ℝ) ≤ (b : ℝ) ^ (1 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
  rw [Real.rpow_one] at h2
  exact h1.trans h2

private lemma rpow_mono_delta {b : ℕ} {δ₁ δ₂ : ℝ} (hb : 1 ≤ b) (hδ : δ₁ ≤ δ₂) :
    (b : ℝ) ^ (1 + δ₁) ≤ (b : ℝ) ^ (1 + δ₂) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hb) (by linarith)

private lemma sub_card_eq_slope_zero_of_snd_one (G : Finset (ℤ × ℤ))
    (hsnd : (G.image Prod.snd).card = 1) :
    (G.image fun p => p.1 - p.2).card =
      (G.image fun p => (p.1 : ℚ) + (0 : ℚ) * (p.2 : ℚ)).card := by
  obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hsnd
  have hall : ∀ p ∈ G, p.2 = y₀ := by
    intro p hp
    have hmem : p.2 ∈ G.image Prod.snd := Finset.mem_image_of_mem _ hp
    rw [hy₀] at hmem
    exact Finset.mem_singleton.mp hmem
  have hsub_eq : (G.image fun p => p.1 - p.2).card = (G.image Prod.fst).card := by
    have hEq : (G.image fun p => p.1 - p.2) = (G.image Prod.fst).image (fun x => x - y₀) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, ⟨p, hp, rfl⟩, by rw [hall p hp]⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by rw [hall p hp]⟩
    rw [hEq, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have h0_eq : (G.image fun p => (p.1 : ℚ) + (0 : ℚ) * (p.2 : ℚ)).card =
      (G.image Prod.fst).card := by
    have hEq : (G.image fun p => (p.1 : ℚ) + (0 : ℚ) * (p.2 : ℚ)) =
        (G.image Prod.fst).image (fun x : ℤ => (x : ℚ)) := by
      ext z
      simp only [Finset.mem_image, zero_mul, add_zero]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [hEq, Finset.card_image_of_injective _ Int.cast_injective]
  rw [hsub_eq, h0_eq]

private lemma sub_card_eq_snd_of_fst_one (G : Finset (ℤ × ℤ))
    (hfst : (G.image Prod.fst).card = 1) :
    (G.image fun p => p.1 - p.2).card = (G.image Prod.snd).card := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hfst
  have hall : ∀ p ∈ G, p.1 = x₀ := by
    intro p hp
    have hmem : p.1 ∈ G.image Prod.fst := Finset.mem_image_of_mem _ hp
    rw [hx₀] at hmem
    exact Finset.mem_singleton.mp hmem
  have hEq : (G.image fun p => p.1 - p.2) = (G.image Prod.snd).image (fun y => x₀ - y) := by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, ⟨p, hp, rfl⟩, by rw [hall p hp]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by rw [hall p hp]⟩
  rw [hEq, Finset.card_image_of_injective _ (fun a b h => by omega)]

/-- Vertical-skew normalized Katz–Tao conjecture (`|π_1(G)| ≤ |π_2(G)|`) at reciprocal
exponents `1 / (m + 1)`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.fst).card ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

/-- Horizontal-skew normalized Katz–Tao conjecture (`|π_2(G)| < |π_1(G)|`) at reciprocal
exponents `1 / (m + 1)`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image Prod.fst).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_aist_arithmetic_kakeya_conjecture_R1.H2 := by
  intro h1 h2 δ hδ _hpoly
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hδm : 1 / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    have : 1 / ((m + 1 : ℕ) : ℝ) < δ := by simpa [Nat.cast_add, Nat.cast_one] using hm
    exact this.le
  obtain ⟨slopes₁, hneg1, hkt1⟩ := h1 m
  obtain ⟨slopes₂, hneg2, hkt2⟩ := h2 m
  let slopes : Finset ℚ := insert 0 (slopes₁ ∪ slopes₂)
  refine ⟨slopes, Finset.insert_nonempty 0 _, ?_, ?_⟩
  · simp only [slopes, Finset.mem_insert, Finset.mem_union, not_or]
    exact ⟨by norm_num, hneg1, hneg2⟩
  · intro G hGne
    have hsnd_pos : 1 ≤ (G.image Prod.snd).card := Finset.card_pos.mpr (hGne.image _)
    have hfst_pos : 1 ≤ (G.image Prod.fst).card := Finset.card_pos.mpr (hGne.image _)
    by_cases hle_snd : (G.image fun p => p.1 - p.2).card ≤ (G.image Prod.snd).card
    · exact Or.inl (card_le_rpow_of_le hsnd_pos hδ.le hle_snd)
    · have hgt_snd : (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card := by omega
      by_cases hsnd1 : (G.image Prod.snd).card = 1
      · right
        refine ⟨0, Finset.mem_insert_self 0 _, ?_⟩
        have heq := sub_card_eq_slope_zero_of_snd_one G hsnd1
        have hpos0 : 1 ≤ (G.image fun p => (p.1 : ℚ) + (0 : ℚ) * (p.2 : ℚ)).card :=
          Finset.card_pos.mpr (hGne.image _)
        exact card_le_rpow_of_le hpos0 hδ.le heq.le
      · by_cases hfst1 : (G.image Prod.fst).card = 1
        · left
          exact card_le_rpow_of_le hsnd_pos hδ.le (sub_card_eq_snd_of_fst_one G hfst1).le
        · have hsnd2 : 2 ≤ (G.image Prod.snd).card := by omega
          have hfst2 : 2 ≤ (G.image Prod.fst).card := by omega
          have hG3 : 3 ≤ G.card := by
            have hle : (G.image fun p => p.1 - p.2).card ≤ G.card := Finset.card_image_le
            omega
          obtain ⟨p₀, hp₀⟩ := hGne
          let G' : Finset (ℤ × ℤ) := G.image fun p => (p.1 - p₀.1, p.2 - p₀.2)
          have h0_mem : (0, 0) ∈ G' :=
            Finset.mem_image.mpr ⟨p₀, hp₀, by simp⟩
          have hG'_card : G'.card = G.card := by
            refine Finset.card_image_of_injective _ ?_
            intro a b hab
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext (by omega) (by omega)
          have hsub_eq : (G'.image fun p => p.1 - p.2).card = (G.image fun p => p.1 - p.2).card :=
            card_image_translate_sub G p₀
          have hfst_eq : (G'.image Prod.fst).card = (G.image Prod.fst).card :=
            card_image_translate_fst G p₀
          have hsnd_eq : (G'.image Prod.snd).card = (G.image Prod.snd).card :=
            card_image_translate_snd G p₀
          have hlift :
              (((G'.image (fun p => p.1 - p.2)).card : ℝ) ≤
                ((G'.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
              ∃ r ∈ slopes₁ ∪ slopes₂, ((G'.image (fun p => p.1 - p.2)).card : ℝ) ≤
                ((G'.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
                  (1 + 1 / ((m + 1 : ℕ) : ℝ))) →
              ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
                ((G.image Prod.snd).card : ℝ) ^ (1 + δ) ∨
              ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
                ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^ (1 + δ) := by
            intro h
            rcases h with hL | ⟨r, hr, hR⟩
            · left
              rw [hsub_eq, hsnd_eq] at hL
              exact hL.trans (rpow_mono_delta hsnd_pos hδm)
            · right
              refine ⟨r, Finset.mem_insert_of_mem hr, ?_⟩
              rw [hsub_eq, card_image_translate_slope G p₀ r] at hR
              have hposr : 1 ≤ (G.image fun p => (p.1 : ℚ) + r * (p.2 : ℚ)).card :=
                Finset.card_pos.mpr (Finset.Nonempty.image ⟨p₀, hp₀⟩ _)
              exact hR.trans (rpow_mono_delta hposr hδm)
          by_cases hskew : (G'.image Prod.fst).card ≤ (G'.image Prod.snd).card
          · rcases hkt1 G' h0_mem (by omega) (by omega) (by omega) hskew (by omega) with
              hL | ⟨r, hr, hR⟩
            · exact hlift (Or.inl hL)
            · exact hlift (Or.inr ⟨r, Finset.mem_union_left _ hr, hR⟩)
          · rcases hkt2 G' h0_mem (by omega) (by omega) (by omega) (by omega) (by omega) with
              hL | ⟨r, hr, hR⟩
            · exact hlift (Or.inl hL)
            · exact hlift (Or.inr ⟨r, Finset.mem_union_right _ hr, hR⟩)

end OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2
