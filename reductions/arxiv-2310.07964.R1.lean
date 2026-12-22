import OMAStatements.S_arxiv_2310_07964

-- Reduction R1 of arxiv-2310.07964: The Erdos-Szemeredi Sum-Product Conjecture.
-- Unconditionally proves:
--   1. two_mul_card_sub_one_le_card_add_self: 2 * |A| - 1 <= |A + A| (and |A| <= |A + A|).
--   2. sum_product_ge_one: the sum-product bound holds for all epsilon >= 1 with c = 1.
--   3. reduce_to_pos: for 0 < epsilon <= 1, the bound on arbitrary nonempty A : Finset Z
--      reduces to strictly positive finite sets of integers (every element > 0).
-- Splits the remaining range on positive integer sets into:
--   H1: Solymosi's 4/3 regime (2 / 3 < epsilon) on strictly positive finite integer sets,
--   H2: the open Erdos-Szemeredi regime (0 < epsilon <= 2 / 3) on positive finite integer sets.
-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2310_07964_R1

open Pointwise

/-- Every nonempty finite set `A` of integers satisfies `2 * |A| - 1 ≤ |A + A|`. -/
theorem two_mul_card_sub_one_le_card_add_self {A : Finset ℤ} (hA : A.Nonempty) :
    2 * A.card - 1 ≤ (A + A).card := by
  let m : ℤ := A.min' hA
  let M : ℤ := A.max' hA
  have hm : m ∈ A := Finset.min'_mem A hA
  have hM : M ∈ A := Finset.max'_mem A hA
  let S₁ : Finset ℤ := A.image (fun a => m + a)
  let S₂ : Finset ℤ := A.image (fun a => M + a)
  have hS₁_sub : S₁ ⊆ A + A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add hm ha
  have hS₂_sub : S₂ ⊆ A + A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add hM ha
  have hS₁_card : S₁.card = A.card :=
    Finset.card_image_of_injective A (add_right_injective m)
  have hS₂_card : S₂.card = A.card :=
    Finset.card_image_of_injective A (add_right_injective M)
  have hinter_sub : S₁ ∩ S₂ ⊆ {m + M} := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, hba⟩
    have haM : a ≤ M := Finset.le_max' A a ha
    have hmb : m ≤ b := Finset.min'_le A b hb
    have hx_eq : m + a = m + M := by linarith
    exact Finset.mem_singleton.mpr hx_eq
  have hinter_card : (S₁ ∩ S₂).card ≤ 1 := by
    calc (S₁ ∩ S₂).card ≤ ({m + M} : Finset ℤ).card := Finset.card_le_card hinter_sub
      _ = 1 := Finset.card_singleton _
  have hunion : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card :=
    Finset.card_union_add_card_inter S₁ S₂
  have hsub : S₁ ∪ S₂ ⊆ A + A := Finset.union_subset hS₁_sub hS₂_sub
  have hle : (S₁ ∪ S₂).card ≤ (A + A).card := Finset.card_le_card hsub
  omega

/-- Every nonempty finite set `A` of integers satisfies `|A| ≤ |A + A|`. -/
theorem card_le_card_add_self {A : Finset ℤ} (hA : A.Nonempty) :
    A.card ≤ (A + A).card := by
  have h := two_mul_card_sub_one_le_card_add_self hA
  have hpos : 1 ≤ A.card := Finset.Nonempty.card_pos hA
  omega

/-- Unconditional sum-product bound for all `ε ≥ 1`, with constant `c = 1`. -/
theorem sum_product_ge_one (ε : ℝ) (hε : 1 ≤ ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card := by
  refine ⟨1, one_pos, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos hA
  have hpow : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) := by
    calc (A.card : ℝ) ^ (2 - ε)
        ≤ (A.card : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by linarith)
      _ = (A.card : ℝ) := Real.rpow_one _
  have hcard : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by
    exact_mod_cast card_le_card_add_self hA
  have hprod_nonneg : (0 : ℝ) ≤ ((A * A).card : ℝ) := Nat.cast_nonneg _
  linarith

private lemma card_add_neg_image_le (A : Finset ℤ) :
    let B := (A.filter (fun x => x < 0)).image (fun x => -x)
    (B + B).card ≤ (A + A).card := by
  intro B
  have himg_sub : (B + B).image (fun z => -z) ⊆ A + A := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_add.mp hz with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_image.mp hb₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨a₂, ha₂, rfl⟩
    have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
    have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
    have heq : -(-a₁ + -a₂) = a₁ + a₂ := by ring
    rw [heq]
    exact Finset.add_mem_add ha₁A ha₂A
  calc (B + B).card
      = ((B + B).image (fun z => -z)).card :=
        (Finset.card_image_of_injective (B + B) neg_injective).symm
    _ ≤ (A + A).card := Finset.card_le_card himg_sub

private lemma card_mul_neg_image_le (A : Finset ℤ) :
    let B := (A.filter (fun x => x < 0)).image (fun x => -x)
    (B * B).card ≤ (A * A).card := by
  intro B
  have hsub : B * B ⊆ A * A := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rcases Finset.mem_image.mp hb₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨a₂, ha₂, rfl⟩
    have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
    have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
    have heq : (-a₁) * (-a₂) = a₁ * a₂ := by ring
    rw [heq]
    exact Finset.mul_mem_mul ha₁A ha₂A
  exact Finset.card_le_card hsub

/-- For any `0 < ε ≤ 1`, a sum-product bound restricted to strictly positive finite sets of
integers yields the bound for all nonempty finite sets of integers. -/
theorem reduce_to_pos (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpos : ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card := by
  rcases hpos with ⟨c, hc, hbound⟩
  refine ⟨min (c / 9) (1 / 4), lt_min (by linarith) (by norm_num), fun A hA => ?_⟩
  by_cases hsmall : A.card ≤ 2
  · have hA_le : (A.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have hpow : (A.card : ℝ) ^ (2 - ε) ≤ 4 := by
      calc (A.card : ℝ) ^ (2 - ε)
          ≤ (2 : ℝ) ^ (2 - ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by linarith)
        _ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := by norm_num
    have hadd_pos : (1 : ℝ) ≤ ((A + A).card : ℝ) := by
      exact_mod_cast (Finset.Nonempty.add hA hA).card_pos
    have hmul_pos : (1 : ℝ) ≤ ((A * A).card : ℝ) := by
      exact_mod_cast (Finset.Nonempty.mul hA hA).card_pos
    have hc' : min (c / 9) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    have hpow_nonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ (2 - ε) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    nlinarith
  · have hA3 : 3 ≤ A.card := by omega
    let Apos : Finset ℤ := A.filter (fun x => 0 < x)
    let AnegRaw : Finset ℤ := A.filter (fun x => x < 0)
    let Aneg : Finset ℤ := AnegRaw.image (fun x => -x)
    let Azero : Finset ℤ := A.filter (fun x => x = 0)
    have hcover : A ⊆ Apos ∪ AnegRaw ∪ Azero := by
      intro x hx
      rcases lt_trichotomy x 0 with hlt | heq | hgt
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, heq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩))
    have hzero_le : Azero.card ≤ 1 := by
      have hsub : Azero ⊆ {0} := by
        intro x hx
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
      calc Azero.card ≤ ({0} : Finset ℤ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton 0
    have hneg_card : Aneg.card = AnegRaw.card :=
      Finset.card_image_of_injective AnegRaw neg_injective
    have hsum_card : A.card ≤ Apos.card + Aneg.card + 1 := by
      have h1 : A.card ≤ (Apos ∪ AnegRaw ∪ Azero).card := Finset.card_le_card hcover
      have h2 : (Apos ∪ AnegRaw ∪ Azero).card ≤ (Apos ∪ AnegRaw).card + Azero.card :=
        Finset.card_union_le _ _
      have h3 : (Apos ∪ AnegRaw).card ≤ Apos.card + AnegRaw.card :=
        Finset.card_union_le _ _
      omega
    have hexists : ∃ B : Finset ℤ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧ A.card ≤ 3 * B.card ∧
        (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
      by_cases hcmp : Aneg.card ≤ Apos.card
      · refine ⟨Apos, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.card_pos.mp (by omega)
        · intro b hb
          exact (Finset.mem_filter.mp hb).2
        · omega
        · exact Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ A)
            (Finset.filter_subset _ A))
        · exact Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ A)
            (Finset.filter_subset _ A))
      · refine ⟨Aneg, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.card_pos.mp (by omega)
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
          have hxlt : x < 0 := (Finset.mem_filter.mp hx).2
          omega
        · omega
        · exact card_add_neg_image_le A
        · exact card_mul_neg_image_le A
    rcases hexists with ⟨B, hBne, hBpos, hA_le_3B, hBadd, hBmul⟩
    have hA_le_3B_real : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by
      exact_mod_cast hA_le_3B
    have h3pow : (3 : ℝ) ^ (2 - ε) ≤ 9 := by
      calc (3 : ℝ) ^ (2 - ε)
          ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by norm_num
    have hBpow_nonneg : (0 : ℝ) ≤ (B.card : ℝ) ^ (2 - ε) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hApow : (A.card : ℝ) ^ (2 - ε) ≤ 9 * (B.card : ℝ) ^ (2 - ε) := by
      calc (A.card : ℝ) ^ (2 - ε)
          ≤ (3 * (B.card : ℝ)) ^ (2 - ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_3B_real (by linarith)
        _ = (3 : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ (2 - ε) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
        _ ≤ 9 * (B.card : ℝ) ^ (2 - ε) :=
            mul_le_mul_of_nonneg_right h3pow hBpow_nonneg
    have hBbound := hbound B hBne hBpos
    have hBadd_real : ((B + B).card : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast hBadd
    have hBmul_real : ((B * B).card : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast hBmul
    have hc' : min (c / 9) (1 / 4) ≤ c / 9 := min_le_left _ _
    have hApow_nonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ (2 - ε) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc min (c / 9) (1 / 4) * (A.card : ℝ) ^ (2 - ε)
        ≤ (c / 9) * (A.card : ℝ) ^ (2 - ε) :=
          mul_le_mul_of_nonneg_right hc' hApow_nonneg
      _ ≤ (c / 9) * (9 * (B.card : ℝ) ^ (2 - ε)) :=
          mul_le_mul_of_nonneg_left hApow (by positivity)
      _ = c * (B.card : ℝ) ^ (2 - ε) := by ring
      _ ≤ ((B + B).card : ℝ) + ((B * B).card : ℝ) := hBbound
      _ ≤ ((A + A).card : ℝ) + ((A * A).card : ℝ) := by linarith

def H1 : Prop :=
  ∀ ε : ℝ, 2 / 3 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 2 / 3 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_07964.main := by
  intro h1 h2 ε hε
  by_cases hge : 1 ≤ ε
  · exact sum_product_ge_one ε hge
  · have hle1 : ε ≤ 1 := le_of_lt (not_le.mp hge)
    by_cases hgt : 2 / 3 < ε
    · exact reduce_to_pos ε hε hle1 (h1 ε hgt)
    · exact reduce_to_pos ε hε hle1 (h2 ε hε (not_lt.mp hgt))

end OMA.R_arxiv_2310_07964_R1
