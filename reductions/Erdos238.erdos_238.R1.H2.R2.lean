import OMAReductions.R_Erdos238_erdos_238_R1

namespace OMA.R_Erdos238_erdos_238_R1_H2_R2

-- A fixed-gap upper-bound sieve estimate, with the constant absorbed into k.
def H1 : Prop :=
  ∀ A > (0 : ℝ), ∀ c : ℕ, 0 < c → ∃ k : ℕ, ∀ᶠ x : ℝ in Filter.atTop,
    let N := ⌊x⌋₊
    let T := ⌊A * (Real.log x) ^ 2⌋₊
    let U := Finset.Ico (N / 2) (N - T)
    let B := (Finset.range N).filter (fun p =>
      p.Prime ∧ ∃ q ∈ Finset.Ioc p (p + c), q.Prime)
    2 * (T / 2 ^ k + 1) * B.card ≤ U.card

-- Asymptotic nonnegative covariance of hits in adjacent blocks.
def H2 : Prop :=
  ∀ A > (0 : ℝ), ∀ c : ℕ, 0 < c → ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
    let N := ⌊x⌋₊
    let T := ⌊A * (Real.log x) ^ 2⌋₊
    let U := Finset.Ico (N / 2) (N - T)
    let B := (Finset.range N).filter (fun p =>
      p.Prime ∧ ∃ q ∈ Finset.Ioc p (p + c), q.Prime)
    let D := fun s l : ℕ => U.filter (fun u => ∃ p ∈ B, u + s ≤ p ∧ p < u + s + l)
    ∀ s : ℕ, ∀ l ≤ T + 1,
      ((D s l).card : ℝ) * (D (s + l) l).card ≤
        ((D s l ∩ D (s + l) l).card : ℝ) * U.card + ε * (U.card : ℝ)^2

lemma amplify (k : ℕ) : ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ),
    ∀ (U B : Finset ℕ) (T : ℕ),
    let D := fun s l : ℕ => U.filter (fun u => ∃ p ∈ B, u + s ≤ p ∧ p < u + s + l)
    (∀ s : ℕ, ∀ l ≤ T + 1,
      ((D s l).card : ℝ) * (D (s + l) l).card ≤
        ((D s l ∩ D (s + l) l).card : ℝ) * U.card + ε * (U.card : ℝ)^2) →
    2 * (T / 2 ^ k + 1) * B.card ≤ U.card →
    ∀ s : ℕ, δ * U.card + (D s (T+1)).card ≤ (U.card : ℝ) := by
  induction k with
  | zero =>
    refine ⟨1/2, by norm_num, 1, by norm_num, ?_⟩
    intro U B T D _ hb s
    simp only [pow_zero, Nat.div_one] at hb
    have sub : D s (T+1) ⊆ ((Finset.range (T+1)) ×ˢ B).image
        (fun z => z.2 - s - z.1) := by
      intro u hu
      obtain ⟨_, p, hp, h₁, h₂⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨(p - (u+s), p),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, by dsimp; omega⟩
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h
    have hh : 2 * (D s (T+1)).card ≤ U.card := by
      rw [mul_assoc] at hb
      omega
    have hr : 2 * ((D s (T+1)).card : ℝ) ≤ U.card := by exact_mod_cast hh
    linarith
  | succ k ih =>
    obtain ⟨d, hd, e, he, ih⟩ := ih
    refine ⟨d^2/2, by positivity, min e (d^2/2), by positivity, ?_⟩
    intro U B T D hcov hb s
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hb
    let l := T / 2 + 1
    have small : ∀ i : ℕ, d * U.card + (D i l).card ≤ (U.card : ℝ) := by
      apply ih U B (T/2) _ hb
      intro i j hj
      exact (hcov i j (by omega)).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) _)
    have hc := (hcov s l (by unfold l; omega)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) _)
    have sub : D s (T+1) ⊆ D s l ∪ D (s+l) l := by
      intro u hu
      obtain ⟨hu, p, hp, h₁, h₂⟩ := Finset.mem_filter.mp hu
      apply Finset.mem_union.mpr
      by_cases h : p < u+s+l
      · exact Or.inl (Finset.mem_filter.mpr ⟨hu, p, hp, h₁, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hu, p, hp, by omega, by unfold l at *; omega⟩)
    have hn := Nat.add_le_add_left (Finset.card_le_card sub) (D s l ∩ D (s+l) l).card
    rw [Nat.add_comm _ (Finset.card (_ ∪ _)), Finset.card_union_add_card_inter, Nat.add_comm] at hn
    have hr : ((D s (T+1)).card : ℝ) + (D s l ∩ D (s+l) l).card ≤
        (D s l).card + ((D (s+l) l).card : ℝ) := by exact_mod_cast hn
    by_cases hz : U.card = 0
    · have hu : U = ∅ := Finset.card_eq_zero.mp hz
      simp [D, hu]
    have pos : (0 : ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply le_of_mul_le_mul_right _ pos
    have prod := mul_le_mul (le_sub_iff_add_le.mpr (small s))
      (le_sub_iff_add_le.mpr (small (s+l))) (by positivity)
      ((by positivity : (0:ℝ) ≤ d * U.card).trans (le_sub_iff_add_le.mpr (small s)))
    linarith only [prod, hc, mul_le_mul_of_nonneg_right hr pos.le]

theorem main : H1 → H2 → OMA.R_Erdos238_erdos_238_R1.H2 := by
  intro h₁ h₂ A hA c hc
  obtain ⟨k, hk⟩ := h₁ A hA c hc
  obtain ⟨δ, hd, ε, he, h⟩ := amplify k
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hk, h₂ A hA c hc ε he] with x hx hy
  let N := ⌊x⌋₊
  let T := ⌊A * (Real.log x) ^ 2⌋₊
  let U := Finset.Ico (N / 2) (N - T)
  let B := (Finset.range N).filter (fun p =>
    p.Prime ∧ ∃ q ∈ Finset.Ioc p (p + c), q.Prime)
  let D := U.filter (fun u => ∃ p ∈ B, u + 0 ≤ p ∧ p < u + 0 + (T+1))
  have hdU : D ⊆ U := Finset.filter_subset _ _
  have bound : δ * U.card ≤ ((U \ D).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hdU, Nat.cast_sub (Finset.card_le_card hdU)]
    exact le_sub_iff_add_le.mpr (h U B T hy hx 0)
  refine bound.trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hu
  refine Finset.mem_filter.mpr ⟨hu, ?_⟩
  intro p hp q hq pp pq hpq
  by_contra! hgap
  have htop := (Finset.mem_Ico.mp hu).2
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hp
  apply hn
  refine Finset.mem_filter.mpr ⟨hu, p, ?_, by omega, by omega⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp, q,
    Finset.mem_Ioc.mpr ⟨hpq, by omega⟩, pq⟩

end OMA.R_Erdos238_erdos_238_R1_H2_R2
