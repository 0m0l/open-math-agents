import OMAReductions.R_Erdos30_erdos_30_R4

/-!
# Circular windows and missing distances

Write N = n². Give distance d weight (w - d)₊. A pair at distance d occurs
together in that many ordinary windows and in (w - (N - d))₊ windows
crossing the cut. The Sidon condition allows each positive distance only once.

We use the same finite second moment bound twice. Padding the circle by w
kills the second term and gives a necessary bound on the weighted holes at
every scale. On the original circle we need only one scale where the mass
across the cut is covered by the holes up to b n w, with w ≥ N / b.
This gives an excess of at most 2b². The integer parameter r lets b grow
as slowly as required for the final real exponent.
-/

namespace OMA.R_Erdos30_erdos_30_R4_H3_R1

open Finset

/-- Finite circular window inequality, independent of the Sidon property.
Apply Cauchy-Schwarz to the M counts in cyclic blocks of w successive sites.
The diagonal contributes |A| w and each unordered pair contributes twice
the sum of its two overlap lengths. -/
def H1 : Prop :=
  ∀ (M w : ℕ) (A : Finset ℕ), 0 < w → w ≤ M → A ⊆ Icc 1 M →
    (A.card * w) ^ 2 ≤ M * (A.card * w +
      2 * ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 < p.2),
        ((w - (p.2 - p.1)) + (w - (M - (p.2 - p.1)))))

/-- A single scale of cancellation between long distances and missing short
distances. Only difference sets satisfying the padded bounds are tested.
Everything in this question is integer-valued. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ A D : Finset ℕ,
    A ⊆ Icc 1 (n ^ 2) → IsSidon (A : Set ℕ) →
    D = ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1) →
    (∀ u : ℕ, 0 < u →
      (n ^ 2 + u) * (2 * ∑ d ∈ Ico 1 (u + 1) \ D, (u - d)) ≤
        (n ^ 2 + u) * (2 * n * u) + u ^ 3) →
    ∃ b w : ℕ, 2 ≤ b ∧ b ^ r ≤ n ∧ 0 < w ∧ 2 * w ≤ n ^ 2 ∧ n ^ 2 ≤ b * w ∧
      (∑ d ∈ D, (w - (n ^ 2 - d))) ≤
        (∑ d ∈ Ico 1 (w + 1) \ D, (w - d)) + b * n * w

section Proof

private lemma triangle (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (w : ℕ) :
    2 * ((∑ d ∈ D, (w - d)) + ∑ d ∈ Ico 1 (w + 1) \ D, (w - d)) ≤ w ^ 2 := by
  have hcut : (∑ d ∈ Ico 1 (w + 1) ∩ D, (w - d)) = ∑ d ∈ D, (w - d) := by
    refine sum_subset inter_subset_right ?_
    intro d hd h
    have := hD d hd
    simp only [mem_inter, mem_Ico, hd, and_true] at h
    omega
  rw [← hcut, sum_inter_add_sum_sdiff]
  have href := sum_Ico_reflect (fun j : ℕ => j) 1 (m := w + 1) (n := w) le_rfl
  simp only [Nat.sub_self, Nat.add_sub_cancel, Nat.Ico_zero_eq_range] at href
  rw [href, mul_comm, sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private lemma energy (h1 : H1) {M w : ℕ} {A D : Finset ℕ}
    (hw : 0 < w) (hwM : w ≤ M) (hA : A ⊆ Icc 1 M) (hs : IsSidon (A : Set ℕ))
    (hD : D = ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)) :
    (A.card * w) ^ 2 + M * (2 * ∑ d ∈ Ico 1 (w + 1) \ D, (w - d)) ≤
      M * (A.card * w + w ^ 2 + 2 * ∑ d ∈ D, (w - (M - d))) := by
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set _) := by
    intro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    simp only [P, mem_coe, mem_filter, mem_product] at hab hcd
    have h := Finset.IsSidon.eq_of_tsub hs hab.1.2 hab.1.1 hcd.1.2 hcd.1.1 hab.2 hcd.2 he
    exact Prod.ext h.2 h.1
  have hpos : ∀ d ∈ D, 0 < d := by
    rw [hD]
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    exact Nat.sub_pos_of_lt (mem_filter.mp hp).2
  have hsum : (∑ d ∈ D, ((w - d) + (w - (M - d)))) =
      ∑ p ∈ P, ((w - (p.2 - p.1)) + (w - (M - (p.2 - p.1)))) := by
    rw [hD, sum_image hinj]
  have h := h1 M w A hw hwM hA
  rw [← hsum, sum_add_distrib] at h
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  linarith only [triangle D hpos w]

private lemma padded (h1 : H1) {n : ℕ} {A D : Finset ℕ}
    (hA : A ⊆ Icc 1 (n ^ 2)) (hs : IsSidon (A : Set ℕ))
    (hD : D = ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1))
    (hlo : n ≤ A.card) (hhi : A.card ≤ 2 * n) (u : ℕ) (hu : 0 < u) :
    (n ^ 2 + u) * (2 * ∑ d ∈ Ico 1 (u + 1) \ D, (u - d)) ≤
      (n ^ 2 + u) * (2 * n * u) + u ^ 3 := by
  have hz : (∑ d ∈ D, (u - (n ^ 2 + u - d))) = 0 := by
    apply sum_eq_zero
    intro d hd
    rw [hD] at hd
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp hd
    have hb := (mem_Icc.mp (hA (mem_product.mp (mem_filter.mp hp).1).2)).2
    dsimp
    omega
  have h := energy h1 hu (Nat.le_add_left u (n ^ 2))
    (hA.trans (Icc_subset_Icc_right (Nat.le_add_right _ _))) hs hD
  rw [hz, mul_zero, add_zero] at h
  have hsq := Nat.pow_le_pow_left (Nat.mul_le_mul_right u hlo) 2
  have hmul := Nat.mul_le_mul_left (n ^ 2 + u) (Nat.mul_le_mul_right u hhi)
  linarith only [h, hsq, hmul]

private lemma from_scale {k n w b : ℕ} (hw : 0 < w) (hb : 2 ≤ b)
    (hwidth : n ^ 2 ≤ b * w) (hhi : k ≤ 2 * n)
    (he : (k * w) ^ 2 ≤ n ^ 2 * (k * w + w ^ 2 + 2 * (b * n * w))) :
    k ≤ n + 2 * b ^ 2 := by
  have hcost : k * w + 2 * (b * n * w) ≤ 4 * b * n * w := by
    have hbn := Nat.mul_le_mul_right (n * w) hb
    linarith only [Nat.mul_le_mul_right w hhi, hbn, Nat.zero_le (b * n * w)]
  have hsq : (k * w) ^ 2 ≤ ((n + 2 * b ^ 2) * w) ^ 2 := by
    calc
      _ ≤ n ^ 2 * (k * w + w ^ 2 + 2 * (b * n * w)) := he
      _ = n ^ 2 * w ^ 2 + n ^ 2 * (k * w + 2 * (b * n * w)) := by ring
      _ ≤ n ^ 2 * w ^ 2 + b * w * (4 * b * n * w) :=
        Nat.add_le_add_left (Nat.mul_le_mul hwidth hcost) _
      _ ≤ ((n + 2 * b ^ 2) * w) ^ 2 := by
        linarith only [Nat.zero_le (4 * b ^ 4 * w ^ 2)]
  exact Nat.le_of_mul_le_mul_right (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (Nat.zero_le _) hsq) hw

private lemma small_power {b n r : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hb : 2 ≤ b)
    (hbr : b ^ r ≤ n) (hr : 0 < r) (hδ : 3 ≤ δ * (r : ℝ)) :
    ((2 * b ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
  have hb3 : 2 * b ^ 2 ≤ b ^ 3 := by
    rw [pow_succ b 2, mul_comm]
    exact Nat.mul_le_mul_left _ hb
  apply le_of_pow_le_pow_left₀ hr.ne' (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
  calc
    _ ≤ (↑(b ^ 3) : ℝ) ^ r := by exact_mod_cast Nat.pow_le_pow_left hb3 r
    _ = (↑(b ^ r) : ℝ) ^ 3 := by rw [← Nat.cast_pow, ← Nat.cast_pow, ← pow_mul,
      ← pow_mul, Nat.mul_comm 3 r]
    _ ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hbr 3
    _ = (n : ℝ) ^ (3 : ℝ) := by norm_cast
    _ ≤ (n : ℝ) ^ (δ * (r : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hδ
    _ = _ := Real.rpow_mul_natCast (Nat.cast_nonneg n) δ r

private lemma card_bound (h1 : H1) (h2 : H2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ A : Finset ℕ, A ⊆ Icc 1 (n ^ 2) →
      IsSidon (A : Set ℕ) → (A.card : ℝ) ≤ n + (n : ℝ) ^ δ := by
  obtain ⟨r, hr⟩ := exists_nat_gt (3 / δ)
  have hr0 : 0 < r := by exact_mod_cast (show (0 : ℝ) < r from
    lt_trans (by positivity : (0 : ℝ) < 3 / δ) hr)
  have hexp : 3 ≤ δ * (r : ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hr).le
  obtain ⟨K, hK⟩ := h2 r hr0
  refine ⟨max K 1, ?_⟩
  intro n hn A hA hs
  have hn1 := (le_max_right _ _).trans hn
  by_cases hlo : n ≤ A.card
  · have hhi : A.card ≤ 2 * n := by
      have hsub : A ⊆ range (n ^ 2 + 1) := by
        intro a ha
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hA ha)).2)
      have hcount := Erdos30.erdos_30.variants.elementary_difference_count A (n ^ 2) hs hsub
      by_contra! hlt
      have hle := Nat.mul_le_mul (show 2 * n ≤ A.card by omega)
        (show 2 * n ≤ A.card - 1 by omega)
      nlinarith
    let D := ((A ×ˢ A).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
    obtain ⟨b, w, hb, hbr, hw, hwN, hwidth, hwrap⟩ :=
      hK n ((le_max_left _ _).trans hn) A D hA hs rfl (padded h1 hA hs rfl hlo hhi)
    have hE := energy h1 hw (show w ≤ n ^ 2 by omega) hA hs (D := D) rfl
    have he : (A.card * w) ^ 2 ≤ n ^ 2 * (A.card * w + w ^ 2 + 2 * (b * n * w)) := by
      linarith only [hE, Nat.mul_le_mul_left (n ^ 2) hwrap]
    have hk := from_scale hw hb hwidth hhi he
    calc
      (A.card : ℝ) ≤ (n : ℝ) + ((2 * b ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
      _ ≤ _ := add_le_add_right (small_power hn1 hb hbr hr0 hexp) _
  · exact le_trans (by exact_mod_cast le_of_not_ge hlo : (A.card : ℝ) ≤ n)
      (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg n) δ))

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H3 := by
  intro h1 h2 δ hδ _
  obtain ⟨K, hK⟩ := card_bound h1 h2 hδ
  refine ⟨K, ?_⟩
  intro s hs
  let S := (Icc 1 ((6 * s) ^ 2)).powerset.filter (fun A : Finset ℕ => IsSidon (A : Set ℕ))
  have hne : S.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [IsSidon]⟩⟩
  obtain ⟨A, ha, he⟩ := exists_mem_eq_sup S hne Finset.card
  change ((S.sup Finset.card : ℕ) : ℝ) ≤ _
  rw [he]
  obtain ⟨hm, hsid⟩ := mem_filter.mp ha
  simpa using hK (6 * s) (by omega) A (mem_powerset.mp hm) hsid

end OMA.R_Erdos30_erdos_30_R4_H3_R1
