import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2

-- Reduction Erdos101.erdos_101.R37.H2.R2.H2.R2 of step Erdos101.erdos_101.R37.H2.R2.H2
-- Credit: @MattPrig

/-!
# Slope-Intercept Bijection and Minimum-Degree Core Reduction for `Erdos101.R37.H2.R2.H2`

We reduce `OMA.R_Erdos101_erdos_101_R37_H2_R2.H2` (common-secant bound for four vertically
separated strips `B 0, B 1, B 2, B 3` in `ℝ²`) by proving unconditionally:

1. `mem_line_iff_slope_intercept`: any two points `p₀, p₁ ∈ ℝ²` with `p₀ 0 < p₁ 0` determine a
   non-vertical line `line[ℝ, p₀, p₁]` whose point-membership is equivalent to the explicit
   slope-intercept equation `q 1 = m * q 0 + b`.
2. `sec_inter_to_slope_family`: the common secant family `sec 0 1 ∩ sec 2 3` embeds injectively
   into a finite family `Λ : Finset (ℝ × ℝ)` of slope-intercept lines of the exact same
   cardinality, every `l ∈ Λ` meeting each of the four strips `B 0, B 1, B 2, B 3`.

This splits `R37.H2.R2.H2` into:
- `H1`: iterative minimum-degree core extraction for dense 4-partite slope-intercept line families
  (pruning low-degree vertices while retaining at least half of the lines and linear strip sizes).
- `H2`: the sharpened coordinate-only sparsity core on 4 vertically separated strips of linear
  size `δ * n ≤ |B i| ≤ n` where every vertex has degree at least `(δ / 4) * n`.
-/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Iterative minimum-degree core extraction for dense 4-partite slope-intercept line families:
given `α * n²` slope-intercept lines each meeting four strictly `x`-separated strips of size
`≤ n`, extract sub-strips `B' i ⊆ B i` of size `≥ (α / 2) * n` and a subfamily `Λ' ⊆ Λ` of size
`≥ (α / 2) * n²` such that every `l ∈ Λ'` meets every `B' i` and every point of every `B' i`
lies on at least `(α / 8) * n` lines of `Λ'`. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n : ℕ,
    ∀ B : Fin 4 → Finset ℝ², (∀ i, (B i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0) →
      ∀ Λ : Finset (ℝ × ℝ), α * (n : ℝ) ^ 2 ≤ Λ.card →
        (∀ l ∈ Λ, ∀ i : Fin 4, ∃ p ∈ B i, p 1 = l.1 * p 0 + l.2) →
        ∃ (B' : Fin 4 → Finset ℝ²) (Λ' : Finset (ℝ × ℝ)),
          (∀ i, B' i ⊆ B i) ∧ Λ' ⊆ Λ ∧
          (α / 2) * (n : ℝ) ^ 2 ≤ Λ'.card ∧
          (∀ i, (α / 2) * (n : ℝ) ≤ (B' i).card) ∧
          (∀ l ∈ Λ', ∀ i : Fin 4, ∃ p ∈ B' i, p 1 = l.1 * p 0 + l.2) ∧
          (∀ i : Fin 4, ∀ p ∈ B' i,
            (α / 8) * (n : ℝ) ≤ ((Λ'.filter (fun l => p 1 = l.1 * p 0 + l.2)).card : ℝ))

/-- Sharpened coordinate-only sparsity core: four vertically separated 5-non-collinear strips of
linear size `δ * n ≤ |B i| ≤ n` with every point incident to at least `(δ / 4) * n` lines of a
4-partite slope-intercept family `Λ` must satisfy `|Λ| < δ * n²` for all sufficiently large `n`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ B : Fin 4 → Finset ℝ²,
      (∀ i, δ * (n : ℝ) ≤ (B i).card ∧ (B i).card ≤ n) →
      (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0) →
      NonCollinearFor 5 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) →
      ∀ Λ : Finset (ℝ × ℝ),
        (∀ l ∈ Λ, ∀ i : Fin 4, ∃ p ∈ B i, p 1 = l.1 * p 0 + l.2) →
        (∀ i : Fin 4, ∀ p ∈ B i,
          (δ / 4) * (n : ℝ) ≤ ((Λ.filter (fun l => p 1 = l.1 * p 0 + l.2)).card : ℝ)) →
        (Λ.card : ℝ) < δ * (n : ℝ) ^ 2

lemma mem_line_iff_slope_intercept {p₀ p₁ : ℝ²} (h01 : p₀ 0 < p₁ 0) (q : ℝ²) :
    q ∈ line[ℝ, p₀, p₁] ↔
      q 1 = ((p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)) * q 0 +
        (p₀ 1 - ((p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)) * p₀ 0) := by
  have hdx : p₁ 0 - p₀ 0 ≠ 0 := by linarith
  constructor
  · intro hq
    have hmem : (q -ᵥ p₀) +ᵥ p₀ ∈ line[ℝ, p₀, p₁] := by simpa using hq
    obtain ⟨t, ht⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hmem
    have hqt : q = t • (p₁ -ᵥ p₀) +ᵥ p₀ := by rw [← vsub_vadd q p₀, ← ht]
    have hq0 : q 0 = t * (p₁ 0 - p₀ 0) + p₀ 0 := by
      have := congrArg (fun z : ℝ² => z 0) hqt
      simpa [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] using this
    have hq1 : q 1 = t * (p₁ 1 - p₀ 1) + p₀ 1 := by
      have := congrArg (fun z : ℝ² => z 1) hqt
      simpa [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] using this
    rw [hq0, hq1]
    field_simp [hdx]
    ring
  · intro hq1
    let t : ℝ := (q 0 - p₀ 0) / (p₁ 0 - p₀ 0)
    have hqt : t • (p₁ -ᵥ p₀) +ᵥ p₀ = q := by
      ext i
      fin_cases i
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.zero_eta, Fin.isValue]
        dsimp [t]
        field_simp [hdx]
        ring
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.mk_one, Fin.isValue]
        rw [hq1]
        dsimp [t]
        field_simp [hdx]
        ring
    rw [← hqt]
    exact (vadd_left_mem_affineSpan_pair (k := ℝ)).mpr ⟨t, rfl⟩

lemma sec_inter_to_slope_family (B : Fin 4 → Finset ℝ²)
    (hord : ∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0) :
    let sec := fun i j : Fin 4 => Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B i) (B j)
    ∃ Λ : Finset (ℝ × ℝ),
      Λ.card = (sec 0 1 ∩ sec 2 3).card ∧
      ∀ l ∈ Λ, ∀ i : Fin 4, ∃ p ∈ B i, p 1 = l.1 * p 0 + l.2 := by
  intro sec
  let I := sec 0 1 ∩ sec 2 3
  have hex01 : ∀ L ∈ I, ∃ p₀ ∈ B 0, ∃ p₁ ∈ B 1, line[ℝ, p₀, p₁] = L := by
    intro L hL
    have h01 : L ∈ sec 0 1 := (Finset.mem_inter.mp hL).1
    obtain ⟨p₀, hp₀, p₁, hp₁, hEq⟩ := Finset.mem_image₂.mp h01
    exact ⟨p₀, hp₀, p₁, hp₁, hEq⟩
  let f : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ I then
      let p₀ := Classical.choose (hex01 L h)
      let p₁ := Classical.choose (Classical.choose_spec (hex01 L h)).2
      let m := (p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)
      (m, p₀ 1 - m * p₀ 0)
    else (0, 0)
  have hf_iff : ∀ L ∈ I, ∀ q : ℝ², q ∈ L ↔ q 1 = (f L).1 * q 0 + (f L).2 := by
    intro L hL q
    have hspec := Classical.choose_spec (hex01 L hL)
    set p₀ := Classical.choose (hex01 L hL)
    have hp₀ : p₀ ∈ B 0 := hspec.1
    have hspec1 := Classical.choose_spec hspec.2
    set p₁ := Classical.choose hspec.2
    have hp₁ : p₁ ∈ B 1 := hspec1.1
    have hL_eq : line[ℝ, p₀, p₁] = L := hspec1.2
    have hlt : p₀ 0 < p₁ 0 := hord 0 1 (by decide) p₀ hp₀ p₁ hp₁
    have hf_val : f L = ((p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0),
        p₀ 1 - ((p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)) * p₀ 0) := by
      simp [f, dif_pos hL, p₀, p₁]
    rw [hf_val, ← hL_eq]
    exact mem_line_iff_slope_intercept hlt q
  have hinj : Set.InjOn f (I : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1 := hf_iff L₁ (Finset.mem_coe.mp hL₁)
    have h2 := hf_iff L₂ (Finset.mem_coe.mp hL₂)
    ext q
    rw [h1 q, h2 q, heq]
  refine ⟨I.image f, Finset.card_image_of_injOn hinj, ?_⟩
  intro l hl i
  obtain ⟨L, hLI, rfl⟩ := Finset.mem_image.mp hl
  have hmem01 : L ∈ sec 0 1 := (Finset.mem_inter.mp hLI).1
  have hmem23 : L ∈ sec 2 3 := (Finset.mem_inter.mp hLI).2
  obtain ⟨p₀, hp₀, p₁, hp₁, hEq01⟩ := Finset.mem_image₂.mp hmem01
  obtain ⟨p₂, hp₂, p₃, hp₃, hEq23⟩ := Finset.mem_image₂.mp hmem23
  fin_cases i
  · refine ⟨p₀, hp₀, (hf_iff L hLI p₀).mp ?_⟩
    rw [← hEq01]
    exact left_mem_affineSpan_pair ℝ p₀ p₁
  · refine ⟨p₁, hp₁, (hf_iff L hLI p₁).mp ?_⟩
    rw [← hEq01]
    exact right_mem_affineSpan_pair ℝ p₀ p₁
  · refine ⟨p₂, hp₂, (hf_iff L hLI p₂).mp ?_⟩
    rw [← hEq23]
    exact left_mem_affineSpan_pair ℝ p₂ p₃
  · refine ⟨p₃, hp₃, (hf_iff L hLI p₃).mp ?_⟩
    rw [← hEq23]
    exact right_mem_affineSpan_pair ℝ p₂ p₃

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R2.H2 := by
  intro h1 h2 ρ hρ _M
  let α : ℝ := ρ ^ 5 / 512
  let δ : ℝ := ρ ^ 5 / 1024
  have hα : 0 < α := by dsimp [α]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := h2 δ hδ
  refine ⟨N, fun n hn B hBcard hord hnc _hupper => ?_⟩
  dsimp only
  let sec := fun i j : Fin 4 => Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B i) (B j)
  by_contra hge
  push Not at hge
  obtain ⟨Λ, hΛcard, hΛhits⟩ := sec_inter_to_slope_family B hord
  have hΛge : α * (n : ℝ) ^ 2 ≤ (Λ.card : ℝ) := by
    rw [hΛcard]
    exact hge
  obtain ⟨B', Λ', hB'sub, _hΛ'sub, hΛ'card, hB'low, hΛ'hits, hdeg⟩ :=
    h1 α hα n B hBcard hord Λ hΛge hΛhits
  have hα2 : α / 2 = δ := by dsimp [α, δ]; ring
  have hα8 : α / 8 = δ / 4 := by dsimp [α, δ]; ring
  have hB'bounds : ∀ i : Fin 4, δ * (n : ℝ) ≤ (B' i).card ∧ (B' i).card ≤ n := by
    intro i
    refine ⟨?_, (Finset.card_le_card (hB'sub i)).trans (hBcard i)⟩
    rw [← hα2]
    exact hB'low i
  have hord' : ∀ i j, i < j → ∀ p ∈ B' i, ∀ q ∈ B' j, p 0 < q 0 :=
    fun i j hij p hp q hq => hord i j hij p (hB'sub i hp) q (hB'sub j hq)
  have hsubU : Finset.univ.biUnion B' ⊆ Finset.univ.biUnion B := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hB'sub i hi⟩
  have hnc' : NonCollinearFor 5 ((Finset.univ.biUnion B' : Finset ℝ²) : Set ℝ²) :=
    hnc.subset (Finset.coe_subset.mpr hsubU)
  have hdeg' : ∀ i : Fin 4, ∀ p ∈ B' i,
      (δ / 4) * (n : ℝ) ≤ ((Λ'.filter (fun l => p 1 = l.1 * p 0 + l.2)).card : ℝ) := by
    intro i p hp
    rw [← hα8]
    exact hdeg i p hp
  have hlt := hN n hn B' hB'bounds hord' hnc' Λ' hΛ'hits hdeg'
  rw [hα2] at hΛ'card
  linarith

end OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R2
