import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Narrowing `DeepRimStressed` (`B9.H2.R1.H2`) by zigzag terrace and 2nd-order rigidity

Splits `DeepRimStressed` into:
- `H1` (`ZigzagTerrace`): global disk packing bound `diam(B) < sqrt(2 * sqrt 3 / pi * n) - 1 / 500000`.
- `H2` (`DeepRimStressedCore`): `DeepRimStressed` upgraded with `D < D0 - 1 / 500000` and
  global second-order rigidity on the unit-contact core (`global_second_order_rigidity_core`).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000

def H2 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→D0-2/s3≤D→D < D0-1/500000→
(n-K≤((A.filter fun p => 6≤((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
1/(2*sin (π/(2*V.card)))≤D→D≤1/sin (π/V.card)→
(∀ v∈V, ∀ x∈V, ∀ y∈V, x≠y→dist v x=1→dist v y=1→1-⟪v-x,y-v⟫_ℝ≤1/20000)→
(∀ p∈I, (V.filter (dist p ·=1)).card≤1)→
(∀ v∈V, (I.filter (dist v ·=1)).card≤1)→
(∀ w : ℝ²→ℝ², (∀ p∈V, w p=0)→
 (∀ p∈A, ∀ q∈A, dist p q=1→⟪p-q,w p-w q⟫_ℝ=0)→
 ∀ p∈A, ∀ q∈A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p∈A, ∀ q∈A, dist p q=1→0 < ⟪p-q,v p-v q⟫_ℝ∨
 (⟪p-q,v p-v q⟫_ℝ=0∧0 < ‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ))→
 ∃ p∈A, ∃ q∈A, (∃ u∈A, dist p u=1)∧(∃ u∈A, dist q u=1)∧dist p q=D∧
 (0 < ⟪p-q,v p-v q⟫_ℝ∨(⟪p-q,v p-v q⟫_ℝ=0∧0≤‖v p-v q‖^2+⟪p-q,a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A×ˢ A).filter fun z => dist z.1 z.2=1∧(z.1∉V∨z.2∉V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q∧s p q=s q p)∧
 (∀ p∈A, ∀ q∈A, s p q≠0 ↔ dist p q=1∧(p∉V∨q∉V))∧
 ∀ p∈I, ∑ q∈A, s p q • (p-q)=0)→
¬(∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1∧dist q r=1∧dist p r=1)→
¬(∃ S⊆V, S.Nonempty∧S.card≤8∧∃ T : Finset ℝ², T.card=(A \ V).card+S.card∧
 (∀ s∈T, ∀ t∈T, s≠t→1 ≤ dist s t)∧(∀ t∈T, ∀ v∈V \ S, 1 < dist t v)∧
 ∀ t∈T, ∀ y∈(V \ S)∪T, dist t y < D)→
(∃ p∈I, ∀ v∈V, ∀ u∈V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ ω l : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ ω p q∧ω p q=ω q p)∧
 (∀ p∈V, ∀ q∈V, ω p q≠0 ↔ dist p q=1)∧(∀ p q, 0 ≤ l p q∧l p q=l q p)∧
 (∀ p∈V, ∀ q∈V, l p q≠0→dist p q=D)∧(∀ v∈V, ∃ q∈V, l v q≠0)∧
 ∑ p∈V, ∑ q∈V, l p q=1∧∑ p∈V, ∑ q∈V, ω p q=D^2∧
 ∀ p∈V, ∑ q∈V, ω p q • (p-q)=∑ q∈V, l p q • (p-q))→False

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 2] with n hn1 hn2 hn2ge
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hDlo _hDhi hdeg hsq1 hsq2 hturn hspin hsbar hrig hbars hpos htf hnopop hdelem hst
  set D := diam (A : Set ℝ²)
  by_cases htight : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000
  · by_contra hbetter
    have hD_pos : 0 < D := by
      obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      exact lt_of_lt_of_le (by norm_num)
        ((hsep p hp q hq hne).trans (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq))
    have hmin : ∀ B : Finset ℝ², B.card = A.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → D ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
    have hrig2 := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
      A hsep hD_pos hmin
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := hpos
    have hs_iff : ∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ A.filter (∃ q ∈ A, dist · q = D) ∨ q ∉ A.filter (∃ q ∈ A, dist · q = D)) := by
      intro p hp q hq
      exact ⟨hs2 p hp q hq, fun ⟨hd, hor⟩ => (hs3 p hp q hq hd hor).ne'⟩
    exact hn2 A hcard hsep hDlo htight hdeg hsq1 hsq2 hturn hspin hsbar hrig hrig2 hbars
      ⟨s, hs1, hs_iff, fun p hp => hs4 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1⟩
      htf hnopop hdelem hst
  · obtain ⟨B, hBc, hBsep, hBdiam⟩ := hn1
    exact ⟨B, hBc, hBsep, lt_of_lt_of_le hBdiam (not_lt.mp htight)⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
