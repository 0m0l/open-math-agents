import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1)
-- Credit: @Stratkoss

/-!
# Structural reduction of `DeepRimOpenStress` (`B9.H2.R1.H3`): any proper pop, zigzag terrace, and 2nd-order rigidity

Splits `DeepRimOpenStress` into three hypotheses:
- `H1` (`DeepRimOpenPop`): any proper pop `S ⊂ V` (no bound on `|S|`, including a `0-pop` that releases
  `(A \ V) ∪ S` into `T` of the same cardinality) contracts `A` via the already-given
  Gordan velocity field `w` on `V`.
- `H2` (`ZigzagTerrace`): global disk packing bound `diam(B) < sqrt(2 * sqrt 3 / pi * n) - 1 / 500000`.
- `H3` (`DeepRimOpenCore`): remaining deep-rim open-stress core upgraded with `D < D0 - 1 / 500000`,
  `¬(any proper pop)` (every `S ⊂ V`, including `S = ∅`), and global second-order rigidity on the
  unit-contact core (`global_second_order_rigidity_core`).
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

lemma rim_card_exact {m : ℕ} {D : ℝ} (hD : 10 ≤ D)
    (hlo : 1 / (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) ≤ D)
    (hhi : D ≤ 1 / Real.sin (Real.pi / (m : ℝ))) :
    Real.pi * D - 1 < (m : ℝ) ∧ (m : ℝ) < Real.pi * D := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hm_ne0 : m ≠ 0 := by
    intro h0; subst h0; simp at hhi; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne0)
  have hsin_lt : Real.sin (Real.pi / (2 * (m : ℝ))) < Real.pi / (2 * (m : ℝ)) :=
    Real.sin_lt (by positivity)
  have hsin_pos1 : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne0
    nlinarith only [hpi_pos, hm1]
  have hlt_piD : (m : ℝ) < Real.pi * D := by
    have h1 : 1 ≤ D * (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) :=
      (div_le_iff₀ (by positivity)).mp hlo
    have h2 : D * (2 * Real.sin (Real.pi / (2 * (m : ℝ)))) < D * (2 * (Real.pi / (2 * (m : ℝ)))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsin_lt (by norm_num)) (by linarith)
    have h3 : D * (2 * (Real.pi / (2 * (m : ℝ)))) = Real.pi * D / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have h4 : 1 < Real.pi * D / (m : ℝ) := by linarith
    exact (one_lt_div hm_pos).mp h4
  have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by
    by_contra! hmlt
    have hm_le9 : m ≤ 9 := by
      have : (m : ℝ) < (10 : ℝ) := hmlt
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this : m < 10)
    have hm_ne1 : m ≠ 1 := by
      intro h1; subst h1
      simp only [Nat.cast_one, div_one, Real.sin_pi, div_zero] at hhi
      linarith
    have hm_ge2 : 2 ≤ m := by omega
    have harg_pos : 0 < Real.pi / (m : ℝ) := by positivity
    have harg_le : Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left hpi_pos.le (by norm_num)
      exact_mod_cast hm_ge2
    have hsin_lb : 1 / 5 < Real.sin (Real.pi / (m : ℝ)) := by
      have harg_ge : 1 / 3 < Real.pi / (m : ℝ) := by
        rw [lt_div_iff₀ hm_pos]
        have : (m : ℝ) ≤ 9 := by exact_mod_cast hm_le9
        nlinarith only [hpi_gt3, this]
      have hsin_mono : Real.sin (1 / 3) ≤ Real.sin (Real.pi / (m : ℝ)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi_pos]) harg_le harg_ge.le
      have hsin13 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 3)
      linarith
    have hD_lt5 : D < 5 := by
      have h1 : 1 / Real.sin (Real.pi / (m : ℝ)) < 5 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    linarith
  have harg_pos : 0 < Real.pi / (m : ℝ) := by positivity
  have hsin_gt := Real.sin_gt_sub_cube harg_pos
  have hsin_pos2 : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    have h1 : (Real.pi / (m : ℝ)) ^ 2 < 6 := by
      have : Real.pi / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by linarith)
      nlinarith only [this, harg_pos]
    have h2 : (Real.pi / (m : ℝ)) ^ 3 / 6 < Real.pi / (m : ℝ) := by
      have : (Real.pi / (m : ℝ)) ^ 3 = (Real.pi / (m : ℝ)) * (Real.pi / (m : ℝ)) ^ 2 := by ring
      nlinarith only [this, h1, harg_pos]
    linarith
  have hpiD_lt : Real.pi * D - 1 < (m : ℝ) := by
    have h1 : D * Real.sin (Real.pi / (m : ℝ)) ≤ 1 := (le_div_iff₀ hsin_pos2).mp hhi
    have h2 : D * (Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6) < 1 := by
      have := mul_lt_mul_of_pos_left hsin_gt (by linarith : 0 < D)
      linarith
    have hmul := mul_lt_mul_of_pos_left h2 hm_pos
    have hexp : (m : ℝ) * (D * (Real.pi / (m : ℝ) - (Real.pi / (m : ℝ)) ^ 3 / 6)) =
        Real.pi * D - Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) := by
      field_simp [hm_pos.ne']
    rw [hexp, mul_one] at hmul
    have hfrac : Real.pi ^ 2 / (6 * (m : ℝ) ^ 2) < 1 / (2 * (m : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith only [hpi_pos, hpi_lt4]
      nlinarith only [hpi2, hm_ge10]
    have hpiD_le : Real.pi * D ≤ 2 * (m : ℝ) := by
      have hfrac2 : Real.pi ^ 2 / (6 * (m : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hpi_pos, hpi_lt4, hm_ge10]
      nlinarith only [hmul, hfrac2, hpi_pos, hD]
    have hterm : Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2)) < 1 := by
      calc Real.pi * D * (Real.pi ^ 2 / (6 * (m : ℝ) ^ 2))
          < Real.pi * D * (1 / (2 * (m : ℝ))) :=
            mul_lt_mul_of_pos_left hfrac (by positivity)
        _ ≤ (2 * (m : ℝ)) * (1 / (2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right hpiD_le (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
    linarith
  exact ⟨hpiD_lt, hlt_piD⟩

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  (∃ w : ℝ² → ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q = 1 → 0 < ⟪p - q, w p - w q⟫_ℝ) ∧
    (∀ p ∈ V, ∀ q ∈ V, dist p q = D → ⟪p - q, w p - w q⟫_ℝ < 0)) →
  (∃ S ⊂ V, ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
    (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
    (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000

def H3 : Prop :=
∀ᶠ n : ℕ in atTop,
let s3 := √3; let D0 := √(2*s3/π*n)
let K := (π/s3*D0+π/3)/(π/18-s3/12)
∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (∃ q ∈ A, dist · q=D)
let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q=1)
(∀ p ∈ A, ∀ q ∈ A, p ≠ q→1 ≤ dist p q)→D0-2/s3 ≤ D→D < D0-1/500000→
(n-K ≤ ((A.filter fun p => 6 ≤ ((A.erase p).filter (dist p · < 2/s3)).card).card : ℝ))→
π*D-1 < V.card→(V.card : ℝ) < π*D→
1/(2*sin (π/(2*V.card))) ≤ D→D ≤ 1/sin (π/V.card)→
(∀ v ∈ V, 2 ≤ (V.filter (dist v ·=1)).card)→
(∀ v ∈ V, ∀ x ∈ V, ∀ y ∈ V, x ≠ y→dist v x=1→dist v y=1→1-⟪v-x, y-v⟫_ℝ ≤ 1/20000)→
(∀ p ∈ I, (V.filter (dist p ·=1)).card ≤ 1)→
(∀ v ∈ V, (I.filter (dist v ·=1)).card ≤ 1)→
(∀ w : ℝ²→ℝ², (∀ p ∈ V, w p=0)→
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→⟪p-q, w p-w q⟫_ℝ=0)→
 ∀ p ∈ A, ∀ q ∈ A, dist p q=1→w p=w q)→
(∀ v a : ℝ²→ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q=1→0 < ⟪p-q, v p-v q⟫_ℝ ∨
 (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 < ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ))→
 ∃ p ∈ A, ∃ q ∈ A, (∃ u ∈ A, dist p u=1) ∧ (∃ u ∈ A, dist q u=1) ∧ dist p q=D ∧
 (0 < ⟪p-q, v p-v q⟫_ℝ ∨ (⟪p-q, v p-v q⟫_ℝ=0 ∧ 0 ≤ ‖v p-v q‖^2+⟪p-q, a p-a q⟫_ℝ)))→
4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card→
(∃ s : ℝ²→ℝ²→ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
 (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0→dist p q=1 ∧ (p ∉ V ∨ q ∉ V)) ∧
 (∀ p ∈ A, ∀ q ∈ A, dist p q=1→p ∉ V ∨ q ∉ V→0 < s p q) ∧
 ∀ p ∈ A, p ∉ V→∑ q ∈ A, s p q • (p-q)=0)→
¬(∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1)→
¬(∃ S ⊂ V, ∃ T : Finset ℝ², T.card=(A \ V).card+S.card ∧
 (∀ s ∈ T, ∀ t ∈ T, s ≠ t→1 ≤ dist s t) ∧
 (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
 ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)→
(∃ p ∈ I, ∀ v ∈ V, ∀ u ∈ V, dist v u=1→2 < |(u-v) 0*(p-v) 1-(u-v) 1*(p-v) 0|)→
(∃ w : ℝ²→ℝ², (∀ p ∈ V, ∀ q ∈ V, dist p q=1→0 < ⟪p-q, w p-w q⟫_ℝ) ∧
 ∀ p ∈ V, ∀ q ∈ V, dist p q=D→⟪p-q, w p-w q⟫_ℝ < 0)→False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop 200] with n hn1 hn2 hn3 hn200
  dsimp only at hn1 hn2 hn3 ⊢
  intro A hcard hsep hDlo _hDhi hdeg hsq1 hsq2 hdegV2 hturn hspin hsbar hrig hbars hpos htf _hnopop hdelem hw
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  by_cases hpop : ∃ S ⊂ V, ∃ T : Finset ℝ², T.card = (A \ V).card + S.card ∧
      (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧
      (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
      (∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D)
  · exact hn1 A hcard hsep hw hpop
  · by_cases htight : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) - 1 / 500000
    · by_contra hbetter
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hD10 : 10 ≤ D := by
        have hlb := OMA.R_Erdos99_erdos_99_R3.isodiametric_disk_packing_lower_bound A hAne hsep
        rw [hcard] at hlb
        have hsq : (11 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          have : (11 : ℝ) ^ 2 ≤ (n : ℝ) := by
            have : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
            linarith
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
          exact Real.sqrt_le_sqrt this
        linarith
      obtain ⟨hVlo, hVhi⟩ := rim_card_exact hD10 hsq1 hsq2
      have hmin : ∀ B : Finset ℝ², B.card = A.card →
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) → D ≤ diam (B : Set ℝ²) := by
        intro B hBc hBsep
        by_contra! hlt
        exact hbetter ⟨B, hBc.trans hcard, hBsep, hlt⟩
      have hrig2 := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
        A hsep (by linarith) hmin
      exact hn3 A hcard hsep hDlo htight hdeg hVlo hVhi hsq1 hsq2 hdegV2 hturn hspin hsbar hrig hrig2 hbars hpos htf hpop hdelem hw
    · obtain ⟨B, hBc, hBsep, hBdiam⟩ := hn2
      exact ⟨B, hBc, hBsep, lt_of_lt_of_le hBdiam (not_lt.mp htight)⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
