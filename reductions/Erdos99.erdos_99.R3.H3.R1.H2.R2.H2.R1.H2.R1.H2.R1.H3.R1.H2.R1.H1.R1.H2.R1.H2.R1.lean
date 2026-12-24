import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Quantitative rim smoothness `O(D^(-1/4))` and exact rim cardinality `|V| = floor(pi * D)` on `L2core`

Splits `L2core` (`B8.H1.R1.H2.R1.H2`) into:
- `H1` (`RimSmoothness`): every closed equilateral rim in the sub-Thue window satisfies the
  quantitative polynomial turn bound `(1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7` at every
  rim vertex (i.e. all exterior angles satisfy `τ_i = O(D^(-1/4))`, proved via the parametrized
  Fourier-free odd double-tent Wirtinger inequality).
- `H2` (`L2coreSmooth`): `L2core` upgraded unconditionally with exact rim cardinality
  `Real.pi * D - 1 < |V| < Real.pi * D` (from the Reinhardt squeeze) and quantitative smoothness
  `(1 - ⟪c (i + 1) - c i, c (i + 2) - c (i + 1)⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7` at every vertex.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  -- Upper bound: m < π * D from sin(π / (2 m)) < π / (2 m)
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
  -- Lower bound: m ≥ 30 from m ≥ 10*π - 1? First show m ≥ 10 from sin(π/m) ≤ 1 and D ≤ 1/sin(π/m)
  -- Wait: if m ≤ 9 then for m ≥ 2, π / m ∈ [π/9, π/2] so sin(π/m) ≥ sin(π/9) > 1/3, giving D < 3, contradicting D ≥ 10!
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
  -- Now m ≥ 10, so π/m < 4/10 < 1, sin(π/m) > π/m - (π/m)^3 / 6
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
    -- Show π * D * (π^2 / (6 m^2)) < 1 using π * D ≤ 2 * m (or just from hmul!)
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
  let t := Real.sqrt 3; let D0 := Real.sqrt (2 * t / Real.pi * n)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D < D0 →
  (∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) →
  ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → dist v a = 1 → dist v b = 1 →
    (1 - ⟪v - a, b - v⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2*Real.sqrt 3/Real.pi*n)-1/500000 →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
   (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 ↔ dist p q = 1) ∧
   (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
   (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
   (∀ v ∈ V, ∃ q ∈ A, lam v q ≠ 0) ∧
   (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧ (∑ p ∈ A, ∑ q ∈ A, ω p q = D^2) ∧
   ∀ p ∈ A, ∑ q ∈ A, ω p q • (p-q) = ∑ q ∈ A, lam p q • (p-q)) →
  (¬ ∃ S ⊆ V, S.Nonempty ∧ S.card ≤ 8 ∧ ∃ T : Finset ℝ², T.card = (A \ V).card+S.card ∧
   (∀ s ∈ T, ∀ t ∈ T, s ≠ t → 1 ≤ dist s t) ∧ (∀ t ∈ T, ∀ v ∈ V \ S, 1 < dist t v) ∧
   ∀ t ∈ T, ∀ y ∈ (V \ S) ∪ T, dist t y < D) →
  2 ≤ D → Real.pi*D-1 < V.card → (V.card : ℝ) < Real.pi*D →
  1/(2*Real.sin (Real.pi/(2*V.card))) ≤ D → D ≤ 1/Real.sin (Real.pi/V.card) →
  (V : Set ℝ²) = (convexHull ℝ (A : Set ℝ²)).extremePoints ℝ →
  (∃ c : ℕ → ℝ², (∀ i, c (i+V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
   (∀ i, dist (c i) (c (i+1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i+1) →
    0 < (c (i+1) 0-c i 0)*(r 1-c i 1)-(c (i+1) 1-c i 1)*(r 0-c i 0)) ∧
   (∀ i, inner ℝ (c (i+1)-c i) (c (i+2)-c (i+1)) ≤ 1-1/(2*D^2)) ∧
   (∀ i, (1-inner ℝ (c (i+1)-c i) (c (i+2)-c (i+1)))^2*D ≤ 5*10^7) ∧
   (∀ i j k l, i < j → j ≤ k → k ≤ l → l < i+V.card → dist (c i) (c j) = D →
    dist (c i) (c l) = D → dist (c i) (c k) = D) ∧
   ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
    ∃ i, (p = c i ∧ q = c (i+1)) ∨ (q = c i ∧ p = c (i+1))) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

theorem main : H1 → H2 →
    OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 200] with n hn1 hn2 hn200
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hDtight hrim hstress hnopop hD2 hReinh1 hReinh2 hext hcyc
  set D := diam (A : Set ℝ²)
  set V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  have hDhi : D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by linarith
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
  obtain ⟨hVlo, hVhi⟩ := rim_card_exact hD10 hReinh1 hReinh2
  obtain ⟨c, hper, himg, hside, hturn_lo, hconsec, hunit_iff⟩ := hcyc
  have hm_ge3 : 3 ≤ V.card := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h29 : (29 : ℝ) < (V.card : ℝ) := by nlinarith only [hVlo, hD10, hpi3]
    exact_mod_cast (show (3 : ℝ) ≤ (V.card : ℝ) by linarith)
  have hcmod : ∀ k, c (k % V.card) = c k := by
    have hmul : ∀ i t, c (i + t * V.card) = c i := fun i t => by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    intro k; have := hmul (k % V.card) (k / V.card); rw [Nat.mod_add_div'] at this; exact this.symm
  have hcV : ∀ k, c k ∈ V := fun k => by
    rw [← himg, ← hcmod k]
    exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))
  have hinj : Set.InjOn c (Finset.range V.card : Set ℕ) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_range])
  have hc_ne2 : ∀ i, c i ≠ c (i + 2) := by
    intro i heq
    have hm_pos : 0 < V.card := by omega
    have h1 : i % V.card = (i + 2) % V.card :=
      hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt i hm_pos)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt (i + 2) hm_pos)))
        (by rw [hcmod, hcmod, heq])
    have h2 : (i + 2) % V.card = (i % V.card + 2) % V.card := by simp [Nat.add_mod]
    rw [h2] at h1
    have hlt := Nat.mod_lt i hm_pos
    by_cases h3 : i % V.card + 2 < V.card
    · rw [Nat.mod_eq_of_lt h3] at h1; omega
    · have h4 : (i % V.card + 2) % V.card = i % V.card + 2 - V.card := by
        have : i % V.card + 2 = (i % V.card + 2 - V.card) + V.card := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h4] at h1; omega
  have htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    have hjlt := Finset.mem_range.mp hj
    let k := if j = 0 then V.card - 1 else j - 1
    have hck : c (k + 1) = c j := by
      dsimp only [k]; split_ifs with hj0
      · rw [hj0, show V.card - 1 + 1 = V.card by omega]; simpa using hper 0
      · rw [show j - 1 + 1 = j by omega]
    rw [← hck]
    have hu1 : c k ∈ V.filter (fun u => dist (c (k + 1)) u = 1) :=
      Finset.mem_filter.mpr ⟨hcV k, by rw [dist_comm]; exact (hside k).1⟩
    have hu2 : c (k + 2) ∈ V.filter (fun u => dist (c (k + 1)) u = 1) :=
      Finset.mem_filter.mpr ⟨hcV (k + 2), (hside (k + 1)).1⟩
    have hlt1 := Finset.one_lt_card.mpr ⟨c k, hu1, c (k + 2), hu2, hc_ne2 k⟩
    omega
  have hsmooth : ∀ i, (1 - ⟪c (i + 1) - c i, c (i + 2) - c (i + 1)⟫_ℝ) ^ 2 * D ≤ 5 * 10 ^ 7 := by
    intro i
    exact hn1 A hcard hsep hDhi htwo (c (i + 1)) (hcV (i + 1)) (c i) (hcV i) (c (i + 2)) (hcV (i + 2))
      (hc_ne2 i) (by rw [dist_comm]; exact (hside i).1) (hside (i + 1)).1
  exact hn2 A hcard hsep hDtight hrim hstress hnopop hD2 hVlo hVhi hReinh1 hReinh2 hext
    ⟨c, hper, himg, hside, hturn_lo, hsmooth, hconsec, hunit_iff⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
