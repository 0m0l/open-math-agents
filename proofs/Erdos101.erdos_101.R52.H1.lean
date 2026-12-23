import OMAReductions.R_Erdos101_erdos_101_R52

private lemma r52_lineMap_mem_subspace {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (r : ℝ) :
    AffineMap.lineMap p q r ∈ L := by
  rw [AffineMap.lineMap_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem L.direction r (AffineSubspace.vsub_mem_direction hq hp)) hp

private lemma r52_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma r52_collinear_det_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 S)
    {A U V : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ L) (hU : U ∈ L) (hV : V ∈ L) :
    (U 0 - A 0) * (V 1 - A 1) - (U 1 - A 1) * (V 0 - A 0) = 0 := by
  rcases hL.1 with ⟨p, _, q, _, _, rfl⟩
  obtain ⟨sA, hsA⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨sU, hsU⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
  obtain ⟨sV, hsV⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hV
  rw [← hsA, ← hsU, ← hsV]
  simp only [r52_lineMap_coord]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R52.H1 := by
  intro S B hB A B₀ C P
  dsimp only
  intro hΔ hwA hwB hwC
    L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃ r₁ r₂ r₃
    hAL1 hPL1 hD1L1 hBL2 hPL2 hD2L2 hCL3 hPL3 hD3L3
    hAM1 hD1M1 hBM2 hD2M2 hCM3 hD3M3
  set Δ := (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)
  set wA := (C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)
  set wB := (A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)
  set wC := (B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)
  set E := wA * wB + wB * wC + wC * wA
  have hdet1 := r52_collinear_det_zero (hB L₁ hL₁) hAL1 hD1L1 hPL1
  have hdet2 := r52_collinear_det_zero (hB L₂ hL₂) hBL2 hD2L2 hPL2
  have hdet3 := r52_collinear_det_zero (hB L₃ hL₃) hCL3 hD3L3 hPL3
  simp only [r52_lineMap_coord] at hdet1 hdet2 hdet3
  have hr1_eq : r₁ * (wB + wC) = wC := by
    have : r₁ * (wB + wC) - wC =
        -(((1 - r₁) * B₀ 0 + r₁ * C 0 - A 0) * (P 1 - A 1) -
          ((1 - r₁) * B₀ 1 + r₁ * C 1 - A 1) * (P 0 - A 0)) := by
      dsimp only [wB, wC]; ring
    linarith
  have hr2_eq : r₂ * (wC + wA) = wA := by
    have : r₂ * (wC + wA) - wA =
        -(((1 - r₂) * C 0 + r₂ * A 0 - B₀ 0) * (P 1 - B₀ 1) -
          ((1 - r₂) * C 1 + r₂ * A 1 - B₀ 1) * (P 0 - B₀ 0)) := by
      dsimp only [wC, wA]; ring
    linarith
  have hr3_eq : r₃ * (wA + wB) = wB := by
    have : r₃ * (wA + wB) - wB =
        -(((1 - r₃) * A 0 + r₃ * B₀ 0 - C 0) * (P 1 - C 1) -
          ((1 - r₃) * A 1 + r₃ * B₀ 1 - C 1) * (P 0 - C 0)) := by
      dsimp only [wA, wB]; ring
    linarith
  have hBC_ne : wB + wC ≠ 0 := by intro h0; rw [h0, mul_zero] at hr1_eq; exact hwC hr1_eq.symm
  have hCA_ne : wC + wA ≠ 0 := by intro h0; rw [h0, mul_zero] at hr2_eq; exact hwA hr2_eq.symm
  have hAB_ne : wA + wB ≠ 0 := by intro h0; rw [h0, mul_zero] at hr3_eq; exact hwB hr3_eq.symm
  have h1r1 : 1 - r₁ = wB / (wB + wC) := by field_simp [hBC_ne]; linarith
  have h1r2 : 1 - r₂ = wC / (wC + wA) := by field_simp [hCA_ne]; linarith
  have h1r3 : 1 - r₃ = wA / (wA + wB) := by field_simp [hAB_ne]; linarith
  have hQ_eqs : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ → Q ∈ M₂ →
      E * ((C 0 - B₀ 0) * (Q 1 - B₀ 1) - (C 1 - B₀ 1) * (Q 0 - B₀ 0)) = wB * wC * Δ ∧
      E * ((A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0)) = wC * wA * Δ ∧
      E * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) = wA * wB * Δ := by
    intro Q hQ1 hQ2
    set qA := (C 0 - B₀ 0) * (Q 1 - B₀ 1) - (C 1 - B₀ 1) * (Q 0 - B₀ 0)
    set qB := (A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0)
    set qC := (B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)
    have hqsum : qA + qB + qC = Δ := by dsimp only [qA, qB, qC, Δ]; ring
    have hd1 := r52_collinear_det_zero (hB M₁ hM₁) hAM1 hD1M1 hQ1
    have hd2 := r52_collinear_det_zero (hB M₂ hM₂) hBM2 hD2M2 hQ2
    simp only [r52_lineMap_coord, h1r1, h1r2] at hd1 hd2
    have h1 : wB * qB = wC * qC := by
      have hid : (wB + wC) * (((1 - wB / (wB + wC)) * B₀ 0 + wB / (wB + wC) * C 0 - A 0) * (Q 1 - A 1) -
          ((1 - wB / (wB + wC)) * B₀ 1 + wB / (wB + wC) * C 1 - A 1) * (Q 0 - A 0)) =
          wC * qC - wB * qB := by
        dsimp only [qB, qC]; field_simp [hBC_ne]; ring
      rw [hd1, mul_zero] at hid; linarith
    have h2 : wC * qC = wA * qA := by
      have hid : (wC + wA) * (((1 - wC / (wC + wA)) * C 0 + wC / (wC + wA) * A 0 - B₀ 0) * (Q 1 - B₀ 1) -
          ((1 - wC / (wC + wA)) * C 1 + wC / (wC + wA) * A 1 - B₀ 1) * (Q 0 - B₀ 0)) =
          wA * qA - wC * qC := by
        dsimp only [qC, qA]; field_simp [hCA_ne]; ring
      rw [hd2, mul_zero] at hid; linarith
    have hlin : ∀ a b c x y z d : ℝ, x + y + z = d → b * y = c * z → c * z = a * x →
        (a * b + b * c + c * a) * x = b * c * d ∧
        (a * b + b * c + c * a) * y = c * a * d ∧
        (a * b + b * c + c * a) * z = a * b * d := by
      intro a b c x y z d hs e1 e2
      exact ⟨by linear_combination b * c * hs - c * e1 - (b + c) * e2,
             by linear_combination c * a * hs + (a + c) * e1 + c * e2,
             by linear_combination a * b * hs - a * e1 + b * e2⟩
    exact hlin wA wB wC qA qB qC Δ hqsum h1 h2
  have hex_of_ne : E ≠ 0 →
      (∃ P' : EuclideanSpace ℝ (Fin 2), P' ∈ M₁ ∧ P' ∈ M₂ ∧ P' ∈ M₃) ∧
      ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ → Q ∈ M₂ →
        Q ∈ M₃ ∧
        E * ((C 0 - B₀ 0) * (Q 1 - B₀ 1) - (C 1 - B₀ 1) * (Q 0 - B₀ 0)) = wB * wC * Δ ∧
        E * ((A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0)) = wC * wA * Δ ∧
        E * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) = wA * wB * Δ := by
    intro hE
    set P' := AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 - r₁)) (wA * (wB + wC) / E)
    have hbar2 : ∀ (a b c u v w : ℝ), b + c ≠ 0 → c + a ≠ 0 → a * b + b * c + c * a ≠ 0 →
        (1 - a * (b + c) / (a * b + b * c + c * a)) * u +
          a * (b + c) / (a * b + b * c + c * a) * ((1 - b / (b + c)) * v + b / (b + c) * w) =
        (1 - b * (c + a) / (a * b + b * c + c * a)) * v +
          b * (c + a) / (a * b + b * c + c * a) * ((1 - c / (c + a)) * w + c / (c + a) * u) := by
      intro a b c u v w hbc hca he
      apply mul_left_cancel₀ he
      have h1 : (b + c) * ((1 - b / (b + c)) * v + b / (b + c) * w) = c * v + b * w := by
        have hb : b / (b + c) * (b + c) = b := div_mul_cancel₀ b hbc
        linear_combination (w - v) * hb
      have h2 : (c + a) * ((1 - c / (c + a)) * w + c / (c + a) * u) = a * w + c * u := by
        have hc : c / (c + a) * (c + a) = c := div_mul_cancel₀ c hca
        linear_combination (u - w) * hc
      have he1 : (a * b + b * c + c * a) * (a * (b + c) / (a * b + b * c + c * a)) = a * (b + c) :=
        mul_div_cancel₀ _ he
      have he2 : (a * b + b * c + c * a) * (b * (c + a) / (a * b + b * c + c * a)) = b * (c + a) :=
        mul_div_cancel₀ _ he
      have hL : (a * b + b * c + c * a) * ((1 - a * (b + c) / (a * b + b * c + c * a)) * u +
          a * (b + c) / (a * b + b * c + c * a) * ((1 - b / (b + c)) * v + b / (b + c) * w)) =
          b * c * u + c * a * v + a * b * w := by
        have hstep : (a * b + b * c + c * a) * (a * (b + c) / (a * b + b * c + c * a) *
            ((1 - b / (b + c)) * v + b / (b + c) * w)) = a * (c * v + b * w) := by
          rw [← mul_assoc, he1, mul_assoc, h1]
        linear_combination -u * he1 + hstep
      have hR : (a * b + b * c + c * a) * ((1 - b * (c + a) / (a * b + b * c + c * a)) * v +
          b * (c + a) / (a * b + b * c + c * a) * ((1 - c / (c + a)) * w + c / (c + a) * u)) =
          b * c * u + c * a * v + a * b * w := by
        have hstep : (a * b + b * c + c * a) * (b * (c + a) / (a * b + b * c + c * a) *
            ((1 - c / (c + a)) * w + c / (c + a) * u)) = b * (a * w + c * u) := by
          rw [← mul_assoc, he2, mul_assoc, h2]
        linear_combination -v * he2 + hstep
      rw [hL, hR]
    have hbar3 : ∀ (a b c u v w : ℝ), b + c ≠ 0 → a + b ≠ 0 → a * b + b * c + c * a ≠ 0 →
        (1 - a * (b + c) / (a * b + b * c + c * a)) * u +
          a * (b + c) / (a * b + b * c + c * a) * ((1 - b / (b + c)) * v + b / (b + c) * w) =
        (1 - c * (a + b) / (a * b + b * c + c * a)) * w +
          c * (a + b) / (a * b + b * c + c * a) * ((1 - a / (a + b)) * u + a / (a + b) * v) := by
      intro a b c u v w hbc hab he
      apply mul_left_cancel₀ he
      have h1 : (b + c) * ((1 - b / (b + c)) * v + b / (b + c) * w) = c * v + b * w := by
        have hb : b / (b + c) * (b + c) = b := div_mul_cancel₀ b hbc
        linear_combination (w - v) * hb
      have h2 : (a + b) * ((1 - a / (a + b)) * u + a / (a + b) * v) = b * u + a * v := by
        have ha : a / (a + b) * (a + b) = a := div_mul_cancel₀ a hab
        linear_combination (v - u) * ha
      have he1 : (a * b + b * c + c * a) * (a * (b + c) / (a * b + b * c + c * a)) = a * (b + c) :=
        mul_div_cancel₀ _ he
      have he2 : (a * b + b * c + c * a) * (c * (a + b) / (a * b + b * c + c * a)) = c * (a + b) :=
        mul_div_cancel₀ _ he
      have hL : (a * b + b * c + c * a) * ((1 - a * (b + c) / (a * b + b * c + c * a)) * u +
          a * (b + c) / (a * b + b * c + c * a) * ((1 - b / (b + c)) * v + b / (b + c) * w)) =
          b * c * u + c * a * v + a * b * w := by
        have hstep : (a * b + b * c + c * a) * (a * (b + c) / (a * b + b * c + c * a) *
            ((1 - b / (b + c)) * v + b / (b + c) * w)) = a * (c * v + b * w) := by
          rw [← mul_assoc, he1, mul_assoc, h1]
        linear_combination -u * he1 + hstep
      have hR : (a * b + b * c + c * a) * ((1 - c * (a + b) / (a * b + b * c + c * a)) * w +
          c * (a + b) / (a * b + b * c + c * a) * ((1 - a / (a + b)) * u + a / (a + b) * v)) =
          b * c * u + c * a * v + a * b * w := by
        have hstep : (a * b + b * c + c * a) * (c * (a + b) / (a * b + b * c + c * a) *
            ((1 - a / (a + b)) * u + a / (a + b) * v)) = c * (b * u + a * v) := by
          rw [← mul_assoc, he2, mul_assoc, h2]
        linear_combination -w * he2 + hstep
      rw [hL, hR]
    have hP'2 : P' = AffineMap.lineMap B₀ (AffineMap.lineMap C A (1 - r₂)) (wB * (wC + wA) / E) := by
      ext i; simp only [P', r52_lineMap_coord, h1r1, h1r2]
      exact hbar2 wA wB wC (A i) (B₀ i) (C i) hBC_ne hCA_ne hE
    have hP'3 : P' = AffineMap.lineMap C (AffineMap.lineMap A B₀ (1 - r₃)) (wC * (wA + wB) / E) := by
      ext i; simp only [P', r52_lineMap_coord, h1r1, h1r3]
      exact hbar3 wA wB wC (A i) (B₀ i) (C i) hBC_ne hAB_ne hE
    have hP'M1 : P' ∈ M₁ := r52_lineMap_mem_subspace hAM1 hD1M1 _
    have hP'M2 : P' ∈ M₂ := hP'2 ▸ r52_lineMap_mem_subspace hBM2 hD2M2 _
    have hP'M3 : P' ∈ M₃ := hP'3 ▸ r52_lineMap_mem_subspace hCM3 hD3M3 _
    refine ⟨⟨P', hP'M1, hP'M2, hP'M3⟩, fun Q hQ1 hQ2 => ?_⟩
    obtain ⟨hqA, hqB, hqC⟩ := hQ_eqs Q hQ1 hQ2
    have hpA : E * ((C 0 - B₀ 0) * (P' 1 - B₀ 1) - (C 1 - B₀ 1) * (P' 0 - B₀ 0)) = wB * wC * Δ :=
      (hQ_eqs P' hP'M1 hP'M2).1
    have hpB : E * ((A 0 - C 0) * (P' 1 - C 1) - (A 1 - C 1) * (P' 0 - C 0)) = wC * wA * Δ :=
      (hQ_eqs P' hP'M1 hP'M2).2.1
    have hpC : E * ((B₀ 0 - A 0) * (P' 1 - A 1) - (B₀ 1 - A 1) * (P' 0 - A 0)) = wA * wB * Δ :=
      (hQ_eqs P' hP'M1 hP'M2).2.2
    have hQP' : Q = P' := by
      have eB : (A 0 - C 0) * (Q 1 - P' 1) - (A 1 - C 1) * (Q 0 - P' 0) = 0 := by
        have h : E * ((A 0 - C 0) * (Q 1 - P' 1) - (A 1 - C 1) * (Q 0 - P' 0)) = 0 := by linarith
        exact (mul_eq_zero.mp h).resolve_left hE
      have eC : (B₀ 0 - A 0) * (Q 1 - P' 1) - (B₀ 1 - A 1) * (Q 0 - P' 0) = 0 := by
        have h : E * ((B₀ 0 - A 0) * (Q 1 - P' 1) - (B₀ 1 - A 1) * (Q 0 - P' 0)) = 0 := by linarith
        exact (mul_eq_zero.mp h).resolve_left hE
      have h0 : Q 0 = P' 0 := by
        have h : Δ * (Q 0 - P' 0) = 0 := by
          dsimp only [Δ]; linear_combination (B₀ 0 - A 0) * eB - (A 0 - C 0) * eC
        linarith [(mul_eq_zero.mp h).resolve_left hΔ]
      have h1 : Q 1 = P' 1 := by
        have h : Δ * (Q 1 - P' 1) = 0 := by
          dsimp only [Δ]; linear_combination (B₀ 1 - A 1) * eB - (A 1 - C 1) * eC
        linarith [(mul_eq_zero.mp h).resolve_left hΔ]
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
    exact ⟨hQP' ▸ hP'M3, hqA, hqB, hqC⟩
  refine ⟨?_, hex_of_ne⟩
  constructor
  · intro hE0 Q ⟨hQ1, hQ2⟩
    have hqA := (hQ_eqs Q hQ1 hQ2).1
    rw [hE0, zero_mul] at hqA
    exact mul_ne_zero (mul_ne_zero hwB hwC) hΔ hqA.symm
  · intro hno
    by_contra hEne
    obtain ⟨⟨P', hP'1, hP'2, _⟩, _⟩ := hex_of_ne hEne
    exact hno P' ⟨hP'1, hP'2⟩
