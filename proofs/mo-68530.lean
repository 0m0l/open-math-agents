import OMAStatements.S_mo_68530

open scoped BigOperators
open OMA.S_mo_68530

private theorem diagonal (i : Vertex) : graphDist i i = 0 := by
  simp [graphDist, squaredInput, pairType, inputSquare]

private theorem symmetricDistance : ∀ i j : Vertex, graphDist i j = graphDist j i := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  by_cases hi : apex i <;> by_cases hj : apex j <;>
    simp [graphDist, squaredInput, pairType, h, Ne.symm h, hi, hj]

private theorem offDiagonalBounds {i j : Vertex} (h : i ≠ j) :
    1 ≤ graphDist i j ∧ graphDist i j ≤ 2 := by
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    calc
      Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hi : apex i <;> by_cases hj : apex j <;>
    simp [graphDist, squaredInput, pairType, inputSquare, h, hi, hj, hs1, hs2, hs4]

private theorem crossDistance {i j : Vertex} (h : i ≠ j)
    (hc : (apex i ∧ ¬ apex j) ∨ (¬ apex i ∧ apex j)) : graphDist i j = 1 := by
  rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
    norm_num [graphDist, squaredInput, pairType, inputSquare, h, hi, hj, Fin.ext_iff]

private theorem graphCertificate : GraphDistanceCertificate := by
  refine ⟨symmetricDistance, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro hz
      by_contra h
      linarith [(offDiagonalBounds h).1]
    · rintro rfl
      exact diagonal i
  · intro i j k
    by_cases h : i = j
    · subst j
      rw [diagonal, zero_add]
    by_cases h' : j = k
    · subst k
      rw [diagonal, add_zero]
    by_cases h'' : i = k
    · subst k
      rw [diagonal]
      linarith [(offDiagonalBounds h).1, (offDiagonalBounds h').1]
    linarith [(offDiagonalBounds h).1, (offDiagonalBounds h').1, (offDiagonalBounds h'').2]
  · intro i j
    by_cases h : i = j
    · exact Or.inl h
    by_cases ha : apex i ∨ apex j
    · exact Or.inr (Or.inl ⟨h, ha⟩)
    push Not at ha
    have h0 : apex (0 : Vertex) := by decide
    have hi : i ≠ 0 := fun he => ha.1 (he ▸ h0)
    have hj : (0 : Vertex) ≠ j := fun he => ha.2 (he ▸ h0)
    refine Or.inr (Or.inr ⟨0, ⟨hi, Or.inr h0⟩, ⟨hj, Or.inl h0⟩, ?_⟩)
    rw [crossDistance hi (Or.inr ⟨ha.1, h0⟩), crossDistance hj (Or.inl ⟨h0, ha.2⟩)]
    simp only [graphDist, squaredInput, pairType, h, ha.1, ha.2, if_false]
    norm_num [inputSquare, Fin.ext_iff, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem orthogonalProjections :
    ∀ a b : Fin 4, ∀ i j : Fin 10, (projection a * projection b) i j =
      if a = b then projection a i j else 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem gramDecomposition :
    ∀ i j : Fin 10, centeredGram i j =
      ∑ a : Fin 4, eigenvalue a * projection a i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
private theorem spectralCertificate : SpectralCertificate :=
  ⟨by
      intro a i j
      simp [projection, and_comm, eq_comm, mul_comm],
    orthogonalProjections,
    by
      intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel,
    by decide +kernel,
    gramDecomposition⟩

private def fitSquare (b : Bool) (k : Fin 4) : ℚ :=
  if k = 0 then 0 else
  if k = 1 then (if b then 2 else 0) else
  if k = 2 then (if b then 9/4 else 7/4) else 4

set_option maxRecDepth 4096 in
private theorem fitDistances : ∀ b : Bool, ∀ i j : Vertex,
    squaredGramDist (classicalGram b) i j = fitSquare b (pairType i j) := by
  decide +kernel

private def pairCount (k : Fin 4) : ℕ :=
  ∑ i : Vertex, ∑ j : Vertex, if pairType i j = k then 1 else 0

set_option maxRecDepth 4096 in
private theorem pairCounts :
    pairCount 0 = 10 ∧ pairCount 1 = 2 ∧ pairCount 2 = 32 ∧ pairCount 3 = 56 := by
  decide +kernel

private theorem sumPairTypes (r : Fin 4 → ℝ) :
    (∑ i : Vertex, ∑ j : Vertex, r (pairType i j)) =
      10 * r 0 + 2 * r 1 + 32 * r 2 + 56 * r 3 := by
  calc
    _ = ∑ i : Vertex, ∑ j : Vertex, ∑ k : Fin 4,
          (if pairType i j = k then (1 : ℝ) else 0) * r k := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp [ite_mul]
    _ = ∑ i : Vertex, ∑ k : Fin 4, ∑ j : Vertex,
          (if pairType i j = k then (1 : ℝ) else 0) * r k := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ k : Fin 4, ∑ i : Vertex, ∑ j : Vertex,
          (if pairType i j = k then (1 : ℝ) else 0) * r k := Finset.sum_comm
    _ = ∑ k : Fin 4, (pairCount k : ℝ) * r k := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [← Finset.sum_mul, pairCount, Nat.cast_sum, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
    _ = _ := by
        rw [Fin.sum_univ_four, pairCounts.1, pairCounts.2.1,
          pairCounts.2.2.1, pairCounts.2.2.2]
        push_cast
        ring

private theorem stressFormula (b : Bool) :
    classicalStress b =
      if b then 32 * (Real.sqrt (9/4) - 1)^2
      else 4 + 32 * (Real.sqrt (7/4) - 1)^2 := by
  simp only [classicalStress, rawStress, fitDistances, graphDist, squaredInput]
  rw [sumPairTypes (fun k => (Real.sqrt (fitSquare b k : ℝ) - Real.sqrt (inputSquare k : ℝ)) ^ 2)]
  cases b <;>
    norm_num [fitSquare, inputSquare, Fin.ext_iff, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem stressIncreases : classicalStress false < classicalStress true := by
  rw [stressFormula false, stressFormula true]
  have hfirst : 1 ≤ Real.sqrt (7/4) := by
    simpa using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 7/4)
  have hsq : (Real.sqrt (7/4)) ^ 2 = (7/4 : ℝ) := Real.sq_sqrt (by norm_num)
  have hupper : Real.sqrt (7/4) < 4/3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt (7/4) + 4/3 by linarith)]
  have hdiff : (Real.sqrt (7/4) - 1)^2 < (1/3 : ℝ)^2 := by
    nlinarith [mul_pos (show 0 < 4/3 - Real.sqrt (7/4) by linarith)
      (show 0 < Real.sqrt (7/4) - 1 + 1/3 by linarith)]
  have hexact : Real.sqrt (9/4) = (3/2 : ℝ) := by
    rw [show (9/4 : ℝ) = (3/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Bool.false_eq_true, ↓reduceIte, hexact]
  norm_num at hdiff ⊢
  linarith

private def coordinate (i : Vertex) (k : Fin 8) : ℚ :=
  if apex i then 0 else (if i.val = k.val + 2 then 1 else 0) - 1/8

set_option maxRecDepth 4096 in
private theorem coordinateDistances : ∀ i j : Vertex,
    2 * (∑ k : Fin 8, (coordinate i k - coordinate j k)^2) =
      squaredGramDist (classicalGram false) i j := by
  decide +kernel

private theorem alternativeBeatsTruncation :
    ∃ x : Vertex → Fin 8 → ℝ, metricStress x < classicalStress true := by
  let x : Vertex → Fin 8 → ℝ := fun i k => Real.sqrt 2 * (coordinate i k : ℝ)
  have hdist (i j : Vertex) : configurationSqDist x i j =
      (squaredGramDist (classicalGram false) i j : ℝ) := by
    calc
      _ = ∑ k : Fin 8, 2 * ((coordinate i k : ℝ) - (coordinate j k : ℝ))^2 := by
        apply Finset.sum_congr rfl
        intro k _
        change (Real.sqrt 2 * (coordinate i k : ℝ) - Real.sqrt 2 * (coordinate j k : ℝ))^2 = _
        rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]
      _ = _ := by
        rw [← Finset.mul_sum]
        exact_mod_cast coordinateDistances i j
  refine ⟨x, ?_⟩
  simpa only [metricStress, classicalStress, hdist] using stressIncreases

private theorem monotoneOptimum (n : ℕ) : bestStress (n + 1) ≤ bestStress n := by
  unfold bestStress
  have lowerBound (m : ℕ) :
      BddBelow (Set.range (fun x : Vertex → Fin m → ℝ => metricStress x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    change 0 ≤ metricStress x
    unfold metricStress rawStress
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hn : (Set.range (fun x : Vertex → Fin n → ℝ => metricStress x)).Nonempty :=
    ⟨_, ⟨fun _ _ => 0, rfl⟩⟩
  apply le_csInf hn
  rintro _ ⟨x, rfl⟩
  apply csInf_le (lowerBound (n + 1))
  let padded : Vertex → Fin (n + 1) → ℝ := fun i => Fin.lastCases 0 (x i)
  refine ⟨padded, ?_⟩
  have hpad (i j : Vertex) :
      configurationSqDist padded i j = configurationSqDist x i j := by
    simp [configurationSqDist, padded, Fin.sum_univ_castSucc]
  simp only [metricStress, hpad]

theorem OMA.solution : type_of% @OMA.S_mo_68530.main := by
  exact ⟨graphCertificate, spectralCertificate, stressIncreases, alternativeBeatsTruncation,
    fun n _ => monotoneOptimum n⟩
