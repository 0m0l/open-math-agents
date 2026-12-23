import OMAStatements.S_mo_68530

open OMA.S_mo_68530
open scoped BigOperators

namespace OMA.P_mo_68530

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma symmQ : ∀ i j, squaredInput i j = squaredInput j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma boundQ : ∀ i j, 0 ≤ squaredInput i j ∧ squaredInput i j ≤ 4 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma diagQ : ∀ i, squaredInput i i = 0 := by first | decide +kernel | decide
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma lowerQ : ∀ i j, i ≠ j → 1 ≤ squaredInput i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma graphOK : GraphDistanceCertificate := by
  have hs : ∀ i j, graphDist i j = graphDist j i := by
    intro i j
    simp only [graphDist, symmQ i j]
  have hd : ∀ i, graphDist i i = 0 := by
    intro i
    simp [graphDist, diagQ]
  have hl : ∀ i j, i ≠ j → 1 ≤ graphDist i j := by
    intro i j h
    have hq : (1 : ℝ) ≤ (squaredInput i j : ℝ) := by exact_mod_cast lowerQ i j h
    change 1 ≤ Real.sqrt (squaredInput i j : ℝ)
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; exact hq)
  have hu : ∀ i j, graphDist i j ≤ 2 := by
    intro i j
    have hq : (squaredInput i j : ℝ) ≤ 4 := by exact_mod_cast (boundQ i j).2
    change Real.sqrt (squaredInput i j : ℝ) ≤ 2
    exact (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num; exact hq)
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro h
      by_contra hn
      linarith [hl i j hn]
    · rintro rfl
      exact hd i
  · intro i j k
    by_cases hij : i = j
    · subst j
      rw [hd, zero_add]
    by_cases hjk : j = k
    · subst k
      rw [hd, add_zero]
    linarith [hl i j hij, hl j k hjk, hu i k]
  · have hp : ∀ i j, i = j ∨ Edge i j ∨
          (Edge i 0 ∧ Edge 0 j ∧ squaredInput i j = 4 ∧
            squaredInput i 0 = 1 ∧ squaredInput 0 j = 1) := by
      simp only [Edge]
      intro i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    intro i j
    rcases hp i j with h | h | ⟨h₁,h₂,h₃,h₄,h₅⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨0,h₁,h₂,?_⟩)
      norm_num [graphDist, h₃,h₄,h₅]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma spectralOK : SpectralCertificate := by
  unfold SpectralCertificate
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a i
    fin_cases a <;> fin_cases i <;> decide +kernel
  · first
    | decide +kernel
    | intro a b
      fin_cases a <;> fin_cases b <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

def gramSq (b : Bool) (k : Fin 4) : ℚ :=
  if k = 0 then 0 else if k = 1 then (if b then 2 else 0)
  else if k = 2 then (if b then 9/4 else 7/4) else 4

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma gramCompute : ∀ b i j, squaredGramDist (classicalGram b) i j = gramSq b (pairType i j) := by
  first | decide +kernel | decide

set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma pairSum (f : Fin 4 → ℝ) :
    (∑ i : Vertex, ∑ j : Vertex, f (pairType i j)) =
      10 * f 0 + 2 * f 1 + 32 * f 2 + 56 * f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, pairType, apex, Fin.ext_iff,
    Fin.val_succ, Fin.val_zero]
  norm_num
  <;> ring

lemma stressCompute (b : Bool) : classicalStress b =
    10 * (Real.sqrt (gramSq b 0 : ℝ) - Real.sqrt (inputSquare 0 : ℝ))^2 +
    2 * (Real.sqrt (gramSq b 1 : ℝ) - Real.sqrt (inputSquare 1 : ℝ))^2 +
    32 * (Real.sqrt (gramSq b 2 : ℝ) - Real.sqrt (inputSquare 2 : ℝ))^2 +
    56 * (Real.sqrt (gramSq b 3 : ℝ) - Real.sqrt (inputSquare 3 : ℝ))^2 := by
  simp only [classicalStress, rawStress, graphDist, squaredInput, gramCompute]
  exact pairSum (fun k => (Real.sqrt (gramSq b k : ℝ) - Real.sqrt (inputSquare k : ℝ))^2)

lemma stressLt : classicalStress false < classicalStress true := by
  rw [stressCompute false, stressCompute true]
  norm_num [gramSq, inputSquare, Fin.ext_iff]
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h : (21/8 : ℝ) < Real.sqrt 7 := by
    have hh := Real.sqrt_lt_sqrt (show 0 ≤ (21/8 : ℝ)^2 by positivity)
      (show (21/8 : ℝ)^2 < 7 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hh
  nlinarith

def q (i : Vertex) (k : Fin 8) : ℚ :=
  if apex i then 0 else (if i.val = k.val + 2 then 1 else 0) - 1/8

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 256 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
lemma qDist : ∀ i j, 2 * (∑ k : Fin 8, (q i k - q j k)^2) =
    squaredGramDist (classicalGram false) i j := by
  simp only [pow_two, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  first | decide +kernel | decide

noncomputable def x (i : Vertex) (k : Fin 8) : ℝ :=
  Real.sqrt 2 * (q i k : ℝ)

lemma xDist (i j : Vertex) : configurationSqDist x i j =
    (squaredGramDist (classicalGram false) i j : ℝ) := by
  have h : (2 : ℝ) * (∑ k : Fin 8, ((q i k : ℝ) - (q j k : ℝ))^2) =
      (squaredGramDist (classicalGram false) i j : ℝ) := by
    exact_mod_cast qDist i j
  rw [← h, configurationSqDist, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold x
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma xStress : metricStress x = classicalStress false := by
  simp only [metricStress, classicalStress, xDist]

lemma monoBest (n : ℕ) : bestStress (n + 1) ≤ bestStress n := by
  unfold bestStress
  apply csInf_le_csInf
  · use 0
    rintro _ ⟨y, rfl⟩
    unfold metricStress rawStress
    positivity
  · exact Set.range_nonempty _
  · rintro _ ⟨y, rfl⟩
    let z : Vertex → Fin (n+1) → ℝ := fun i => Fin.snoc (y i) 0
    refine ⟨z, ?_⟩
    have hz (i j : Vertex) : configurationSqDist z i j = configurationSqDist y i j := by
      simp [configurationSqDist, Fin.sum_univ_castSucc, z]
    simp only [metricStress, hz]

end OMA.P_mo_68530

open OMA.P_mo_68530

theorem OMA.solution : type_of% @OMA.S_mo_68530.main := by
  refine ⟨graphOK, spectralOK, stressLt, ⟨x, xStress ▸ stressLt⟩, ?_⟩
  intro n _
  exact monoBest n
