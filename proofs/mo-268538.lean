import OMAStatements.S_mo_268538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268538.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Castelnuovo (-1)-curve criterion from adjunction
    intro pa E2 KE hpa hE2 hadj
    constructor
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  · -- 2. Non-minimal component must appear with positive multiplicity in any effective K
    intro ι S a B i₀ hi₀ hpos hneg _
    by_contra hlt
    have ha0 : a i₀ = 0 := by omega
    have hnn : 0 ≤ ∑ i ∈ S, (a i : ℤ) * B i i₀ := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      by_cases heq : i = i₀
      · subst heq; simp [ha0]
      · exact mul_nonneg (Nat.cast_nonneg _) (hpos i hi i₀ hi₀ heq)
    linarith
  · -- 3. Purely horizontal effective K has non-negative intersection with vertical E
    intro ι S a b hb
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) (hb i hi)
  · -- 4. Blow-up formulas: K'^2 = K^2 - 1, arithmetic genus drop m(m-1)/2
    intro K2 KD D2 m
    refine ⟨by ring, by ring, fun hm ↦ ?_⟩
    by_cases h0 : m = 0
    · subst h0; norm_num
    · have h1 : 1 ≤ m := by omega
      nlinarith
  · -- 5. Zariski's lemma on vertical fibers of an arithmetic surface
    intro ι I m c B hm hsym hnn hfib
    have hexpand :
        ∑ i ∈ I, ∑ j ∈ I, m i * m j * B i j * (c i / m i - c j / m j) ^ 2 =
        -2 * ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j := by
      have hterm : ∀ i ∈ I, ∀ j ∈ I,
          m i * m j * B i j * (c i / m i - c j / m j) ^ 2 =
          (c i ^ 2 / m i) * (m j * B i j) + (c j ^ 2 / m j) * (m i * B i j) -
            2 * (c i * c j * B i j) := by
        intro i hi j hj
        have hmi : m i ≠ 0 := (hm i hi).ne'
        have hmj : m j ≠ 0 := (hm j hj).ne'
        field_simp [hmi, hmj]; ring
      calc ∑ i ∈ I, ∑ j ∈ I, m i * m j * B i j * (c i / m i - c j / m j) ^ 2
          = ∑ i ∈ I, ∑ j ∈ I,
              ((c i ^ 2 / m i) * (m j * B i j) + (c j ^ 2 / m j) * (m i * B i j) -
                2 * (c i * c j * B i j)) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
        _ = (∑ i ∈ I, (c i ^ 2 / m i) * ∑ j ∈ I, m j * B i j) +
            (∑ j ∈ I, (c j ^ 2 / m j) * ∑ i ∈ I, m i * B j i) -
            2 * ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hsym i hi j hj]
        _ = -2 * ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j := by
          have hA : ∑ i ∈ I, (c i ^ 2 / m i) * ∑ j ∈ I, m j * B i j = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by rw [hfib i hi, mul_zero]
          have hB : ∑ j ∈ I, (c j ^ 2 / m j) * ∑ i ∈ I, m i * B j i = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by rw [hfib j hj, mul_zero]
          rw [hA]; ring
    have heq : ∑ i ∈ I, ∑ j ∈ I, c i * c j * B i j =
        -(∑ i ∈ I, ∑ j ∈ I, m i * m j * B i j * (c i / m i - c j / m j) ^ 2) / 2 := by
      linarith
    refine ⟨heq, ?_⟩
    rw [heq]
    have hsum_nn : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, m i * m j * B i j * (c i / m i - c j / m j) ^ 2 := by
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · have := hnn i hi j hj hij
        have hmi := (hm i hi).le
        have hmj := (hm j hj).le
        positivity
    linarith
