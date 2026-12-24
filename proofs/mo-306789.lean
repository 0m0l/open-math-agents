import OMAStatements.S_mo_306789
import Mathlib

namespace OMA.P_mo_306789
open MeasureTheory ProbabilityTheory

theorem hoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hind : iIndepFun Z P) (c : NNReal)
    (hc : ∀ i, HasSubgaussianMGF (Z i) c P) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i, Z i ω} ≤ Real.exp (-t ^ 2 / (2 * ((n : ℝ) * c))) := by
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := Finset.univ) (c := fun _ => c)
    (fun i _ => hc i) ht
  simpa using this

end OMA.P_mo_306789

open MeasureTheory ProbabilityTheory OMA.S_mo_306789 OMA.P_mo_306789 in
theorem OMA.solution : type_of% @OMA.S_mo_306789.main := by
  intro d a b
  set lo : ℝ := min a b - 1 with hlo
  set hi : ℝ := max a b + 1 with hhi
  have hw : 2 ≤ hi - lo := by
    have := min_le_max (a := a) (b := b)
    simp only [hlo, hhi]; linarith
  set cN : NNReal := (‖hi - lo‖₊ / 2) ^ 2 with hcN
  have hcNR : (cN : ℝ) = ((hi - lo) / 2) ^ 2 := by
    rw [hcN]; push_cast; rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hcpos : 0 < (cN : ℝ) := by
    rw [hcNR]; have : 0 < (hi - lo) / 2 := by linarith
    positivity
  refine ⟨2 * d, 1 / (2 * ((d : ℝ) + 1) ^ 2 * cN), by positivity, ?_⟩
  intro Ω _ P _ X hX n hn x hind hid ε hε
  set m : Fin d → ℝ := fun j => ∫ ω', X ω' j ∂P with hm
  set t : ℝ := n * ε / (d + 1) with ht
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have htpos : 0 ≤ t := by positivity
  set B : ℝ := Real.exp (-(1 / (2 * ((d : ℝ) + 1) ^ 2 * cN) * n * ε ^ 2)) with hB
  have hexp : Real.exp (-t ^ 2 / (2 * ((n : ℝ) * cN))) = B := by
    rw [hB]; congr 1; rw [ht]; field_simp
  have hmeas : ∀ i j, AEMeasurable (fun ω => x i ω j) P := fun i j =>
    (measurable_pi_apply j).comp_aemeasurable (hid i).aemeasurable_fst
  have hint : ∀ i j, ∫ ω, x i ω j ∂P = m j := fun i j =>
    ((hid i).comp (measurable_pi_apply j)).integral_eq
  have hbd : ∀ i j, ∀ᵐ ω ∂P, x i ω j ∈ Set.Icc lo hi := by
    intro i j
    have h1 : ∀ᵐ ω ∂P, X ω ∈ Set.univ.pi (fun _ : Fin d => Set.Icc lo hi) := by
      filter_upwards [hX] with ω hω
      rw [Set.mem_univ_pi]
      intro j'
      have := hω j'
      exact ⟨by linarith [this.1, min_le_left a b], by linarith [this.2, le_max_right a b]⟩
    have h2 := (hid i).symm.ae_mem_snd (MeasurableSet.univ_pi (fun _ => measurableSet_Icc)) h1
    filter_upwards [h2] with ω hω
    exact (Set.mem_univ_pi.mp hω) j
  have hsub : ∀ i j, HasSubgaussianMGF (fun ω => x i ω j - m j) cN P := by
    intro i j
    have h := hasSubgaussianMGF_of_mem_Icc (X := fun ω => x i ω j) (hmeas i j) (hbd i j)
    rw [hint i j] at h
    exact h
  have hindj : ∀ j, iIndepFun (fun i ω => x i ω j - m j) P := fun j =>
    hind.comp (fun _ v => v j - m j) (fun _ => (measurable_pi_apply j).sub_const _)
  have hindj' : ∀ j, iIndepFun (fun i ω => -(x i ω j - m j)) P := fun j =>
    hind.comp (fun _ v => -(v j - m j)) (fun _ => ((measurable_pi_apply j).sub_const _).neg)
  have bound1 : ∀ j, P.real {ω | t ≤ ∑ i, (x i ω j - m j)} ≤ B := fun j => by
    rw [← hexp]; exact hoeff (fun i ω => x i ω j - m j) (hindj j) cN (fun i => hsub i j) t htpos
  have bound2 : ∀ j, P.real {ω | t ≤ ∑ i, -(x i ω j - m j)} ≤ B := fun j => by
    rw [← hexp]
    exact hoeff (fun i ω => -(x i ω j - m j)) (hindj' j) cN (fun i => (hsub i j).neg) t htpos
  have hincl : {ω | ε ≤ l1norm (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - m j)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin d)),
        ({ω | t ≤ ∑ i, (x i ω j - m j)} ∪ {ω | t ≤ ∑ i, -(x i ω j - m j)}) := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq, Finset.mem_univ,
      exists_true_left, not_exists, not_or, not_le] at hcon
    have hlt : ∀ j, |(1 / (n : ℝ)) * ∑ i, x i ω j - m j| ≤ ε / (d + 1) := by
      intro j
      obtain ⟨h1, h2⟩ := hcon j
      rw [Finset.sum_neg_distrib] at h2
      set S := ∑ i, (x i ω j - m j) with hS
      have e : (1 / (n : ℝ)) * ∑ i, x i ω j - m j = S / n := by
        rw [hS, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [e, abs_le]
      have e2 : t = ε / (d + 1) * n := by rw [ht]; ring
      rw [e2] at h1 h2
      constructor
      · rw [le_div_iff₀ hnpos]; linarith
      · rw [div_le_iff₀ hnpos]; linarith
    unfold l1norm at hω
    have hsum : ∑ j, |(1 / (n : ℝ)) * ∑ i, x i ω j - m j| ≤ ∑ _j : Fin d, ε / (d + 1) :=
      Finset.sum_le_sum (fun j _ => hlt j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd : (d : ℝ) * (ε / (d + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  calc P.real {ω | ε ≤ l1norm (fun j => (1 / (n : ℝ)) * ∑ i, x i ω j - m j)}
      ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin d)),
          ({ω | t ≤ ∑ i, (x i ω j - m j)} ∪ {ω | t ≤ ∑ i, -(x i ω j - m j)})) :=
        measureReal_mono hincl (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)),
          P.real ({ω | t ≤ ∑ i, (x i ω j - m j)} ∪ {ω | t ≤ ∑ i, -(x i ω j - m j)}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin d)), (B + B) :=
        Finset.sum_le_sum (fun j _ =>
          (measureReal_union_le _ _).trans (add_le_add (bound1 j) (bound2 j)))
    _ = 2 * d * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
