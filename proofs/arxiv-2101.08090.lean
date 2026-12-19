import OMAStatements.S_arxiv_2101_08090
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := by
  intro n N hsymm _ _ _ hdiv K hK i
  obtain ⟨w, hw⟩ := hdiv (Pi.single i (1 : ℤ))
  have hN_symm : ∀ j k, N k j = N j k := fun j k => by
    have h := congr_fun (congr_fun hsymm k) j
    simpa [Matrix.transpose_apply] using h.symm
  have hw_dot : w ⬝ᵥ (N *ᵥ w) = 2 * w i := by
    rw [hw]
    simp [dotProduct, Pi.single_apply, mul_comm]
  let f : Fin n → Fin n → ℤ := fun j k => w j * N j k * w k
  have hf_symm : ∀ j k, f k j = f j k := fun j k => by
    dsimp [f]
    rw [hN_symm j k]
    ring
  have hf_split : ∀ j k : Fin n,
      f j k = (if j = k then f j j else 0) + (if j < k then f j k else 0) +
        (if k < j then f j k else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | rfl | h
    · simp [ne_of_lt h, h, not_lt_of_gt h]
    · simp
    · simp [ne_of_gt h, h, not_lt_of_gt h]
  have hsum_f : (∑ j : Fin n, ∑ k : Fin n, f j k) =
      (∑ j : Fin n, f j j) + 2 * (∑ j : Fin n, ∑ k : Fin n, if j < k then f j k else 0) := by
    have h1 : (∑ j : Fin n, ∑ k : Fin n, f j k) =
        (∑ j : Fin n, ∑ k : Fin n, if j = k then f j j else 0) +
        (∑ j : Fin n, ∑ k : Fin n, if j < k then f j k else 0) +
        (∑ j : Fin n, ∑ k : Fin n, if k < j then f j k else 0) := by
      have h0 : (∑ j : Fin n, ∑ k : Fin n, f j k) =
          ∑ j : Fin n, ∑ k : Fin n,
            ((if j = k then f j j else 0) + (if j < k then f j k else 0) +
              (if k < j then f j k else 0)) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hf_split j k
      rw [h0]
      simp only [Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin n, ∑ k : Fin n, if j = k then f j j else 0) = ∑ j : Fin n, f j j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have hoff : (∑ j : Fin n, ∑ k : Fin n, if k < j then f j k else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if j < k then f j k else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hf_symm j k]
    rw [h1, hdiag, hoff]
    ring
  have hdot_eq : w ⬝ᵥ (N *ᵥ w) = ∑ j : Fin n, ∑ k : Fin n, f j k := by
    simp [dotProduct, Matrix.mulVec, f, Finset.mul_sum, mul_assoc]
  have heven_diag : Even (∑ j : Fin n, N j j * w j) := by
    have heven_diff : Even (∑ j : Fin n, (f j j - N j j * w j)) := by
      refine Finset.sum_induction _ (fun x => Even x) (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ ?_
      intro j _
      have hsq : Even (w j * w j - w j) := by
        rcases Int.even_or_odd (w j) with ⟨m, hm⟩ | ⟨m, hm⟩
        · refine ⟨m * (2 * m - 1), ?_⟩
          rw [hm]
          ring
        · refine ⟨(2 * m + 1) * m, ?_⟩
          rw [hm]
          ring
      rcases hsq with ⟨m, hm⟩
      refine ⟨N j j * m, ?_⟩
      have hdiff : f j j - N j j * w j = N j j * (w j * w j - w j) := by
        dsimp [f]
        ring
      rw [hdiff, hm]
      ring
    have heven_f : Even (∑ j : Fin n, f j j) := by
      have hsum_even : Even (w ⬝ᵥ (N *ᵥ w)) := ⟨w i, by rw [hw_dot]; ring⟩
      rw [hdot_eq, hsum_f] at hsum_even
      rcases hsum_even with ⟨a, ha⟩
      refine ⟨a - (∑ j : Fin n, ∑ k : Fin n, if j < k then f j k else 0), ?_⟩
      linarith
    rcases heven_f with ⟨a, ha⟩
    rcases heven_diff with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    have hsub : (∑ j : Fin n, f j j) - (∑ j : Fin n, (f j j - N j j * w j)) =
        ∑ j : Fin n, N j j * w j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have heven_u : Even (∑ j : Fin n, w j * (-N j j - 2)) := by
    rcases heven_diag with ⟨a, ha⟩
    refine ⟨-a - ∑ j : Fin n, w j, ?_⟩
    have hid : (∑ j : Fin n, w j * (-N j j - 2)) =
        -(∑ j : Fin n, N j j * w j) - 2 * ∑ j : Fin n, w j := by
      have h1 : ∀ j : Fin n, w j * (-N j j - 2) = -(N j j * w j) - 2 * w j := fun j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hid, ha]
    ring
  rcases heven_u with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hQ_lhs : (∑ j : Fin n, K j * ((N *ᵥ w) j : ℚ)) = 2 * K i := by
    have h1 : ∀ j : Fin n, K j * ((N *ᵥ w) j : ℚ) = if j = i then 2 * K i else 0 := by
      intro j
      have hj := congr_fun hw j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hj
      rw [hj]
      split_ifs with hji
      · subst hji; norm_num; ring
      · norm_num
    simp_rw [h1]
    simp
  have hQ_rhs : (∑ j : Fin n, K j * ((N *ᵥ w) j : ℚ)) =
      ((∑ j : Fin n, w j * (-N j j - 2) : ℤ) : ℚ) := by
    have h1 : (∑ j : Fin n, K j * ((N *ᵥ w) j : ℚ)) =
        ∑ j : Fin n, K j * (∑ k : Fin n, (N j k : ℚ) * (w k : ℚ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mulVec, dotProduct]
    have h2 : (∑ j : Fin n, K j * (∑ k : Fin n, (N j k : ℚ) * (w k : ℚ))) =
        ∑ k : Fin n, (w k : ℚ) * (∑ j : Fin n, (N k j : ℚ) * K j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hN_symm j k]
      ring
    have h3 : ∀ k : Fin n, (∑ j : Fin n, (N k j : ℚ) * K j) = ((-N k k - 2 : ℤ) : ℚ) := by
      intro k
      have hk := congr_fun hK k
      simpa [Matrix.mulVec, dotProduct] using hk
    rw [h1, h2]
    simp_rw [h3]
    push_cast
    rfl
  have h2K : (2 : ℚ) * K i = (2 : ℚ) * (z : ℚ) := by
    rw [← hQ_lhs, hQ_rhs, hz]
    push_cast
    ring
  linarith
