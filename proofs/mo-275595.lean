import OMAStatements.S_mo_275595
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open OMA.S_mo_275595

namespace OMA.P_mo_275595

lemma mulConjGamma (s : ℂ) :
    Complex.Gamma s * Complex.Gamma ((starRingEnd ℂ) s) = ((‖Complex.Gamma s‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma GammaIt (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 = Real.pi / (t * Real.sinh (Real.pi * t)) := by
  have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero ht
  have hc : (starRingEnd ℂ) ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hne : (starRingEnd ℂ) ((t : ℂ) * Complex.I) ≠ 0 := by
    rw [hc, neg_ne_zero]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hr := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * Complex.I)
  rw [show (1 : ℂ) - t * Complex.I = (starRingEnd ℂ) ((t : ℂ) * Complex.I) + 1 by rw [hc]; ring,
    Complex.Gamma_add_one _ hne, mul_left_comm, mulConjGamma, hc,
    show (Real.pi : ℂ) * ((t : ℂ) * Complex.I) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.sin_mul_I, ← Complex.ofReal_sinh] at hr
  have hs' : ((Real.sinh (Real.pi * t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
  rw [eq_div_iff (mul_ne_zero hs' Complex.I_ne_zero)] at hr
  have E : ((‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) *
      ((t : ℂ) * ((Real.sinh (Real.pi * t) : ℝ) : ℂ)) = (Real.pi : ℂ) := by
    generalize ((‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) = X at hr ⊢
    linear_combination hr + (X * t * (Real.sinh (Real.pi * t) : ℂ)) * Complex.I_sq
  have E' : ‖Complex.Gamma ((t : ℂ) * Complex.I)‖ ^ 2 * (t * Real.sinh (Real.pi * t)) = Real.pi := by
    exact_mod_cast E
  rw [eq_div_iff (mul_ne_zero ht hsh)]; exact E'

lemma GammaHalf (t : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  have hc : (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  have hr := Complex.Gamma_mul_Gamma_one_sub (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  rw [show (1 : ℂ) - (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by rw [hc]; push_cast; ring,
    mulConjGamma,
    show (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.pi * t : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 by push_cast; ring,
    Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh] at hr
  exact_mod_cast hr

lemma imNe (x t : ℝ) (ht : t ≠ 0) (j : ℕ) : ((x : ℂ) + (t : ℂ) * Complex.I) + (j : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

lemma normSqAddNat (s : ℂ) (hs : ∀ j : ℕ, s + j ≠ 0) (n : ℕ) :
    ‖Complex.Gamma (s + n)‖ ^ 2 = ‖Complex.Gamma s‖ ^ 2 * ∏ j ∈ Finset.range n, ‖s + j‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hs n), norm_mul, mul_pow, ih,
      Finset.prod_range_succ]
    ring

lemma normXY (x t : ℝ) : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

lemma lemA (t : ℝ) (ht : t ≠ 0) (k : ℕ) :
    ‖Complex.Gamma ((k : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / (t * Real.sinh (Real.pi * t)) * ∏ j ∈ Finset.range k, (t ^ 2 + (j : ℝ) ^ 2) := by
  have h := normSqAddNat (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (imNe 0 t ht) k
  rw [show ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (k : ℂ) = (k : ℂ) + (t : ℂ) * Complex.I by
    push_cast; ring] at h
  rw [h, show ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I = (t : ℂ) * Complex.I by push_cast; ring,
    GammaIt t ht]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [show (t : ℂ) * Complex.I + (j : ℂ) = ((j : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring,
    normXY]
  ring

lemma lemB (t : ℝ) (ht : t ≠ 0) (k : ℕ) :
    ‖Complex.Gamma ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) *
        ∏ j ∈ Finset.range k, (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) := by
  have h := normSqAddNat (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (imNe _ t ht) k
  rw [show ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (k : ℂ) =
    (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring] at h
  rw [h, GammaHalf]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [show ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (j : ℂ) =
    (((j : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, normXY]
  ring

lemma rhoBProd (m : ℕ) (f : ℝ → ℝ) :
    ∏ i : Fin (m - 1), f (rhoB m i) = ∏ j ∈ Finset.range (m - 1), f ((j : ℝ) + 1 / 2) := by
  show ∏ i : Fin (m - 1), f (((m - 1 - i.1 : ℕ) : ℝ) - 1 / 2) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => f (((m - 1 - j : ℕ) : ℝ) - 1 / 2)) (m - 1),
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  congr 1
  rw [show m - 1 - (m - 1 - 1 - j) = j + 1 by omega]
  push_cast
  ring

lemma rhoBProd' (m : ℕ) (f : ℝ → ℝ) :
    ∏ i : Fin (m - 1), f (1 / 2 + rhoB m i) = ∏ j ∈ Finset.range (m - 1), f ((j : ℝ) + 1) := by
  rw [rhoBProd m (fun x => f (1 / 2 + x))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1; ring

lemma rhoDProd (m : ℕ) (f : ℝ → ℝ) :
    ∏ i : Fin (m - 1), f (rhoD m i) = ∏ j ∈ Finset.range (m - 1), f (j : ℝ) := by
  show ∏ i : Fin (m - 1), f ((m - 2 - i.1 : ℕ) : ℝ) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => f ((m - 2 - j : ℕ) : ℝ)) (m - 1),
    ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  congr 3
  omega

lemma rhoBpos (m : ℕ) (i : Fin (m - 1)) : 1 / 2 ≤ rhoB m i := by
  have := i.2
  have h : (1 : ℝ) ≤ ((m - 1 - i.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1 - i.1)
  unfold rhoB; linarith

lemma rhoBlt (m : ℕ) (i j : Fin (m - 1)) (h : i < j) : rhoB m j < rhoB m i := by
  have := j.2
  have hij : i.1 < j.1 := h
  have h : ((m - 1 - j.1 : ℕ) : ℝ) < ((m - 1 - i.1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - 1 - j.1 < m - 1 - i.1)
  unfold rhoB; linarith

lemma rhoDnn (m : ℕ) (i : Fin (m - 1)) : 0 ≤ rhoD m i := by
  unfold rhoD; positivity

lemma rhoDlt (m : ℕ) (i j : Fin (m - 1)) (h : i < j) : rhoD m j < rhoD m i := by
  have := j.2
  have hij : i.1 < j.1 := h
  unfold rhoD
  exact_mod_cast (by omega : m - 2 - j.1 < m - 2 - i.1)

lemma weylB0 (m : ℕ) : weylDimB m (fun _ => 0) = 1 := by
  unfold weylDimB
  rw [Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
  · intro i _
    refine Finset.prod_eq_one (fun j hj => ?_)
    rw [Finset.mem_filter] at hj
    have h1 := rhoBlt m i j hj.2
    have h2 := rhoBpos m j
    simp only [zero_add]
    apply div_self
    nlinarith
  · intro i _
    have := rhoBpos m i
    simp only [zero_add]
    apply div_self
    linarith

lemma weylD0 (m : ℕ) : weylDimD m (fun _ => 0) = 1 := by
  unfold weylDimD
  refine Finset.prod_eq_one (fun i _ => Finset.prod_eq_one (fun j hj => ?_))
  rw [Finset.mem_filter] at hj
  have h1 := rhoDlt m i j hj.2
  have h2 := rhoDnn m j
  simp only [zero_add]
  apply div_self
  nlinarith

lemma tanhPos (x : ℝ) (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

lemma weylBpos (m : ℕ) (a : Fin (m - 1) → ℝ) (ha : IsDominantB m a) : 0 < weylDimB m a := by
  unfold weylDimB
  apply mul_pos
  · apply Finset.prod_pos; intro i _
    have := rhoBpos m i; have := ha.1 i
    apply div_pos <;> linarith
  · apply Finset.prod_pos; intro i _
    apply Finset.prod_pos; intro j hj
    rw [Finset.mem_filter] at hj
    have h1 := rhoBlt m i j hj.2; have h2 := rhoBpos m j
    have h3 := ha.2 i j hj.2; have h4 := ha.1 j
    have hxy : a j + rhoB m j < a i + rhoB m i := by linarith
    have hy : 0 < a j + rhoB m j := by linarith
    apply div_pos
    · nlinarith
    · nlinarith

lemma weylDpos (m : ℕ) (a : Fin (m - 1) → ℝ) (ha : IsDominantD m a) : 0 < weylDimD m a := by
  unfold weylDimD
  apply Finset.prod_pos; intro i _
  apply Finset.prod_pos; intro j hj
  rw [Finset.mem_filter] at hj
  have h1 := rhoDlt m i j hj.2; have h2 := rhoDnn m j
  have h3 := abs_le.mp (ha i j hj.2)
  apply div_pos
  · exact sub_pos.mpr (sq_lt_sq' (by linarith) (by linarith))
  · exact sub_pos.mpr (sq_lt_sq' (by linarith) (by linarith))

lemma piG (n : ℕ) (c : ℝ) (hc : Real.Gamma ((n : ℝ) + 1 / 2) = c * √Real.pi) :
    Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) = c * Real.pi ^ (n + 1) := by
  rw [hc, Real.rpow_add Real.pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  linear_combination (c * Real.pi ^ n) * Real.mul_self_sqrt Real.pi_pos.le

lemma G1 : Real.Gamma (((1 : ℕ) : ℝ) + 1 / 2) = 1 / 2 * √Real.pi := by
  rw [show ((1 : ℕ) : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]

lemma G2 : Real.Gamma (((2 : ℕ) : ℝ) + 1 / 2) = 3 / 4 * √Real.pi := by
  rw [show ((2 : ℕ) : ℝ) + 1 / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

lemma G3 : Real.Gamma (((3 : ℕ) : ℝ) + 1 / 2) = 15 / 8 * √Real.pi := by
  rw [show ((3 : ℕ) : ℝ) + 1 / 2 = ((1 / 2 + 1) + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

end OMA.P_mo_275595

open OMA.P_mo_275595

theorem OMA.solution : type_of% @OMA.S_mo_275595.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m t hm ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero ht
    have hch := Real.cosh_pos (Real.pi * t)
    have hpi := Real.pi_pos
    simp only [Nat.add_sub_cancel]
    rw [show ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
      lemA t ht, lemA t ht, lemB t ht, GammaIt t ht, GammaHalf, Finset.prod_range_succ',
      Real.tanh_eq_sinh_div_cosh]
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · generalize (∏ x ∈ Finset.range k, (t ^ 2 + ((x : ℝ) + 1 / 2) ^ 2)) = P
      field_simp
    · generalize (∏ x ∈ Finset.range k, (t ^ 2 + ((x : ℝ) + 1) ^ 2)) = P
      field_simp
      ring
  · intro m t hm ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsh : Real.sinh (Real.pi * t) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero ht
    have hch := Real.cosh_pos (Real.pi * t)
    have hpi := Real.pi_pos
    have hG : 0 < Real.Gamma ((k + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have hG' : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) - 1 / 2) :=
      Real.Gamma_pos_of_pos (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hR : 0 < Real.pi ^ (((k + 1 : ℕ) : ℝ) - 1 / 2) := Real.rpow_pos_of_pos hpi _
    refine ⟨?_, ?_, ?_⟩
    · simp only [plancherelEven, Bool.false_eq_true, if_false, weylB0, zero_add]
      have hp := rhoBProd (k + 1) (fun x => t ^ 2 + x ^ 2)
      rw [hp, show ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
        lemB t ht, GammaIt t ht, Nat.add_sub_cancel, Real.tanh_eq_sinh_div_cosh]
      generalize (∏ x ∈ Finset.range k, (t ^ 2 + ((x : ℝ) + 1 / 2) ^ 2)) = P
      field_simp
    · simp only [plancherelEven, if_true]
      have hp := rhoBProd' (k + 1) (fun x => t ^ 2 + x ^ 2)
      simp only [Nat.add_sub_cancel] at hp
      rw [hp, lemA t ht, GammaHalf, Finset.prod_range_succ',
        Real.tanh_eq_sinh_div_cosh]
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · simp only [plancherelOdd, weylD0, zero_add]
      have hp := rhoDProd (k + 1) (fun x => t ^ 2 + x ^ 2)
      rw [hp, Nat.add_sub_cancel, lemA t ht, GammaIt t ht]
      field_simp
  · refine ⟨weylBpos, weylDpos, ?_, ?_, ?_, ?_, ?_⟩
    · intro m b a t hm ha ht
      unfold plancherelEven
      have hth := tanhPos (Real.pi * t) (mul_pos Real.pi_pos ht)
      have hW := weylBpos m a ha
      have hG : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast hm)
      apply mul_pos (mul_pos ?_ ?_) ?_
      · split_ifs
        · exact inv_pos.mpr hth
        · exact hth
      · exact div_pos (mul_pos ht hW) (mul_pos (pow_pos Real.pi_pos _) hG)
      · exact Finset.prod_pos (fun i _ => by positivity)
    · intro m b a t
      unfold plancherelEven
      cases b <;> simp only [mul_neg, Real.tanh_neg, neg_sq, inv_neg, Bool.false_eq_true,
        if_false, if_true] <;> ring
    · intro m a t hm ha ht
      unfold plancherelOdd
      have hW := weylDpos m a ha
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hG : 0 < Real.Gamma ((m : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      apply mul_pos
      · exact div_pos hW (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) hG)
      · exact Finset.prod_pos (fun i _ => by positivity)
    · intro m a t
      unfold plancherelOdd
      simp only [neg_sq]
    · intro m a t a'
      have hsq : ∀ i, (a' i + rhoD m i) ^ 2 = (a i + rhoD m i) ^ 2 := by
        intro i
        simp only [a']
        split_ifs with h
        · have : rhoD m i = 0 := by
            unfold rhoD; rw [show m - 2 - i.1 = 0 by omega]; simp
          rw [this]; ring
        · rfl
      constructor
      · unfold weylDimD; simp only [hsq]
      · unfold plancherelOdd weylDimD; simp only [hsq]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a t
      simp [plancherelEven, weylDimB]
      constructor <;> ring
    · intro a t
      unfold plancherelOdd weylDimD
      rw [show ((2 : ℕ) : ℝ) - 1 / 2 = ((1 : ℕ) : ℝ) + 1 / 2 by norm_num, piG 1 _ G1]
      simp only [Finset.prod_filter]
      simp [rhoD]
      field_simp
      try simp
      try ring
    · intro a t
      unfold plancherelOdd weylDimD
      rw [show ((3 : ℕ) : ℝ) - 1 / 2 = ((2 : ℕ) : ℝ) + 1 / 2 by norm_num, piG 2 _ G2]
      simp [Finset.prod_filter, rhoD, Fin.prod_univ_two]
      field_simp
    · intro a t
      unfold plancherelOdd weylDimD
      rw [show ((4 : ℕ) : ℝ) - 1 / 2 = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, piG 3 _ G3]
      simp [Finset.prod_filter, rhoD, Fin.prod_univ_three]
      field_simp
      ring
