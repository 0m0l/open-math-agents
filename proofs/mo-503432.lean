import OMAStatements.S_mo_503432
import Mathlib

namespace OMA_H_O
open OMA.S_mo_503432
open scoped ContDiff ComplexOrder ComplexConjugate

lemma d (A B C : ℝ) : deriv (fun t : ℝ => A + (B * t + C * t ^ 2)) 0 = B := by
  have h1 : HasDerivAt (fun t : ℝ => A + (B * t + C * t ^ 2)) (B * 1 + C * ((2:ℕ) * (0:ℝ) ^ (2-1) )) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_mul B).add ((hasDerivAt_pow 2 (0:ℝ)).const_mul C)).const_add A
  rw [h1.deriv]; simp

noncomputable def phi {n : ℕ} (k : ℕ) (w : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, if i.val < k then 2 * Real.pi * ((w i).re ^ 2 + (w i).im ^ 2) else 0

noncomputable def cc (k q : ℕ) : ℝ := if q < k then 4 * Real.pi else 0

lemma phi_add {n : ℕ} (k : ℕ) (z : Fin n → ℂ) (q : Fin n) (u : ℂ) :
    phi k (z + Pi.single q u) = phi k z +
      cc k q * ((z q).re * u.re + (z q).im * u.im + (u.re ^ 2 + u.im ^ 2) / 2) := by
  have : ∀ i : Fin n, (if i.val < k then 2 * Real.pi * (((z + Pi.single q u : Fin n → ℂ) i).re ^ 2 + ((z + Pi.single q u : Fin n → ℂ) i).im ^ 2) else 0)
     = (if i.val < k then 2 * Real.pi * ((z i).re ^ 2 + (z i).im ^ 2) else 0) +
       (if i = q then cc k q * ((z q).re * u.re + (z q).im * u.im + (u.re ^ 2 + u.im ^ 2) / 2) else 0) := by
    intro i
    by_cases hi : i = q
    · subst hi
      simp only [Pi.add_apply, Pi.single_eq_same, Complex.add_re, Complex.add_im, if_true, cc]
      split_ifs <;> ring
    · simp [hi]
  unfold phi
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
  simp

lemma pRe {n : ℕ} (k : ℕ) (q : Fin n) :
    partialRe (phi k) q = fun z => cc k q * (z q).re := by
  funext z
  have : (fun t : ℝ => phi k (z + Pi.single q (t:ℂ))) =
      fun t : ℝ => phi k z + ((cc k q * (z q).re) * t + (cc k q / 2) * t ^ 2) := by
    funext t; rw [phi_add]; simp; ring
  unfold partialRe
  rw [this, d]

lemma pIm {n : ℕ} (k : ℕ) (q : Fin n) :
    partialIm (phi k) q = fun z => cc k q * (z q).im := by
  funext z
  have : (fun t : ℝ => phi k (z + Pi.single q ((t:ℂ) * Complex.I))) =
      fun t : ℝ => phi k z + ((cc k q * (z q).im) * t + (cc k q / 2) * t ^ 2) := by
    funext t; rw [phi_add]; simp; ring
  unfold partialIm
  rw [this, d]

lemma pp {n : ℕ} (c : ℝ) (p q : Fin n) (z : Fin n → ℂ) :
    partialRe (fun z => c * (z q).re) p z = (if p = q then c else 0) ∧
    partialIm (fun z => c * (z q).im) p z = (if p = q then c else 0) ∧
    partialRe (fun z => c * (z q).im) p z = 0 ∧
    partialIm (fun z => c * (z q).re) p z = 0 := by
  unfold partialRe partialIm
  by_cases h : p = q
  · subst h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [if_pos rfl, ← d (c * (z p).re) c 0]; congr 1; funext t; simp; ring
    · rw [if_pos rfl, ← d (c * (z p).im) c 0]; congr 1; funext t; simp; ring
    · simp
    · simp
  · have h' : q ≠ p := fun e => h e.symm
    simp [h, h']

noncomputable def E {n : ℕ} (k : ℕ) (l z : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i.val < k then 2 * (Real.pi : ℂ) * (conj (l i) * z i + conj (l i) * l i / 2) else 0

lemma E_re {n : ℕ} (k : ℕ) (l z : Fin n → ℂ) :
    phi k (z + l) = phi k z + 2 * (E k l z).re := by
  unfold phi E
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · have : 2 * (Real.pi : ℂ) * (conj (l i) * z i + conj (l i) * l i / 2)
        = ((Real.pi : ℝ) : ℂ) * (2 * (conj (l i) * z i) + conj (l i) * l i) := by ring
    rw [this, Complex.re_ofReal_mul]
    simp
    ring
  · simp

noncomputable def Lb (n k : ℕ) (l : Fin n) : TorusLineBundle n (gaussianLattice n) where
  factor lam z := Complex.exp (Complex.I * ((lam.1 l).re : ℂ) + E k lam.1 z)
  factor_ne_zero _ _ := Complex.exp_ne_zero _
  factor_holomorphic lam := by
    refine Differentiable.cexp (Differentiable.const_add _ ?_)
    unfold E
    refine Differentiable.fun_sum fun i _ => ?_
    split_ifs
    · fun_prop
    · fun_prop
  cocycle lam mu z := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    choose a b h using lam.2
    choose c e h' using mu.2
    refine ⟨∑ i : Fin n, if i.val < k then b i * c i - a i * e i else 0, ?_⟩
    have key : E k (lam + mu).1 z = E k lam.1 (z + mu.1) + E k mu.1 z +
        ((∑ i : Fin n, if i.val < k then b i * c i - a i * e i else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold E
      rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp only [AddSubgroup.coe_add, Pi.add_apply, h, h', map_add, map_mul, Complex.conj_I, map_intCast]
        push_cast
        ring
      · simp
    rw [key]
    simp only [AddSubgroup.coe_add, Pi.add_apply, Complex.add_re, Complex.ofReal_add]
    ring

noncomputable def hm (n k : ℕ) (l : Fin n) : SmoothHermitianMetric (Lb n k l) where
  weight z := Real.exp (-phi k z)
  smooth := by
    refine ContDiff.exp (ContDiff.neg ?_)
    unfold phi
    refine ContDiff.sum fun i _ => ?_
    split_ifs
    · have h1 : ContDiff ℝ ∞ (fun x : Fin n → ℂ => (x i).re) :=
        Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
      have h2 : ContDiff ℝ ∞ (fun x : Fin n → ℂ => (x i).im) :=
        Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
      exact contDiff_const.mul ((h1.pow 2).add (h2.pow 2))
    · exact contDiff_const
  pos _ := Real.exp_pos _
  equivariant lam z := by
    simp only [Lb]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, E_re]
    congr 1
    simp

lemma curv (n k : ℕ) (l : Fin n) (z : Fin n → ℂ) :
    curvatureMatrix (hm n k l) z =
      Matrix.diagonal (fun i : Fin n => ((cc k i / 2 : ℝ) : ℂ)) := by
  have h0 : (fun w => -Real.log ((hm n k l).weight w)) = phi k := by
    funext w; simp [hm]
  ext p q
  unfold curvatureMatrix
  simp only [h0, Matrix.of_apply, pRe, pIm]
  obtain ⟨h1, h2, h3, h4⟩ := pp (cc k q) p q z
  rw [h1, h2, h3, h4]
  by_cases h : p = q
  · subst h; simp; ring
  · simp [h]

lemma nosec (n k : ℕ) (l : Fin n) (hl : l.val = k) (m : ℕ) (hm : 1 ≤ m) (f : (Fin n → ℂ) → ℂ)
    (hf : IsGlobalSection (Lb n k l) m f) (z : Fin n → ℂ) : f z = 0 := by
  obtain ⟨hd, hs⟩ := hf
  have hs' : ∀ (a b : ℤ) (z : Fin n → ℂ), f (z + Pi.single l ((a:ℂ) + b * Complex.I)) =
      (Complex.exp (Complex.I * ((a:ℝ):ℂ))) ^ m * f z := by
    intro a b z
    have hmem : (Pi.single l ((a:ℂ) + b * Complex.I) : Fin n → ℂ) ∈ gaussianLattice n := by
      intro i
      by_cases hi : i = l
      · subst hi; exact ⟨a, b, by simp⟩
      · exact ⟨0, 0, by simp [hi]⟩
    have h := hs ⟨_, hmem⟩ z
    have hE : E k (Pi.single l ((a:ℂ) + b * Complex.I) : Fin n → ℂ) z = 0 := by
      unfold E
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hi
      · have : i ≠ l := by rintro rfl; omega
        simp [this]
      · rfl
    simp only [Lb, hE] at h
    rw [h]; simp
  let g : ℂ → ℂ := fun t => f (z + Pi.single l t)
  have hg : Differentiable ℂ g := by
    refine hd.comp (Differentiable.const_add _ ?_)
    exact (ContinuousLinearMap.single ℂ (fun _ : Fin n => ℂ) l).differentiable
  have hper : ∀ (a b : ℤ) (t : ℂ), g (t + ((a:ℂ) + b * Complex.I)) =
      (Complex.exp (Complex.I * ((a:ℝ):ℂ))) ^ m * g t := by
    intro a b t
    simp only [g]
    rw [Pi.single_add, ← add_assoc, hs']
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hb : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := hper ⌊t.re⌋ ⌊t.im⌋ (t - ((⌊t.re⌋:ℂ) + ⌊t.im⌋ * Complex.I))
    rw [sub_add_cancel] at h1
    rw [h1, norm_mul, norm_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
    apply hC
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (t - ((⌊t.re⌋:ℂ) + ⌊t.im⌋ * Complex.I)).re = Int.fract t.re := by
      rw [← Int.self_sub_floor]; simp
    have e2 : (t - ((⌊t.re⌋:ℂ) + ⌊t.im⌋ * Complex.I)).im = Int.fract t.im := by
      rw [← Int.self_sub_floor]; simp
    rw [e1, e2, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one t.re, Int.fract_lt_one t.im]
  have h1 := hper 1 0 0
  rw [hg.apply_eq_apply_of_bounded hb _ 0] at h1
  have h2 : g 0 = f z := by simp [g]
  rw [h2] at h1
  by_contra hne
  have h3 : (Complex.exp (Complex.I * (((1:ℤ):ℝ):ℂ))) ^ m = 1 :=
    mul_right_cancel₀ hne (by rw [one_mul]; exact h1.symm)
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
  obtain ⟨j, hj⟩ := h3
  have h4 : (m:ℝ) = j * (2 * Real.pi) := by
    have := congrArg Complex.im hj
    simpa using this
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj0 : (j:ℝ) ≠ 0 := by
    intro h; rw [h] at h4; linarith
  apply irrational_pi
  refine ⟨(m:ℚ) / (2 * j), ?_⟩
  push_cast
  rw [h4]; field_simp

lemma cpt (n : ℕ) : CompactSpace ((Fin n → ℂ) ⧸ gaussianLattice n) := by
  have hK : IsCompact (Set.pi Set.univ (fun _ : Fin n => Metric.closedBall (0:ℂ) 2)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h2 := hK.image (f := (QuotientAddGroup.mk : (Fin n → ℂ) → (Fin n → ℂ) ⧸ gaussianLattice n))
    continuous_quotient_mk'
  refine ⟨?_⟩
  convert h2
  symm
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨fun i => t i - ((⌊(t i).re⌋:ℂ) + ⌊(t i).im⌋ * Complex.I), ?_, ?_⟩
  · intro i _
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : (t i - ((⌊(t i).re⌋:ℂ) + ⌊(t i).im⌋ * Complex.I)).re = Int.fract (t i).re := by
      rw [← Int.self_sub_floor]; simp
    have e2 : (t i - ((⌊(t i).re⌋:ℂ) + ⌊(t i).im⌋ * Complex.I)).im = Int.fract (t i).im := by
      rw [← Int.self_sub_floor]; simp
    rw [e1, e2, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)]
    linarith [Int.fract_lt_one (t i).re, Int.fract_lt_one (t i).im]
  · rw [QuotientAddGroup.eq]
    intro i
    exact ⟨⌊(t i).re⌋, ⌊(t i).im⌋, by simp⟩

lemma closedL (n : ℕ) : IsClosed (gaussianLattice n : Set (Fin n → ℂ)) := by
  have hr : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have : (gaussianLattice n : Set (Fin n → ℂ)) =
      ⋂ i : Fin n, ((fun v : Fin n → ℂ => (v i).re) ⁻¹' Set.range ((↑) : ℤ → ℝ)) ∩
        ((fun v : Fin n → ℂ => (v i).im) ⁻¹' Set.range ((↑) : ℤ → ℝ)) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
    constructor
    · intro h i
      obtain ⟨a, b, h⟩ := h i
      exact ⟨⟨a, by simp [h]⟩, ⟨b, by simp [h]⟩⟩
    · intro h i
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h i
      exact ⟨a, b, by apply Complex.ext <;> simp [ha, hb]⟩
  rw [this]
  refine isClosed_iInter fun i => (hr.preimage ?_).inter (hr.preimage ?_)
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

lemma cc_nonneg (k q : ℕ) : 0 ≤ cc k q := by
  unfold cc; split_ifs <;> positivity

lemma eig (n k : ℕ) (hk : k < n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M = Matrix.diagonal (fun i : Fin n => ((cc k i / 2 : ℝ) : ℂ))) :
    ∃ hpsd : M.PosSemidef,
      (Finset.univ.filter (fun i : Fin n => 0 < hpsd.isHermitian.eigenvalues i)).card = k := by
  have hp : M.PosSemidef := by
    rw [hM]
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    have := cc_nonneg k i
    exact Complex.zero_le_real.2 (by linarith)
  refine ⟨hp, ?_⟩
  have h1 := hp.isHermitian.rank_eq_card_non_zero_eigs
  have h2 : M.rank = k := by
    rw [hM, Matrix.rank_diagonal, Fintype.card_subtype]
    have : (Finset.univ.filter (fun i : Fin n => ((cc k i / 2 : ℝ) : ℂ) ≠ 0)) =
        Finset.univ.filter (fun i : Fin n => i < (⟨k, hk⟩ : Fin n)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      unfold cc
      split_ifs with h <;> simp [h, Real.pi_ne_zero]
    rw [this, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [h2, Fintype.card_subtype] at h1
  rw [h1.symm.symm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (hp.eigenvalues_nonneg i) (Ne.symm h)⟩

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_503432.main := by
  intro n k _ hk
  refine ⟨cpt n, ?_, Lb n k ⟨k, hk⟩, hm n k ⟨k, hk⟩, ?_, ?_⟩
  · haveI := closedL n
    infer_instance
  · intro z
    exact eig n k hk _ (curv n k _ z)
  · intro m hm f hf z
    exact nosec n k ⟨k, hk⟩ rfl m hm f hf z
