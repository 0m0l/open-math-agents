import OMAStatements.S_mo_385777

open Matrix MeasureTheory Filter Set
noncomputable section
open OMA.S_mo_385777
section
lemma gramPSD {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : (X * Xᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

set_option maxHeartbeats 800000 in
lemma detVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (t : ℝ) (ht : 0 < t) (e : Fin n → ℝ) :
    let z := (G * (G + t • 1)⁻¹) *ᵥ e
    z ⬝ᵥ z ≤ e ⬝ᵥ e ∧ ∀ a : ℝ, 2*a*(e ⬝ᵥ (G *ᵥ e)) -
      a^2*((G *ᵥ e) ⬝ᵥ (G *ᵥ e) + t * (e ⬝ᵥ (G *ᵥ e))) ≤ e ⬝ᵥ z := by
  let M := G + t • (1 : Matrix (Fin n) (Fin n) ℝ)
  let r := M⁻¹ *ᵥ e
  let z := G *ᵥ r
  have hp : M.PosDef := Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul ht)
  have hr : M *ᵥ r = e := by
    dsimp only [r]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (M.isUnit_iff_isUnit_det.mp hp.isUnit),
      one_mulVec]
  have hres : z + t • r = e := by
    simpa only [M, add_mulVec, smul_mulVec, one_mulVec] using hr
  have nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have psd (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ (G *ᵥ v) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg v
  dsimp only
  rw [← mulVec_mulVec]
  change z ⬝ᵥ z ≤ e ⬝ᵥ e ∧ ∀ a : ℝ, 2*a*(e ⬝ᵥ (G *ᵥ e)) -
      a^2*((G *ᵥ e) ⬝ᵥ (G *ᵥ e) + t * (e ⬝ᵥ (G *ᵥ e))) ≤ e ⬝ᵥ z
  constructor
  · have hn : 0 ≤ t * (r ⬝ᵥ z) := mul_nonneg ht.le (psd r)
    have hz : e ⬝ᵥ z = z ⬝ᵥ z + t * (r ⬝ᵥ z) := by
      rw [← hres, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hn' := nonneg (e - z)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm z e] at hn'
    linarith only [hn, hz, hn']
  · intro a
    have hsym : Gᵀ = G := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
    have hs : r ⬝ᵥ (G *ᵥ e) = e ⬝ᵥ z := by
      simpa only [hsym] using Matrix.dotProduct_transpose_mulVec G r e
    have hb : z ⬝ᵥ (G *ᵥ e) + t * (e ⬝ᵥ z) = e ⬝ᵥ (G *ᵥ e) := by
      have h := congrArg (fun u => u ⬝ᵥ (G *ᵥ e)) hres
      simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, hs] using h
    have he : 0 ≤ (M *ᵥ (r - a • e)) ⬝ᵥ (G *ᵥ (r - a • e)) := by
      let v := r - a • e
      change 0 ≤ (M *ᵥ v) ⬝ᵥ (G *ᵥ v)
      rw [show M = G + t • 1 from rfl, add_mulVec, smul_mulVec, one_mulVec,
        add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact add_nonneg (nonneg _) (mul_nonneg ht.le (psd _))
    rw [mulVec_sub, hr, mulVec_smul, mulVec_sub, mulVec_smul,
      show M *ᵥ e = G *ᵥ e + t • e by rw [show M = G + t • 1 from rfl,
        add_mulVec, smul_mulVec, one_mulVec]] at he
    change 0 ≤ (e - a • (G *ᵥ e + t • e)) ⬝ᵥ (z - a • (G *ᵥ e)) at he
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (G *ᵥ e) z] at he
    linarith only [he, congrArg (fun b : ℝ => a * b) hb]

set_option maxHeartbeats 800000 in
lemma detBounds {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (t : ℝ) (ht : 0 < t) :
    let G := X * Xᵀ
    let S := G * (G + t • 1)⁻¹
    (∑ i, ∑ j, (S i j)^2) ≤ (n : ℝ) ∧ ∀ a : ℝ, 2*a*G.trace -
      a^2*((∑ i, ∑ j, (G i j)^2) + t * G.trace) ≤ S.trace := by
  intro G S
  have h (i : Fin n) : (∑ j, (S j i)^2) ≤ (1 : ℝ) ∧ ∀ a : ℝ, 2*a*G i i -
      a^2*((∑ j, (G j i)^2) + t * G i i) ≤ S i i := by
    have hv := detVec G (gramPSD X) t ht (Pi.single i 1)
    simp only [mulVec_single_one, single_one_dotProduct, Pi.single_eq_same,
      Matrix.col_apply] at hv
    simpa only [sq, dotProduct, Matrix.col_apply, S] using hv
  constructor
  · rw [Finset.sum_comm]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · intro a
    rw [Finset.sum_comm]
    simpa only [Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2 a)
end

section SignMoments

variable {n : ℕ}

private lemma signPairSelf (y : Fin n → Bool) (i : Fin n) :
    signs y i * signs y i = 1 := by
  unfold signs
  cases y i <;> simp

private lemma signOdd (i j k l : Fin n) (hj : j ≠ i) (hk : k ≠ i) (hl : l ≠ i) :
    (∑ y : Fin n → Bool, (signs y i * signs y j) * (signs y k * signs y l)) = 0 := by
  let flip : (Fin n → Bool) → Fin n → Bool :=
    fun y a => if a = i then !(y a) else y a
  have hi : Function.Involutive flip := by
    intro y
    funext a
    by_cases h : a = i <;> simp [flip, h]
  let f := fun y : Fin n → Bool => (signs y i * signs y j) * (signs y k * signs y l)
  have he : (∑ y, f y) = ∑ y, -f y := by
    refine Fintype.sum_bijective flip hi.bijective f (fun y => -f y) ?_
    intro y
    have hn : signs (flip y) i = -signs y i := by
      cases h : y i <;> simp [signs, flip, h]
    have hfix : ∀ a, a ≠ i → signs (flip y) a = signs y a := by
      intro a ha
      simp [signs, flip, ha]
    simp only [f, hn, hfix j hj, hfix k hk, hfix l hl, neg_mul, neg_neg]
  rw [Finset.sum_neg_distrib] at he
  change (∑ y, f y) = 0
  linarith

private lemma signFourth (i j k l : Fin n) (hij : i ≠ j) :
    (∑ y : Fin n → Bool, (signs y i * signs y j) * (signs y k * signs y l)) =
    (if k = i then if l = j then (Fintype.card (Fin n → Bool) : ℝ) else 0 else 0) +
    (if k = j then if l = i then (Fintype.card (Fin n → Bool) : ℝ) else 0 else 0) := by
  have hj : k ≠ j → l ≠ j →
      (∑ y : Fin n → Bool, (signs y i * signs y j) * (signs y k * signs y l)) = 0 := by
    intro hk hl
    simpa only [fun y : Fin n → Bool => mul_comm (signs y j) (signs y i)] using signOdd j i k l hij hk hl
  have hs : ∀ y : Fin n → Bool, (signs y i * signs y j) * (signs y i * signs y j) = 1 := by
    intro y
    rw [mul_mul_mul_comm, signPairSelf, signPairSelf, one_mul]
  by_cases hki : k = i
  · by_cases hlj : l = j
    · subst k
      subst l
      simp [hs, hij]
    · rw [hj (by rw [hki]; exact hij) hlj]
      simp [hki, hij, hlj]
  by_cases hli : l = i
  · by_cases hkj : k = j
    · subst k
      subst l
      simp only [fun y : Fin n → Bool => mul_comm (signs y j) (signs y i), hs]
      simp [hij.symm]
    · rw [hj hkj (by rw [hli]; exact hij)]
      simp [hki, hkj]
  rw [signOdd i j k l hij.symm hki hli]
  simp [hki, hli]

private def signOff (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :=
  if i = j then 0 else A i j

private lemma signExpand (A : Matrix (Fin n) (Fin n) ℝ) (F : (Fin n → Bool) → ℝ) :
    (∑ y, F y * (signs y ⬝ᵥ (A *ᵥ signs y) - A.trace)) =
      ∑ i, ∑ j, signOff A i j * ∑ y, F y * (signs y i * signs y j) := by
  have h (y : Fin n → Bool) : signs y ⬝ᵥ (A *ᵥ signs y) - A.trace =
      ∑ i, ∑ j, signOff A i j * (signs y i * signs y j) := by
    simp only [dotProduct, mulVec, trace, diag_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have he : A i i = ∑ j, if i = j then A i j else 0 := by simp
    rw [he, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst j
      simp only [signOff, if_true, zero_mul]
      rw [mul_left_comm, signPairSelf, mul_one, sub_self]
    · simp only [signOff, if_neg hij, sub_zero]
      ring
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  ring

set_option maxHeartbeats 800000 in
lemma signVar (A : Matrix (Fin n) (Fin n) ℝ) :
    (∑ y : Fin n → Bool, (signs y ⬝ᵥ (A *ᵥ signs y) - A.trace)^2) ≤
      (Fintype.card (Fin n → Bool) : ℝ) * (2 * ∑ i, ∑ j, (A i j)^2) := by
  let N : ℝ := Fintype.card (Fin n → Bool)
  have hN : 0 ≤ N := by unfold N; positivity
  let q := fun y => signs y ⬝ᵥ (A *ᵥ signs y) - A.trace
  have H (i j : Fin n) (hij : i ≠ j) :
      (∑ y, q y * (signs y i * signs y j)) = A i j * N + A j i * N := by
    simp_rw [fun y => mul_comm (q y) (signs y i * signs y j)]
    unfold q
    rw [signExpand A (fun y => signs y i * signs y j)]
    simp_rw [fun k l => signFourth i j k l hij, mul_add, Finset.sum_add_distrib]
    simp [mul_ite, signOff, hij, hij.symm, N]
  have hsum : (∑ i, ∑ j, N * (3 / 2 * (A i j)^2 + 1 / 2 * (A j i)^2)) =
      N * (2 * ∑ i, ∑ j, (A i j)^2) := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (A j i)^2)]
    ring
  change (∑ y, q y ^ 2) ≤ N * (2 * ∑ i, ∑ j, (A i j)^2)
  rw [← hsum]
  conv_lhs => arg 2; ext y; rw [sq]
  change (∑ y, q y * (signs y ⬝ᵥ (A *ᵥ signs y) - A.trace)) ≤ _
  rw [signExpand A q]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [signOff, if_true, zero_mul]
    positivity
  rw [H i j hij]
  simp only [signOff, if_neg hij]
  -- Use the transpose term from the opposite ordered pair as well.
  nlinarith [mul_nonneg hN (sq_nonneg (A i j - A j i))]

end SignMoments
section GramVariance

variable {n d : ℕ}

private lemma rowDotSqBound (u v : Row d) : (u.val ⬝ᵥ v.val)^2 ≤ 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u.val v.val
  simp only [sq] at h
  change (u.val ⬝ᵥ v.val) * (u.val ⬝ᵥ v.val) ≤ (u.val ⬝ᵥ u.val) * (v.val ⬝ᵥ v.val) at h
  rw [u.property, v.property, one_mul] at h
  exact (sq _).trans_le h

private def cGram (p : Fin n × Fin n) (x : Fin n → Row d) : ℝ :=
  ((x p.1).val ⬝ᵥ (x p.2).val)^2 - 1 / (d : ℝ) -
    if p.1 = p.2 then (1 - 1 / (d : ℝ)) else 0

private lemma cGram_diag (i : Fin n) (x : Fin n → Row d) : cGram (i,i) x = 0 := by
  simp [cGram, (x i).property]

private lemma cGram_swap (p : Fin n × Fin n) (x : Fin n → Row d) :
    cGram p.swap x = cGram p x := by
  simp only [cGram, Prod.fst_swap, Prod.snd_swap]
  rw [dotProduct_comm]
  by_cases h : p.1 = p.2
  · simp [h]
  · simp [h, Ne.symm h]

private lemma cGram_meas (p : Fin n × Fin n) : Measurable (cGram (d := d) p) := by
  have hm (i : Fin n) (k : Fin d) : Measurable (fun x : Fin n → Row d => (x i).val k) :=
    (measurable_pi_apply k).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  unfold cGram dotProduct
  refine Measurable.sub (Measurable.sub ?_ measurable_const) measurable_const
  exact (Finset.measurable_fun_sum _ (fun k _ => (hm p.1 k).mul (hm p.2 k))).pow_const _

private lemma cGram_bound (p : Fin n × Fin n) (x : Fin n → Row d) :
    ‖cGram p x‖ ≤ 1 + 1 / (d : ℝ) := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    rw [cGram_diag, norm_zero]
    positivity
  simp only [cGram, h, if_false, sub_zero, Real.norm_eq_abs]
  have hp : 0 ≤ 1 / (d : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [sq_nonneg ((x i).val ⬝ᵥ (x j).val)],
    by linarith [rowDotSqBound (x i) (x j)]⟩

variable (μ : Measure (Row d)) [IsProbabilityMeasure μ]

private lemma cGram_int (p : Fin n × Fin n) :
    Integrable (cGram p) (Measure.pi fun _ => μ) :=
  Integrable.of_bound (cGram_meas _).aestronglyMeasurable _ (ae_of_all _ (cGram_bound p))

private lemma cGram_mul_int (p q : Fin n × Fin n) :
    Integrable (fun x => cGram p x * cGram q x) (Measure.pi fun _ => μ) := by
  refine Integrable.of_bound ((cGram_meas _).mul (cGram_meas _)).aestronglyMeasurable
    ((1 + 1 / (d : ℝ)) * (1 + 1 / (d : ℝ))) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul (cGram_bound _ _) (cGram_bound _ _) (norm_nonneg _) (by positivity)

variable (iso : ∀ v : Row d, (∫ w : Row d, (w.val ⬝ᵥ v.val)^2 ∂μ) = 1 / (d : ℝ))

include iso in
private lemma cGram_orth (i j : Fin n) (F : (Fin n → Row d) → ℝ)
    (hF : ∀ x y, (∀ k, k ≠ i → x k = y k) → F x = F y)
    (hi : Integrable (fun x => cGram (i,j) x * F x) (Measure.pi fun _ => μ)) :
    (∫ x, cGram (i,j) x * F x ∂Measure.pi (fun _ => μ)) = 0 := by
  by_cases hij : j = i
  · subst j
    simp [cGram_diag]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have mp := (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
    have hi' := mp.integrable_comp_of_integrable hi
    simp only [Function.comp_def] at hi'
    rw [← mp.integral_comp', integral_prod_symm _ hi']
    suffices h : ∀ y : Fin n → Row d,
        (∫ w, cGram (i,j) (Fin.insertNth (α := fun _ => Row d) i w y) *
          F (Fin.insertNth (α := fun _ => Row d) i w y) ∂μ) = 0 by
      change (∫ y, (∫ w, cGram (i,j) (Fin.insertNth (α := fun _ => Row d) i w y) *
          F (Fin.insertNth (α := fun _ => Row d) i w y) ∂μ) ∂Measure.pi (fun _ => μ)) = 0
      simp_rw [h]
      simp
    intro y
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hij
    have hc (w : Row d) : F (Fin.insertNth (α := fun _ => Row d) i w y) =
        F (Fin.insertNth (α := fun _ => Row d) i (y r) y) := by
      apply hF
      intro k hk
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hk
      simp
    have hv (w : Row d) : cGram (i,j) (Fin.insertNth (α := fun _ => Row d) i w y) =
        (w.val ⬝ᵥ (y r).val)^2 - 1 / (d : ℝ) := by
      simp only [cGram, if_neg (Ne.symm hij), sub_zero]
      rw [← hr, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hvint : Integrable (fun w : Row d => (w.val ⬝ᵥ (y r).val)^2) μ := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun w => ?_)
      · have hm (k : Fin d) : Measurable (fun w : Row d => w.val k) :=
          (measurable_pi_apply k).comp measurable_subtype_coe
        unfold dotProduct
        exact (Finset.measurable_fun_sum _ (fun k _ => (hm k).mul (measurable_const
          (a := (y r).val k)))).pow_const _
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact rowDotSqBound _ _
    simp only [hv, hc]
    rw [integral_mul_const, integral_sub hvint (integrable_const _), iso]
    simp

include iso in
private lemma cGram_avg (p : Fin n × Fin n) :
    (∫ x, cGram p x ∂Measure.pi (fun _ => μ)) = 0 := by
  rcases p with ⟨i,j⟩
  simpa using cGram_orth μ iso i j (fun _ => 1) (by intros; rfl)
    (by simpa using cGram_int μ (i,j))

include iso in
private lemma cGram_sq_int (p : Fin n × Fin n) :
    (∫ x, cGram p x * cGram p x ∂Measure.pi (fun _ => μ)) ≤ 1 / (d : ℝ) := by
  let m := 1 / (d : ℝ)
  have hb (x : Fin n → Row d) : cGram p x * cGram p x ≤ m + (1 - 2*m) * cGram p x := by
    rcases p with ⟨i,j⟩
    by_cases h : i = j
    · subst j
      rw [cGram_diag, mul_zero, mul_zero, add_zero]
      dsimp [m]
      positivity
    simp only [cGram, if_neg h, sub_zero, m]
    nlinarith only [mul_nonneg (sq_nonneg ((x i).val ⬝ᵥ (x j).val))
      (sub_nonneg.mpr (rowDotSqBound (x i) (x j))), sq_nonneg (1 / (d : ℝ))]
  refine (integral_mono (cGram_mul_int μ p p)
    ((integrable_const m).add ((cGram_int μ p).const_mul (1 - 2*m))) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const m) ((cGram_int μ p).const_mul (1 - 2*m)),
    integral_const_mul, cGram_avg μ iso]
  simp [m]

include iso in
private lemma cGram_cov (p q : Fin n × Fin n) :
    (∫ x, cGram p x * cGram q x ∂Measure.pi (fun _ => μ)) ≤
      (if q = p then 1 / (d : ℝ) else 0) + (if q = p.swap then 1 / (d : ℝ) else 0) := by
  by_cases h : q = p
  · subst q
    rw [if_pos rfl]
    exact (cGram_sq_int μ iso p).trans (le_add_of_nonneg_right (by split <;> positivity))
  rw [if_neg h, zero_add]
  by_cases hs : q = p.swap
  · rw [if_pos hs, hs]
    simp_rw [cGram_swap]
    exact cGram_sq_int μ iso p
  rw [if_neg hs]
  rcases p with ⟨i,j⟩
  by_cases hij : i = j
  · subst j
    simp [cGram_diag]
  have hzero (a b : Fin n) (h1 : q.1 ≠ a) (h2 : q.2 ≠ a) :
      (∫ x, cGram (a,b) x * cGram q x ∂Measure.pi (fun _ => μ)) = 0 := by
    refine cGram_orth μ iso a b (cGram q) ?_ (cGram_mul_int μ _ _)
    intro x y hxy
    simp only [cGram, hxy _ h1, hxy _ h2]
  have hmiss : (q.1 ≠ i ∧ q.2 ≠ i) ∨ (q.1 ≠ j ∧ q.2 ≠ j) := by
    change q ≠ (j,i) at hs
    rcases q with ⟨k,l⟩
    simp only [ne_eq, Prod.mk.injEq] at h hs ⊢
    grind
  rcases hmiss with H|H
  · exact (hzero i j H.1 H.2).le
  · have hh := hzero j i H.1 H.2
    have he (x : Fin n → Row d) : cGram (j,i) x = cGram (i,j) x := cGram_swap (i,j) x
    simpa only [he] using hh.le

private lemma cGram_sum (x : Fin n → Row d) :
    (∑ p : Fin n × Fin n, cGram p x) =
      gramSq x - ((n : ℝ) + n * (n - 1 : ℝ) / d) := by
  simp [Fintype.sum_prod_type, cGram, gramSq, Finset.sum_sub_distrib]
  ring

set_option maxHeartbeats 800000 in
lemma sphereVar (_hd : 0 < d)
    (hiso : ∀ v : Row d, (∫ w : Row d, (w.val ⬝ᵥ v.val)^2 ∂μ) = 1 / (d : ℝ)) :
    (∫ x : Fin n → Row d, (gramSq x - ((n : ℝ) + n * (n - 1 : ℝ) / d))^2
      ∂Measure.pi (fun _ => μ)) ≤ 2 * (n : ℝ)^2 / d := by
  simp_rw [← cGram_sum, sq, Fintype.sum_mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => cGram_mul_int μ p q))]
  calc
    _ ≤ ∑ _p : Fin n × Fin n, (1 / (d : ℝ) + 1 / (d : ℝ)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [integral_finsetSum _ (fun q _ => cGram_mul_int μ p q)]
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        using Finset.sum_le_sum (s := Finset.univ) (fun q _ => cGram_cov μ hiso p q)
    _ = _ := by
      simp
      ring

end GramVariance
section
variable {d n : ℕ}

local instance rowCompact : CompactSpace (Row d) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) ?_
  intro v hv i _
  change v ⬝ᵥ v = 1 at hv
  have h : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 800000 in
lemma isoRow (μ : Measure (Row d)) [IsProbabilityMeasure μ] (hd : 0 < d)
    (hs : spherical μ) (v : Row d) :
    (∫ w : Row d, (w.val ⬝ᵥ v.val)^2 ∂μ) = 1 / (d : ℝ) := by
  have eq (i : Fin d) : (∫ w : Row d, (w.val ⬝ᵥ v.val)^2 ∂μ) =
      ∫ w : Row d, (w.val i)^2 ∂μ := by
    let u : Row d := ⟨Pi.single i 1, by simp⟩
    have h (z : Row d) : (∫ r : ℝ, r^2 ∂μ.map (fun w => w.val ⬝ᵥ z.val)) =
        ∫ w : Row d, (w.val ⬝ᵥ z.val)^2 ∂μ :=
      integral_map (continuous_subtype_val.dotProduct continuous_const).measurable.aemeasurable
        (by fun_prop)
    rw [← h, hs v u, h]
    simp [u]
  apply (eq_div_iff (by positivity : (d : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  calc
    _ = ∑ i : Fin d, ∫ w : Row d, (w.val i)^2 ∂μ := by simp_rw [← eq]; simp
    _ = ∫ w : Row d, ∑ i : Fin d, (w.val i)^2 ∂μ := by
      rw [integral_finsetSum _ (fun i _ => (show Continuous (fun w : Row d => (w.val i)^2)
        by exact ((continuous_apply i).comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    _ = 1 := by
      have hh (w : Row d) : ∑ i, (w.val i)^2 = 1 := by simpa [dotProduct, sq] using w.property
      simp [hh]

lemma selfNN (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ridgeNormal (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    Xᵀ *ᵥ (X *ᵥ ridge X y t) + t • ridge X y t = Xᵀ *ᵥ y := by
  let M := X * Xᵀ + t • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hp : M.PosDef := Matrix.PosDef.posSemidef_add (gramPSD X) (Matrix.PosDef.one.smul ht)
  have h : M *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hp.isUnit), one_mulVec]
  have e := congrArg (fun v => Xᵀ *ᵥ v) h
  simpa only [M, add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
    ← mulVec_mulVec, ridge] using e

def Gm (x : Fin n → Row d) := design x * (design x)ᵀ
def Sm (x : Fin n → Row d) := Gm x * (Gm x + 1)⁻¹

set_option maxHeartbeats 800000 in
lemma normalBound (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (B : ℝ) (hB : 0 < B) (hn : 0 < (n : ℝ))
    (hz : (Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y) ≤ 2*n)
    (hl : (n : ℝ) / (2*B) ≤ (Xᵀ *ᵥ y) ⬝ᵥ ridge X y 1)
    (b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hb : Xᵀ *ᵥ (X *ᵥ b) + t • b = Xᵀ *ᵥ y) :
    (n : ℝ) / (128 * B^2 * (1 + t)^2) ≤ b ⬝ᵥ b := by
  let z := Xᵀ *ᵥ y
  let r := ridge X y 1
  have hr : Xᵀ *ᵥ (X *ᵥ r) + r = z := by simpa only [one_smul] using ridgeNormal X y 1 one_pos
  have hrr : r ⬝ᵥ r ≤ z ⬝ᵥ z := by
    have e : r ⬝ᵥ z = (X *ᵥ r) ⬝ᵥ (X *ᵥ r) + r ⬝ᵥ r := by
      rw [← hr, dotProduct_add, dotProduct_mulVec, vecMul_transpose]
    have hh := selfNN (r - z)
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm z r] at hh
    linarith only [hh, e, selfNN (X *ᵥ r)]
  let u := z + (t-1) • r
  have hu : b ⬝ᵥ u = z ⬝ᵥ r := by
    have e : b ⬝ᵥ z = (X *ᵥ b) ⬝ᵥ (X *ᵥ r) + b ⬝ᵥ r := by
      rw [← hr, dotProduct_add, dotProduct_mulVec, vecMul_transpose]
    change Xᵀ *ᵥ (X *ᵥ b) + t • b = z at hb
    unfold u
    rw [dotProduct_add, e, dotProduct_smul, smul_eq_mul, ← hb, add_dotProduct,
      smul_dotProduct, smul_eq_mul, dotProduct_comm (Xᵀ *ᵥ _), dotProduct_mulVec r Xᵀ,
      vecMul_transpose, dotProduct_comm (X *ᵥ r)]
    ring
  have huu : u ⬝ᵥ u ≤ 32 * (n : ℝ) * (1+t)^2 := by
    have aux (v : Fin d → ℝ) : (z+v) ⬝ᵥ (z+v) ≤ 2*(z ⬝ᵥ z) + 2*(v ⬝ᵥ v) := by
      have e := selfNN (z-v)
      simp only [sub_dotProduct, dotProduct_sub] at e
      simp only [add_dotProduct, dotProduct_add]
      linarith
    apply (aux ((t-1) • r)).trans
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change z ⬝ᵥ z ≤ 2*n at hz
    nlinarith only [hz, mul_le_mul_of_nonneg_left (hrr.trans hz) (sq_nonneg (t-1)),
      hn, mul_nonneg hn.le ht, mul_nonneg hn.le (sq_nonneg t)]
  have he : ((n : ℝ)/(2*B))^2 ≤ (b ⬝ᵥ b)*(32*n*(1+t)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left huu (selfNN b))
    have h : (b ⬝ᵥ u)^2 ≤ (b ⬝ᵥ b)*(u ⬝ᵥ u) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b u
    apply le_trans _ h
    rw [hu]
    exact pow_le_pow_left₀ (by positivity) hl 2
  field_simp at he ⊢
  nlinarith only [he]

def gramMean (n d : ℕ) : ℝ := (n : ℝ) + n * (n - 1 : ℝ) / d
def fluct (x : Fin n → Row d) := (gramSq x - gramMean n d)^2
def errQ (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → Bool) :=
  signs y ⬝ᵥ (A *ᵥ signs y) - A.trace
def cost (B : ℝ) (y : Fin n → Bool) (x : Fin n → Row d) :=
  fluct x + (errQ (Gm x) y)^2 + (2*B)^2 * (errQ (Sm x) y)^2

lemma trG (x : Fin n → Row d) : (Gm x).trace = (n : ℝ) := by
  have h (i : Fin n) : Gm x i i = 1 := (x i).property
  simp [Matrix.trace, Matrix.diag_apply, h]

set_option maxHeartbeats 800000 in
lemma good (x : Fin n → Row d) (y : Fin n → Bool) (γ : ℝ) (hg : 0 < γ)
    (hn : 0 < (n : ℝ)) (hm : gramMean n d ≤ (γ+2)*n)
    (hc : cost (γ+4) y x < (n : ℝ)^2) : ridgeBound γ (design x) (signs y) := by
  let B := γ+4
  have hB : 0 < B := by unfold B; positivity
  change cost B y x < _ at hc
  unfold cost fluct at hc
  rw [← mul_pow] at hc
  have h (a b c : ℝ) (hh : a^2 + b^2 + c^2 < (n : ℝ)^2) :
      a < n ∧ b < n ∧ -(n : ℝ) < c := by
    constructor
    · by_contra! e; nlinarith [sq_nonneg b, sq_nonneg c]
    constructor
    · by_contra! e; nlinarith [sq_nonneg a, sq_nonneg c]
    · by_contra! e; nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨ha,hg',hs⟩ := h _ _ _ hc
  unfold errQ at hg' hs
  rw [trG] at hg'
  have hz : ((design x)ᵀ *ᵥ signs y) ⬝ᵥ ((design x)ᵀ *ᵥ signs y) ≤ 2*n := by
    have e : signs y ⬝ᵥ (Gm x *ᵥ signs y) ≤ 2*n := by linarith
    rwa [Gm, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at e
  have htrace : (n : ℝ)/B ≤ (Sm x).trace := by
    have e := (detBounds (design x) 1 one_pos).2 (1/B)
    have tt : (design x * (design x)ᵀ).trace = (n : ℝ) := trG x
    simp only [one_smul, one_mul, tt] at e
    apply le_trans _ e
    change (n : ℝ)/B ≤ 2*(1/B)*n - (1/B)^2*(gramSq x + n)
    field_simp
    unfold B
    nlinarith
  have hl : (n : ℝ)/(2*B) ≤ ((design x)ᵀ *ᵥ signs y) ⬝ᵥ ridge (design x) (signs y) 1 := by
    have e : (n : ℝ)/(2*B) ≤ signs y ⬝ᵥ (Sm x *ᵥ signs y) := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hB] at htrace
      linarith
    rw [Sm, Gm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at e
    simpa only [Gm,
      ridge, one_smul] using e
  have hh := normalBound (design x) (signs y) B hB hn hz hl
  constructor
  · exact fun t ht => hh _ t ht.le (ridgeNormal _ _ _ ht)
  · intro b hb
    simpa [B] using hh b 0 le_rfl (by simp [hb])

lemma contG : Continuous (Gm (n := n) (d := d)) := by
  have h : Continuous (design (n := n) (d := d)) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply i))
  exact h.matrix_mul h.matrix_transpose

lemma contS : Continuous (Sm (n := n) (d := d)) := by
  apply contG.matrix_mul
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : (Gm x + 1).PosDef := Matrix.PosDef.posSemidef_add (gramPSD (design x)) Matrix.PosDef.one
  have hn := ((Gm x + 1).isUnit_iff_isUnit_det.mp hp.isUnit).ne_zero
  have hi : ContinuousAt Ring.inverse (Gm x + 1).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hn
  exact (continuousAt_matrix_inv _ hi).comp (f := fun w => Gm w + 1) (x := x) (contG.add continuous_const).continuousAt

lemma contF : Continuous (fluct (n := n) (d := d)) := by
  change Continuous (fun x : Fin n → Row d =>
    ((∑ i, ∑ j, (Gm x i j)^2) - gramMean n d)^2)
  exact ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (contG.matrix_elem i j).pow 2).sub continuous_const).pow 2

lemma contCost (B : ℝ) (y : Fin n → Bool) : Continuous (cost (d := d) B y) := by
  have e (A : (Fin n → Row d) → Matrix (Fin n) (Fin n) ℝ) (h : Continuous A) :
      Continuous (fun x => (errQ (A x) y)^2) :=
    ((continuous_const.dotProduct (h.matrix_mulVec continuous_const)).sub h.matrix_trace).pow 2
  exact (contF.add (e Gm contG)).add (continuous_const.mul (e Sm contS))

def coeff (B : ℝ) := 2*B + 8*B^2

set_option maxHeartbeats 800000 in
lemma costSum (x : Fin n → Row d) (B : ℝ) (hn : (1:ℝ) ≤ n)
    (hm : gramMean n d ≤ (B-2)*n) :
    (∑ y : Fin n → Bool, cost B y x) ≤
    (Fintype.card (Fin n → Bool) : ℝ) * (2*fluct x + coeff B * n) := by
  let N : ℝ := Fintype.card (Fin n → Bool)
  have hN : 0 ≤ N := by unfold N; positivity
  have hG : (∑ y, (errQ (Gm x) y)^2) ≤ N*(2*gramSq x) := signVar (Gm x)
  have hS : (∑ y, (errQ (Sm x) y)^2) ≤ N*(2*n) := by
    apply (signVar (Sm x)).trans
    apply mul_le_mul_of_nonneg_left _ hN
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Sm, Gm, one_smul] using (detBounds (design x) 1 one_pos).1
  simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum]
  apply (add_le_add (add_le_add le_rfl hG) (mul_le_mul_of_nonneg_left hS (sq_nonneg (2*B)))).trans
  have he : 2*gramSq x ≤ fluct x + 2*B*n := by
    unfold fluct
    nlinarith [sq_nonneg (gramSq x - gramMean n d - 1)]
  unfold coeff
  change N * fluct x + N * (2 * gramSq x) + (2*B)^2 * (N * (2*n)) ≤ N * _
  nlinarith only [mul_le_mul_of_nonneg_left he hN]

set_option maxHeartbeats 800000 in
lemma finiteBound (μ : Measure (Row d)) [IsProbabilityMeasure μ] (hs : spherical μ)
    (γ : ℝ) (hg : 0 < γ) (hn : 0 < n) (hd : 0 < d)
    (hr : (n : ℝ)/d < γ+1) :
    failProb n d γ μ ≤ 4/(d : ℝ) + coeff (γ+4)/n := by
  let P := Measure.pi (fun _ : Fin n => μ)
  let B := γ+4
  let N : ℝ := Fintype.card (Fin n → Bool)
  have hN : 0 < N := by unfold N; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hd0 : (0 : ℝ) < d := by positivity
  have hm : gramMean n d ≤ (γ+2)*n := by
    unfold gramMean
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hd0]
    rw [div_lt_iff₀ hd0] at hr
    nlinarith [mul_lt_mul_of_pos_left hr hn0]
  have hi (y : Fin n → Bool) : Integrable (cost B y) P :=
    (contCost B y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf : Integrable (fluct (n := n) (d := d)) P :=
    contF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (n : ℝ)^2 * (∑ y : Fin n → Bool,
      P.real {x | ¬ ridgeBound γ (design x) (signs y)}) ≤
      N * (2*(2*(n : ℝ)^2/d) + coeff B * n) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ y : Fin n → Bool, ∫ x, cost B y x ∂P := by
        refine Finset.sum_le_sum fun y _ => ?_
        have hp : 0 ≤ᵐ[P] cost B y := ae_of_all _ fun x => by
          change 0 ≤ cost B y x
          unfold cost fluct
          positivity
        apply le_trans _ (mul_meas_ge_le_integral_of_nonneg hp (hi y) ((n : ℝ)^2))
        refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)
        intro x hx
        exact le_of_not_gt fun hc => hx (good x y γ hg hn0 hm hc)
      _ = ∫ x, ∑ y, cost B y x ∂P := (integral_finsetSum _ fun y _ => hi y).symm
      _ ≤ ∫ x, N * (2 * fluct x + coeff B * n) ∂P := by
        refine integral_mono (integrable_finsetSum _ fun y _ => hi y)
          (((hf.const_mul 2).add (integrable_const _)).const_mul N) ?_
        intro x
        exact costSum x B hn' (by unfold B; linarith)
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (hf.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (sphereVar (n := n) μ hd (isoRow μ hd hs)) (by norm_num)) le_rfl) hN.le
  change (∑ y : Fin n → Bool, P.real {x | ¬ ridgeBound γ (design x) (signs y)}) / N ≤
    4/(d : ℝ) + coeff B / n
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_left _ (pow_pos hn0 2)
  apply hsum.trans
  field_simp
  linarith
end

theorem OMA.solution : type_of% @OMA.S_mo_385777.main := by
  intro n d γ hg hn hd hr μ hp hs
  have h1 : Tendsto (fun k => 4/(d k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  have h2 : Tendsto (fun k => coeff (γ+4)/(n k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hu := h1.add h2
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with k
    unfold failProb
    positivity
  · filter_upwards [hn.eventually (eventually_gt_atTop 0), hd.eventually (eventually_gt_atTop 0),
      hr.eventually (gt_mem_nhds (show γ < γ+1 by linarith))] with k hnk hdk hk
    have := hp k
    exact finiteBound (μ k) (hs k) γ hg hnk hdk hk
