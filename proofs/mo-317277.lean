import OMAStatements.S_mo_317277

namespace JohnStabilityProof
open OMA.S_mo_317277 Module InnerProductSpace Filter Topology Set
open scoped RealInnerProductSpace

private lemma singular_frames {n : ℕ} (T : Vec n ≃ₗ[ℝ] Vec n) :
    ∃ (u v : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ),
      (∀ i, 0 < s i) ∧ ∀ i, T (u i) = s i • v i := by
  classical
  let L := T.toLinearMap
  have hn : finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
  let u := L.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  let s (i : Fin n) := L.singularValues i
  have hp (i : Fin n) : 0 < s i := L.injective_iff_forall_lt_finrank_singularValues_pos.mp
    T.injective i (by rw [hn]; exact i.isLt)
  let w (i : Fin n) := (s i)⁻¹ • L (u i)
  have hw : Orthonormal ℝ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have he : L.adjoint (L (u j)) = s j ^ 2 • u j := by
      rw [show s j^2 = _ from L.sq_singularValues_fin hn j]
      exact L.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn j
    simp only [w, real_inner_smul_left, real_inner_smul_right, ← L.adjoint_inner_right, he,
      orthonormal_iff_ite.mp u.orthonormal]
    split_ifs with h
    · subst j
      field_simp [(hp i).ne']
    · ring
  have hs := hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])
  refine ⟨u,OrthonormalBasis.mk hw hs.ge,s,hp,fun i => ?_⟩
  simp [w, L, smul_smul, (hp i).ne']

private lemma det_diagonal_in_basis {n : ℕ} (u : OrthonormalBasis (Fin n) ℝ (Vec n))
    (M : Vec n →ₗ[ℝ] Vec n) (z : Fin n → ℝ) (hz : ∀ i, M (u i) = z i • u i) :
    M.det = ∏ i, z i := by
  classical
  rw [← LinearMap.det_toMatrix u.toBasis]
  suffices LinearMap.toMatrix u.toBasis u.toBasis M = Matrix.diagonal z by
    rw [this, Matrix.det_diagonal]
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hz, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  change z j * u.toBasis.repr (u.toBasis j) i = _
  by_cases h : i = j <;> simp [h, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]

private lemma prod_deriv {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ S, (1+t*z i)) (∑ i ∈ S, z i) 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | @insert b s hb ih =>
    have hh := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).mul_const (z b))).mul ih
    simpa [hb, Pi.mul_def, Pi.add_def] using hh

private lemma sum_bound {n : ℕ} {z : Fin n → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, (∏ i, (1+t*(z i-1))) ≤ 1) : ∑ i, z i ≤ n := by
  have hh := (prod_deriv (fun i => z i-1) Finset.univ).tendsto_slope_zero_right
  have hb : (∑ i, (z i-1)) ≤ 0 := by
    apply le_of_tendsto hh
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with t ht ht'
    simp only [zero_add, zero_mul, add_zero, Finset.prod_const_one, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht)) (sub_nonpos.mpr (h t ⟨le_of_lt ht,ht'.le⟩))
  simpa [Finset.sum_sub_distrib] using hb

private lemma trace_bound {n : ℕ} {I : Type} {a : I → Vec n} {p q : I → ℝ}
    {A B : Vec n ≃ₗ[ℝ] Vec n} (hA : John a p A) (hB : Fits a q B.toLinearMap)
    {c : ℝ} (hc : 0 < c) (hpq : ∀ i, q i ≤ c * p i)
    (u v : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ)
    (hs : ∀ i, B (A.symm (u i)) = s i • v i) : ∑ i, s i ≤ n*c := by
  classical
  let O := v.equiv u (Equiv.refl _)
  let R := O.toLinearMap.comp (B.toLinearMap.comp A.symm.toLinearMap)
  have hR (i : Fin n) : R (u i) = s i • u i := by
    change O (B (A.symm (u i))) = _
    rw [hs, map_smul]
    simp [O, OrthonormalBasis.equiv_apply_basis]
  have bound := sum_bound (z := fun i => c⁻¹*s i) (by
    intro t ht
    let M : Vec n →ₗ[ℝ] Vec n := (1-t) • LinearMap.id + (t*c⁻¹) • R
    have hM (i : Fin n) : M (u i) = (1+t*(c⁻¹*s i-1)) • u i := by
      simp only [M, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hR, smul_smul]
      rw [← add_smul]
      congr 1 <;> ring
    have hfit : Fits a p (M.comp A.toLinearMap) := by
      intro i
      change ‖(1-t) • A (a i) + (t*c⁻¹) • O (B (A.symm (A (a i))))‖ ≤ _
      rw [A.symm_apply_apply]
      calc
        _ ≤ ‖(1-t) • A (a i)‖ + ‖(t*c⁻¹) • O (B (a i))‖ := norm_add_le .. 
        _ = (1-t)*‖A (a i)‖ + (t*c⁻¹)*‖B (a i)‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2),
            abs_of_nonneg ht.1, abs_of_pos hc]
        _ ≤ (1-t)*p i + (t*c⁻¹)*(c*p i) := add_le_add
          (mul_le_mul_of_nonneg_left (hA.1 i) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left ((hB i).trans (hpq i)) (mul_nonneg ht.1 (inv_nonneg.mpr hc.le)))
        _ = p i := by field_simp; ring
    have hh := hA.2 _ hfit
    rw [LinearMap.det_comp, abs_mul] at hh
    have hd : 0 < |A.toLinearMap.det| := abs_pos.mpr A.isUnit_det'.ne_zero
    have hdet : |M.det| ≤ 1 := (mul_le_mul_iff_left₀ hd).mp (by simpa using hh)
    exact (det_diagonal_in_basis u M _ hM ▸ (le_abs_self M.det).trans hdet))
  rw [← Finset.mul_sum] at bound
  calc
    ∑ i, s i = c * (c⁻¹ * ∑ i, s i) := by field_simp
    _ ≤ c * n := mul_le_mul_of_nonneg_left bound hc.le
    _ = _ := mul_comm ..

private lemma norm_bound {n : ℕ} {T : Vec n ≃ₗ[ℝ] Vec n}
    (u v : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ)
    (hs : ∀ i, T (u i) = s i • v i) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, |s i| ≤ C) (x : Vec n) : ‖T x‖ ≤ C * ‖x‖ := by
  have he (i : Fin n) : ⟪v i,T x⟫_ℝ = s i * ⟪u i,x⟫_ℝ := by
    nth_rw 1 [← u.sum_repr' x]
    simp [map_sum, map_smul, hs, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.mp v.orthonormal, mul_comm]
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [← v.sum_sq_inner_right, mul_pow, ← u.sum_sq_inner_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using hb i))
    (sq_nonneg _)

private lemma scalar_bound {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (h : r+r⁻¹-2 ≤ b^2) : r ≤ Real.exp (2*b) := by
  let y := Real.sqrt r
  have hy : 0 < y := Real.sqrt_pos.mpr hr
  have hy2 : y^2 = r := Real.sq_sqrt hr.le
  have hsq : (y-y⁻¹)^2 = r+r⁻¹-2 := by rw [← hy2]; field_simp; ring
  have hle : y-y⁻¹ ≤ b := by nlinarith [hsq, sq_nonneg (y-y⁻¹+b)]
  have hyb : y ≤ 1+b := by
    by_cases hy1 : y ≤ 1
    · linarith
    · have := inv_le_one_of_one_le₀ (le_of_not_ge hy1)
      linarith
  have hey : y ≤ Real.exp b := hyb.trans (by linarith [Real.add_one_le_exp b])
  rw [← hy2, two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ hy.le hey 2

private lemma upper {n : ℕ} {I : Type} {a : I → Vec n} {p q : I → ℝ}
    {A B : Vec n ≃ₗ[ℝ] Vec n} {d : ℝ} (hd : 0 ≤ d) (hsmall : d ≤ 1/2)
    (hA : John a p A) (hB : John a q B) (h : Within d p q) :
    ∀ x, ‖B x‖ ≤ Real.exp (5*Real.sqrt (n*d)) * ‖A x‖ := by
  classical
  let T := A.symm.trans B
  obtain ⟨u,v,s,hpos,hs⟩ := singular_frames T
  have hr (i) : A (B.symm (v i)) = (s i)⁻¹ • u i := by
    apply T.injective
    change B (A.symm (A (B.symm (v i)))) = T ((s i)⁻¹ • u i)
    rw [A.symm_apply_apply, B.apply_symm_apply, map_smul, hs, smul_smul,
      inv_mul_cancel₀ (hpos i).ne', one_smul]
  have h₁ := trace_bound hA hB.1 (Real.exp_pos d) (fun i => (h i).2) u v s hs
  have h₂ := trace_bound hB hA.1 (Real.exp_pos d) (fun i => (h i).1) v u _ hr
  have hnn (i) : 0 ≤ s i + (s i)⁻¹ - 2 := by
    have he : s i * (s i + (s i)⁻¹ - 2) = (s i-1)^2 := by field_simp [(hpos i).ne']; ring
    exact nonneg_of_mul_nonneg_right (he ▸ sq_nonneg _) (hpos i)
  have he : Real.exp d ≤ 1+2*d := by
    apply (Real.exp_bound_div_one_sub_of_interval hd (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hd (show 0 ≤ 1-2*d by linarith)]
  have hb (i) : |s i| ≤ Real.exp (5*Real.sqrt (n*d)) := by
    have ha := Finset.single_le_sum (s := Finset.univ) (fun j _ => hnn j) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at ha
    rw [abs_of_pos (hpos i)]
    apply (scalar_bound (b := 2*Real.sqrt (n*d)) (hpos i) (by positivity) ?_).trans
    · exact Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (n*d)])
    · nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n),
        Real.sq_sqrt (show 0 ≤ (n:ℝ)*d by positivity)]
  intro x
  simpa [T] using norm_bound u v s hs (Real.exp_pos _).le hb (A x)

private noncomputable def axes := EuclideanSpace.basisFun (Fin 2) ℝ

private lemma gram2 (M : Vec 2 →ₗ[ℝ] Vec 2) :
    |M.det|^2 = ‖M (axes 0)‖^2 * ‖M (axes 1)‖^2 -
      ⟪M (axes 0),M (axes 1)⟫_ℝ^2 := by
  have h := M.normDet_sq_eq_det_gram axes
  rw [M.normDet_eq_abs_det, Matrix.det_fin_two] at h
  simpa [Matrix.gram_apply, real_inner_self_eq_norm_sq, real_inner_comm (M (axes 1)), sq] using h

private lemma axis_norm (x y : ℝ) : ‖x • axes 0 + y • axes 1‖^2 = x^2+y^2 := by
  simp [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp axes.orthonormal, norm_smul, axes.norm_eq_one]

private lemma area_bound {a b c t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (ha : a ≤ 1) (hb : b ≤ 1) (hb' : 0 ≤ b) (h : a+2*t*c+t^2*b ≤ 1) :
    a*b-c^2 ≤ 1-t^2/4 := by
  have h₁ : 0 ≤ 1-a-t*c-t^2*b/2 := by linarith
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)]
  have h₂ : 0 ≤ 1-t^2/4*(1+b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (show 0 ≤ 1+b by linarith)]
  nlinarith [mul_nonneg hb' h₁, mul_nonneg (sub_nonneg.mpr hb) h₂, sq_nonneg (c+t*b/2)]

private lemma sharp (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ (a : Fin 3 → Vec 2) (p q : Fin 3 → ℝ) (A B : Vec 2 ≃ₗ[ℝ] Vec 2),
      Submodule.span ℝ (Set.range a) = ⊤ ∧ (∀ i, 0 < p i ∧ 0 < q i) ∧
      John a p A ∧ John a q B ∧ Within (t^2) p q ∧
      ¬ Within (t/8) (fun x => ‖A x‖) (fun x => ‖B x‖) := by
  classical
  let a : Fin 3 → Vec 2 := ![axes 0,axes 1,axes 0 + t • axes 1]
  let p : Fin 3 → ℝ := ![1,1,Real.sqrt (1+t^2)]
  let r := Real.sqrt (1-t^2/4)
  have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)]
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2 = 1-t^2/4 := Real.sq_sqrt (by linarith)
  let F := axes.toBasis.constr ℝ ![r • axes 0 + (-t/2) • axes 1, axes 1]
  have hF (i : Fin 2) : F (axes i) = ![r • axes 0 + (-t/2) • axes 1, axes 1] i :=
    axes.toBasis.constr_basis .. 
  have h₀ : F (axes 0) = r • axes 0 + (-t/2) • axes 1 := hF 0
  have h₁ : F (axes 1) = axes 1 := hF 1
  have hf0 : ‖F (axes 0)‖^2 = 1 := by rw [h₀, axis_norm]; linarith
  have hf1 : ‖F (axes 1)‖^2 = 1 := by simp [h₁, axes.norm_eq_one]
  have hf01 : ⟪F (axes 0),F (axes 1)⟫_ℝ = -t/2 := by
    simp [h₀, h₁, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp axes.orthonormal]
  have hf (s : ℝ) : ‖F (axes 0 + s • axes 1)‖^2 = 1-s*t+s^2 := by
    simp only [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, hf0, hf1, hf01]
    ring
  have hdet : |F.det|^2 = 1-t^2/4 := by rw [gram2, hf0, hf1, hf01]; ring
  have hker : F.ker = ⊥ := by
    by_contra hk
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk, abs_zero, zero_pow (by decide : 2 ≠ 0)] at hdet
    linarith
  let B := LinearEquiv.ofBijective F ⟨LinearMap.ker_eq_bot.mp hker,
    F.surjective_of_injective (LinearMap.ker_eq_bot.mp hker)⟩
  let A := LinearEquiv.refl ℝ (Vec 2)
  have h0 (x : ℝ) : ‖axes 0 + x • axes 1‖^2 = 1+x^2 := by
    simpa using axis_norm 1 x
  have hsqrt : 1 ≤ Real.sqrt (1+t^2) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg t]
  refine ⟨a,p,fun _ => 1,A,B,?_,?_,?_,?_,?_,?_⟩
  · apply top_unique
    rw [← axes.toBasis.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · intro i
    fin_cases i <;> simp [p] <;> positivity
  · constructor
    · intro i
      fin_cases i <;> simp [a, p, A, axes.norm_eq_one]
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [h0, Real.sq_sqrt (by positivity)]
    · intro M hM
      have hm₀ : ‖M (axes 0)‖ ≤ 1 := hM 0
      have hm₁ : ‖M (axes 1)‖ ≤ 1 := hM 1
      have hm₂ := gram2 M
      have hb := mul_le_mul (pow_le_one₀ (n := 2) (norm_nonneg _) hm₀) (pow_le_one₀ (n := 2) (norm_nonneg _) hm₁)
        (sq_nonneg _) zero_le_one
      change |M.det| ≤ |(LinearMap.id : Module.End ℝ (Vec 2)).det|
      rw [LinearMap.det_id, abs_one]
      nlinarith [sq_nonneg ⟪M (axes 0),M (axes 1)⟫_ℝ]
  · constructor
    · intro i
      change ‖F (a i)‖ ≤ 1
      fin_cases i
      · change ‖F (axes 0)‖ ≤ 1
        nlinarith [hf0]
      · change ‖F (axes 1)‖ ≤ 1
        nlinarith [hf1]
      · change ‖F (axes 0+t • axes 1)‖ ≤ 1
        nlinarith [hf t]
    · intro M hM
      have hm₀ : ‖M (axes 0)‖ ≤ 1 := hM 0
      have hm₁ : ‖M (axes 1)‖ ≤ 1 := hM 1
      have hm₂ : ‖M (axes 0+t • axes 1)‖ ≤ 1 := hM 2
      have hsq := pow_le_one₀ (n := 2) (norm_nonneg _) hm₂
      simp only [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs] at hsq
      have hh := area_bound (c := ⟪M (axes 0),M (axes 1)⟫_ℝ) ht ht'
        (pow_le_one₀ (n := 2) (norm_nonneg _) hm₀) (pow_le_one₀ (n := 2) (norm_nonneg _) hm₁)
        (sq_nonneg _) (by linarith)
      change |M.det| ≤ |F.det|
      exact le_of_sq_le_sq (by rw [gram2, hdet]; exact hh) (abs_nonneg _)
  · intro i
    have h1 : 1 ≤ Real.exp (t^2) := Real.one_le_exp (sq_nonneg t)
    have h2 : Real.sqrt (1+t^2) ≤ Real.exp (t^2) := by
      apply le_trans _ (Real.add_one_le_exp (t^2))
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity), sq_nonneg t, hsqrt]
    fin_cases i <;> simp [p, h1, h2]
    exact one_le_mul_of_one_le_of_one_le h1 hsqrt
  · intro bad
    have hh := (bad (axes 0 + (1:ℝ) • axes 1)).1
    change ‖axes 0 + (1:ℝ) • axes 1‖ ≤ Real.exp (t/8)*‖F (axes 0+(1:ℝ) • axes 1)‖ at hh
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [mul_pow, h0, hf, ← Real.exp_nat_mul] at hsq
    have h₂ : Real.exp (2*(t/8)) ≤ 1/(1-t/4) := by
      convert Real.exp_bound_div_one_sub_of_interval (x := t/4) (by linarith) (by linarith) using 1 <;> ring
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2-t by linarith)
    have ht₄ : 1/(1-t/4)*(2-t) < 2 := by
      rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ (by linarith)]
      linarith
    norm_num at hsq
    nlinarith

end JohnStabilityProof

open OMA.S_mo_317277 JohnStabilityProof in
theorem OMA.solution : type_of% @OMA.S_mo_317277.main := by
  constructor
  · intro n I a p q A B d hd hs hA hB h x
    exact ⟨upper hd hs hB hA (fun i => (h i).symm) x, upper hd hs hA hB h x⟩
  · exact sharp
