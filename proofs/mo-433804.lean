import OMAStatements.S_mo_433804

namespace OMA.Mo433804

open Matrix Set

private abbrev V := Fin 3 → ℝ
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

private noncomputable def quad (A : M) (x : V) : ℝ := x ⬝ᵥ A *ᵥ x

private noncomputable def sixTerms (p q r d e f x y z : ℝ) : ℝ :=
  p * x^2 + q * y^2 + r * z^2 + d * x*y + e * y*z + f * z*x

-- The two sign choices in each of the first two coordinates cancel the mixed terms.
private lemma diagonal_common_zero {a b c p q r d e f : ℝ}
    (habc : a + b + c = 0) (hpqr : p + q + r = 0)
    (hac : 0 ≤ -a / c) (hbc : 0 ≤ -b / c) (hc : c = 0 → a = 0 ∧ b = 0) :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*x^2 + b*y^2 + c*z^2 = 0 ∧ sixTerms p q r d e f x y z = 0 := by
  let z (v : ℝ × ℝ) : ℝ :=
    if c = 0 then 1 else Real.sqrt ((-a / c) * v.1^2 + (-b / c) * v.2^2)
  have hz : Continuous z := by
    by_cases h : c = 0
    · simpa [z, h] using (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : ℝ))
    · simp only [z, if_neg h]
      fun_prop
  have hzq (v : ℝ × ℝ) : a*v.1^2 + b*v.2^2 + c*(z v)^2 = 0 := by
    by_cases h : c = 0
    · rcases hc h with ⟨ha, hb⟩
      simp [h, ha, hb]
    · dsimp [z]
      rw [if_neg h, Real.sq_sqrt (by positivity)]
      field_simp
      ring
  have hz_one (v : ℝ × ℝ) (hx : v.1^2 = 1) (hy : v.2^2 = 1) : z v = 1 := by
    by_cases h : c = 0
    · simp [z, h]
    · have hsum : -a / c + -b / c = 1 := by
        field_simp
        linarith
      simp [z, h, hx, hy, hsum]
  let g (v : ℝ × ℝ) : ℝ := sixTerms p q r d e f v.1 v.2 (z v)
  have hg : Continuous g := by
    dsimp [g, sixTerms]
    fun_prop
  let s : Set (ℝ × ℝ) := {0}ᶜ
  have hs : IsPreconnected s := by
    apply IsConnected.isPreconnected
    apply isConnected_compl_singleton_of_one_lt_rank
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  let v : Fin 4 → ℝ × ℝ := ![(1, 1), (-1, 1), (1, -1), (-1, -1)]
  have hv (i : Fin 4) : v i ∈ s := by
    fin_cases i <;> norm_num [v, s, Prod.ext_iff]
  have hvz (i : Fin 4) : z (v i) = 1 := by
    apply hz_one <;> fin_cases i <;> norm_num [v]
  have hsum : ∑ i, g (v i) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [g, hvz]
    change sixTerms p q r d e f 1 1 1 + sixTerms p q r d e f (-1) 1 1 +
      sixTerms p q r d e f 1 (-1) 1 + sixTerms p q r d e f (-1) (-1) 1 = 0
    norm_num [sixTerms]
    linarith
  obtain ⟨i, hi⟩ : ∃ i, g (v i) ≤ 0 := by
    by_contra! h
    exact (ne_of_gt (Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty)) hsum
  obtain ⟨j, hj⟩ : ∃ j, 0 ≤ g (v j) := by
    by_contra! h
    exact (ne_of_lt (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty)) hsum
  obtain ⟨w, hw, hgw⟩ := hs.intermediate_value (hv i) (hv j) hg.continuousOn ⟨hi, hj⟩
  refine ⟨w.1, w.2, z w, ?_, hzq w, hgw⟩
  have hw' : w ≠ 0 := by simpa [s] using hw
  by_contra! h
  exact hw' (Prod.ext h.1 h.2.1)

private lemma same_sign_ratios {a b c : ℝ} (h : a + b + c = 0)
    (hs : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    0 ≤ -a/c ∧ 0 ≤ -b/c ∧ (c = 0 → a = 0 ∧ b = 0) := by
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hc : c ≤ 0 := by linarith
    refine ⟨div_nonneg_of_nonpos (neg_nonpos.mpr ha) hc,
      div_nonneg_of_nonpos (neg_nonpos.mpr hb) hc, fun h₀ => ⟨by linarith, by linarith⟩⟩
  · have hc : 0 ≤ c := by linarith
    refine ⟨div_nonneg (by linarith) hc, div_nonneg (by linarith) hc,
      fun h₀ => ⟨by linarith, by linarith⟩⟩

private lemma some_same_sign (a b c : ℝ) :
    ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) ∨
    ((0 ≤ b ∧ 0 ≤ c) ∨ (b ≤ 0 ∧ c ≤ 0)) ∨
    ((0 ≤ c ∧ 0 ≤ a) ∨ (c ≤ 0 ∧ a ≤ 0)) := by
  rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc <;> tauto

private lemma diagonal_matrix_common_zero {l : V} {B : M}
    (hl : (diagonal l).trace = 0) (hB : B.trace = 0) :
    ∃ x : V, x ≠ 0 ∧ quad (diagonal l) x = 0 ∧ quad B x = 0 := by
  let a := l 0
  let b := l 1
  let c := l 2
  let p := B 0 0
  let q := B 1 1
  let r := B 2 2
  let d := B 0 1 + B 1 0
  let e := B 1 2 + B 2 1
  let f := B 2 0 + B 0 2
  have habc : a+b+c = 0 := by simpa [Matrix.trace, Fin.sum_univ_three, a,b,c] using hl
  have hpqr : p+q+r = 0 := by simpa [Matrix.trace, Fin.sum_univ_three, p,q,r] using hB
  have hquad₁ (x y z : ℝ) : quad (diagonal l) ![x,y,z] = a*x^2+b*y^2+c*z^2 := by
    simp [quad, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, a,b,c]
    ring
  have hquad₂ (x y z : ℝ) : quad B ![x,y,z] = sixTerms p q r d e f x y z := by
    simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_three, sixTerms, p,q,r,d,e,f]
    ring
  suffices ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*x^2+b*y^2+c*z^2 = 0 ∧ sixTerms p q r d e f x y z = 0 by
    obtain ⟨x, y, z, hn, h₁, h₂⟩ := this
    refine ⟨![x,y,z], ?_, (hquad₁ ..).trans h₁, (hquad₂ ..).trans h₂⟩
    intro hz
    rcases hn with hx | hy | hz'
    · exact hx (congrFun hz 0)
    · exact hy (congrFun hz 1)
    · exact hz' (congrFun hz 2)
  rcases some_same_sign a b c with h | h | h
  · obtain ⟨h₁, h₂, h₃⟩ := same_sign_ratios habc h
    exact diagonal_common_zero habc hpqr h₁ h₂ h₃
  · have hs : b+c+a = 0 := by linarith
    obtain ⟨h₁, h₂, h₃⟩ := same_sign_ratios hs h
    obtain ⟨y, z, x, hn, hq₁, hq₂⟩ :=
      diagonal_common_zero (d := e) (e := f) (f := d) hs (show q+r+p = 0 by linarith) h₁ h₂ h₃
    refine ⟨x, y, z, by tauto, by linarith, ?_⟩
    unfold sixTerms at *
    linarith
  · have hs : c+a+b = 0 := by linarith
    obtain ⟨h₁, h₂, h₃⟩ := same_sign_ratios hs h
    obtain ⟨z, x, y, hn, hq₁, hq₂⟩ :=
      diagonal_common_zero (d := f) (e := d) (f := e) hs (show r+p+q = 0 by linarith) h₁ h₂ h₃
    refine ⟨x, y, z, by tauto, by linarith, ?_⟩
    unfold sixTerms at *
    linarith

private lemma dot_mulVec_transpose (S : M) (x y : V) :
    x ⬝ᵥ Sᵀ *ᵥ y = (S *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma quad_congr (A S : M) (x : V) :
    quad (Sᵀ * A * S) x = quad A (S *ᵥ x) := by
  simp only [quad, ← mulVec_mulVec, dot_mulVec_transpose]

-- In dimension three, two quadratic forms of trace zero share a nonzero zero.
private lemma common_zero {A B : M} (hA : A.IsHermitian) (ha : A.trace = 0)
    (hb : B.trace = 0) : ∃ x : V, x ≠ 0 ∧ quad A x = 0 ∧ quad B x = 0 := by
  let S : M := hA.eigenvectorUnitary
  have hSt : star S = Sᵀ := Matrix.conjTranspose_eq_transpose_of_trivial S
  have hSS : S * Sᵀ = 1 := by
    rw [← hSt]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hStS : Sᵀ * S = 1 := by
    rw [← hSt]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : Sᵀ * A * S = diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, ← hSt, S,
      Function.comp_def] using h
  have htrace (C : M) : (Sᵀ * C * S).trace = C.trace := by
    rw [Matrix.trace_mul_cycle, hSS, one_mul]
  obtain ⟨x, hx, hxA, hxB⟩ := diagonal_matrix_common_zero
    (by rw [← hdiag, htrace, ha]) (show (Sᵀ * B * S).trace = 0 by rw [htrace, hb])
  refine ⟨S *ᵥ x, ?_, ?_, ?_⟩
  · intro hn
    apply hx
    have he := congrArg (fun y => Sᵀ *ᵥ y) hn
    simpa [mulVec_mulVec, hStS] using he
  · rwa [← quad_congr, hdiag]
  · rwa [← quad_congr]

private noncomputable def columns (v : Fin 3 → V) (s : V) : M :=
  fun i j => s j * v j i

private lemma trace_columns (v : Fin 3 → V) (s t : V) :
    ((columns v s)ᵀ * columns v t).trace = ∑ j, (s j * t j) * (v j ⬝ᵥ v j) := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, columns, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma projection (n : V) (v : Fin 3 → V) (s x : V) (i : Fin 3)
    (h : ∀ j, j ≠ i → n ⬝ᵥ v j = 0) :
    n ⬝ᵥ columns v s *ᵥ x = s i * (n ⬝ᵥ v i) * x i := by
  rw [dotProduct_mulVec]
  have hrow (j : Fin 3) : (n ᵥ* columns v s) j = s j * (n ⬝ᵥ v j) := by
    simp only [Matrix.vecMul, columns, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [dotProduct, hrow] at ⊢
  change (∑ j, s j * (n ⬝ᵥ v j) * x j) = _
  apply Finset.sum_eq_single i
  · intro j _ hj
    rw [h j hj, mul_zero, zero_mul]
  · simp

private lemma self_dot_pos {x : V} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private def Fits (red green blue : V) (a b : ℝ) (u w : V) : Prop :=
  u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ u ⬝ᵥ w = 0 ∧ red ⬝ᵥ u = 0 ∧
  green ⬝ᵥ (Real.cos a • u + Real.sin a • w) = 0 ∧
  blue ⬝ᵥ (Real.cos b • u + Real.sin b • w) = 0

-- Column j is a rank-one map that kills the j-th marked direction.
-- Its image is perpendicular to the other two circle normals.
private lemma exists_fit_strict (red green blue : V) (a b : ℝ)
    (htriple : blue ⬝ᵥ red ⨯₃ green ≠ 0)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (ha' : a < Real.pi/2) (hab' : b-a < Real.pi/2) (hb' : Real.pi-b < Real.pi/2) :
    ∃ u w, Fits red green blue a b u w := by
  let n : Fin 3 → V := ![red, green, blue]
  let v : Fin 3 → V := ![green ⨯₃ blue, blue ⨯₃ red, red ⨯₃ green]
  -- The determinants of the doubled-angle directions give positive balancing weights.
  let k : V := ![Real.sin (2*(b-a)), -Real.sin (2*b), Real.sin (2*a)]
  let θ : V := ![0, a, b]
  have hp := Real.pi_pos
  have hk (i : Fin 3) : 0 < k i := by
    fin_cases i
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · change 0 < -Real.sin (2*b)
      rw [← Real.sin_sub_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hkc : ∑ j, Real.cos (2 * θ j) * k j = 0 := by
    rw [Fin.sum_univ_three]
    change Real.cos (2*0) * Real.sin (2*(b-a)) +
      Real.cos (2*a) * (-Real.sin (2*b)) + Real.cos (2*b) * Real.sin (2*a) = 0
    rw [show 2*(b-a) = 2*b-2*a by ring, Real.sin_sub]
    simp
    ring
  have hks : ∑ j, Real.sin (2 * θ j) * k j = 0 := by
    rw [Fin.sum_univ_three]
    change Real.sin (2*0) * Real.sin (2*(b-a)) +
      Real.sin (2*a) * (-Real.sin (2*b)) + Real.sin (2*b) * Real.sin (2*a) = 0
    simp
    ring
  have hdiag (i : Fin 3) : n i ⬝ᵥ v i = blue ⬝ᵥ red ⨯₃ green := by
    fin_cases i
    · exact (triple_product_permutation red green blue).trans
        (triple_product_permutation green blue red)
    · exact triple_product_permutation green blue red
    · rfl
  have horth (i j : Fin 3) (h : j ≠ i) : n i ⬝ᵥ v j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [n, v]
  let c (i : Fin 3) := Real.sqrt (k i / (v i ⬝ᵥ v i))
  have hv (i : Fin 3) : 0 < v i ⬝ᵥ v i := by
    apply self_dot_pos
    intro hv₀
    apply htriple
    rw [← hdiag i, hv₀, dotProduct_zero]
  have hc (i : Fin 3) : 0 < c i :=
    Real.sqrt_pos_of_pos (div_pos (hk i) (hv i))
  let z (i : Fin 3) : V := c i • v i
  have hz (i : Fin 3) : z i ⬝ᵥ z i = k i := by
    simp only [z, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, show c i ^ 2 = k i / (v i ⬝ᵥ v i) from
      Real.sq_sqrt (div_nonneg (hk i).le (hv i).le)]
    exact div_mul_cancel₀ _ (hv i).ne'
  let s : V := fun i => -Real.sin (θ i)
  let t : V := fun i => Real.cos (θ i)
  let U := columns z s
  let W := columns z t
  -- The two quadratic constraints impose equal column lengths and orthogonality.
  let A := Uᵀ * U - Wᵀ * W
  let B := Uᵀ * W + Wᵀ * U
  have hA : A.IsHermitian := by
    change star A = A
    rw [show star A = Aᵀ from Matrix.conjTranspose_eq_transpose_of_trivial A]
    simp [A, Matrix.transpose_mul]
  have hAtr : A.trace = 0 := by
    simp only [A, U, W, trace_sub, trace_columns, hz, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, -(Real.cos (2 * θ j) * k j) := by
        apply Finset.sum_congr rfl
        intro j _
        have he : s j * s j - t j * t j = -Real.cos (2 * θ j) := by
          simp only [s, t, Real.cos_two_mul]
          nlinarith [Real.sin_sq_add_cos_sq (θ j)]
        rw [← sub_mul, he, neg_mul]
      _ = 0 := by rw [Finset.sum_neg_distrib, hkc, neg_zero]
  have hBtr : B.trace = 0 := by
    simp only [B, U, W, trace_add, trace_columns, hz, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j, -(Real.sin (2 * θ j) * k j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← add_mul]
        simp only [s, t, Real.sin_two_mul]
        ring
      _ = 0 := by rw [Finset.sum_neg_distrib, hks, neg_zero]
  obtain ⟨x, hx, hxA, hxB⟩ := common_zero hA hAtr hBtr
  let u := U *ᵥ x
  let w := W *ᵥ x
  have hlen : u ⬝ᵥ u = w ⬝ᵥ w := by
    simpa only [A, quad, sub_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dot_mulVec_transpose, sub_eq_zero, u, w] using hxA
  have huw : u ⬝ᵥ w = 0 := by
    simp only [B, quad, add_mulVec, dotProduct_add, ← mulVec_mulVec,
      dot_mulVec_transpose] at hxB
    change u ⬝ᵥ w + w ⬝ᵥ u = 0 at hxB
    rw [dotProduct_comm w u] at hxB
    linarith
  have hzort (i j : Fin 3) (h : j ≠ i) : n i ⬝ᵥ z j = 0 := by
    simp [z, dotProduct_smul, horth i j h]
  have hU (i : Fin 3) : n i ⬝ᵥ u = s i * (n i ⬝ᵥ z i) * x i :=
    projection (n i) z s x i (hzort i)
  have hW (i : Fin 3) : n i ⬝ᵥ w = t i * (n i ⬝ᵥ z i) * x i :=
    projection (n i) z t x i (hzort i)
  have hu : u ≠ 0 := by
    intro hu
    have hw : w = 0 := dotProduct_self_eq_zero.mp (by simpa [hu] using hlen.symm)
    apply hx
    funext i
    have hzi : n i ⬝ᵥ z i ≠ 0 := by
      simp only [z, dotProduct_smul, smul_eq_mul, hdiag]
      exact mul_ne_zero (hc i).ne' htriple
    have heU : (n i ⬝ᵥ z i) * (s i * x i) = 0 := by
      calc
        _ = s i * (n i ⬝ᵥ z i) * x i := by ring
        _ = _ := (hU i).symm.trans (by simp [hu])
    have heW : (n i ⬝ᵥ z i) * (t i * x i) = 0 := by
      calc
        _ = t i * (n i ⬝ᵥ z i) * x i := by ring
        _ = _ := (hW i).symm.trans (by simp [hw])
    have hsu := (mul_eq_zero.mp heU).resolve_left hzi
    have htw := (mul_eq_zero.mp heW).resolve_left hzi
    change x i = 0
    simp only [s, t] at hsu htw
    linear_combination -x i * (Real.sin_sq_add_cos_sq (θ i)) -
      Real.sin (θ i) * hsu + Real.cos (θ i) * htw
  have hinc (i : Fin 3) :
      n i ⬝ᵥ (Real.cos (θ i) • u + Real.sin (θ i) • w) = 0 := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hU, hW, s, t]
    ring
  let ρ := Real.sqrt (u ⬝ᵥ u)
  have hρ : 0 < ρ := Real.sqrt_pos_of_pos (self_dot_pos hu)
  have hρ₂ : ρ ^ 2 = u ⬝ᵥ u := Real.sq_sqrt (self_dot_pos hu).le
  have hunit : ρ⁻¹ * (ρ⁻¹ * (u ⬝ᵥ u)) = 1 := by
    rw [← hρ₂]
    field_simp
  have hscale (i : Fin 3) :
      n i ⬝ᵥ (Real.cos (θ i) • (ρ⁻¹ • u) + Real.sin (θ i) • (ρ⁻¹ • w)) = 0 := by
    rw [smul_comm (Real.cos (θ i)), smul_comm (Real.sin (θ i)), ← smul_add,
      dotProduct_smul, hinc i, smul_zero]
  have hr := hscale 0
  change red ⬝ᵥ (Real.cos 0 • (ρ⁻¹ • u) + Real.sin 0 • (ρ⁻¹ • w)) = 0 at hr
  refine ⟨ρ⁻¹ • u, ρ⁻¹ • w, ?_⟩
  refine ⟨?_, ?_, ?_, by simpa using hr, hscale 1, hscale 2⟩
  · simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul] using hunit
  · simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hlen] using hunit
  · simp [smul_dotProduct, dotProduct_smul, huw]

private lemma continuous_dot {X : Type*} [TopologicalSpace X] {u v : X → V}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => u x ⬝ᵥ v x) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hv)

private lemma coord_bounds {x : V} (hx : x ⬝ᵥ x = 1) (i : Fin 3) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have hsq : x i ^ 2 ≤ 1 := by
    rw [pow_two, ← hx]
    exact Finset.single_le_sum (f := fun j => x j * x j)
      (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  apply abs_le.mp
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  simpa only [sq_abs, one_pow] using hsq

private lemma isClosed_exists_fit (red green : V) {blue : ℝ → V} {a b : ℝ → ℝ}
    (hblue : Continuous blue) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {t | ∃ u w, Fits red green (blue t) (a t) (b t) u w} := by
  let C : Set (V × V) := Icc (fun _ => -1, fun _ => -1) (fun _ => 1, fun _ => 1)
  let : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_Icc
  let u (q : ℝ × C) := q.2.val.1
  let w (q : ℝ × C) := q.2.val.2
  have hu : Continuous u := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hw : Continuous w := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  let S : Set (ℝ × C) :=
    {q | Fits red green (blue q.1) (a q.1) (b q.1) (u q) (w q)}
  have hg : Continuous (fun q : ℝ × C =>
      Real.cos (a q.1) • u q + Real.sin (a q.1) • w q) := by fun_prop
  have hb' : Continuous (fun q : ℝ × C =>
      Real.cos (b q.1) • u q + Real.sin (b q.1) • w q) := by fun_prop
  have hs : IsClosed S :=
    (isClosed_eq (continuous_dot hu hu) continuous_const).inter
      ((isClosed_eq (continuous_dot hw hw) continuous_const).inter
      ((isClosed_eq (continuous_dot hu hw) continuous_const).inter
      ((isClosed_eq (continuous_dot continuous_const hu) continuous_const).inter
      ((isClosed_eq (continuous_dot continuous_const hg) continuous_const).inter
        (isClosed_eq (continuous_dot (hblue.comp continuous_fst) hb') continuous_const)))))
  convert isClosedMap_fst_of_compactSpace S hs using 1
  ext t
  constructor
  · rintro ⟨x, y, h⟩
    have hx := coord_bounds h.1
    have hy := coord_bounds h.2.1
    have hmem : (x,y) ∈ C :=
      ⟨⟨fun i => (hx i).1, fun i => (hy i).1⟩, ⟨fun i => (hx i).2, fun i => (hy i).2⟩⟩
    exact ⟨(t, ⟨(x, y), hmem⟩), h, rfl⟩
  · rintro ⟨⟨q, Q⟩, h, rfl⟩
    exact ⟨Q.val.1, Q.val.2, h⟩

private noncomputable def blend (x y t : ℝ) : ℝ := (1-t)*x + t*y

private lemma blend_pos {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (ht : 0 < t) (ht' : t ≤ 1) : 0 < blend x y t :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hx) (mul_pos ht hy)

private lemma exists_fit (red green blue : V) (a b : ℝ)
    (hr : red ⬝ᵥ red = 1) (hg : green ⬝ᵥ green = 1)
    (hrg : |red ⬝ᵥ green| < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (ha' : a ≤ Real.pi/2) (hab' : b-a ≤ Real.pi/2) (hb' : Real.pi-b ≤ Real.pi/2) :
    ∃ u w, Fits red green blue a b u w := by
  let n := red ⨯₃ green
  have hn : 0 < n ⬝ᵥ n := by
    have hh := abs_lt.mp hrg
    have hmul := mul_pos (sub_pos.mpr hh.2) (show 0 < 1 + red ⬝ᵥ green by linarith [hh.1])
    change 0 < (red ⨯₃ green) ⬝ᵥ (red ⨯₃ green)
    rw [cross_dot_cross, hr, hg, dotProduct_comm green red]
    nlinarith
  -- Perturb coplanar normals and move the three gaps toward equal spacing.
  let blue' (t : ℝ) : V := if blue ⬝ᵥ n = 0 then blue + t • n else blue
  let a' := blend a (Real.pi/3)
  let b' := blend b (2*Real.pi/3)
  have hblue' : Continuous blue' := by
    by_cases h : blue ⬝ᵥ n = 0
    · simp only [blue', if_pos h]
      fun_prop
    · simpa [blue', h] using (continuous_const : Continuous fun _ : ℝ => blue)
  have hac : Continuous a' := by
    change Continuous (fun t : ℝ => (1-t)*a + t*(Real.pi/3))
    fun_prop
  have hbc : Continuous b' := by
    change Continuous (fun t : ℝ => (1-t)*b + t*(2*Real.pi/3))
    fun_prop
  have htriple (t : ℝ) (ht : 0 < t) : blue' t ⬝ᵥ n ≠ 0 := by
    by_cases h : blue ⬝ᵥ n = 0
    · rw [show blue' t = blue + t • n from if_pos h, add_dotProduct, smul_dotProduct, h, zero_add]
      exact (mul_pos ht hn).ne'
    · simp [blue', h]
  let S : Set ℝ := {t | ∃ u w, Fits red green (blue' t) (a' t) (b' t) u w}
  have hS : IsClosed S := isClosed_exists_fit red green hblue' hac hbc
  have hp := Real.pi_pos
  have hsub : Ioc (0 : ℝ) 1 ⊆ S := by
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2
    have h₁ : 0 < a' t := blend_pos ha.le (by linarith) ht₀ ht₁
    have h₂ : a' t < b' t := by
      apply sub_pos.mp
      convert blend_pos (sub_nonneg.mpr hab.le)
        (show 0 < 2*Real.pi/3 - Real.pi/3 by linarith) ht₀ ht₁ using 1
      dsimp [a', b', blend]
      ring
    have h₃ : b' t < Real.pi := by
      apply sub_pos.mp
      convert blend_pos (sub_nonneg.mpr hb.le)
        (show 0 < Real.pi - 2*Real.pi/3 by linarith) ht₀ ht₁ using 1
      dsimp [b', blend]
      ring
    have h₄ : a' t < Real.pi/2 := by
      apply sub_pos.mp
      convert blend_pos (sub_nonneg.mpr ha')
        (show 0 < Real.pi/2 - Real.pi/3 by linarith) ht₀ ht₁ using 1
      dsimp [a', blend]
      ring
    have h₅ : b' t - a' t < Real.pi/2 := by
      apply sub_pos.mp
      convert blend_pos (sub_nonneg.mpr hab')
        (show 0 < Real.pi/2 - (2*Real.pi/3 - Real.pi/3) by linarith) ht₀ ht₁ using 1
      dsimp [a', b', blend]
      ring
    have h₆ : Real.pi - b' t < Real.pi/2 := by
      apply sub_pos.mp
      convert blend_pos (sub_nonneg.mpr hb')
        (show 0 < Real.pi/2 - (Real.pi - 2*Real.pi/3) by linarith) ht₀ ht₁ using 1
      dsimp [b', blend]
      ring
    exact exists_fit_strict red green (blue' t) (a' t) (b' t)
      (htriple t ht₀) h₁ h₂ h₃ h₄ h₅ h₆
  have hz : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hzero : (0 : ℝ) ∈ S := closure_minimal hsub hS hz
  change (∃ u w, Fits red green (blue' 0) (a' 0) (b' 0) u w) at hzero
  simpa [blue', a', b', blend] using hzero

end OMA.Mo433804

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro red green blue hr hg _ hrg _ _ a b ha hab hb ha' hab' hb'
  exact OMA.Mo433804.exists_fit red green blue a b hr hg hrg ha hab hb ha' hab' hb'
