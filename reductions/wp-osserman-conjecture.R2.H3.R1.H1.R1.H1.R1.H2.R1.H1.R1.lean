import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1

-- Credit: @bigdegenenergy
namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators

private abbrev V := Fin 16 → ℝ
private abbrev M := Matrix (Fin 16) (Fin 16) ℝ
private abbrev Tensor := Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ

private def q (u : V) : ℝ := ∑ i, u i * u i

private noncomputable def tangent (u : V) : M := q u • 1 - Matrix.vecMulVec u u

private noncomputable def jac (R : Tensor) (u : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

private def Curv (R : Tensor) : Prop :=
  (∀ i j k l, R i j k l = -R j i k l) ∧
  (∀ i j k l, R i j k l = -R i j l k) ∧
  (∀ i j k l, R i j k l + R j k i l + R k i j l = 0)

private noncomputable def quad (B : Tensor) (u : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * B i l j k

private theorem q_scale (a : ℝ) (u : V) : q (a • u) = a * a * q u := by
  simp only [q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem q_pos {u : V} (hu : u ≠ 0) : 0 < q u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  exact lt_of_lt_of_le (mul_self_pos.2 hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i))

/-- A nonzero vector can be rescaled onto the unit sphere. -/
theorem exists_unit_scale {u : V} (h : u ≠ 0) : ∃ a : ℝ, a ≠ 0 ∧ q (a • u) = 1 := by
  let a := (Real.sqrt (q u))⁻¹
  have hq := q_pos h
  refine ⟨a, inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hq)), ?_⟩
  rw [q_scale]
  dsimp [a]
  field_simp
  rw [Real.sq_sqrt hq.le]

private abbrev Projections := ℝ → V → M

private def Spectral (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections) : Prop :=
  ∀ u, q u = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
      (E t u).trace = (m t : ℝ) ∧ jac R u * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

private noncomputable def filterJac (A P : M) (r : ℝ) : List ℝ → M
  | [] => P
  | a :: L => (A - (a * r) • 1) * filterJac A P r L

private theorem filterJac_unit {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (h : Spectral R σ m E) {u : V} (hu : q u = 1)
    (L : List ℝ) :
    filterJac (jac R u) (tangent u) (q u) L =
      ∑ t ∈ σ, (L.map (fun a => t - a)).prod • E t u := by
  induction L with
  | nil => simpa [filterJac, tangent, hu] using (h u hu).2.2.symm
  | cons a L ih =>
      rw [filterJac, ih, hu, mul_one, Finset.mul_sum]
      simp only [List.map_cons, List.prod_cons]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, ((h u hu).1 t ht).2.2.2,
        ← sub_smul, smul_smul, mul_comm ((List.map (fun a => t - a) L).prod)]

private theorem filtered {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (h : Spectral R σ m E) {u : V} (hu : q u = 1)
    (t : ℝ) (ht : t ∈ σ) (L : List ℝ) (hL : ∀ s, s ∈ L ↔ s ∈ σ ∧ s ≠ t) :
    filterJac (jac R u) (tangent u) (q u) L = (L.map (fun a => t - a)).prod • E t u := by
  rw [filterJac_unit h hu]
  refine Finset.sum_eq_single_of_mem t ht fun s hs hst => ?_
  have hzero : 0 ∈ L.map (fun a => s - a) :=
    List.mem_map.2 ⟨s, (hL s).2 ⟨hs, hst⟩, sub_self s⟩
  rw [List.prod_eq_zero hzero, zero_smul]

private theorem filter_coeff (t : ℝ) (L : List ℝ)
    (hL : ∀ s ∈ L, s ≠ t) : (L.map (fun a => t - a)).prod ≠ 0 := by
  intro hz
  have h := List.prod_eq_zero_iff.1 hz
  obtain ⟨a, ha, hzero⟩ := List.mem_map.1 h
  exact hL a ha (sub_eq_zero.1 hzero).symm

private theorem proj_kills {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (h : Spectral R σ m E) {u : V} (hu : q u = 1)
    (t : ℝ) (ht : t ∈ σ) : (E t u).mulVec u = 0 := by
  have e : E t u * (1 - Matrix.vecMulVec u u) = E t u := by
    rw [← (h u hu).2.2, Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem t ht]
    · exact ((h u hu).1 t ht).2.1
    · exact fun s hs hst => (h u hu).2.1 t ht s hs hst.symm
  have hv : (1 - Matrix.vecMulVec u u : M).mulVec u = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    have hd : dotProduct u u = 1 := hu
    rw [hd, MulOpposite.op_one, one_smul, sub_self]
  rw [← e, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

private theorem jac_tangent {R : Tensor} (hR : Curv R) {u : V} (hu : q u = 1) :
    jac R u * tangent u = jac R u := by
  rw [tangent, hu, one_smul]
  exact OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.mul_tan
    (OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.jac_self hR.1 u)

private theorem tangent_quad (u : V) :
    tangent u = quad (fun i l j k =>
      (if i = l then 1 else 0) * (if j = k then 1 else 0) -
      (if j = l then 1 else 0) * (if i = k then 1 else 0)) u := by
  classical
  ext l i
  simp only [tangent, quad, q, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Matrix.vecMulVec_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = l
    · subst l
      simp [mul_ite, Finset.sum_ite_eq]
    · simp [e, Ne.symm e]
  · simp [mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem quad_add (B C : Tensor) (u : V) :
    quad (fun i l j k => B i l j k + C i l j k) u = quad B u + quad C u := by
  ext l i
  simp only [quad, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem quad_smul (a : ℝ) (B : Tensor) (u : V) :
    quad (fun i l j k => a * B i l j k) u = a • quad B u := by
  ext l i
  simp only [quad, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem jac_quad (R : Tensor) (u : V) :
    jac R u = quad (fun i l j k => R i j k l) u := rfl

open MvPolynomial

private abbrev P := MvPolynomial (Fin 16) ℝ

private theorem degree_two_singles {d : Fin 16 →₀ ℕ} (hd : d.degree = 2) :
    ∃ j k, d = Finsupp.single j 1 + Finsupp.single k 1 := by
  have hc : d.toMultiset.card = 2 := by
    rw [Finsupp.card_toMultiset]
    exact hd
  obtain ⟨j, k, hjk⟩ := Multiset.card_eq_two.1 hc
  refine ⟨j, k, ?_⟩
  apply (Multiset.toFinsupp (α := Fin 16)).symm.injective
  simpa [Finsupp.toMultiset_add, Finsupp.toMultiset_single] using hjk

private theorem quad_coeffs {p : P} (hp : p.IsHomogeneous 2) :
    ∃ b : Fin 16 → Fin 16 → ℝ, p = ∑ j, ∑ k, X j * X k * C (b j k) := by
  classical
  have repr (d : Fin 16 →₀ ℕ) (hd : d.degree = 2) :
      ∃ b : Fin 16 → Fin 16 → ℝ,
        monomial d (coeff d p) = ∑ j, ∑ k, X j * X k * C (b j k) := by
    obtain ⟨a, b, hab⟩ := degree_two_singles hd
    let c := coeff d p
    refine ⟨fun j k => if j = a then if k = b then c else 0 else 0, ?_⟩
    change monomial d c = _
    rw [hab, monomial_single_add, ← C_mul_X_eq_monomial, pow_one]
    simp only [apply_ite, map_zero, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have sum_repr (s : Finset (Fin 16 →₀ ℕ)) (hs : ∀ d ∈ s, d.degree = 2) :
      ∃ b : Fin 16 → Fin 16 → ℝ,
        ∑ d ∈ s, monomial d (coeff d p) = ∑ j, ∑ k, X j * X k * C (b j k) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert d s hds ih =>
        obtain ⟨b, hb⟩ := repr d (hs d (Finset.mem_insert_self d s))
        obtain ⟨c, hc⟩ := ih fun e he => hs e (Finset.mem_insert_of_mem he)
        refine ⟨fun j k => b j k + c j k, ?_⟩
        rw [Finset.sum_insert hds, hb, hc]
        simp only [map_add, mul_add, Finset.sum_add_distrib]
  rw [← homogeneousComponent_eq_self hp, homogeneousComponent_apply]
  exact sum_repr _ (fun _ hd => (Finset.mem_filter.1 hd).2)

private theorem homogeneous_quotient {f g : P} {n : ℕ}
    (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous (n+2)) (hd : f ∣ g) :
    ∃ h : P, h.IsHomogeneous 2 ∧ g = f * h := by
  obtain ⟨h, e⟩ := hd
  refine ⟨homogeneousComponent 2 h, homogeneousComponent_isHomogeneous _ h, ?_⟩
  have eq := congrArg (homogeneousComponent (n+2)) e
  rw [homogeneousComponent_eq_self hg] at eq
  rw [← sum_homogeneousComponent (φ := h), Finset.mul_sum, map_sum] at eq
  rw [eq]
  by_cases hn : 2 ∈ Finset.range (h.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem 2 hn]
    · exact homogeneousComponent_eq_self (hf.mul (homogeneousComponent_isHomogeneous _ h))
    · intro i hi hi2
      rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous _ h)),
        if_neg (by omega)]
  · have hzero : homogeneousComponent 2 h = 0 :=
      homogeneousComponent_eq_zero 2 h (by simpa using hn)
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous _ h)),
      if_neg (by
        intro eq
        have e : i = 2 := by omega
        exact hn (e ▸ hi))]

private abbrev PM := Matrix (Fin 16) (Fin 16) P

private noncomputable def polyNorm : P := ∑ i : Fin 16, X i * X i

private noncomputable def polyJac (R : Tensor) : PM :=
  Matrix.of fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)

private noncomputable def polyTangent : PM := polyNorm • 1 - Matrix.vecMulVec X X

private noncomputable def polyFilter (R : Tensor) : List ℝ → PM
  | [] => polyTangent
  | a :: L => (polyJac R - (C a * polyNorm) • 1) * polyFilter R L

private theorem polyNorm_hom : polyNorm.IsHomogeneous 2 := by
  exact IsHomogeneous.sum _ _ _ fun i _ =>
    (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

private theorem polyJac_hom (R : Tensor) (l i : Fin 16) :
    ((polyJac R) l i).IsHomogeneous 2 := by
  change (∑ j, ∑ k, X j * X k * C (R i j k l)).IsHomogeneous 2
  exact IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun k _ =>
    ((isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ k)).mul (isHomogeneous_C _ _)

private theorem scalar_hom {p : P} (hp : p.IsHomogeneous 2) (l i : Fin 16) :
    ((p • (1 : PM)) l i).IsHomogeneous 2 := by
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs
  · simpa only [mul_one] using hp
  · rw [mul_zero]
    exact isHomogeneous_zero (Fin 16) ℝ 2

private theorem matrix_mul_hom {A B : PM} {a b : ℕ}
    (hA : ∀ i j, (A i j).IsHomogeneous a) (hB : ∀ i j, (B i j).IsHomogeneous b) (i j : Fin 16) :
    ((A * B) i j).IsHomogeneous (a+b) := by
  rw [Matrix.mul_apply]
  exact IsHomogeneous.sum _ _ _ fun k _ => (hA i k).mul (hB k j)

private theorem filter_hom (R : Tensor) (L : List ℝ) (i j : Fin 16) :
    (polyFilter R L i j).IsHomogeneous (2 * L.length + 2) := by
  induction L generalizing i j with
  | nil =>
      rw [polyFilter, polyTangent, Matrix.sub_apply, Matrix.vecMulVec_apply]
      exact (scalar_hom polyNorm_hom i j).sub ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j))
  | cons a L ih =>
      have hs : ∀ i j, ((polyJac R - (C a * polyNorm) • (1 : PM)) i j).IsHomogeneous 2 := by
        intro i j
        rw [Matrix.sub_apply]
        exact (polyJac_hom R i j).sub (scalar_hom (polyNorm_hom.C_mul a) i j)
      rw [polyFilter, List.length_cons, show 2 * (L.length+1) + 2 = 2 + (2 * L.length + 2) by omega]
      exact matrix_mul_hom hs ih i j

private theorem eval_norm (u : V) : eval u polyNorm = q u := by
  simp [polyNorm, q]

private theorem eval_jac (R : Tensor) (u : V) : (polyJac R).map (eval u) = jac R u := by
  ext l i
  simp [polyJac, jac]

private theorem eval_filter (R : Tensor) (u : V) (L : List ℝ) :
    (polyFilter R L).map (eval u) = filterJac (jac R u) (tangent u) (q u) L := by
  induction L with
  | nil =>
      ext l i
      by_cases e : l = i <;> simp [polyFilter, filterJac, polyTangent, tangent,
      Matrix.vecMulVec_apply, eval_norm, e]
  | cons a L ih =>
      rw [polyFilter, Matrix.map_mul, ih, filterJac]
      congr 1
      ext l i
      by_cases e : l = i <;> simp [polyJac, jac, eval_norm, e]

private theorem matrix_quotient (A : PM) (d : ℕ)
    (hA : ∀ l i, (A l i).IsHomogeneous (2*d+2))
    (hD : ∀ l i, polyNorm ^ d ∣ A l i) :
    ∃ B : Tensor, ∀ u, A.map (eval u) = q u ^ d • quad B u := by
  have h (l i : Fin 16) : ∃ b : Fin 16 → Fin 16 → ℝ,
      A l i = polyNorm ^ d * (∑ j, ∑ k, X j * X k * C (b j k)) := by
    obtain ⟨p, hp, he⟩ := homogeneous_quotient (polyNorm_hom.pow d) (hA l i) (hD l i)
    obtain ⟨b, hb⟩ := quad_coeffs hp
    exact ⟨b, he.trans (congrArg (fun x => polyNorm ^ d * x) hb)⟩
  choose b hb using h
  refine ⟨fun i l j k => b l i j k, fun u => ?_⟩
  ext l i
  simp [quad, hb l i, eval_norm]

open scoped Polynomial

private abbrev Rest := MvPolynomial (Fin 15) ℝ

private noncomputable def restNorm : Rest := ∑ i : Fin 15, MvPolynomial.X i * MvPolynomial.X i

private noncomputable def splitEval (z : ℂ) (u : Fin 15 → ℝ) : Polynomial Rest →+* ℂ :=
  Polynomial.eval₂RingHom (Complex.ofRealHom.comp (MvPolynomial.eval u)) z

private theorem splitEval_C (z : ℂ) (u : Fin 15 → ℝ) (a : Rest) :
    splitEval z u (Polynomial.C a) = (MvPolynomial.eval u a : ℂ) :=
  Polynomial.eval₂_C _ _

private theorem splitEval_X (z : ℂ) (u : Fin 15 → ℝ) :
    splitEval z u Polynomial.X = z := Polynomial.eval₂_X _ _

private theorem split_eval (z : ℂ) (u : Fin 15 → ℝ) (p : P) :
    splitEval z u (finSuccEquiv ℝ 15 p) = MvPolynomial.aeval (Fin.cons z fun i => (u i : ℂ)) p := by
  have e : (splitEval z u).comp (finSuccEquiv ℝ 15).toRingHom =
      (MvPolynomial.aeval (Fin.cons z fun i => (u i : ℂ))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun (finSuccEquiv_comp_C_eq_C (R := ℝ) 15) c
      change (finSuccEquiv ℝ 15).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c at hc
      have he := congrArg (finSuccEquiv ℝ 15) hc
      rw [AlgEquiv.apply_symm_apply] at he
      change splitEval z u (finSuccEquiv ℝ 15 (MvPolynomial.C c)) = _
      rw [← he, splitEval_C, MvPolynomial.eval_C]
      change ↑c = MvPolynomial.aeval (Fin.cons z fun i => (u i : ℂ)) (MvPolynomial.C c)
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [splitEval, finSuccEquiv_X_zero]
      · simp [splitEval, finSuccEquiv_X_succ]
  exact RingHom.congr_fun e p

private theorem split_norm :
    finSuccEquiv ℝ 15 polyNorm = Polynomial.X ^ 2 + Polynomial.C restNorm := by
  rw [polyNorm, Fin.sum_univ_succ]
  simp only [map_add, map_sum, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ, restNorm, pow_two]

private noncomputable def slice (p : P) (u : Fin 15 → ℝ) : Polynomial ℂ :=
  (finSuccEquiv ℝ 15 p).map (Complex.ofRealHom.comp (MvPolynomial.eval u))

/-- Fix the last fifteen coordinates at positive real values. At each root of the
specialized squared norm, the derivatives in the first coordinate vanish below order d. -/
private def VanishesTo (d : ℕ) (p : P) : Prop :=
  ∀ (u : Fin 15 → ℝ), (∀ i, 0 < u i) → ∀ z : ℂ,
    z ^ 2 = -(↑(∑ i, u i * u i) : ℂ) → ∀ k < d,
      (Polynomial.derivative^[k] (slice p u)).eval z = 0

private theorem root_power_of_jets {F : Polynomial ℂ} {z : ℂ} {d : ℕ}
    (h : ∀ k < d, (Polynomial.derivative^[k] F).eval z = 0) :
    (Polynomial.X - Polynomial.C z) ^ d ∣ F := by
  by_cases hf : F = 0
  · simp [hf]
  rw [← Polynomial.le_rootMultiplicity_iff hf]
  by_contra! hd
  have e : F.rootMultiplicity z < F.rootMultiplicity z :=
    Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hf
      (fun k hk => h k (lt_of_le_of_lt hk hd))
  exact (lt_irrefl _ e)

private theorem two_roots (F : Polynomial ℂ) (d : ℕ) (r : ℝ) (hr : 0 < r)
    (h : ∀ z : ℂ, z ^ 2 = -(r : ℂ) → ∀ k < d, (Polynomial.derivative^[k] F).eval z = 0) :
    (Polynomial.X ^ 2 + Polynomial.C (r : ℂ)) ^ d ∣ F := by
  let z : ℂ := (Real.sqrt r : ℂ) * Complex.I
  have hsq : z ^ 2 = -(r : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr.le, mul_neg_one]
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hr).ne') Complex.I_ne_zero
  have hne : z - (-z) ≠ 0 := by
    rw [sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero hz
  have hc := Polynomial.isCoprime_X_sub_C_of_isUnit_sub hne.isUnit
  have hd := (hc.pow (m := d) (n := d)).mul_dvd (root_power_of_jets (h z hsq))
    (root_power_of_jets (h (-z) (by rwa [neg_sq])))
  have e : (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (-z)) =
      Polynomial.X ^ 2 + Polynomial.C (r : ℂ) := by
    rw [map_neg]
    have he : (Polynomial.C z)^2 = -(Polynomial.C (r : ℂ)) := by
      rw [← map_pow, hsq, map_neg]
    linear_combination -he
  rwa [← mul_pow, e] at hd

theorem dvd_norm_pow_of_jets {d : ℕ} {p : P} (h : VanishesTo d p) : polyNorm ^ d ∣ p := by
  let F := finSuccEquiv ℝ 15 p
  let Q : Polynomial Rest := Polynomial.X ^ 2 + Polynomial.C restNorm
  have hQ : Q.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hQd : (Q ^ d).Monic := hQ.pow _
  let D := F %ₘ (Q ^ d)
  have hD : D = 0 := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    refine MvPolynomial.funext_set _ (fun _ => Set.Ioi_infinite (0 : ℝ)) fun u hu => ?_
    let f := Complex.ofRealHom.comp (MvPolynomial.eval u)
    have hp : ∀ i, 0 < u i := fun i => hu i (Set.mem_univ _)
    have hr : 0 < ∑ i, u i * u i :=
      lt_of_lt_of_le (mul_pos (hp 0) (hp 0)) (Finset.single_le_sum
        (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ 0))
    have hmap : Q.map f = Polynomial.X ^ 2 + Polynomial.C (↑(∑ i, u i * u i) : ℂ) := by
      change (Polynomial.X ^ 2 + Polynomial.C restNorm).map f = _
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      congr 1
      simp [f, restNorm]
    have hdiv : (Polynomial.map f (Q ^ d)) ∣ Polynomial.map f F := by
      rw [Polynomial.map_pow, hmap]
      exact two_roots (slice p u) d _ hr (h u hp)
    have hzero : D.map f = 0 := by
      change (F %ₘ (Q ^ d)).map f = 0
      rw [Polynomial.map_modByMonic f hQd]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQd.map f)).2 hdiv
    have hz := congrArg (fun g : Polynomial ℂ => g.coeff n) hzero
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hz
    have he : ((MvPolynomial.eval u (D.coeff n) : ℝ) : ℂ) = 0 := hz
    simpa using he
  obtain ⟨g, hg⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hQd).1 hD
  refine ⟨(finSuccEquiv ℝ 15).symm g, (finSuccEquiv ℝ 15).injective ?_⟩
  have he : finSuccEquiv ℝ 15 polyNorm = Q := split_norm
  simpa only [map_mul, map_pow, AlgEquiv.apply_symm_apply, he] using hg

theorem dvd_norm_of_null {p : P}
    (h : ∀ z : Fin 16 → ℂ, MvPolynomial.aeval z polyNorm = 0 → MvPolynomial.aeval z p = 0) :
    polyNorm ∣ p := by
  rw [← pow_one polyNorm]
  apply dvd_norm_pow_of_jets
  intro u hu z hz k hk
  have h0 : k = 0 := by omega
  subst k
  simp only [Function.iterate_zero_apply]
  rw [show (slice p u).eval z = splitEval z u (finSuccEquiv ℝ 15 p) by
    exact (Polynomial.eval₂_eq_eval_map _).symm, split_eval]
  apply h
  rw [← split_eval, split_norm, map_add, map_pow, splitEval_X, splitEval_C, hz]
  simp [restNorm]

private theorem hom_scale {p : P} {d : ℕ} (hp : p.IsHomogeneous d) (u : V) (a : ℝ) :
    eval (a • u) p = a ^ d * eval u p := by
  classical
  rw [← homogeneousComponent_eq_self hp, homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := (Finset.mem_filter.1 hs).2
  rw [eval_monomial, eval_monomial]
  simp only [Pi.smul_apply, smul_eq_mul, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  change coeff s p * (a ^ s.degree * _) = a ^ d * (coeff s p * _)
  rw [hd]
  ring

private theorem vanish_of_unit {p : P} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : ∀ u : V, q u = 1 → eval u p = 0) : p = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _) fun u hu => ?_
  have hne : u ≠ 0 := by
    intro he
    have e : 0 < u 0 := hu 0 (Set.mem_univ _)
    simp [he] at e
  obtain ⟨a, ha, hunit⟩ := exists_unit_scale hne
  have e := h (a • u) hunit
  rw [hom_scale hp] at e
  rw [map_zero]
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ ha)

private theorem map_smul_mat {K : Type*} [CommRing K] (f : P →+* K) (a : P) (B : PM) :
    (a • B).map f = f a • B.map f := by
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]

private theorem poly_jac_tangent (R : Tensor) (hR : Curv R) :
    polyJac R * polyTangent = polyNorm • polyJac R := by
  apply Matrix.ext
  intro l i
  apply MvPolynomial.funext
  intro u
  change ((polyJac R * polyTangent).map (eval u)) l i = ((polyNorm • polyJac R).map (eval u)) l i
  rw [Matrix.map_mul, eval_jac, map_smul_mat, eval_norm, eval_jac]
  have ht := eval_filter R u []
  change polyTangent.map (eval u) = tangent u at ht
  rw [ht]
  have h0 : (jac R u).mulVec u = 0 := OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.jac_self hR.1 u
  simp [tangent, Matrix.mul_sub, Matrix.mul_vecMulVec, h0]

private theorem map_sub_mat {K : Type*} [CommRing K] (f : P →+* K) (A B : PM) :
    (A - B).map f = A.map f - B.map f := by
  ext i j
  simp

private theorem annihilator_three {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : Projections}
    (hR : Curv R) (h : Spectral R σ m E) (hc : σ.card = 3) :
    ∀ z : Fin 16 → ℂ, MvPolynomial.aeval z polyNorm = 0 →
      ∀ l i, MvPolynomial.aeval z ((polyJac R ^ 3) l i) = 0 := by
  classical
  obtain ⟨a, b, c, _, _, _, eσ⟩ := Finset.card_eq_three.1 hc
  let A := polyJac R
  let fA (x : ℝ) : PM := A - (C x * polyNorm) • 1
  let G : PM := (fA a) * ((fA b) * (A - (C c : P) • polyTangent))
  have hA (x : ℝ) (i j : Fin 16) : (fA x i j).IsHomogeneous 2 := by
    exact (polyJac_hom R i j).sub (scalar_hom (polyNorm_hom.C_mul x) i j)
  have hT (i j : Fin 16) : (polyTangent i j).IsHomogeneous 2 := filter_hom R [] i j
  have hC (i j : Fin 16) : ((A - (C c : P) • polyTangent) i j).IsHomogeneous 2 := by
    exact (polyJac_hom R i j).sub ((hT i j).C_mul c)
  have hG : G = 0 := by
    apply Matrix.ext
    intro l i
    change G l i = 0
    apply vanish_of_unit (matrix_mul_hom (hA a) (matrix_mul_hom (hA b) hC) l i)
    intro u hu
    have hzero : filterJac (jac R u) (tangent u) (q u) [a,b,c] = 0 := by
      rw [filterJac_unit h hu]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' : s ∈ [a,b,c] := by simpa [eσ] using hs
      have hz : 0 ∈ [a,b,c].map (fun t => s - t) := List.mem_map.2 ⟨s,hs',sub_self _⟩
      rw [List.prod_eq_zero hz, zero_smul]
    have hAu (x : ℝ) : (fA x).map (eval u) = jac R u - x • 1 := by
      rw [show fA x = A - (C x * polyNorm) • 1 from rfl, map_sub_mat,
        map_smul_mat, show A = polyJac R from rfl, eval_jac, map_mul, eval_C, eval_norm, hu,
        mul_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have hTu : polyTangent.map (eval u) = tangent u := eval_filter R u []
    have e : G.map (eval u) = 0 := by
      change ((fA a) * ((fA b) * (A - (C c : P) • polyTangent))).map (eval u) = 0
      rw [Matrix.map_mul, Matrix.map_mul, hAu, hAu, map_sub_mat, map_smul_mat,
        show A = polyJac R from rfl, eval_jac, hTu, eval_C]
      simpa only [filterJac, hu, mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        jac_tangent hR hu] using hzero
    exact congrFun (congrFun e l) i
  intro z hz l i
  let f : P →+* ℂ := (MvPolynomial.aeval z).toRingHom
  let W := A.map f
  let T := polyTangent.map f
  have fz : f polyNorm = 0 := hz
  have hAW (x : ℝ) : (fA x).map f = W := by
    rw [show fA x = A - (C x * polyNorm) • 1 from rfl, map_sub_mat, map_smul_mat,
      map_mul, fz, mul_zero, zero_smul, sub_zero]
  have hWt : W * T = 0 := by
    have e := congrArg (fun B : PM => B.map f) (poly_jac_tangent R hR)
    simpa only [Matrix.map_mul, map_smul_mat, fz, zero_smul] using e
  have hzG : G.map f = 0 := by
    rw [hG]
    ext a b
    simp
  change ((fA a) * ((fA b) * (A - (C c : P) • polyTangent))).map f = 0 at hzG
  rw [Matrix.map_mul, Matrix.map_mul, hAW, hAW, map_sub_mat, map_smul_mat,
    show A.map f = W from rfl, show polyTangent.map f = T from rfl,
    Matrix.mul_sub, Matrix.mul_smul, hWt, smul_zero, sub_zero] at hzG
  change ((A ^ 3).map f) l i = 0
  rw [pow_succ, pow_two, Matrix.map_mul, Matrix.map_mul, show A.map f = W from rfl, mul_assoc, hzG]
  rfl

/-- At a complex null vector, the Jacobi matrix has cube zero in the three-eigenvalue case.
The remaining claim for nonsimple eigenvalues is that its square vanishes. -/
def H1 : Prop :=
  ∀ (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections),
    Curv R → Spectral R σ m E → σ.card = 3 → (∀ t ∈ σ, 2 ≤ m t) →
    (∀ z : Fin 16 → ℂ, MvPolynomial.aeval z polyNorm = 0 →
      ∀ l i, MvPolynomial.aeval z ((polyJac R ^ 3) l i) = 0) →
    ∀ z : Fin 16 → ℂ, MvPolynomial.aeval z polyNorm = 0 →
      ∀ l i, MvPolynomial.aeval z ((polyJac R * polyJac R) l i) = 0

/-- With four or more tangent eigenvalues, one spectral numerator vanishes to the order
needed to cancel the squared norm in its denominator. -/
def H2 : Prop :=
  ∀ (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections),
    Curv R → Spectral R σ m E → 4 ≤ σ.card → (∀ t ∈ σ, 1 ≤ m t) →
    ∃ t ∈ σ, ∀ l i, VanishesTo (σ.card - 1) (polyFilter R (σ.erase t).toList l i)

/-- Reconstruct an algebraic curvature tensor from a symmetric quadratic matrix family
that kills its input on the unit sphere. -/
def H3 : Prop :=
  ∀ B : Tensor,
    (∀ u, q u = 1 → (quad B u).transpose = quad B u) →
    (∀ u, q u = 1 → (quad B u).mulVec u = 0) →
    ∃ S, Curv S ∧ ∀ u, jac S u = quad B u

section Projection

private theorem finish_projection (h3 : H3) {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (h : Spectral R σ m E) (t : ℝ) (ht : t ∈ σ)
    (B : Tensor) (hB : ∀ u, q u = 1 → quad B u = E t u) :
    ∃ S, Curv S ∧ ∀ u, q u = 1 → jac S u = E t u := by
  obtain ⟨S, hS, he⟩ := h3 B
    (fun u hu => by rw [hB u hu]; exact ((h u hu).1 t ht).1)
    (fun u hu => by rw [hB u hu]; exact proj_kills h hu t ht)
  exact ⟨S, hS, fun u hu => (he u).trans (hB u hu)⟩

private theorem from_filter (h3 : H3) {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (h : Spectral R σ m E) {t : ℝ} (ht : t ∈ σ)
    (L : List ℝ) (hL : ∀ s, s ∈ L ↔ s ∈ σ ∧ s ≠ t) (B : Tensor)
    (hB : ∀ u, q u = 1 → filterJac (jac R u) (tangent u) (q u) L = quad B u) :
    ∃ S, Curv S ∧ ∀ u, q u = 1 → jac S u = E t u := by
  let c := (L.map (fun a => t - a)).prod
  have hc : c ≠ 0 := filter_coeff t L (fun s hs => ((hL s).1 hs).2)
  refine finish_projection h3 h t ht (fun i l j k => c⁻¹ * B i l j k) fun u hu => ?_
  rw [quad_smul, ← hB u hu, filtered h hu t ht L hL]
  change c⁻¹ • (c • E t u) = E t u
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem from_square (h3 : H3) {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (hR : Curv R) (h : Spectral R σ m E) (hc : σ.card = 3)
    (B : Tensor) (hB : ∀ u, jac R u * jac R u = q u • quad B u) :
    ∃ t ∈ σ, ∃ S, Curv S ∧ ∀ u, q u = 1 → jac S u = E t u := by
  classical
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < σ.card by omega)
  have hh := Finset.card_erase_add_one ht
  obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 (show (σ.erase t).card = 2 by omega)
  let C : Tensor := fun i l j k => (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)
  refine ⟨t, ht, from_filter h3 h ht [a, b] ?_
    (fun i l j k => (B i l j k + (-(a+b)) * R i j k l) + (a*b) * C i l j k) ?_⟩
  · intro s
    rw [← and_comm, ← Finset.mem_erase, hab]
    simp
  · intro u hu
    rw [quad_add, quad_add, quad_smul, quad_smul, ← jac_quad]
    change _ = quad B u + (-(a+b)) • jac R u + (a*b) • quad C u
    rw [← show tangent u = quad C u from tangent_quad u]
    simp only [filterJac, hu, mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, jac_tangent hR hu, hB, one_smul]
    module

end Projection

theorem main : H1 → H2 → H3 →
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 R σ m E hR hm h hs
  change Curv R at hR
  change Spectral R σ m E at h
  change ∃ t ∈ σ, ∃ S, Curv S ∧ ∀ u, q u = 1 → jac S u = E t u
  rcases hs with ⟨hc, hns⟩ | hc
  · obtain ⟨B, hB⟩ := matrix_quotient (polyJac R * polyJac R) 1
      (matrix_mul_hom (polyJac_hom R) (polyJac_hom R)) (fun l i => by
        rw [pow_one]
        exact dvd_norm_of_null (fun z hz => h1 R σ m E hR h hc hns (annihilator_three hR h hc) z hz l i))
    refine from_square h3 hR h hc B (fun u => ?_)
    simpa only [Matrix.map_mul, eval_jac, pow_one] using hB u
  · obtain ⟨t, ht, hD⟩ := h2 R σ m E hR h hc hm
    have hl : (σ.erase t).toList.length = σ.card - 1 := by
      rw [Finset.length_toList]
      have := Finset.card_erase_add_one ht
      omega
    obtain ⟨B, hB⟩ := matrix_quotient (polyFilter R (σ.erase t).toList) (σ.card - 1)
      (fun l i => hl ▸ filter_hom R (σ.erase t).toList l i)
      (fun l i => dvd_norm_pow_of_jets (hD l i))
    refine ⟨t, ht, from_filter h3 h ht (σ.erase t).toList (fun s => ?_) B (fun u hu => ?_)⟩
    · simp [and_comm]
    · simpa only [eval_filter, hu, one_pow, one_smul] using hB u

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
