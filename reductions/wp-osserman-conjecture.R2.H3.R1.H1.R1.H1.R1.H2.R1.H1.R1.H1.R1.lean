import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators
open MvPolynomial
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1 (exists_unit_scale)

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

private abbrev Projections := ℝ → V → M

private def Spectral (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections) : Prop :=
  ∀ u, q u = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧
      (E t u).trace = (m t : ℝ) ∧ jac R u * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

private theorem jac_tangent {R : Tensor} (hR : Curv R) {u : V} (hu : q u = 1) :
    jac R u * tangent u = jac R u := by
  rw [tangent, hu, one_smul]
  exact OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1.mul_tan
    (OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1.jac_self hR.1 u)

private abbrev P := MvPolynomial (Fin 16) ℝ
private abbrev PM := Matrix (Fin 16) (Fin 16) P

private noncomputable def polyNorm : P := ∑ i : Fin 16, X i * X i

private noncomputable def polyJac (R : Tensor) : PM :=
  Matrix.of fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)

private noncomputable def polyTangent : PM := polyNorm • 1 - Matrix.vecMulVec X X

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

private theorem map_sub_mat {K : Type*} [CommRing K] (f : P →+* K) (A B : PM) :
    (A - B).map f = A.map f - B.map f := by
  ext i j
  simp

private noncomputable def polyQuad (B : Tensor) : PM :=
  polyJac (fun i j k l => B i l j k)

private theorem eval_norm (u : V) : eval u polyNorm = q u := by
  simp [polyNorm, q]

private theorem eval_jac (R : Tensor) (u : V) : (polyJac R).map (eval u) = jac R u := by
  ext l i
  simp [polyJac, jac]

private theorem eval_tangent (u : V) : polyTangent.map (eval u) = tangent u := by
  rw [polyTangent, map_sub_mat, map_smul_mat, eval_norm,
    Matrix.map_one _ (map_zero _) (map_one _)]
  ext l i
  simp [tangent, Matrix.vecMulVec_apply]

private theorem tangent_hom (i j : Fin 16) : (polyTangent i j).IsHomogeneous 2 := by
  rw [polyTangent, Matrix.sub_apply, Matrix.vecMulVec_apply]
  exact (scalar_hom polyNorm_hom i j).sub
    ((isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j))

private theorem spectral_square {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (hR : Curv R) (h : Spectral R σ m E)
    {u : V} (hu : q u = 1) {a b t : ℝ} (hσ : σ = {a,b,t}) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) :
    jac R u * jac R u = (a+b) • jac R u - (a*b) • tangent u +
      ((t-a)*(t-b)) • E t u := by
  classical
  have htan : tangent u = ∑ s ∈ σ, E s u := by
    simpa only [tangent, hu, one_smul] using (h u hu).2.2.symm
  have hJ : jac R u = ∑ s ∈ σ, s • E s u := by
    rw [← jac_tangent hR hu, htan, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => ((h u hu).1 s hs).2.2.2
  have hJ2 : jac R u * jac R u = ∑ s ∈ σ, (s*s) • E s u := by
    nth_rw 2 [hJ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_smul, ((h u hu).1 s hs).2.2.2, smul_smul]
  rw [hJ2, hJ, htan, hσ]
  simp only [Finset.sum_insert (show a ∉ ({b,t} : Finset ℝ) by simp [hab, hat]),
    Finset.sum_insert (show b ∉ ({t} : Finset ℝ) by simp [hbt]), Finset.sum_singleton]
  module

private theorem other_roots {σ : Finset ℝ} (hc : σ.card = 3) {t : ℝ} (ht : t ∈ σ) :
    ∃ a b : ℝ, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ σ = {a,b,t} := by
  classical
  have hcard := Finset.card_erase_add_one ht
  obtain ⟨a,b,hab,herase⟩ := Finset.card_eq_two.1 (show (σ.erase t).card = 2 by omega)
  have ha : a ∈ σ.erase t := by simp [herase]
  have hb : b ∈ σ.erase t := by simp [herase]
  have hat := Finset.ne_of_mem_erase ha
  have hbt := Finset.ne_of_mem_erase hb
  have hσ : σ = {a,b,t} := by
    rw [← Finset.insert_erase ht, herase]
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact ⟨a, b, hab, hat, hbt, hσ⟩

private theorem square_of_projection {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (hR : Curv R) (h : Spectral R σ m E) (hc : σ.card = 3)
    {t : ℝ} (ht : t ∈ σ) {B : Tensor} (hB : ∀ u, q u = 1 → quad B u = E t u)
    (z : Fin 16 → ℂ) (hz : aeval z polyNorm = 0) (l i : Fin 16) :
    aeval z ((polyJac R * polyJac R) l i) = 0 := by
  classical
  obtain ⟨a,b,hab,hat,hbt,hσ⟩ := other_roots hc ht
  let d := (t-a)*(t-b)
  let Q : PM := (C (a+b) : P) • polyJac R - (C (a*b) : P) • polyTangent + (C d : P) • polyQuad B
  have hQ (j k : Fin 16) : (Q j k).IsHomogeneous 2 := by
    change (C (a+b) * polyJac R j k - C (a*b) * polyTangent j k +
      C d * polyQuad B j k).IsHomogeneous 2
    exact (((polyJac_hom R j k).C_mul _).sub ((tangent_hom j k).C_mul _)).add
      ((polyJac_hom _ j k).C_mul _)
  have hidentity : polyJac R * polyJac R = polyNorm • Q := by
    apply Matrix.ext
    intro j k
    apply sub_eq_zero.mp
    apply vanish_of_unit
      ((matrix_mul_hom (polyJac_hom R) (polyJac_hom R) j k).sub
        (polyNorm_hom.mul (hQ j k)))
    intro u hu
    have hQeval : Q.map (eval u) =
        (a+b) • jac R u - (a*b) • tangent u + d • quad B u := by
      unfold Q polyQuad
      rw [Matrix.map_add _ (map_add (eval u)), map_sub_mat, map_smul_mat, map_smul_mat, map_smul_mat,
        eval_C, eval_C, eval_C, eval_jac, eval_tangent, eval_jac]
      rfl
    change (((polyJac R * polyJac R - polyNorm • Q).map (eval u)) j k) = 0
    rw [map_sub_mat, Matrix.map_mul, eval_jac, map_smul_mat, eval_norm, hu, one_smul,
      hQeval, hB u hu, spectral_square hR h hu hσ hab hat hbt, sub_self, Matrix.zero_apply]
  rw [hidentity, Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul]

/-- One eigenspace of the reduced Jacobi operator has a quadratic projector. -/
private def HasQuadraticProjection (σ : Finset ℝ) (E : Projections) : Prop :=
  ∃ t ∈ σ, ∃ B : Tensor, ∀ u, q u = 1 → quad B u = E t u

/-- The sum of outer products of a fixed family of linear fields is quadratic in the input. -/
theorem quadratic_of_linear_frame {t : ℝ} {E : Projections} {n : ℕ}
    (J : Fin n → M) (hJ : ∀ u, q u = 1 →
      E t u = ∑ s, Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u)) :
    ∃ B : Tensor, ∀ u, q u = 1 → quad B u = E t u := by
  let D : Tensor := fun i l j k => ∑ s, J s l j * J s i k
  refine ⟨D, fun u hu => Matrix.ext fun l i => ?_⟩
  rw [hJ u hu]
  simp only [quad, D, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs =>
    enter [2, s]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The projector fields are continuous on the real unit sphere. -/
theorem continuous_spectral_projection {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : Projections} (hR : Curv R) (h : Spectral R σ m E) (hc : σ.card = 3)
    {t : ℝ} (ht : t ∈ σ) :
    Continuous (fun u : {u : V // q u = 1} => E t u.val) := by
  classical
  obtain ⟨a,b,hab,hat,hbt,hσ⟩ := other_roots hc ht
  let d := (t-a)*(t-b)
  have hd : d ≠ 0 := mul_ne_zero (sub_ne_zero.2 hat.symm) (sub_ne_zero.2 hbt.symm)
  have hE (u : {u : V // q u = 1}) :
      E t u.val = d⁻¹ •
        (jac R u.val * jac R u.val - (a+b) • jac R u.val + (a*b) • tangent u.val) := by
    rw [spectral_square hR h u.property hσ hab hat hbt]
    have he : (a+b) • jac R u.val - (a*b) • tangent u.val + d • E t u.val -
        (a+b) • jac R u.val + (a*b) • tangent u.val = d • E t u.val := by module
    change E t u.val = d⁻¹ • ((a+b) • jac R u.val - (a*b) • tangent u.val + d • E t u.val -
        (a+b) • jac R u.val + (a*b) • tangent u.val)
    rw [he, smul_smul, inv_mul_cancel₀ hd, one_smul]
  simp_rw [hE]
  let G : V → M := fun u => d⁻¹ • (jac R u * jac R u - (a+b) • jac R u + (a*b) • tangent u)
  change Continuous (G ∘ Subtype.val)
  refine Continuous.comp ?_ continuous_subtype_val
  unfold G
  apply continuous_pi
  intro l
  apply continuous_pi
  intro i
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul,
    jac, tangent, q, Matrix.of_apply, Matrix.vecMulVec_apply]
  fun_prop

/-- The reduced multiplicities add to the dimension of the unit vector's orthogonal complement. -/
theorem multiplicity_sum {R : Tensor} {σ : Finset ℝ} {m : ℝ → ℕ} {E : Projections}
    (h : Spectral R σ m E) : ∑ t ∈ σ, m t = 15 := by
  classical
  let u : V := Pi.single 0 1
  have hu : q u = 1 := by
    change u ⬝ᵥ u = 1
    simp [u]
  have he := congrArg Matrix.trace (h u hu).2.2
  rw [Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_vecMulVec] at he
  have huu : u ⬝ᵥ u = 1 := hu
  rw [huu] at he
  have hs : (∑ t ∈ σ, (m t : ℝ)) = 15 := by
    rw [← Finset.sum_congr rfl (fun t ht => ((h u hu).1 t ht).2.2.1)]
    norm_num at he ⊢
    exact he
  exact_mod_cast hs

private theorem eval_degree_one (p : P) (hp : p.IsHomogeneous 1) :
    ∃ b : V, ∀ u : V, eval u p = ∑ j, b j * u j := by
  classical
  have hspan : p ∈ Submodule.span ℝ (Set.range (X : Fin 16 → P)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  clear hp
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨Pi.single i 1, fun u => ?_⟩
    change eval u (X i) = (Pi.single i 1 : V) ⬝ᵥ u
    simp
  | zero =>
    exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨b,hb⟩ := ihx
    obtain ⟨c,hc⟩ := ihy
    exact ⟨b+c, fun u => by
      rw [map_add, hb, hc, ← Finset.sum_add_distrib]
      simp [add_mul]⟩
  | smul a x hx ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨a • b, fun u => ?_⟩
    rw [smul_eq_C_mul, map_mul, eval_C, hb, Finset.mul_sum]
    simp [mul_assoc]

private theorem linear_frame_of_odd_degree_at_most_two
    {t : ℝ} {E : Projections} {d : ℕ} (hodd : Odd d) (hd : d ≤ 2)
    (L : Fin 2 → Fin 16 → P) (hL : ∀ s i, (L s i).IsHomogeneous d)
    (hproj : ∀ u : V, q u = 1 →
      E t u = ∑ s, Matrix.vecMulVec (fun i => eval u (L s i)) (fun i => eval u (L s i))) :
    ∃ J : Fin 2 → M, ∀ u, q u = 1 →
      E t u = ∑ s, Matrix.vecMulVec ((J s).mulVec u) ((J s).mulVec u) := by
  obtain ⟨k,hk⟩ := hodd
  have hd₁ : d = 1 := by omega
  rw [hd₁] at hL
  choose b hb using fun s i => eval_degree_one (L s i) (hL s i)
  let J : Fin 2 → M := fun s => Matrix.of fun i => b s i
  refine ⟨J, fun u hu => ?_⟩
  rw [hproj u hu]
  have e (s : Fin 2) : (fun i => eval u (L s i)) = (J s).mulVec u :=
    funext fun i => hb s i u
  simp only [e]

/-- A multiplicity two eigenspace has a homogeneous polynomial frame of low odd degree.
Nikolayevsky's polynomial eigenfield lemma gives odd degree at most two after shifting
a different reduced root to zero. See Lemma 3.1 of On Osserman manifolds of dimension 16. -/
def H1 : Prop :=
  ∀ (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections) (t : ℝ),
    Curv R → Spectral R σ m E → σ.card = 3 → (∀ s ∈ σ, 2 ≤ m s) →
    t ∈ σ → m t = 2 →
    ∃ (d : ℕ) (L : Fin 2 → Fin 16 → P),
      Odd d ∧ d ≤ 2 ∧ (∀ s i, (L s i).IsHomogeneous d) ∧
      ∀ u : V, q u = 1 →
        E t u = ∑ s, Matrix.vecMulVec (fun i => eval u (L s i)) (fun i => eval u (L s i))

/-- The multiplicities nine, three and three. The rank-six factorization for this pattern
is developed separately in Section 3.2 of On Osserman manifolds of dimension 16. -/
def H2 : Prop :=
  ∀ (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections),
    Curv R → Spectral R σ m E → σ.card = 3 → (∀ t ∈ σ, 3 ≤ m t) →
    (∃ t ∈ σ, m t = 9 ∧ ∀ s ∈ σ, s ≠ t → m s = 3) →
    HasQuadraticProjection σ E

/-- The cases with no multiplicity two and largest multiplicity seven or eight.
The possible triples are 8, 4, 3 and 7, 5, 3 and 7, 4, 4. -/
def H3 : Prop :=
  ∀ (R : Tensor) (σ : Finset ℝ) (m : ℝ → ℕ) (E : Projections),
    Curv R → Spectral R σ m E → σ.card = 3 → (∀ t ∈ σ, 3 ≤ m t ∧ m t ≤ 8) →
    (∃ t ∈ σ, 7 ≤ m t) → HasQuadraticProjection σ E

/-- A continuous orthogonal splitting of the tangent bundle of the real unit sphere
into three summands has one summand of dimension at least seven.
The clutching argument in Section 2 of arXiv:math/0204258 reduces the bound
to the eight-field limit on the sphere of dimension fifteen. -/
def H4 : Prop :=
  ∀ (σ : Finset ℝ) (m : ℝ → ℕ) (F : ℝ → {u : V // q u = 1} → M),
    σ.card = 3 → (∀ t ∈ σ, 3 ≤ m t) →
    (∀ t ∈ σ, Continuous (F t)) →
    (∀ u, (∀ t ∈ σ, (F t u).transpose = F t u ∧ F t u * F t u = F t u ∧
      (F t u).trace = (m t : ℝ)) ∧
      (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → F s u * F t u = 0) ∧
      ∑ t ∈ σ, F t u = 1 - Matrix.vecMulVec u.val u.val) →
    ∃ t ∈ σ, 7 ≤ m t

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3 h4 R σ m E hR h hc hm _
  have hproj : HasQuadraticProjection σ E := by
    by_cases htwo : ∃ t ∈ σ, m t = 2
    · obtain ⟨t, ht, hm₂⟩ := htwo
      obtain ⟨d, L, hd, hdeg, hL, hframe⟩ := h1 R σ m E t hR h hc hm ht hm₂
      obtain ⟨J, hJ⟩ := linear_frame_of_odd_degree_at_most_two hd hdeg L hL hframe
      exact ⟨t, ht, quadratic_of_linear_frame J hJ⟩
    have hmin (t : ℝ) (ht : t ∈ σ) : 3 ≤ m t :=
      Nat.lt_of_le_of_ne (hm t ht) (fun e => htwo ⟨t, ht, e.symm⟩)
    by_cases hlarge : ∃ t ∈ σ, 9 ≤ m t
    · obtain ⟨t, ht, hmt⟩ := hlarge
      have hn := multiplicity_sum h
      have hc' := Finset.card_erase_add_one ht
      obtain ⟨a,b,hab,herase⟩ := Finset.card_eq_two.1 (show (σ.erase t).card = 2 by omega)
      have ha : a ∈ σ.erase t := by simp [herase]
      have hb : b ∈ σ.erase t := by simp [herase]
      have ha3 := hmin a (Finset.mem_of_mem_erase ha)
      have hb3 := hmin b (Finset.mem_of_mem_erase hb)
      rw [← Finset.add_sum_erase σ m ht, herase,
        Finset.sum_insert (show a ∉ ({b} : Finset ℝ) by simp [hab]), Finset.sum_singleton] at hn
      refine h2 R σ m E hR h hc hmin ⟨t, ht, by omega, ?_⟩
      intro s hs hst
      have hs' := Finset.mem_erase.2 ⟨hst, hs⟩
      rw [herase, Finset.mem_insert, Finset.mem_singleton] at hs'
      rcases hs' with rfl | rfl <;> omega
    have hmedium : ∃ t ∈ σ, 7 ≤ m t := by
      refine h4 σ m (fun t u => E t u.val) hc hmin
        (fun t ht => continuous_spectral_projection hR h hc ht) ?_
      intro u
      have hp := h u.val u.property
      exact ⟨fun t ht => ⟨(hp.1 t ht).1, (hp.1 t ht).2.1, (hp.1 t ht).2.2.1⟩,
        hp.2.1, hp.2.2⟩
    refine h3 R σ m E hR h hc (fun t ht => ⟨hmin t ht, ?_⟩) hmedium
    by_contra! hgt
    exact hlarge ⟨t, ht, hgt⟩
  obtain ⟨t, ht, B, hB⟩ := hproj
  exact square_of_projection hR h hc ht hB

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
