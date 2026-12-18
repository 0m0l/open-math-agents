import OMAReductions.R_oeis_a261602_R1

/-!
# Log-concavity of the factorial-weighted board counts

The tensor argument below is adapted from the reference repository's
`proofs/oeis-a261602.lean` (JinhyeokYun). It follows the cubic quadratic-form
method of Brändén and Huh. Row, column and edge tensors encode the factorial
weights. Their contraction has a reverse Cauchy inequality, and its
two distinguished coordinates give the three adjacent board coefficients.
-/

namespace A261602.Cubic
open Finset

variable {ι : Type*} [Fintype ι]

/-- A nonnegative weighted averaging operator has no positive eigenvalue
above 1 when it fixes a strictly positive vector. -/
theorem positive_eigen_le {M : ι → ι → ℝ} {v d x : ι → ℝ} {t : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i) (hd : ∀ i, 0 < d i)
    (hx : ∃ i, x i ≠ 0) (ht : 0 < t)
    (fixed : ∀ i, ∑ j, M i j*v j = d i*v i)
    (eig : ∀ i, ∑ j, M i j*x j = t*d i*x i) : t ≤ 1 := by
  classical
  obtain ⟨i₀,hi₀⟩ := hx
  have nonempty : (univ : Finset ι).Nonempty := ⟨i₀,mem_univ _⟩
  obtain ⟨i,_,hmax⟩ := exists_max_image univ (fun j => |x j|/v j) nonempty
  let m := |x i|/v i
  have hm : 0 < m := lt_of_lt_of_le (div_pos (abs_pos.mpr hi₀) (hv i₀))
    (hmax i₀ (mem_univ _))
  have hxi : 0 < |x i| := (div_pos_iff_of_pos_right (hv i)).mp hm
  have hbound (j : ι) : |x j| ≤ m*v j := (div_le_iff₀ (hv j)).mp (hmax j (mem_univ j))
  have est : |∑ j, M i j*x j| ≤ m*(∑ j, M i j*v j) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (hM i j)]
    have := mul_le_mul_of_nonneg_left (hbound j) (hM i j)
    linarith only [this]
  rw [eig, fixed, abs_mul, abs_of_pos (mul_pos ht (hd i))] at est
  have ratio : m*v i = |x i| := div_mul_cancel₀ _ (hv i).ne'
  rw [show m*(d i*v i)=d i*(m*v i) by ring,ratio] at est
  have e : t*(d i*|x i|) ≤ 1*(d i*|x i|) := by simpa [mul_assoc] using est
  exact (mul_le_mul_iff_of_pos_right (mul_pos (hd i) hxi)).mp e

/-- On a connected averaging graph a fixed vector has a constant ratio
to every strictly positive fixed vector. -/
theorem fixed_proportional [Nonempty ι] {M : ι → ι → ℝ} {v d x : ι → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (fixed : ∀ i, ∑ j, M i j*v j = d i*v i)
    (eig : ∀ i, ∑ j, M i j*x j = d i*x i) : ∃ r : ℝ, ∀ j, x j=r*v j := by
  classical
  obtain ⟨i,_,hmax⟩ := exists_max_image univ (fun j => x j/v j) univ_nonempty
  let r := x i/v i
  have bound (j : ι) : x j ≤ r*v j := (div_le_iff₀ (hv j)).mp (hmax j (mem_univ j))
  have init : x i=r*v i := (div_mul_cancel₀ _ (hv i).ne').symm
  have step {j l : ι} (hj : x j=r*v j) (hjl : 0 < M j l) : x l=r*v l := by
    have total : ∑ u, M j u*(r*v u-x u) = 0 := by
      calc
        _ = r*(∑ u, M j u*v u) - ∑ u, M j u*x u := by
          rw [mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro u _
          ring
        _ = 0 := by rw [fixed,eig,hj]; ring
    have hnon (u : ι) : 0 ≤ M j u*(r*v u-x u) :=
      mul_nonneg (hM _ _) (sub_nonneg.mpr (bound u))
    have hz := (sum_eq_zero_iff_of_nonneg (fun u _ => hnon u)).mp total l (mem_univ l)
    have := (mul_eq_zero.mp hz).resolve_left hjl.ne'
    linarith
  refine ⟨r,fun j => ?_⟩
  have h := conn i j
  induction h with
  | refl => exact init
  | tail _ edge ih => exact step ih edge

/-- The cubic Hessian bound gives a gap between eigenvalues 0 and 1. -/
theorem eigen_gap {M : ι → ι → ℝ} {d x : ι → ℝ} {t : ℝ}
    (hd : ∀ i, 0 < d i) (hx : ∃ i, x i ≠ 0) (ht : 0 < t)
    (eig : ∀ i, ∑ j, M i j*x j = t*d i*x i)
    (local_bound : (∑ i, x i*(∑ j, M i j*x j)) ≤
      ∑ i, (∑ j, M i j*x j)^2/d i) : 1 ≤ t := by
  classical
  obtain ⟨i₀,hi₀⟩ := hx
  let energy := ∑ i, d i * (x i)^2
  have epos : 0 < energy := by
    exact lt_of_lt_of_le (mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀))
      (single_le_sum (f:=fun i => d i*(x i)^2)
        (fun i _ => mul_nonneg (hd i).le (sq_nonneg _)) (mem_univ i₀))
  have bound : t*energy ≤ t^2*energy := by
    calc
      _ = ∑ i, x i*(∑ j, M i j*x j) := by
        dsimp [energy]
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [eig]; ring
      _ ≤ _ := local_bound
      _ = t^2*energy := by
        dsimp [energy]
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [eig]
        field_simp [(hd i).ne']
  have := (mul_le_mul_iff_of_pos_right epos).mp bound
  nlinarith

end A261602.Cubic

namespace A261602.Cubic
open Finset Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a reversible finite operator with the cubic Hessian bound, every
positive eigendirection is proportional to the given positive direction. -/
theorem positive_direction {M : Matrix ι ι ℝ} {v x : ι → ℝ} {t : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (fixed : ∀ i, ∑ j, M i j*v j = v i)
    (bound : ∀ u : ι → ℝ, (∑ i, u i*(∑ j, M i j*u j)) ≤ ∑ i, (∑ j, M i j*u j)^2)
    (eigen : M *ᵥ x = t • x) (hx : ∃ i, x i ≠ 0) (ht : 0 < t) :
    ∃ r : ℝ, ∀ j, x j=r*v j := by
  have eig (i : ι) : ∑ j, M i j*x j=t*(1:ℝ)*x i := by
    simpa [Matrix.mulVec, dotProduct] using congrFun eigen i
  have fixed₁ (i : ι) : ∑ j, M i j*v j=(1:ℝ)*v i := by simpa using fixed i
  have lhs := positive_eigen_le hM hv (fun _ => zero_lt_one) hx ht fixed₁ eig
  have rhs := eigen_gap (d:=fun _ => (1:ℝ)) (fun _ => zero_lt_one) hx ht eig (by simpa using bound x)
  have et := le_antisymm lhs rhs
  subst t
  exact fixed_proportional hM hv conn fixed₁ (fun i => by simpa using eig i)

/-- An orthonormal eigenbasis turns the preceding eigendirection statement
into nonpositivity on the perpendicular hyperplane. -/
theorem spectral_hyperplane [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : EuclideanSpace ℝ ι)
    (pos_eigen : ∀ i, 0 < hM.eigenvalues i → ∃ r : ℝ, hM.eigenvectorBasis i = r • v)
    (x : EuclideanSpace ℝ ι) (hx : inner ℝ x v = 0) :
    inner ℝ x (M.toEuclideanLin x) ≤ 0 := by
  let b := hM.eigenvectorBasis
  have selfAdj := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  rw [← b.sum_inner_mul_inner x (M.toEuclideanLin x)]
  apply sum_nonpos
  intro i _
  by_cases hi : 0 < hM.eigenvalues i
  · obtain ⟨r,hr⟩ := pos_eigen i hi
    change inner ℝ x (hM.eigenvectorBasis i) * _ ≤ 0
    rw [hr,real_inner_smul_right,hx]
    simp
  · have eigen : M.toEuclideanLin (b i) = hM.eigenvalues i • b i := by
      apply WithLp.ofLp_injective
      exact hM.mulVec_eigenvectorBasis i
    rw [← selfAdj (b i) x,eigen,real_inner_smul_left,real_inner_comm (b i) x]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt hi) (sq_nonneg (inner ℝ (b i) x))]

theorem normalized_hyperplane [DecidableEq ι] {M : Matrix ι ι ℝ} (hs : M.IsHermitian)
    {v : EuclideanSpace ℝ ι} (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (fixed : ∀ i, ∑ j, M i j*v j = v i)
    (bound : ∀ u : ι → ℝ, (∑ i, u i*(∑ j, M i j*u j)) ≤ ∑ i, (∑ j, M i j*u j)^2)
    (x : EuclideanSpace ℝ ι) (hx : inner ℝ x v = 0) :
    inner ℝ x (M.toEuclideanLin x) ≤ 0 := by
  apply spectral_hyperplane hs v _ x hx
  intro i ht
  have nonzero : ∃ j, hs.eigenvectorBasis i j ≠ 0 := by
    by_contra! h
    apply hs.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact h j
  obtain ⟨r,hr⟩ := positive_direction hM hv conn fixed bound
    (hs.mulVec_eigenvectorBasis i) nonzero ht
  exact ⟨r,by ext j; exact hr j⟩

end A261602.Cubic

namespace A261602.Cubic
open Finset Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]

noncomputable def mv (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j*x j
noncomputable def form (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := ∑ i, x i*mv A y i

theorem form_add_matrix (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    form (A+B) x y = form A x y+form B x y := by
  simp [form,mv,add_mul,mul_add,sum_add_distrib]

theorem form_smul_matrix (w : ℝ) (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    form (w • A) x y = w*form A x y := by
  simp only [form,mv,Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem form_weighted_sum (H : ι → Matrix ι ι ℝ) (v x y : ι → ℝ) :
    form (∑ i, v i • H i) x y = ∑ i, v i * form (H i) x y := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [form,mv]
  | insert i s hi ih => simp [hi, form_add_matrix, form_smul_matrix, ih]

theorem cubic_weighted_bound (H : ι → Matrix ι ι ℝ) (M : Matrix ι ι ℝ)
    (v d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (weighted : M = ∑ i, v i • H i)
    (slices : ∀ i j, mv (H i) v j = M i j)
    (fixed : ∀ i, mv M v i = d i*v i)
    (local_cauchy : ∀ i x, form (H i) x x * form (H i) v v ≤ form (H i) x v ^ 2)
    (x : ι → ℝ) : form M x x ≤ ∑ i, mv M x i ^ 2 / d i := by
  have slice_eval (i : ι) (u : ι → ℝ) : form (H i) u v = mv M u i := by
    simp only [form, mv] at *
    apply sum_congr rfl
    intro j _
    rw [slices, mul_comm]
  conv_lhs => rw [weighted,form_weighted_sum]
  apply sum_le_sum
  intro i _
  apply (le_div_iff₀ (hd i)).mpr
  have h := local_cauchy i x
  rw [slice_eval,slice_eval,fixed] at h
  simpa [mul_assoc,mul_comm,mul_left_comm] using h

noncomputable def rescale (M : Matrix ι ι ℝ) (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => M i j / (s i*s j)

theorem rescale_mv (M : Matrix ι ι ℝ) (s u : ι → ℝ) (i : ι) :
    mv (rescale M s) u i = mv M (fun j => u j / s j) i / s i := by
  rw [mv, mv, sum_div]
  apply sum_congr rfl
  intro j _
  change M i j/(s i*s j)*u j = M i j*(u j/s j)/s i
  ring

theorem rescale_form (M : Matrix ι ι ℝ) (s x y : ι → ℝ) :
    form (rescale M s) x y = form M (fun j => x j / s j) (fun j => y j / s j) := by
  simp only [form, rescale_mv M s]
  apply sum_congr rfl
  intro _ _
  ring

theorem rescale_hermitian {M : Matrix ι ι ℝ} (hm : M.IsHermitian) (s : ι → ℝ) :
    (rescale M s).IsHermitian := by
  ext i j
  change star (M j i / (s j*s i)) = M i j / (s i*s j)
  have eq := congrFun (congrFun hm i) j
  change star (M j i)=M i j at eq
  simpa [mul_comm] using congrArg (fun a : ℝ => a / (s i*s j)) eq

theorem weighted_hyperplane [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) (hm : M.IsHermitian) (v s : ι → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 < v i) (hs : ∀ i, 0 < s i)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (fixed : ∀ i, mv M v i = s i^2*v i)
    (bound : ∀ u, form M u u ≤ ∑ i, mv M u i^2/(s i)^2)
    (x : ι → ℝ) (hx : form M x v=0) : form M x x ≤ 0 := by
  let lift (u : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => s i*u i)
  have cancel (u : ι → ℝ) : (fun j => (lift u) j / s j) = u := by
    funext j
    change s j*u j /s j = u j
    field_simp [(hs j).ne']
  let A := rescale M s
  have Anon (i j : ι) : 0 ≤ A i j := div_nonneg (hM _ _) (mul_pos (hs _) (hs _)).le
  have Aconn (i j : ι) : Relation.ReflTransGen (fun i j => 0 < A i j) i j := by
    have h := conn i j
    induction h with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (div_pos edge (mul_pos (hs _) (hs _)))
  have Afix (i : ι) : mv A (lift v) i = lift v i := by
    rw [rescale_mv M s _,cancel,fixed]
    change s i^2*v i / s i = s i*v i
    field_simp [(hs i).ne']
  have Abound (u : ι → ℝ) : form A u u ≤ ∑ i, mv A u i^2 := by
    rw [rescale_form M s _ _]
    calc
      _ ≤ _ := bound _
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [rescale_mv M s _, div_pow]
  have orth : inner ℝ (lift x) (lift v) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, (s i*v i)*star (s i*x i))=0
    convert hx using 1
    unfold form
    apply sum_congr rfl
    intro i _
    rw [fixed]
    simp
    ring
  have neg := normalized_hyperplane (rescale_hermitian hm s) Anon
    (v:=lift v) (fun i => mul_pos (hs i) (hv i)) Aconn Afix Abound (lift x) orth
  change inner ℝ (lift x) (A.toEuclideanLin (lift x)) ≤ 0 at neg
  rw [EuclideanSpace.inner_eq_star_dotProduct] at neg
  have exact_form : inner ℝ (lift x) (A.toEuclideanLin (lift x)) = form A (lift x) (lift x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, (mv A (lift x) i)*star ((lift x) i)) = _
    simp [form, mul_comm]
  rw [← EuclideanSpace.inner_eq_star_dotProduct,exact_form,rescale_form M s _ _,cancel] at neg
  exact neg

end A261602.Cubic

namespace A261602.Cubic
open Finset Matrix
variable {ι : Type*} [Fintype ι]

theorem combo_left (A : Matrix ι ι ℝ) (r t : ℝ) (x y z : ι → ℝ) :
    form A (fun i => r*x i+t*y i) z = r*form A x z + t*form A y z := by
  simp [form,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem combo_right (A : Matrix ι ι ℝ) (r t : ℝ) (x y z : ι → ℝ) :
    form A z (fun i => r*x i+t*y i) = r*form A z x + t*form A z y := by
  have inside (i : ι) : mv A (fun j => r*x j+t*y j) i=r*mv A x i+t*mv A y i := by
    simp only [mv,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
  simp only [form,inside,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

theorem form_symm (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x y : ι → ℝ) :
    form A x y=form A y x := by
  simp only [form,mv,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have eq := congrFun (congrFun hA i) j
  change star (A j i) = A i j at eq
  simp only [star_trivial] at eq
  rw [eq]
  ring

/-- The one-positive-direction condition can be tested using any
reference vector of positive square. -/
theorem change_axis (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (v w : ι → ℝ)
    (negative : ∀ z, form A z v=0 → form A z z≤0)
    (hww : 0< form A w w) (x : ι → ℝ) :
    form A x x * form A w w ≤ form A x w ^ 2 := by
  have hwv : form A w v≠0 := fun h => hww.not_ge (negative _ h)
  have on_w (z : ι → ℝ) (hz : form A z w=0) : form A z z≤0 := by
    let u (i : ι) := form A w v*z i+(-form A z v)*w i
    have orth : form A u v=0 := by rw [show form A u v=_ from combo_left ..]; ring
    have neg := negative u orth
    change form A (fun i => _*z i+_*w i) (fun i => _*z i+_*w i) ≤ 0 at neg
    rw [combo_left,combo_right,combo_right,hz,form_symm A hA w z,hz] at neg
    by_contra! positive
    nlinarith only [neg, mul_pos (sq_pos_of_ne_zero hwv) positive,
      mul_nonneg (sq_nonneg (form A z v)) hww.le]
  let y (i : ι) := form A w w*x i + (-form A x w)*w i
  have orth : form A y w=0 := by rw [show form A y w=_ from combo_left ..]; ring
  have neg := on_w y orth
  change form A (fun i => _*x i+_*w i) (fun i => _*x i+_*w i) ≤ 0 at neg
  rw [combo_left,combo_right,combo_right,form_symm A hA w x] at neg
  by_contra! bad
  nlinarith only [neg, mul_pos hww (sub_pos.mpr bad)]

theorem cubic_lift [DecidableEq ι] [Nonempty ι]
    (H : ι → Matrix ι ι ℝ) (M : Matrix ι ι ℝ) (hm : M.IsHermitian)
    (v : ι → ℝ) (hv : ∀ i, 0< v i) (hM : ∀ i j, 0≤ M i j)
    (conn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (active : ∀ i, 0 < mv M v i)
    (weighted : M = ∑ i, v i • H i)
    (slices : ∀ i j, mv (H i) v j = M i j)
    (local_cauchy : ∀ i x, form (H i) x x * form (H i) v v ≤ form (H i) x v ^ 2)
    (w : ι → ℝ) (hw : 0 < form M w w) (x : ι → ℝ) :
    form M x x * form M w w ≤ form M x w ^ 2 := by
  apply change_axis M hm v w _ hw x
  let d (i : ι) := mv M v i / v i
  have hd (i : ι) : 0 < d i := div_pos (active i) (hv i)
  have fixed (i : ι) : mv M v i = d i*v i := (div_mul_cancel₀ _ (hv i).ne').symm
  let s (i : ι) := Real.sqrt (d i)
  have hs (i : ι) : 0< s i := Real.sqrt_pos.mpr (hd i)
  have square (i : ι) : s i ^ 2=d i := Real.sq_sqrt (hd i).le
  apply weighted_hyperplane M hm v s hM hv hs conn
  · simpa only [square] using fixed
  · intro u
    simpa only [square] using cubic_weighted_bound H M v d hd weighted slices fixed local_cauchy u

end A261602.Cubic

namespace A261602.Cubic
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem restricted_sum (S : Finset ι) (f : ι → ℝ) (h : ∀ i, i ∉ S → f i=0) :
    (∑ i : S, f i) = ∑ i : ι, f i := by
  rw [Finset.sum_coe_sort]
  exact sum_subset (subset_univ S) (fun i _ hi => h i hi)

theorem restricted_mv (S : Finset ι) (A : Matrix ι ι ℝ) (y : ι → ℝ)
    (hz : ∀ i j, j ∉ S → A i j=0) (i : S) :
    mv (A.submatrix (↑) (↑)) (fun j : S => y j) i = mv A y i := by
  exact restricted_sum S (fun j => A i j*y j) (fun j hj => by rw [hz _ j hj,zero_mul])

theorem restricted_form (S : Finset ι) (A : Matrix ι ι ℝ) (x y : ι → ℝ)
    (hr : ∀ i j, i ∉ S → A i j=0) (hc : ∀ i j, j ∉ S → A i j=0) :
    form (A.submatrix (↑) (↑)) (fun i : S => x i) (fun i : S => y i) = form A x y := by
  unfold form
  simp_rw [restricted_mv S A y hc]
  apply restricted_sum S (fun i => x i*mv A y i)
  intro i hi
  simp [mv,fun j => hr i j hi]

theorem active_cubic (H : ι → Matrix ι ι ℝ) (v : ι → ℝ)
    (hv : ∀ i, 0< v i)
    (hn : ∀ i j k, 0≤ H i j k)
    (h12 : ∀ i j k, H i j k=H j i k) (h23 : ∀ i j k, H i j k=H i k j)
    (S : Finset ι)
    (inactive : ∀ i, i ∉ S → ∀ j k, H i j k=0)
    (active : ∀ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, 0 < H i j k)
    (conn : ∀ i j : S, Relation.ReflTransGen
      (fun i j : S => ∃ l ∈ S, 0 < H l i j) i j)
    (local_bound : ∀ i w, 0< form (H i) w w → ∀ x,
      form (H i) x x*form (H i) w w≤ form (H i) x w ^ 2)
    (w x : ι → ℝ) (hw : 0 < form (∑ i, v i • H i) w w) :
    form (∑ i, v i • H i) x x * form (∑ i, v i • H i) w w ≤
      form (∑ i, v i • H i) x w ^ 2 := by
  classical
  let M : Matrix ι ι ℝ := ∑ i, v i • H i
  have entries (i j : ι) : M i j=∑ l,v l*H l i j := by simp [M,Matrix.sum_apply]
  have hrow (l i j : ι) (hi : i ∉ S) : H l i j=0 := by rw [h12, inactive i hi]
  have hcol (l i j : ι) (hj : j ∉ S) : H l i j=0 := by rw [h23,hrow _ _ _ hj]
  have mr (i j : ι) (hi : i ∉ S) : M i j=0 := by simp [entries,fun l => hrow l i j hi]
  have mc (i j : ι) (hj : j ∉ S) : M i j=0 := by simp [entries,fun l => hcol l i j hj]
  have mnon (i j : ι) : 0 ≤ M i j := by
    rw [entries]
    exact sum_nonneg (fun l _ => mul_nonneg (hv l).le (hn _ _ _))
  let m := M.submatrix ((↑) : S → ι) ((↑) : S → ι)
  let h (l : S) := (H l).submatrix ((↑) : S → ι) ((↑) : S → ι)
  let u (l : S) := v l
  have mform (y z : ι → ℝ) : form m (fun i : S => y i) (fun i : S => z i)=form M y z :=
    restricted_form S M y z mr mc
  have mpos : 0 < form m (fun i : S => w i) (fun i : S => w i) := by rw [mform]; exact hw
  have si : Nonempty S := by
    by_contra! he
    letI : IsEmpty S := he
    simp [form] at mpos
  letI := si
  have pos (i j : S) (q : ∃ l ∈ S, 0 < H l i j) : 0 < m i j := by
    obtain ⟨l,_,hl⟩ := q
    change 0< M i j
    rw [entries]
    exact lt_of_lt_of_le (mul_pos (hv l) hl)
      (single_le_sum (f:=fun k => v k*H k i j) (fun k _ => mul_nonneg (hv _).le (hn _ _ _))
        (mem_univ l))
  have row_active (i : S) : 0 < mv m u i := by
    obtain ⟨j,hj,k,hk,he⟩ := active i i.property
    have edge : 0 < H k i j := by simpa only [h12 k i j,h23 i k j] using he
    let j' : S := ⟨j,hj⟩
    exact lt_of_lt_of_le (mul_pos (pos i j' ⟨k,hk,edge⟩) (hv j))
      (single_le_sum (f:=fun l : S => m i l*u l)
        (fun l _ => mul_nonneg (mnon i l) (hv l).le) (mem_univ j'))
  have slices (i j : S) : mv (h i) u j=m i j := by
    rw [show mv (h i) u j=mv (H i) v j from restricted_mv S (H i) v (hcol i) j]
    change _=M i j
    rw [entries]
    unfold mv
    apply sum_congr rfl
    intro l _
    rw [h23 i j l,h12 i l j,mul_comm]
  rw [← mform,← mform,← mform]
  apply cubic_lift h m ?_ u (fun i => hv i) (fun i j => mnon i j) ?_ row_active ?_ slices ?_ _ mpos
  · ext i j
    change star (M j i)=M i j
    simp only [star_trivial,entries]
    apply sum_congr rfl
    intro l _
    rw [h23 l j i]
  · intro i j
    have path := conn i j
    induction path with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (pos _ _ hstep)
  · ext i j
    change M i j=_
    simp only [entries,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact (restricted_sum S (fun l => v l*H l i j)
      (fun l hl => by rw [inactive l hl, mul_zero])).symm
  · intro i y
    let Y (j : ι) := if hj : j∈S then y ⟨j,hj⟩ else 0
    have hy : (fun j : S => Y j)=y := by funext j; simp [Y,j.property]
    have eq (y z : ι → ℝ) := restricted_form S (H i) y z (hrow i) (hcol i)
    have vv : 0 < form (H i) v v := by
      rw [← eq]
      change 0 < ∑ j : S, u j*mv (h i) u j
      simp only [slices]
      simpa [mv,mul_comm] using row_active i
    have bound := local_bound i v vv Y
    rw [← eq Y Y,← eq v v,← eq Y v,hy] at bound
    exact bound

end A261602.Cubic

namespace A261602.Tensor
open Finset Matrix A261602.Cubic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor stores the value at zero of each mixed coordinate derivative. -/
abbrev T (ι : Type*) := Multiset ι → ℝ
def hess (A : T ι) (s : Multiset ι) : Matrix ι ι ℝ := fun i j => A (i ::ₘ j ::ₘ s)
def deriv (v : ι → ℝ) (A : T ι) : T ι := fun s => ∑ i, v i*A (i ::ₘ s)
def iter : List (ι → ℝ) → T ι → T ι
  | [], A => A
  | v::vs, A => deriv v (iter vs A)
def cauchy (M : Matrix ι ι ℝ) : Prop := ∀ w, 0< form M w w → ∀ x,
  form M x x * form M w w ≤ form M x w ^ 2
def extendsTo (A : T ι) (m : ℕ) (s : Multiset ι) : Prop :=
  ∃ q : Multiset ι, q.card=m ∧ 0< A (s+q)

/-- The support of the cubic is connected on the coordinates actually present. -/
def joined (P : Multiset ι → Prop) (s : Multiset ι) : Prop :=
  ∃ S : Finset ι,
    (∀ i, i ∉ S → ∀ j k, ¬P (i ::ₘ j ::ₘ k ::ₘ s)) ∧
    (∀ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, P (i ::ₘ j ::ₘ k ::ₘ s)) ∧
    (∀ i j : S, Relation.ReflTransGen
      (fun i j : S => ∃ l ∈ S, P (l ::ₘ (i:ι) ::ₘ (j:ι) ::ₘ s)) i j)

theorem iter_nonneg (A : T ι) (vs : List (ι → ℝ)) (hA : ∀ s, 0≤ A s)
    (hvs : ∀ v∈vs, ∀ i, 0≤ v i) (s : Multiset ι) : 0 ≤ iter vs A s := by
  induction vs generalizing s with
  | nil => exact hA _
  | cons v vs ih =>
    exact sum_nonneg (fun i _ => mul_nonneg (hvs _ (by simp) _)
      (ih (fun u hu => hvs u (by simp [hu])) _))

theorem iter_pos (A : T ι) (vs : List (ι → ℝ)) (hA : ∀ s, 0≤ A s)
    (hvs : ∀ v∈vs, ∀ i, 0< v i) (s : Multiset ι) :
    0 < iter vs A s ↔ extendsTo A vs.length s := by
  induction vs generalizing s with
  | nil => simp [iter,extendsTo]
  | cons v vs ih =>
    have hv := hvs v (by simp)
    have ht (u) (hu : u∈vs) := hvs u (by simp [hu])
    have nn (q : Multiset ι) := iter_nonneg A vs hA (fun u hu i => (ht u hu i).le) q
    change 0<∑ i, v i*iter vs A (i ::ₘ s) ↔ _
    rw [sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hv i).le (nn _))]
    constructor
    · rintro ⟨i,_,hp⟩
      obtain ⟨q,hq,hpos⟩ := (ih ht (i ::ₘ s)).mp ((mul_pos_iff_of_pos_left (hv i)).mp hp)
      exact ⟨i ::ₘ q, by simp [hq], by simpa using hpos⟩
    · rintro ⟨q,hq,hp⟩
      induction q using Multiset.induction with
      | empty => simp at hq
      | cons i q _ =>
        refine ⟨i,mem_univ _,mul_pos (hv _) ((ih ht _).mpr ⟨q,?_,?_⟩)⟩
        · simpa using hq
        · simpa using hp

theorem iter_cauchy_positive (A : T ι) (d : ℕ) (vs : List (ι → ℝ))
    (hA : ∀ s, 0≤ A s) (hvs : ∀ v∈vs, ∀ i, 0< v i)
    (base : ∀ s : Multiset ι, s.card+2=d → cauchy (hess A s))
    (connect : ∀ (m : ℕ) (s : Multiset ι), s.card+3+m=d → joined (extendsTo A m) s)
    (s : Multiset ι) (deg : s.card+2+vs.length=d) : cauchy (hess (iter vs A) s) := by
  induction vs generalizing s with
  | nil => exact base s (by simpa using deg)
  | cons v vs ih =>
    have hv := hvs v (by simp)
    have ht (u) (hu : u∈vs) := hvs u (by simp [hu])
    let H (i : ι) : Matrix ι ι ℝ := fun j k => iter vs A (i ::ₘ j ::ₘ k ::ₘ s)
    have hn (i j k : ι) : 0 ≤ H i j k := iter_nonneg A vs hA (fun u hu i => (ht u hu i).le) _
    have hp (i j k : ι) : 0 < H i j k ↔ extendsTo A vs.length (i ::ₘ j ::ₘ k ::ₘ s) :=
      iter_pos A vs hA ht _
    have h12 (i j k : ι) : H i j k=H j i k := by simp only [H,Multiset.cons_swap i j]
    have h23 (i j k : ι) : H i j k=H i k j := by simp only [H,Multiset.cons_swap j k]
    have hlocal (i : ι) : cauchy (H i) := by
      have eq : H i=hess (iter vs A) (i ::ₘ s) := by
        ext j k
        simp only [H,hess,Multiset.cons_swap i j,Multiset.cons_swap i k]
      rw [eq]
      apply ih ht
      simp only [Multiset.card_cons,List.length_cons] at *
      omega
    obtain ⟨S,hin,hact,hconn⟩ := connect vs.length s (by simp only [List.length_cons] at deg; omega)
    have eq : hess (iter (v::vs) A) s=∑ i, v i • H i := by
      ext j k
      simp only [Matrix.sum_apply]
      rfl
    rw [eq]
    intro w hw x
    apply active_cubic H v hv hn h12 h23 S ?_ ?_ ?_ hlocal w x hw
    · intro i hi j k
      exact le_antisymm (le_of_not_gt (fun h => hin i hi j k ((hp ..).mp h))) (hn ..)
    · intro i hi
      obtain ⟨j,hj,k,hk,h⟩ := hact i hi
      exact ⟨j,hj,k,hk,(hp ..).mpr h⟩
    · intro i j
      have h := hconn i j
      induction h with
      | refl => exact .refl
      | tail _ step prev =>
        obtain ⟨l,hl,he⟩ := step
        exact prev.tail ⟨l,hl,(hp ..).mpr he⟩

end A261602.Tensor

namespace A261602.Tensor
open Finset
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]

noncomputable def binary (i j : ι) (c : ℝ) (k : ι) :=
  (if k=i then c else 0)+(if k=j then 1 else 0)

theorem deriv_binary (i j : ι) (c : ℝ) (A : T ι) (s : Multiset ι) :
    deriv (binary i j c) A s=c*A (i ::ₘ s)+A (j ::ₘ s) := by
  simp [deriv,binary,add_mul,sum_add_distrib,ite_mul]

noncomputable def choices (f g : E → ι) (c : E → ℝ) (S : Finset E) (A : T ι) (s : Multiset ι) :=
  ∑ U∈S.powerset, (∏ e∈U,c e)*A (s+U.val.map f+(S\U).val.map g)

theorem choices_insert (f g : E → ι) (c : E → ℝ) (S : Finset E) (e : E) (he : e∉S)
    (A : T ι) (s : Multiset ι) : choices f g c (insert e S) A s =
    c e*choices f g c S A (f e ::ₘ s)+choices f g c S A (g e ::ₘ s) := by
  unfold choices
  rw [sum_powerset_insert he,add_comm,mul_sum]
  apply congrArg₂ (·+·) <;> apply sum_congr rfl <;> intro U hu
  · have heu : e∉U := fun h => he ((mem_powerset.mp hu) h)
    have diff : insert e S\insert e U=S\U := by
      ext x
      by_cases h : x=e <;> simp_all
    rw [diff,prod_insert heu]
    simp [Finset.insert_val_of_notMem heu,mul_assoc]
  · have heu : e∉U := fun h => he ((mem_powerset.mp hu) h)
    have diff : insert e S\U=insert e (S\U) := by
      ext x
      by_cases h : x=e <;> simp_all
    have hz : e∉S\U := by simp [he]
    simp [diff,Finset.insert_val_of_notMem hz]

theorem choices_directions (f g : E → ι) (c : E → ℝ) (hc : ∀ e,0≤ c e) (S : Finset E) :
    ∃ vs : List (ι → ℝ), vs.length=S.card ∧ (∀ v∈vs,∀ i,0≤ v i) ∧
      ∀ A s,iter vs A s=choices f g c S A s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],rfl,by simp,by simp [iter,choices]⟩
  | insert e S he ih =>
    obtain ⟨vs,hlen,hn,eq⟩ := ih
    refine ⟨binary (f e) (g e) (c e) :: vs,by simp [he,hlen],?_,?_⟩
    · intro v hv i
      rcases List.mem_cons.mp hv with rfl | hv
      · unfold binary
        apply add_nonneg
        · split <;> first | exact hc e | exact le_rfl
        · split <;> norm_num
      · exact hn _ hv _
    · intro A s
      simp only [iter,deriv_binary,eq,choices_insert f g c S e he]

theorem iter_append (v w : List (ι → ℝ)) (A : T ι) :
    iter (v++w) A=iter v (iter w A) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append,iter,ih]

end A261602.Tensor

namespace A261602.Tensor
open Finset Matrix A261602.Cubic
variable {ι κ : Type*}

def leftPart (q : Multiset (ι⊕κ)) : Multiset ι := q.filterMap (Sum.elim some (fun _ => none))
def rightPart (q : Multiset (ι⊕κ)) : Multiset κ := q.filterMap (Sum.elim (fun _ => none) some)
@[simp] theorem left_inl (i : ι) (q : Multiset (ι⊕κ)) : leftPart (Sum.inl i ::ₘ q)=i ::ₘ leftPart q :=
  Multiset.filterMap_cons_some _ _ _ rfl
@[simp] theorem left_inr (j : κ) (q : Multiset (ι⊕κ)) : leftPart (Sum.inr j ::ₘ q)=leftPart q :=
  Multiset.filterMap_cons_none _ _ rfl
@[simp] theorem right_inr (j : κ) (q : Multiset (ι⊕κ)) : rightPart (Sum.inr j ::ₘ q)=j ::ₘ rightPart q :=
  Multiset.filterMap_cons_some _ _ _ rfl
@[simp] theorem right_inl (i : ι) (q : Multiset (ι⊕κ)) : rightPart (Sum.inl i ::ₘ q)=rightPart q :=
  Multiset.filterMap_cons_none _ _ rfl
theorem split_card (q : Multiset (ι⊕κ)) : (leftPart q).card+(rightPart q).card=q.card := by
  induction q using Multiset.induction with
  | empty => rfl
  | cons i q ih => cases i <;> simp <;> omega

def product (A : T ι) (B : T κ) : T (ι⊕κ) := fun q => A (leftPart q)*B (rightPart q)
def homogeneous (A : T ι) (d : ℕ) := ∀ q : Multiset ι, q.card≠d → A q=0
variable [Fintype ι] [Fintype κ]
noncomputable def linear (A : T ι) (q : Multiset ι) (x : ι → ℝ) := ∑ i,x i*A (i ::ₘ q)

theorem product_form (A : T ι) (B : T κ) (q : Multiset (ι⊕κ)) (x y : ι⊕κ → ℝ) :
    form (hess (product A B) q) x y =
      B (rightPart q)*form (hess A (leftPart q)) (x ∘ Sum.inl) (y ∘ Sum.inl) +
      A (leftPart q)*form (hess B (rightPart q)) (x ∘ Sum.inr) (y ∘ Sum.inr) +
      linear A (leftPart q) (x ∘ Sum.inl)*linear B (rightPart q) (y ∘ Sum.inr) +
      linear B (rightPart q) (x ∘ Sum.inr)*linear A (leftPart q) (y ∘ Sum.inl) := by
  simp only [form,mv,Fintype.sum_sum_type,hess,product,left_inl,left_inr,right_inl,right_inr,
    linear,Function.comp_apply,mul_add,sum_add_distrib,sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [show ∀ a b c d : ℝ,a+b+c+d=(a+d)+(c+b) from fun a b c d => by ring]
  congr 1 <;> congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring

theorem zero_hess (C : T ι) (s : Multiset ι) (d : ℕ) (hh : homogeneous C d) (hd : s.card+2≠d) :
    hess C s=0 := by
  ext i j
  exact hh _ (by simpa only [Multiset.card_cons] using hd)

theorem zero_linear (C : T ι) (s : Multiset ι) (d : ℕ) (hh : homogeneous C d)
    (hd : s.card+1≠d) (x : ι → ℝ) : linear C s x=0 := by
  have z (i : ι) : C (i ::ₘ s)=0 := hh _ (by simpa using hd)
  simp [linear,z]

theorem empty_form (x y : ι → ℝ) : form (0 : Matrix ι ι ℝ) x y=0 := by simp [form,mv]

theorem product_base (A : T ι) (B : T κ) (d e : ℕ)
    (hnA : ∀ s, 0≤ A s) (hnB : ∀ s,0≤ B s) (homA : homogeneous A d) (homB : homogeneous B e)
    (baseA : ∀ s : Multiset ι,s.card+2=d → cauchy (hess A s))
    (baseB : ∀ s : Multiset κ,s.card+2=e → cauchy (hess B s))
    (q : Multiset (ι⊕κ)) (hq : q.card+2=d+e) : cauchy (hess (product A B) q) := by
  have hc := split_card q
  intro w hw x
  simp only [product_form] at hw ⊢
  by_cases ll : (leftPart q).card+2=d
  · have az := homA (leftPart q) (by omega)
    have lin := zero_linear A (leftPart q) d homA (by omega)
    simp only [az,lin,zero_mul,mul_zero,add_zero] at hw ⊢
    have pos := pos_of_mul_pos_right hw (hnB _)
    have h := baseA _ ll _ pos (x ∘ Sum.inl)
    nlinarith only [mul_nonneg (sq_nonneg (B (rightPart q))) (sub_nonneg.mpr h)]
  by_cases rr : (rightPart q).card+2=e
  · have bz := homB (rightPart q) (by omega)
    have lin := zero_linear B (rightPart q) e homB (by omega)
    simp only [bz,lin,zero_mul,mul_zero,zero_add,add_zero] at hw ⊢
    have pos := pos_of_mul_pos_right hw (hnA _)
    have h := baseB _ rr _ pos (x ∘ Sum.inr)
    nlinarith only [mul_nonneg (sq_nonneg (A (leftPart q))) (sub_nonneg.mpr h)]
  have za := zero_hess A (leftPart q) d homA ll
  have zb := zero_hess B (rightPart q) e homB rr
  simp only [za,zb,empty_form,mul_zero,zero_add]
  nlinarith only [sq_nonneg (linear A (leftPart q) (x ∘ Sum.inl)*linear B (rightPart q) (w ∘ Sum.inr)-
    linear B (rightPart q) (x ∘ Sum.inr)*linear A (leftPart q) (w ∘ Sum.inl))]

end A261602.Tensor

namespace A261602.Tensor
open Multiset
variable {ι κ I J : Type*} [DecidableEq ι] [DecidableEq κ]

def totalsSum (a : Multiset I) (b : Multiset J) : Multiset (I⊕J) :=
  a.map Sum.inl+b.map Sum.inr

@[simp] theorem count_left (q : Multiset (ι⊕κ)) (i : ι) :
    (leftPart q).count i=q.count (Sum.inl i) := by
  induction q using Multiset.induction with
  | empty => rfl
  | cons a q ih => cases a <;> simp [count_cons,ih]
@[simp] theorem count_right (q : Multiset (ι⊕κ)) (j : κ) :
    (rightPart q).count j=q.count (Sum.inr j) := by
  induction q using Multiset.induction with
  | empty => rfl
  | cons a q ih => cases a <;> simp [count_cons,ih]

theorem totals_inj {a a' : Multiset I} {b b' : Multiset J} :
    totalsSum a b=totalsSum a' b' ↔ a=a' ∧ b=b' := by
  have proj (a : Multiset I) (b : Multiset J) : leftPart (totalsSum a b)=a ∧ rightPart (totalsSum a b)=b := by
    induction a using Multiset.induction with
    | empty =>
      induction b using Multiset.induction with
      | empty => exact ⟨rfl,rfl⟩
      | cons j b ih =>
        simpa only [totalsSum,map_cons,add_cons,left_inr,right_inr,cons_inj_right] using ih
    | cons i a ih =>
      simpa only [totalsSum,map_cons,cons_add,left_inl,right_inl,cons_inj_right] using ih
  constructor
  · intro eq
    exact ⟨(proj a b).1.symm.trans ((congrArg leftPart eq).trans (proj a' b').1),
      (proj a b).2.symm.trans ((congrArg rightPart eq).trans (proj a' b').2)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem map_split (q : Multiset (ι⊕κ)) (l : ι → I) (r : κ → J) :
    q.map (Sum.map l r)=totalsSum ((leftPart q).map l) ((rightPart q).map r) := by
  induction q using Multiset.induction with
  | empty => rfl
  | cons i q ih => cases i <;> simp [totalsSum,ih]

def partition {α β : Type*} [DecidableEq α] (A : T α) (block : α → β) (cap : α → ℕ)
    (total : Multiset β) := ∀ t, 0< A t ↔ t.map block=total ∧ ∀ i, t.count i≤ cap i

theorem product_partition (A : T ι) (B : T κ) (l : ι → I) (r : κ → J) (cl : ι → ℕ)
    (cr : κ → ℕ) (tl : Multiset I) (tr : Multiset J)
    (ha : partition A l cl tl) (hb : partition B r cr tr) (nnA : ∀ q, 0≤ A q) (nnB : ∀ q,0≤ B q) :
    partition (product A B) (Sum.map l r) (Sum.elim cl cr) (totalsSum tl tr) := by
  intro q
  have caps : (∀ i : ι⊕κ, q.count i≤ Sum.elim cl cr i) ↔
      (∀ i, (leftPart q).count i≤ cl i) ∧ (∀ j, (rightPart q).count j≤ cr j) := by
    constructor
    · intro h; exact ⟨fun i => by simpa using h (.inl i),fun j => by simpa using h (.inr j)⟩
    · rintro ⟨hl,hr⟩ (i | j)
      · simpa using hl i
      · simpa using hr j
  have p : 0< A (leftPart q)*B (rightPart q) ↔ 0< A (leftPart q) ∧ 0< B (rightPart q) :=
    ⟨fun h => ⟨pos_of_mul_pos_left h (nnB _),pos_of_mul_pos_right h (nnA _)⟩,fun h => mul_pos h.1 h.2⟩
  simp only [product,p,ha _,hb _,map_split,totals_inj,caps]
  tauto

end A261602.Tensor

namespace A261602.Tensor
open Finset Topology Filter A261602.Cubic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shift (vs : List (ι → ℝ)) (t : ℝ) := vs.map (fun v i => v i+t)

theorem iter_continuous (vs : List (ι → ℝ)) (A : T ι) (s : Multiset ι) :
    Continuous (fun t : ℝ => iter (shift vs t) A s) := by
  induction vs generalizing s with
  | nil => exact continuous_const
  | cons v vs ih =>
    change Continuous (fun t : ℝ => ∑ i, (v i+t)*iter (shift vs t) A (i ::ₘ s))
    exact continuous_finsetSum _ (fun i _ => (continuous_const.add continuous_id).mul (ih _))

theorem iter_form_continuous (vs : List (ι → ℝ)) (A : T ι) (s : Multiset ι) (x y : ι → ℝ) :
    Continuous (fun t : ℝ => form (hess (iter (shift vs t) A) s) x y) := by
  unfold form mv hess
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun j _ => (iter_continuous vs A _).mul continuous_const)

theorem iter_cauchy (A : T ι) (d : ℕ) (vs : List (ι → ℝ))
    (hA : ∀ s, 0≤ A s) (hvs : ∀ v∈vs, ∀ i, 0≤ v i)
    (base : ∀ s : Multiset ι, s.card+2=d → cauchy (hess A s))
    (connect : ∀ (m : ℕ) (s : Multiset ι), s.card+3+m=d → joined (extendsTo A m) s)
    (s : Multiset ι) (deg : s.card+2+vs.length=d) : cauchy (hess (iter vs A) s) := by
  let Q (t : ℝ) (x y : ι → ℝ) := form (hess (iter (shift vs t) A) s) x y
  have zero : shift vs 0=vs := by simpa [shift] using List.map_id vs
  have c (x y : ι → ℝ) : Tendsto (fun t => Q t x y) (𝓝[>] (0:ℝ)) (𝓝 (Q 0 x y)) :=
    (iter_form_continuous vs A s x y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  intro w hw x
  have eq (x y : ι → ℝ) : Q 0 x y=form (hess (iter vs A) s) x y := by simp [Q,zero]
  rw [← eq] at hw
  rw [← eq,← eq,← eq]
  apply le_of_tendsto_of_tendsto ((c x x).mul (c w w)) ((c x w).pow 2)
  filter_upwards [self_mem_nhdsWithin,(c w w) (Ioi_mem_nhds hw)] with t ht hpos
  have tp : 0< t := ht
  have pos (u) (hu : u∈shift vs t) (i : ι) : 0< u i := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact add_pos_of_nonneg_of_pos (hvs _ hv _) tp
  exact iter_cauchy_positive A d (shift vs t) hA pos base connect s
    (by simpa [shift] using deg) w hpos x

end A261602.Tensor

namespace A261602.Tensor
open Multiset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bases (A : T ι) (m : ℕ) (s : Multiset ι) :=
  {q : Multiset ι // q.card=m+3 ∧ 0< A (s+q)}

def swapOne {A : T ι} {m : ℕ} {s : Multiset ι} (u v : bases A m s) : Prop :=
  ∃ i j q, u.val=i ::ₘ q ∧ v.val=j ::ₘ q

theorem two_more {m : ℕ} {u : Multiset ι} (hu : u.card=m+3) {i : ι} (hi : i∈u) :
    ∃ j k q, u=i ::ₘ j ::ₘ k ::ₘ q ∧ q.card=m := by
  obtain ⟨v,rfl⟩ := exists_cons_of_mem hi
  obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (show 0< v.card by simp only [card_cons] at hu; omega)
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hj
  obtain ⟨k,hk⟩ := card_pos_iff_exists_mem.mp (show 0< w.card by simp only [card_cons] at hu; omega)
  obtain ⟨q,rfl⟩ := exists_cons_of_mem hk
  exact ⟨j,k,q,rfl, by simp only [card_cons] at hu; omega⟩

theorem one_more {m : ℕ} {u : Multiset ι} (hu : u.card=m+3) {i j : ι} (hne : i≠j)
    (hi : i∈u) (hj : j∈u) :
    ∃ k q, u=i ::ₘ j ::ₘ k ::ₘ q ∧ q.card=m := by
  obtain ⟨v,rfl⟩ := exists_cons_of_mem hi
  have h : j∈v := (mem_cons.mp hj).resolve_left (Ne.symm hne)
  obtain ⟨w,rfl⟩ := exists_cons_of_mem h
  obtain ⟨k,hk⟩ := card_pos_iff_exists_mem.mp (show 0< w.card by simp only [card_cons] at hu; omega)
  obtain ⟨q,rfl⟩ := exists_cons_of_mem hk
  exact ⟨k,q,rfl, by simp only [card_cons] at hu; omega⟩

theorem joined_of_exchanges (A : T ι) (m : ℕ) (s : Multiset ι)
    (exchanges : ∀ u v : bases A m s, Relation.ReflTransGen swapOne u v) :
    joined (extendsTo A m) s := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => ∃ u : bases A m s, i∈u.val
  have mem (i : ι) : i∈S ↔ ∃ u : bases A m s, i∈u.val := by simp [S]
  have triple (u : bases A m s) (i j k : ι) (q : Multiset ι)
      (eq : u.val=i ::ₘ j ::ₘ k ::ₘ q) (hq : q.card=m) :
      extendsTo A m (i ::ₘ j ::ₘ k ::ₘ s) := by
    exact ⟨q,hq,by simpa [eq] using u.property.2⟩
  let edge (a b : S) := ∃ l∈S, extendsTo A m (l ::ₘ (a:ι) ::ₘ (b:ι) ::ₘ s)
  have clique (u : bases A m s) (i j : S) (hi : (i:ι)∈u.val) (hj : (j:ι)∈u.val) :
      Relation.ReflTransGen edge i j := by
    by_cases eq : i=j
    · subst j; exact .refl
    obtain ⟨k,q,eq',hq⟩ := one_more u.property.1 (fun h => eq (Subtype.ext h)) hi hj
    apply Relation.ReflTransGen.single
    refine ⟨k,(mem k).mpr ⟨u,by simp [eq']⟩,triple u k i j q ?_ hq⟩
    rw [eq',cons_swap k i,cons_swap k j]
  have bridge {u v : bases A m s} (path : Relation.ReflTransGen swapOne u v) :
      ∀ i j : S, (i:ι)∈u.val → (j:ι)∈v.val → Relation.ReflTransGen edge i j := by
    induction path with
    | refl => exact clique _
    | @tail v w _ step ih =>
      obtain ⟨a,b,q,hv,hw⟩ := step
      have hc := w.property.1
      rw [hw,card_cons] at hc
      obtain ⟨k,hk⟩ := card_pos_iff_exists_mem.mp (show 0< q.card by omega)
      have kv : k∈v.val := by simp [hv,hk]
      have kw : k∈w.val := by simp [hw,hk]
      let t : S := ⟨k,(mem _).mpr ⟨v,kv⟩⟩
      exact fun i j hi hj => (ih i t hi kv).trans (clique w t j kw hj)
  refine ⟨S,?_,?_,?_⟩
  · rintro i hi j k ⟨q,hq,hpos⟩
    let u : bases A m s := ⟨i ::ₘ j ::ₘ k ::ₘ q,by simp [hq],by simpa using hpos⟩
    exact hi ((mem _).mpr ⟨u,mem_cons_self ..⟩)
  · intro i hi
    obtain ⟨u,hu⟩ := (mem _).mp hi
    obtain ⟨j,k,q,eq,hq⟩ := two_more u.property.1 hu
    exact ⟨j,(mem _).mpr ⟨u,by simp [eq]⟩,k,(mem _).mpr ⟨u,by simp [eq]⟩,triple u i j k q eq hq⟩
  · intro i j
    obtain ⟨u,hu⟩ := (mem _).mp i.property
    obtain ⟨v,hv⟩ := (mem _).mp j.property
    exact bridge (exchanges u v) i j hu hv

end A261602.Tensor

namespace A261602.Tensor
open Multiset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

theorem partition_exchanges (A : T ι) (block : ι → κ) (cap : ι → ℕ) (totals : Multiset κ)
    (support : ∀ t, 0< A t ↔ t.map block=totals ∧ ∀ i, t.count i≤ cap i)
    (m : ℕ) (s : Multiset ι) (U V : bases A m s) : Relation.ReflTransGen swapOne U V := by
  classical
  have aux (v : Multiset ι) : ∀ (u f : Multiset ι) (U V : bases A m s),
      U.val=f+u → V.val=f+v → u.map block=v.map block → Relation.ReflTransGen swapOne U V := by
    induction v using Multiset.induction with
    | empty =>
      intro u f U V hu hv eq
      have uc := congrArg card eq
      have uz : u=0 := by simpa using uc
      obtain rfl : U=V := Subtype.ext (by simpa [hu,hv,uz])
      exact .refl
    | cons j v ih =>
      intro u f U V hu hv maps
      have pick : ∃ i∈u, block i=block j ∧ (i=j ∨ j∉u) := by
        by_cases hj : j∈u
        · exact ⟨j,hj,rfl,Or.inl rfl⟩
        have hm : block j∈u.map block := by rw [maps,map_cons]; exact mem_cons_self .. 
        obtain ⟨i,hi,hc⟩ := mem_map.mp hm
        exact ⟨i,hi,hc,Or.inr hj⟩
      obtain ⟨i,hi,hij,choice⟩ := pick
      obtain ⟨q,hq⟩ := exists_cons_of_mem hi
      have ue : U.val=i ::ₘ (f+q) := by simp [hu,hq]
      have ve : V.val=j ::ₘ (f+v) := by simp [hv]
      have qt : q.map block=v.map block := by simpa [hq,hij] using maps
      let q' := j ::ₘ (f+q)
      have pos : 0< A (s+q') := by
        obtain ⟨um,ub⟩ := (support _).mp U.property.2
        obtain ⟨_,vb⟩ := (support _).mp V.property.2
        apply (support _).mpr
        constructor
        · simpa [ue,q',hij] using um
        · intro k
          by_cases kj : k=j
          · subst k
            rcases choice with rfl | hnot
            · simpa [ue,q'] using ub i
            · have hnotq : j∉q := by intro h; exact hnot (by simp [hq,h])
              have bound := vb j
              simp [ve,q',count_eq_zero.mpr hnotq] at bound ⊢
              omega
          · have bound := ub k
            by_cases ki : k=i
            · subst k
              simp [ue,q',kj] at bound ⊢
              omega
            · simpa [ue,q',kj,ki,Ne.symm kj,Ne.symm ki] using bound
      let W : bases A m s := ⟨q',by simpa [ue,q'] using U.property.1,pos⟩
      have step : swapOne U W := ⟨i,j,f+q,ue,rfl⟩
      exact (Relation.ReflTransGen.single step).trans
        (ih q (j ::ₘ f) W V (by simp [W,q']) (by simp [ve]) qt)
  apply aux V.val U.val 0 U V (by simp) (by simp)
  have um := ((support _).mp U.property.2).1
  have vm := ((support _).mp V.property.2).1
  exact add_left_cancel (by simpa only [Multiset.map_add] using um.trans vm.symm)

/-- Every nonnegative directional derivative of a homogeneous tensor with
partition support preserves the reverse Cauchy inequality on its quadratic slices. -/
theorem partition_lift (A : T ι) (d : ℕ) (block : ι → κ) (cap : ι → ℕ) (totals : Multiset κ)
    (support : ∀ t, 0< A t ↔ t.map block=totals ∧ ∀ i, t.count i≤ cap i)
    (hn : ∀ t, 0≤ A t)
    (base : ∀ s : Multiset ι, s.card+2=d → cauchy (hess A s))
    (vs : List (ι → ℝ)) (hvs : ∀ v∈vs, ∀ i, 0≤ v i) (s : Multiset ι)
    (degree : s.card+2+vs.length=d) : cauchy (hess (iter vs A) s) :=
  iter_cauchy A d vs hn hvs base (fun m s _ => joined_of_exchanges A m s
    (partition_exchanges A block cap totals support m s)) s degree

end A261602.Tensor

namespace A261602.Row
open Finset
variable {E I : Type*} [DecidableEq E] [DecidableEq I] [Fintype I]

def group (row : E → I) (R : Finset E) (i : I) := R.filter (fun e => row e=i)
def height (row : E → I) (R : Finset E) (i : I) := (group row R i).card
noncomputable def mass (row : E → I) (R : Finset E) : ℝ :=
  ∏ i : I, ((height row R i).factorial : ℝ)

theorem mass_pos (row : E → I) (R : Finset E) : 0< mass row R := by
  exact prod_pos (fun i _ => by exact_mod_cast Nat.factorial_pos (height row R i))

theorem group_erase (row : E → I) (R : Finset E) (e : E) (i : I) :
    group row (R.erase e) i=(group row R i).erase e := by
  ext a
  simp [group,and_assoc]

theorem height_same (row : E → I) (R : Finset E) {e : E} (he : e∈R) :
    height row (R.erase e) (row e)+1=height row R (row e) := by
  unfold height
  rw [group_erase]
  exact card_erase_add_one (by simp [group,he])

theorem height_other (row : E → I) (R : Finset E) {e : E} {i : I} (h : i≠row e) :
    height row (R.erase e) i=height row R i := by
  simp [height,group_erase,Finset.erase_eq_of_notMem (show e∉group row R i by simp [group,Ne.symm h])]

theorem mass_step (row : E → I) (R : Finset E) {e : E} (he : e∈R) :
    mass row (R.erase e)*(height row R (row e) : ℝ)=mass row R := by
  let f (S : Finset E) (i : I) : ℝ := (height row S i).factorial
  have split (S : Finset E) : mass row S=
      (∏ i∈(univ : Finset I).erase (row e),f S i)*f S (row e) :=
    (prod_erase_mul _ _ (mem_univ _)).symm
  have same : (∏ i∈(univ : Finset I).erase (row e),f (R.erase e) i)=
      (∏ i∈(univ : Finset I).erase (row e),f R i) := by
    apply prod_congr rfl
    intro i hi
    simp [f,height_other row R (mem_erase.mp hi).1]
  rw [split,split,same,mul_assoc]
  apply congrArg (_*·)
  have h := height_same row R he
  let k := height row (R.erase e) (row e)
  change (k.factorial : ℝ)*(height row R (row e))=((height row R (row e)).factorial : ℝ)
  rw [← h,Nat.factorial_succ]
  push_cast
  ring

theorem mass_ratio (row : E → I) (R : Finset E) {e : E} (he : e∈R) :
    mass row (R.erase e)=mass row R/(height row R (row e) : ℝ) := by
  have h := height_same row R he
  have pos : 0< height row R (row e) := by omega
  exact (eq_div_iff (by exact_mod_cast pos.ne')).mpr (mass_step row R he)

end A261602.Row

namespace A261602.Row
open Finset Matrix A261602.Cubic A261602.Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric matrix with nonnegative off-diagonal terms and nonpositive
row sums is negative semidefinite. -/
theorem form_nonpos (D : Matrix ι ι ℝ) (symm : ∀ i j, D i j=D j i)
    (off : ∀ i j, i≠j → 0≤ D i j) (rows : ∀ i, ∑ j,D i j ≤ 0) (x : ι → ℝ) :
    form D x x ≤ 0 := by
  have energy : 0 ≤ ∑ i, ∑ j,D i j*(x i-x j)^2 := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    by_cases h : i=j
    · simp [h]
    exact mul_nonneg (off _ _ h) (sq_nonneg _)
  have rowbound : ∑ i, ∑ j,D i j*x i^2 ≤ 0 := by
    apply sum_nonpos
    intro i _
    rw [← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (rows i) (sq_nonneg _)
  have columns : (∑ i, ∑ j,D i j*x j^2)=(∑ i, ∑ j,D i j*x i^2) := by
    rw [sum_comm]; exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by rw [symm]))
  have ident : (∑ i, ∑ j,D i j*(x i-x j)^2)=
      ((∑ i, ∑ j,D i j*x i^2)+(∑ i, ∑ j,D i j*x j^2))-2*form D x x := by
    simp only [form,mv,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intros
    ring
  linarith

theorem rank_one_correction (M D : Matrix ι ι ℝ) (u : ι → ℝ) (c : ℝ) (s : ι)
    (hc : 0< c) (hs : u s=1) (ds : ∀ i, D i s=0)
    (entries : ∀ i j, M i j=c*u i*u j+D i j)
    (symm : ∀ i j,D i j=D j i) (off : ∀ i j,i≠j→0≤ D i j)
    (rows : ∀ i, ∑ j,D i j≤0) : cauchy M := by
  let e (i : ι) : ℝ := if i=s then 1 else 0
  have hsymm : M.IsHermitian := by
    ext i j
    change star (M j i)=M i j
    rw [star_trivial,entries,entries,symm i j]
    ring
  have line (x : ι → ℝ) : form M x e=c*(∑ i,u i*x i) := by
    simp [form,mv,e,mul_ite,entries,hs,ds,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have value (x : ι → ℝ) : form M x x=c*(∑ i,u i*x i)^2+form D x x := by
    simp only [form,mv,entries,add_mul,sum_add_distrib,mul_add]
    rw [add_left_inj,pow_two,sum_mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_sum]
    apply sum_congr rfl
    intros
    ring
  intro w hww x
  apply change_axis M hsymm e w _ hww x
  intro z hz
  rw [line] at hz
  have z0 := (mul_eq_zero.mp hz).resolve_left hc.ne'
  simpa [value,z0] using form_nonpos D symm off rows z

end A261602.Row

namespace A261602.Row
open Finset Matrix A261602.Tensor
variable {E I : Type*} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]

noncomputable def first (row : E → I) (R : Finset E) : Option E → ℝ
  | none => 1
  | some e => if e∈R then 1/(height row R (row e):ℝ) else 0

noncomputable def diagMass (row : E → I) (R : Finset E) (e : E) :=
  mass row R/(height row R (row e):ℝ)^2

noncomputable def correction (row : E → I) (R : Finset E) : Matrix (Option E) (Option E) ℝ
  | some e,some f =>
    if e∈R ∧ f∈group row R (row e) then
      if f=e then -(diagMass row R e)
      else diagMass row R e/((height row R (row e)-1 : ℕ):ℝ)
    else 0
  | _,_ => 0

theorem correction_symm (row : E → I) (R : Finset E) (a b : Option E) :
    correction row R a b=correction row R b a := by
  cases a with
  | none => cases b <;> rfl
  | some e =>
    cases b with
    | none => rfl
    | some f =>
      by_cases h : row e=row f
      · simp only [correction,group,mem_filter,diagMass,h,and_true,true_and,Eq.comm (a:=e),and_comm]
      · simp [correction,group,h,Ne.symm h]

theorem lap_row (G : Finset E) (e : E) (he : e∈G) (c : ℝ) (hc : 0≤ c) :
    (∑ f : E,if f∈G then (if f=e then -c else c/((G.card-1 : ℕ):ℝ)) else 0)≤0 := by
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  rw [← sum_erase_add G _ he]
  have same : (∑ f∈G.erase e,if f=e then -c else c/((G.card-1 : ℕ):ℝ))=
      (G.erase e).card*(c/((G.card-1 : ℕ):ℝ)) := by
    trans ∑ f ∈ G.erase e, c/((G.card-1 : ℕ):ℝ)
    · exact sum_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)
    · simp
  rw [same,if_pos rfl,card_erase_of_mem he]
  by_cases h : G.card-1=0
  · simp [h,hc]
  have nz : ((G.card-1 : ℕ):ℝ) ≠ 0 := by exact_mod_cast h
  rw [show ((G.card-1 : ℕ):ℝ)*(c/((G.card-1 : ℕ):ℝ))=c by field_simp]
  simp

theorem template_cauchy (row : E → I) (R : Finset E) (M : Matrix (Option E) (Option E) ℝ)
    (entries : ∀ i j,M i j=mass row R*first row R i*first row R j+correction row R i j) :
    cauchy M := by
  apply rank_one_correction M (correction row R) (first row R) (mass row R) none
    (mass_pos row R) rfl (fun i => by cases i <;> rfl) entries (correction_symm row R)
  · rintro (_ | e) (_ | f) h <;> try {exact le_rfl}
    have ne : f≠e := fun eq => h (congrArg some eq.symm)
    by_cases g : e∈R ∧ f∈group row R (row e)
    · simp only [correction,if_pos g,if_neg ne,diagMass]
      positivity [mass_pos row R]
    · simp [correction,g]
  · rintro (_ | e)
    · simp [correction]
    · rw [Fintype.sum_option]
      by_cases he : e∈R
      · simpa [correction,he,height] using lap_row (group row R (row e)) e
          (by simp [group,he]) (diagMass row R e) (by unfold diagMass; positivity [mass_pos row R])
      · simp [correction,he]

end A261602.Row

namespace A261602.Row
open Finset Matrix A261602.Tensor
variable {E I : Type*} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]

noncomputable def kernel (row : E → I) (R : Finset E) : Matrix (Option E) (Option E) ℝ
  | none,none => mass row R
  | none,some e | some e,none => if e∈R then mass row (R.erase e) else 0
  | some e,some f => if e∈R ∧ f∈R ∧ e≠f then mass row ((R.erase e).erase f) else 0

theorem kernel_cauchy (row : E → I) (R : Finset E) : cauchy (kernel row R) := by
  apply template_cauchy row R
  intro a b
  cases a with
  | none =>
    cases b with
    | none => simp [kernel,first,correction]
    | some f =>
      by_cases h : f∈R
      · simp [kernel,first,correction,h,mass_ratio row R h,div_eq_mul_inv]
      · simp [kernel,first,correction,h]
  | some e =>
    cases b with
    | none =>
      by_cases h : e∈R
      · simp [kernel,first,correction,h,mass_ratio row R h,div_eq_mul_inv]
      · simp [kernel,first,correction,h]
    | some f =>
      by_cases he : e∈R
      · by_cases hf : f∈R
        · by_cases eq : e=f
          · subst f
            simp [kernel,first,correction,group,diagMass,he,div_eq_mul_inv,pow_two]
            ring
          · have hfe : f∈R.erase e := mem_erase.mpr ⟨Ne.symm eq,hf⟩
            by_cases g : row f=row e
            · have h1 := height_same row R he
              have h2 := height_same row (R.erase e) hfe
              rw [g] at h2
              have heq : height row (R.erase e) (row e)=height row R (row e)-1 := by omega
              have h0 : (height row R (row e):ℝ)≠0 := by exact_mod_cast (show height row R (row e)≠0 by omega)
              have h01 : ((height row R (row e)-1 : ℕ):ℝ)≠0 := by
                exact_mod_cast (show height row R (row e)-1≠0 by omega)
              have gap : ((height row R (row e)-1 : ℕ):ℝ)=(height row R (row e):ℝ)-1 := by
                rw [Nat.cast_sub (by omega : 1≤ height row R (row e)),Nat.cast_one]
              simp [kernel,he,hf,eq,
                mass_ratio row (R.erase e) hfe,mass_ratio row R he,first,correction,group,mem_filter,
                g,Ne.symm eq,diagMass,heq]
              field_simp
              rw [gap]
              ring
            · simp [kernel,first,correction,group,diagMass,he,hf,eq,g,mass_ratio row (R.erase e) hfe,
                mass_ratio row R he,height_other row R g,div_eq_mul_inv]
        · simp [kernel,first,correction,group,hf]
      · simp [kernel,first,correction,he]

end A261602.Row

namespace A261602.Row
open Finset Matrix A261602.Cubic A261602.Tensor
variable {E I : Type*} [Fintype E] [DecidableEq E] [DecidableEq I] [Fintype I]

def free (q : Multiset (Option E)) : Finset E := univ.filter fun e => some e∉q
def slots (q : Multiset (Option E)) : Prop := ∀ e : E,q.count (some e)≤1
@[simp] theorem free_mem (q : Multiset (Option E)) (e : E) : e∈free q ↔ some e∉q := by simp [free]

@[simp] theorem free_none (q : Multiset (Option E)) : free (none ::ₘ q)=free q := by
  ext i
  simp [free]
@[simp] theorem free_some (q : Multiset (Option E)) (e : E) : free (some e ::ₘ q)=(free q).erase e := by
  ext i
  simp [free]
@[simp] theorem slots_none (q : Multiset (Option E)) : slots (none ::ₘ q) ↔ slots q := by
  simp [slots,Multiset.count_cons]
@[simp] theorem slots_some (q : Multiset (Option E)) (e : E) :
    slots (some e ::ₘ q) ↔ some e∉q ∧ slots q := by
  constructor
  · intro h
    have cnt := h e
    simp only [Multiset.count_cons_self] at cnt
    refine ⟨Multiset.count_eq_zero.mp (by omega),?_⟩
    intro i
    have hi := h i
    by_cases eq : i=e
    · subst i; omega
    · simpa [Multiset.count_cons,eq,Ne.symm eq] using hi
  · intro ⟨he,h⟩ i
    by_cases eq : i=e
    · subst i; simp [Multiset.count_cons_self,Multiset.count_eq_zero.mpr he]
    · simpa [Multiset.count_cons,eq,Ne.symm eq] using h i

/-- The value of a top mixed partial of a row moment polynomial.
The distinguished index none denotes the integration parameter. -/
noncomputable def rowT (row : E → I) (d : ℕ) : T (Option E) := by
  classical
  exact fun q => if q.card=d ∧ slots q then mass row (free q) else 0

theorem rowT_nonneg (row : E → I) (d : ℕ) (q : Multiset (Option E)) : 0≤ rowT row d q := by
  unfold rowT
  split
  · exact (mass_pos ..).le
  · rfl

theorem rowT_pos (row : E → I) (d : ℕ) (q : Multiset (Option E)) :
    0< rowT row d q ↔ q.card=d ∧ slots q := by
  unfold rowT
  split <;> rename_i h
  · simp [h,mass_pos]
  · simp [h]

theorem rowT_base (row : E → I) (d : ℕ) (q : Multiset (Option E)) (hd : q.card+2=d) :
    cauchy (hess (rowT row d) q) := by
  by_cases hs : slots q
  · have eq : hess (rowT row d) q=kernel row (free q) := by
      ext a b
      cases a with
      | none =>
        cases b with
        | none => simp [hess,rowT,hd,hs,kernel]
        | some f => simp [hess,rowT,hd,hs,kernel]
      | some e =>
        cases b with
        | none => simp [hess,rowT,hd,hs,kernel]
        | some f =>
          by_cases he : some e∈q <;> by_cases hf : some f∈q <;> by_cases eq : e=f <;>
            simp [hess,rowT,hd,hs,kernel,he,hf,eq,erase_right_comm]
    rw [eq]
    exact kernel_cauchy row (free q)
  · have zero : hess (rowT row d) q=0 := by
      ext a b
      cases a <;> cases b <;> simp [hess,rowT,hd,hs]
    rw [zero]
    intro w h
    simp [form,mv] at h

end A261602.Row

namespace A261602.Tensor
open Finset A261602.Cubic
variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def edgeT : T (E×Bool) :=
  fun q => if q.map Prod.fst=(univ : Finset E).val then 1 else 0

theorem cross_cauchy {α : Type*} [Fintype α] (M : Matrix α α ℝ) (u v : α → ℝ)
    (rule : ∀ i j, M i j=u i*v j+v i*u j) : cauchy M := by
  let F (a x : α → ℝ) := ∑ i,a i*x i
  have f (x y : α → ℝ) : form M x y=F u x*F v y+F v x*F u y := by
    simp only [form,mv,rule,add_mul,sum_add_distrib,mul_add,F,sum_mul_sum]
    simp only [mul_sum,mul_comm,mul_left_comm,mul_assoc]
  intro w _ x
  simp only [f]
  nlinarith only [sq_nonneg (F u x*F v w-F v x*F u w)]

theorem two_eq (q : Multiset E) (a b i j : E) :
    i ::ₘ j ::ₘ q=a ::ₘ b ::ₘ q ↔ (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  constructor
  · intro eq
    have eq' : (i ::ₘ {j} : Multiset E)=(a ::ₘ {b} : Multiset E) :=
      add_right_cancel (b:=q) (by simpa using eq)
    have h : i=a ∨ i=b := by
      have mem : i∈a ::ₘ ({b} : Multiset E) := eq' ▸ Multiset.mem_cons_self ..
      simpa using mem
    rcases h with rfl | rfl
    · simp_all
    · rw [Multiset.cons_swap a i] at eq
      simp_all
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · apply Multiset.cons_swap

theorem edgeT_base (q : Multiset (E×Bool)) : cauchy (hess edgeT q) := by
  by_cases h : ∃ a b : E, a ::ₘ b ::ₘ q.map Prod.fst=(univ : Finset E).val
  · obtain ⟨a,b,hab⟩ := h
    have ne : a≠b := by
      have hn := (univ : Finset E).nodup
      rw [← hab] at hn
      exact fun e => (Multiset.nodup_cons.mp hn).1 (Multiset.mem_cons.mpr (Or.inl e))
    let u (i : E×Bool) : ℝ := if i.1=a then 1 else 0
    let v (i : E×Bool) : ℝ := if i.1=b then 1 else 0
    apply cross_cauchy _ u v
    intro i j
    simp only [hess,edgeT,Multiset.map_cons,← hab,two_eq,u,v]
    by_cases ia : i.1=a <;> by_cases ib : i.1=b <;> by_cases ja : j.1=a <;> by_cases jb : j.1=b <;>
      simp_all
  · have z : hess edgeT q=0 := by
      ext i j
      simp only [hess,edgeT,Multiset.map_cons]
      exact if_neg (fun h' => h ⟨i.1,j.1,h'⟩)
    rw [z]
    intro w hw
    simp [form,mv] at hw

end A261602.Tensor

namespace A261602.Start
open Finset Multiset A261602.Tensor A261602.Row

structure Factor (α β : Type*) [Fintype α] [DecidableEq α] where
  coeff : T α
  degree : ℕ
  block : α → β
  cap : α → ℕ
  totals : Multiset β
  nonnegative : ∀ t, 0≤ coeff t
  support : partition coeff block cap totals
  homogeneous : A261602.Tensor.homogeneous coeff degree
  quadratic : ∀ q : Multiset α,q.card+2=degree → cauchy (hess coeff q)

noncomputable def rowFactor {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    (row : E → I) (d : ℕ) : Factor (Option E) Unit where
  coeff := rowT row d
  degree := d
  block _ := ()
  cap o := o.elim d (fun _ => 1)
  totals := Multiset.replicate d ()
  nonnegative := rowT_nonneg row d
  support q := by
    rw [rowT_pos]
    have card : q.map (fun _ => ())=Multiset.replicate d () ↔ q.card=d := by
      rw [Multiset.map_const']
      constructor
      · intro h; simpa using congrArg Multiset.card h
      · intro h; rw [h]
    rw [card]
    constructor
    · rintro ⟨h,hs⟩
      refine ⟨h,?_⟩
      rintro (_ | i)
      · simpa [← h] using (Multiset.count_le_card none q)
      · exact hs i
    · rintro ⟨h,hs⟩
      exact ⟨h,fun i => hs (some i)⟩
  homogeneous q h := by simp [rowT,h]
  quadratic := rowT_base row d

noncomputable def edgeFactor (E : Type*) [Fintype E] [DecidableEq E] : Factor (E×Bool) E where
  coeff := edgeT
  degree := Fintype.card E
  block := Prod.fst
  cap _ := Fintype.card E
  totals := (univ : Finset E).val
  nonnegative q := by unfold edgeT; split <;> norm_num
  support q := by
    by_cases eq : q.map Prod.fst=(univ : Finset E).val
    · have hc : q.card=Fintype.card E := by simpa using congrArg Multiset.card eq
      simp [edgeT,eq,← hc,Multiset.count_le_card]
    · simp [edgeT,eq]
  homogeneous q h := by
    have ne : q.map Prod.fst ≠ (univ : Finset E).val := fun eq => h (by simpa using congrArg Multiset.card eq)
    simp [edgeT,ne]
  quadratic q _ := edgeT_base q

noncomputable def times {α β γ δ : Type*} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (p : Factor α β) (q : Factor γ δ) : Factor (α⊕γ) (β⊕δ) where
  coeff := product p.coeff q.coeff
  degree := p.degree+q.degree
  block := Sum.map p.block q.block
  cap := Sum.elim p.cap q.cap
  totals := totalsSum p.totals q.totals
  nonnegative s := mul_nonneg (p.nonnegative _) (q.nonnegative _)
  support := product_partition _ _ _ _ _ _ _ _ p.support q.support p.nonnegative q.nonnegative
  homogeneous s h := by
    have card := split_card s
    by_cases hl : (leftPart s).card=p.degree
    · simp [Tensor.product,q.homogeneous (rightPart s) (by omega)]
    · simp [Tensor.product,p.homogeneous _ hl]
  quadratic := product_base _ _ _ _ p.nonnegative q.nonnegative p.homogeneous q.homogeneous p.quadratic q.quadratic

abbrev Coord (E : Type*) := (Option E ⊕ Option E) ⊕ (E×Bool)
noncomputable def seed {E I J : Type*} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (row : E → I) (col : E → J) (d e : ℕ) : Factor (Coord E) ((Unit⊕Unit)⊕E) :=
  times (times (rowFactor row d) (rowFactor col e)) (edgeFactor E)

theorem derivative_cauchy {E I J : Type*} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (row : E → I) (col : E → J) (d e : ℕ) (vs : List (Coord E → ℝ))
    (hn : ∀ v∈vs, ∀ i,0≤ v i) (s : Multiset (Coord E)) (hd : s.card+2+vs.length=d+e+Fintype.card E) :
    cauchy (hess (iter vs (seed row col d e).coeff) s) :=
  let P := seed row col d e
  partition_lift P.coeff P.degree P.block P.cap P.totals P.support P.nonnegative P.quadratic vs hn s hd

end A261602.Start

namespace A261602.Start
open Finset A261602.Tensor A261602.Row
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def aSlot (e : E) : Coord E := .inl (.inl (some e))
def bSlot (e : E) : Coord E := .inl (.inr (some e))
def wSlot (e : E) : Coord E := .inr (e,false)
def zSlot (e : E) : Coord E := .inr (e,true)
def sSlot : Coord E := .inl (.inl none)
def tSlot : Coord E := .inl (.inr none)

noncomputable def contract (row : E → I) (col : E → J) (r t : ℕ) (c : E → ℝ) : T (Coord E) :=
  choices aSlot bSlot c univ (choices aSlot wSlot (fun _ => 1) univ
    (seed row col (r+Fintype.card E) (t+Fintype.card E)).coeff)

theorem contract_cauchy (row : E → I) (col : E → J) (r t : ℕ) (c : E → ℝ)
    (hc : ∀ i,0≤ c i) (q : Multiset (Coord E)) (degree : q.card+2=r+t+Fintype.card E) :
    cauchy (hess (contract row col r t c) q) := by
  obtain ⟨p,pl,pn,pe⟩ := choices_directions aSlot bSlot c hc univ
  obtain ⟨v,vl,vn,ve⟩ := choices_directions (aSlot (E:=E)) wSlot (fun _ => 1) (fun _ => zero_le_one) univ
  let A := (seed row col (r+Fintype.card E) (t+Fintype.card E)).coeff
  have inner : iter v A=choices aSlot wSlot (fun _ => 1) univ A := funext (ve A)
  have outer : iter (p++v) A=contract row col r t c := by
    rw [iter_append,inner]
    exact funext (pe _)
  rw [← outer]
  apply derivative_cauchy
  · intro z hz
    exact (List.mem_append.mp hz).elim (pn z) (vn z)
  · simp only [List.length_append,pl,vl,Finset.card_univ] at *
    omega

end A261602.Start

namespace A261602.Start
open Finset A261602.Row A261602.Tensor
variable {E I : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

def rowArgs (k : ℕ) (P V : Finset E) : Multiset (Option E) :=
  Multiset.replicate k none + P.val.map some + V.val.map some
def tagArgs (Z W : Finset E) : Multiset (E×Bool) :=
  Z.val.map (fun e => (e,true))+W.val.map (fun e => (e,false))

theorem set_count (S : Finset E) (e : E) : S.val.count e=if e∈S then 1 else 0 := by
  by_cases h : e∈S
  · exact (if_pos h).symm ▸ (Multiset.nodup_iff_count_eq_one.mp S.nodup e h)
  · simpa [h] using Multiset.count_eq_zero.mpr (show e∉S.val from h)

theorem row_count (k : ℕ) (P V : Finset E) (e : E) :
    (rowArgs k P V).count (some e)=(if e∈P then 1 else 0)+(if e∈V then 1 else 0) := by
  simp [rowArgs,Multiset.count_replicate,Multiset.count_map_eq_count' some _ (Option.some_injective E),set_count]

theorem row_eval (row : E → I) (k d : ℕ) (P V : Finset E) :
    rowT row d (rowArgs k P V)=
      if k+P.card+V.card=d ∧ Disjoint P V then mass row (P ∪ V)ᶜ else 0 := by
  have card : (rowArgs k P V).card=k+P.card+V.card := by simp [rowArgs]
  have hs : slots (rowArgs k P V) ↔ Disjoint P V := by
    rw [Finset.disjoint_left]
    constructor
    · intro h e hp hv
      have n := h e
      simp [row_count,hp,hv] at n
    · intro h e
      rw [row_count]
      by_cases hp : e∈P <;> by_cases hv : e∈V <;> simp_all
  have fr : free (rowArgs k P V)=(P∪V)ᶜ := by
    ext i
    rw [free_mem,← Multiset.count_eq_zero,row_count]
    by_cases hp : i∈P <;> by_cases hv : i∈V <;> simp [hp,hv]
  simp [rowT,card,hs,fr]

theorem vals_compl (S : Finset E) : S.val+Sᶜ.val=(univ : Finset E).val := by
  ext i
  by_cases h : i∈S <;> simp [set_count,h]

theorem tags_eval (Z V : Finset E) : edgeT (tagArgs Z Vᶜ)=if Z=V then 1 else 0 := by
  have tags : (tagArgs Z Vᶜ).map Prod.fst=Z.val+Vᶜ.val := by simp [tagArgs]
  have eq : Z.val+Vᶜ.val=(univ : Finset E).val ↔ Z=V := by
    rw [← vals_compl V,add_left_inj]
    exact Finset.val_inj
  simp [edgeT,tags,eq]

theorem project_totals {α β : Type*} (a : Multiset α) (b : Multiset β) :
    leftPart (totalsSum a b)=a ∧ rightPart (totalsSum a b)=b := by
  induction a using Multiset.induction with
  | empty =>
    induction b using Multiset.induction with
    | empty => exact ⟨rfl,rfl⟩
    | cons j b ih =>
      simpa only [totalsSum,Multiset.map_cons,Multiset.add_cons,left_inr,right_inr,Multiset.cons_inj_right] using ih
  | cons i a ih =>
    simpa only [totalsSum,Multiset.map_cons,Multiset.cons_add,left_inl,right_inl,Multiset.cons_inj_right] using ih

def args (s t : ℕ) (Z : Finset E) : Multiset (Coord E) :=
  Multiset.replicate s sSlot + Multiset.replicate t tSlot + Z.val.map zSlot

theorem pack_args (s t : ℕ) (Z P V : Finset E) :
    args s t Z+P.val.map aSlot+Pᶜ.val.map bSlot+V.val.map aSlot+Vᶜ.val.map wSlot =
    totalsSum (totalsSum (rowArgs s P V) (rowArgs t Pᶜ ∅)) (tagArgs Z Vᶜ) := by
  simp only [args,totalsSum,rowArgs,tagArgs,Multiset.map_add,Multiset.map_replicate,
    Multiset.map_map,Finset.empty_val,Multiset.map_zero,add_zero,Function.comp_def,
    aSlot,bSlot,zSlot,wSlot,sSlot,tSlot]
  change Multiset.replicate s (.inl (.inl none) : Coord E) + Multiset.replicate t (.inl (.inr none)) +
    Z.val.map (fun x => Sum.inr (x,true)) + P.val.map (fun x => Sum.inl (.inl (some x))) +
    Pᶜ.val.map (fun x => Sum.inl (.inr (some x))) + V.val.map (fun x => Sum.inl (.inl (some x))) +
    Vᶜ.val.map (fun x => Sum.inr (x,false)) = _
  abel

end A261602.Start

namespace A261602.Start
open Finset A261602.Row A261602.Tensor
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem evaluate_seed (row : E → I) (col : E → J) (dr dc s t : ℕ) (Z P V : Finset E) :
    (seed row col dr dc).coeff
      (args s t Z+P.val.map aSlot+Pᶜ.val.map bSlot+V.val.map aSlot+Vᶜ.val.map wSlot) =
      (rowT row dr (rowArgs s P V)*rowT col dc (rowArgs t Pᶜ ∅))*(if Z=V then 1 else 0) := by
  rw [pack_args]
  simp only [seed,times,product,rowFactor,edgeFactor,
    (project_totals _ _).1,(project_totals _ _).2,tags_eval]

/-- The contraction coefficient at a specified set Z of deleted edges.
P consists of the cells whose column endpoint is selected. -/
theorem contract_coefficient (row : E → I) (col : E → J) (r t : ℕ) (c : E → ℝ)
    (α β : ℕ) (Z : Finset E) :
    contract row col r t c (args α β Z) =
    ∑ P : Finset E, if Disjoint P Z ∧ α=r+(Zᶜ \ P).card ∧ β=t+P.card
      then (∏e∈P,c e)*mass row (Zᶜ \ P)*mass col P else 0 := by
  classical
  unfold contract choices
  simp only [Finset.powerset_univ,← Finset.compl_eq_univ_sdiff,Finset.prod_const_one,one_mul]
  apply sum_congr rfl
  intro P _
  have diag : (∑ V : Finset E, (seed row col (r+Fintype.card E) (t+Fintype.card E)).coeff
      (args α β Z+P.val.map aSlot+Pᶜ.val.map bSlot+V.val.map aSlot+Vᶜ.val.map wSlot)) =
      rowT row (r+Fintype.card E) (rowArgs α P Z)*rowT col (t+Fintype.card E) (rowArgs β Pᶜ ∅) := by
    simp_rw [evaluate_seed]
    simp
  rw [diag,row_eval,row_eval]
  have complements : (P∪Z)ᶜ=Zᶜ \ P := by ext i; simp [and_comm]
  have pc := card_compl_add_card P
  have pz := card_compl_add_card (P∪Z)
  rw [complements] at pz ⊢
  by_cases dis : Disjoint P Z
  · rw [card_union_of_disjoint dis] at pz
    have ra : α+P.card+Z.card=r+Fintype.card E ↔ α=r+(Zᶜ \ P).card := by omega
    have cb : β+Pᶜ.card=t+Fintype.card E ↔ β=t+P.card := by omega
    have empty : Disjoint Pᶜ (∅ : Finset E) := by simp
    simp only [dis,and_true,true_and,card_empty,add_zero,empty,
      union_empty,compl_compl,ra,cb]
    by_cases ar : α=r+(Zᶜ \ P).card <;> by_cases bc : β=t+P.card <;>
      simp [ar,bc,mul_assoc]
  · simp [dis]

end A261602.Start

namespace A261602.Deletion
open Finset A261602.Row
variable {E I J : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

noncomputable def coefficient (row : E → I) (col : E → J) (G : Finset E) (k : ℕ) : ℝ :=
  ∑ R ∈ G.powersetCard k, mass row R * mass col (G \ R)

end A261602.Deletion

namespace A261602.Start
open Finset A261602.Row A261602.Deletion
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

noncomputable def weighted (row : E → I) (col : E → J) (c : E → ℝ) (G : Finset E) (k : ℕ) : ℝ :=
  ∑ R ∈ G.powersetCard k, (∏e∈G \ R,c e)*mass row R*mass col (G \ R)

/-- The degree constraint makes the column count redundant once the row count
is fixed. This version includes boundary indices beyond the number of cells. -/
theorem contract_count (row : E → I) (col : E → J) (r t : ℕ) (c : E → ℝ)
    (G : Finset E) (k β : ℕ) (degree : k+β=t+G.card) :
    contract row col r t c (args (r+k) β Gᶜ) = weighted row col c G k := by
  classical
  rw [contract_coefficient]
  simp only [compl_compl,Nat.add_left_cancel_iff]
  rw [←sum_filter]
  unfold weighted
  have sub (P : Finset E) : Disjoint P Gᶜ ↔ P⊆G := by
    simp only [Finset.disjoint_left,Finset.subset_iff,mem_compl,not_not]
  apply sum_bij (fun P _ => G \ P)
  · intro P hp
    obtain ⟨_,h,card,_⟩ := mem_filter.mp hp
    exact mem_powersetCard.mpr ⟨sdiff_subset,card.symm⟩
  · intro P hp V hv eq
    have p := (sub P).mp (mem_filter.mp hp).2.1
    have v := (sub V).mp (mem_filter.mp hv).2.1
    simpa only [Finset.sdiff_sdiff_eq_self p,Finset.sdiff_sdiff_eq_self v] using congrArg (G \ ·) eq
  · intro R hr
    obtain ⟨inc,card⟩ := mem_powersetCard.mp hr
    have diff := card_sdiff_of_subset inc
    have bound := card_le_card inc
    refine ⟨G \ R,mem_filter.mpr ⟨mem_univ _,(sub _).mpr sdiff_subset,?_,?_⟩,Finset.sdiff_sdiff_eq_self inc⟩
    · rw [Finset.sdiff_sdiff_eq_self inc,card]
    · omega
  · intro P hp
    rw [Finset.sdiff_sdiff_eq_self ((sub P).mp (mem_filter.mp hp).2.1)]

theorem weighted_one (row : E → I) (col : E → J) (G : Finset E) (k : ℕ) :
    weighted row col (fun _ => 1) G k=coefficient row col G k := by
  simp [weighted,coefficient]

end A261602.Start

namespace A261602.Tensor
open Finset A261602.Cubic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def axis (i j : ι) : ℝ := if j=i then 1 else 0
private theorem on_axes (M : Matrix ι ι ℝ) (i j : ι) :
    form M (axis i) (axis j)=M i j := by
  simp [form,mv,axis,mul_ite,ite_mul]

theorem coordinate_minor (M : Matrix ι ι ℝ) (h : cauchy M) (i j : ι) (hj : 0< M j j) :
    M i i*M j j≤(M i j)^2 := by
  simpa only [on_axes] using h (axis j) ((on_axes M j j).symm ▸ hj) (axis i)

end A261602.Tensor

namespace A261602.Start
open Finset A261602.Tensor A261602.Deletion
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

private theorem args_s (a b : ℕ) (Z : Finset E) :
    sSlot ::ₘ args a b Z=args (a+1) b Z := by simp [args]
private theorem args_t (a b : ℕ) (Z : Finset E) :
    tSlot ::ₘ args a b Z=args a (b+1) Z := by simp [args]
private theorem args_z (a b : ℕ) (G : Finset E) {e : E} (he : e∈G) :
    zSlot e ::ₘ args a b Gᶜ=args a b (G.erase e)ᶜ := by
  rw [compl_erase]
  simp only [args,insert_val_of_notMem (show e∉Gᶜ by simpa),Multiset.map_cons,Multiset.add_cons]

noncomputable def countMatrix (row : E → I) (col : E → J) (c : E → ℝ) (G : Finset E)
    (m b : ℕ) : Matrix (Coord E) (Coord E) ℝ :=
  hess (contract row col 1 1 c) (args (m+1) b Gᶜ)

theorem countMatrix_cauchy (row : E → I) (col : E → J) (c : E → ℝ) (hc : ∀ i,0≤ c i)
    (G : Finset E) (m b : ℕ) (deg : m+1+b=G.card) : cauchy (countMatrix row col c G m b) := by
  apply contract_cauchy _ _ _ _ _ hc
  simp only [args,Multiset.card_add,Multiset.card_replicate,Multiset.card_map,←Finset.card_def]
  have := card_compl_add_card G
  omega

theorem countMatrix_entries (row : E → I) (col : E → J) (c : E → ℝ)
    (G : Finset E) (m b : ℕ) (deg : m+1+b=G.card) :
    let H := countMatrix row col c G m b
    let W := weighted row col c
    H sSlot sSlot=W G (m+2) ∧ H sSlot tSlot=W G (m+1) ∧ H tSlot tSlot=W G m ∧
      ∀ e∈G, H sSlot (zSlot e)=W (G.erase e) (m+1) ∧ H tSlot (zSlot e)=W (G.erase e) m := by
  dsimp only
  unfold countMatrix hess
  simp only [args_s,args_t]
  refine ⟨?_,?_,?_,?_⟩
  · convert contract_count row col 1 1 c G (m+2) b (by omega) using 1 <;>
      congr 2 <;> omega
  · convert contract_count row col 1 1 c G (m+1) (b+1) (by omega) using 1 <;>
      congr 2 <;> omega
  · convert contract_count row col 1 1 c G m (b+1+1) (by omega) using 1 <;>
      congr 2 <;> omega
  · intro e he
    have card := card_erase_add_one he
    rw [args_z _ _ _ he,args_s,args_t]
    constructor
    · convert contract_count row col 1 1 c (G.erase e) (m+1) b (by omega) using 1 <;>
        congr 2 <;> omega
    · convert contract_count row col 1 1 c (G.erase e) m (b+1) (by omega) using 1 <;>
        congr 2 <;> omega

end A261602.Start

namespace A261602.Start
open Finset A261602.Tensor A261602.Deletion
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem weighted_minor (row : E → I) (col : E → J) (c : E → ℝ) (hc : ∀ i,0≤ c i)
    (G : Finset E) (m : ℕ) (hk : m+1≤ G.card) (hp : 0< weighted row col c G m) :
    weighted row col c G (m+2)*weighted row col c G m≤(weighted row col c G (m+1))^2 := by
  let b := G.card-(m+1)
  have hd : m+1+b=G.card := by dsimp [b]; omega
  obtain ⟨ss,st,tt,_⟩ := countMatrix_entries row col c G m b hd
  have hh := countMatrix_cauchy row col c hc G m b hd
  simpa only [ss,st,tt] using coordinate_minor _ hh sSlot tSlot (tt.symm ▸ hp)

end A261602.Start

namespace A261602.Deletion
open Finset A261602.Row
variable {E I J : Type*} [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem coeff_pos (row : E → I) (col : E → J) (G : Finset E) (k : ℕ) (h : k≤ G.card) :
    0< coefficient row col G k := by
  apply sum_pos (fun R _ => mul_pos (mass_pos row R) (mass_pos col _)) (powersetCard_nonempty.mpr h)

end A261602.Deletion

namespace A261602.Deletion
open Finset A261602.Row A261602.Start
variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem coefficient_minor (row : E → I) (col : E → J) (G : Finset E) (m : ℕ)
    (hm : m+1≤ G.card) : coefficient row col G (m+2)*coefficient row col G m≤
      (coefficient row col G (m+1))^2 := by
  simpa only [weighted_one] using weighted_minor row col (fun _ => 1) (fun _ => zero_le_one) G m hm
    (by rw [weighted_one]; exact coeff_pos _ _ _ _ (by omega))

end A261602.Deletion

open Finset A261602.Row A261602.Deletion in
theorem OMA.solution : OMA.R_oeis_a261602_R1.H1 := by
  intro n j hj hjn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let G := (univ : Finset (Fin n × Fin n))
  let A (k : ℕ) : ℕ := ∑ S ∈ G.powersetCard k,
    (∏ i : Fin n, (S.filter fun x => x.1 = i).card.factorial) *
    (∏ j : Fin n, (Sᶜ.filter fun x => x.2 = j).card.factorial)
  change A m * A (m + 2) ≤ A (m + 1) ^ 2
  have board (k : ℕ) : coefficient Prod.fst Prod.snd G k = (A k : ℝ) := by
    simp [coefficient, mass, height, group, A, G, ← Finset.compl_eq_univ_sdiff]
  have hm : m + 1 ≤ G.card := by simpa [G] using hjn.le
  have minor := coefficient_minor Prod.fst Prod.snd G m hm
  rw [board, board, board, mul_comm] at minor
  exact_mod_cast minor
