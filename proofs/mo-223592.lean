import OMAStatements.S_mo_223592

/-!
# Commutation preserving operators

Problem: Mark Roelands, https://mathoverflow.net/questions/223592
Statement: statements/mo-223592.lean (upstream a936f15abc8)
Credit: @Cameron-Lyons

We prove the assertion for every bounded complex-linear map preserving
commutation. Fix a functional f on the target. The form V(a,b) = f([Ta,Tb])
vanishes on commuting pairs. We show that V(a,b) = g([a,b]) for some
bounded g on the source. Evaluating in each variable in turn then gives
the required identity on biduals by Arens regularity.

The argument includes proofs of the functional-analytic ingredients.

* Polarization and functional calculus give the derivation identity for V.
* Hilbert space coefficients give Arens regularity and the C*-structure
  on the bidual. In the fourth dual we construct a central projection
  for the annihilator of the first dual.
* This projection gives a strict improvement in squared distances for
  every candidate center outside the original dual. The set of best
  centers is thus weakly compact. A minimal-set argument, Baire category,
  and repeated midpoints give a fixed point for the affine action.
* For the unitary action the fixed point implements V. The linear span
  of the unitaries finishes the factorization.

Background and inspiration include S. Goldstein, Stationarity of operator
algebras (1993), U. Haagerup and N. J. Laustsen, Weak amenability of
C*-algebras and a theorem of Goldstein (1998), and U. Bader, T. Gelander,
N. Monod, A fixed point theorem for L¹ spaces, https://arxiv.org/abs/1012.1488.
-/

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]
  (V : A →L[ℂ] StrongDual ℂ A)
  (hV : ∀ a b : A, a * b = b * a → V a b = 0)

/-- Failure of the skew form to satisfy the derivation identity. -/
noncomputable def defect (a b c : A) : ℂ :=
  V (a * b) c - V a (b * c) - V b (c * a)

include hV in
lemma skew (a b : A) : V a b = - V b a := by
  have h := hV (a+b) (a+b) rfl
  simp only [map_add, add_apply, hV a a rfl, hV b b rfl,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

include hV in
lemma cyclic (a b c : A) : defect V a b c = defect V b c a := by
  simp only [defect]
  rw [skew V hV (a*b) c, skew V hV (b*c) a]
  ring

include hV in
lemma jordan (a b c : A) :
    V (a*b + b*a) c = V a (b*c+c*b) + V b (c*a+a*c) := by
  have sq (x : A) := hV (x*x) x (mul_assoc x x x)
  have t := sq (a+b+c)
  have r := sq (a+b)
  have s := sq (b+c)
  have u := sq (c+a)
  simp only [mul_add, add_mul, map_add, add_apply] at r s u t ⊢
  rw [skew V hV a (b*c), skew V hV a (c*b), skew V hV b (c*a), skew V hV b (a*c)]
  linear_combination t - r - s - u + sq a + sq b + sq c

include hV in
lemma flip_defect (a b c : A) : defect V a b c = -defect V b a c := by
  have h := jordan V hV a b c
  simp only [map_add, add_apply] at h
  unfold defect
  linear_combination h

include hV in
lemma sandwich (a b c : A) : V (a*b*a) c = V a (b*a*c+c*a*b) + V b (a*c*a) := by
  have h := jordan V hV (a*b+b*a) a c
  rw [jordan V hV a b (a*c+c*a)] at h
  have k := jordan V hV (a*a) b c
  have j := jordan V hV a a (b*c+c*b)
  simp only [mul_add, add_mul, map_add, add_apply, mul_assoc] at h k j ⊢
  linear_combination h/2 - k/2 - j/4

include hV in
lemma triple (a b c d : A) :
    V (a*b*c+c*b*a) d = V a (b*c*d+d*c*b) + V b (c*d*a+a*d*c) + V c (d*a*b+b*a*d) := by
  have t := sandwich V hV (a+c) b d
  have k := sandwich V hV a b d
  have l := sandwich V hV c b d
  simp only [add_mul, mul_add, map_add, add_apply, mul_assoc] at t k l ⊢
  linear_combination t - k - l

include hV in
lemma twoWays (a b c d : A) :
    defect V a b (c * (a*b-b*a) * d + d * (a*b-b*a) * c) = 0 := by
  have h := triple V hV (a*b) c (b*a) d
  rw [map_add, add_apply] at h
  rw [show a*b*c*(b*a) = a*(b*c*b)*a by simp only [mul_assoc],
    show b*a*c*(a*b) = b*(a*c*a)*b by simp only [mul_assoc],
    sandwich V hV, sandwich V hV b (a*c*a), sandwich V hV b c, sandwich V hV a c] at h
  have l := flip_defect V hV a b (c*a*b*d+d*a*b*c)
  unfold defect at l ⊢
  simp only [sub_mul, mul_sub, add_mul, mul_add, map_add, map_sub, mul_assoc] at h l ⊢
  linear_combination l + h

include hV in
lemma twice (a b c d e : A) :
    defect V a b (c * (a*b-b*a) * d * (a*b-b*a) * e) = 0 := by
  let k := a*b-b*a
  have h := twoWays V hV a b c (d*k*e)
  have i := twoWays V hV a b d (e*k*c)
  have j := twoWays V hV a b e (c*k*d)
  unfold defect at h i j ⊢
  simp only [k, add_mul, mul_add, map_add, mul_assoc] at h i j ⊢
  linear_combination (h - i + j) / 2

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]

/-- The element k belongs to the closure of k A k. -/
lemma inner_approx (k : A) :
    k ∈ closure (Set.range fun t : A => k * t * k) := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  let δ := ε^2/2
  have hd : 0 < δ := by unfold δ; positivity
  let a := star k * k
  have ha : 0 ≤ a := star_mul_self_nonneg k
  have hs : IsSelfAdjoint a := ha.isSelfAdjoint
  let f : ℝ → ℝ := fun t => (|t|+δ)⁻¹
  let g : ℝ → ℝ := fun t => 1 - f t * t
  have hf : Continuous f := (continuous_id.abs.add continuous_const).inv₀
    (by intro x; exact ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg _) hd))
  have hg : Continuous g := continuous_const.sub (hf.mul continuous_id)
  have eq : k - k * (cfc f a * star k) * k = k * cfc g a := by
    unfold g
    rw [cfc_sub (fun _ : ℝ => 1) (fun t => f t * t) a continuous_const.continuousOn (hf.mul continuous_id).continuousOn,
      cfc_const_one ℝ a, cfc_mul f (fun t => t) a hf.continuousOn continuous_id.continuousOn, cfc_id' ℝ a hs]
    simp only [a, mul_sub, mul_one, mul_assoc]
  refine ⟨_, ⟨cfc f a * star k, rfl⟩, ?_⟩
  rw [dist_eq_norm, eq]
  have h : ‖k * cfc g a‖ * ‖k * cfc g a‖ ≤ δ := by
    rw [← CStarRing.norm_star_mul_self, star_mul, ← mul_assoc, mul_assoc (star _) (star k) k]
    change ‖star (cfc g a) * a * cfc g a‖ ≤ δ
    have heq : star (cfc g a) * a * cfc g a = cfc (fun t => g t * t * g t) a := by
      rw [cfc_mul (fun t => g t * t) g a (hg.mul continuous_id).continuousOn hg.continuousOn,
        cfc_mul g (fun t => t) a hg.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ a hs, ← cfc_star]
      simp
    rw [heq]
    apply norm_cfc_le hd.le
    intro t ht
    have ht0 := spectrum_nonneg_of_nonneg ha ht
    have heqt : g t = δ / (t+δ) := by
      simp only [g, f, abs_of_nonneg ht0]
      field_simp
      ring
    rw [heqt, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp
    nlinarith
  unfold δ at h
  nlinarith [norm_nonneg (k * cfc g a)]

lemma remove_one (f : A → ℂ) (hf : Continuous f) (k : A)
    (hz : ∀ x y z : A, f (x*k*y*k*z) = 0) (x z : A) : f (x*k*z) = 0 := by
  have sub : Set.range (fun t => k*t*k) ⊆ {t | f (x*t*z) = 0} := by
    rintro _ ⟨t, rfl⟩
    simpa only [Set.mem_ofPred, mul_assoc] using hz x t z
  exact closure_minimal sub (isClosed_eq (by fun_prop) continuous_const) (inner_approx k)

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]
  (V : A →L[ℂ] StrongDual ℂ A)
  (hV : ∀ a b : A, a * b = b * a → V a b = 0)

lemma def_add (a b c d : A) :
    defect V a (b+c) d = defect V a b d + defect V a c d := by
  simp only [defect, mul_add, add_mul, map_add, add_apply]
  ring

lemma def_add₃ (a b c d : A) :
    defect V a b (c+d) = defect V a b c + defect V a b d := by
  simp only [defect, mul_add, add_mul, map_add]
  ring

lemma def_sub₃ (a b c d : A) :
    defect V a b (c-d) = defect V a b c - defect V a b d := by
  simp only [defect, mul_sub, sub_mul, map_sub]
  ring

lemma def_cont (a b : A) : Continuous (defect V a b) := by
  unfold defect
  fun_prop

include hV in
lemma once (a b x y : A) :
    defect V a b (x * (a*b-b*a) * y) = 0 :=
  remove_one _ (def_cont V a b) _ (twice V hV a b) x y

include hV in
lemma mixed (a b t x y : A) :
    defect V a b (x * (a*t-t*a) * y) + defect V a t (x * (a*b-b*a) * y) = 0 := by
  have q := once V hV a (b+t) x y
  rw [show a*(b+t)-(b+t)*a = (a*b-b*a)+(a*t-t*a) by noncomm_ring, mul_add, add_mul,
      def_add, def_add₃, def_add₃, once V hV a b, once V hV a t, zero_add, add_zero] at q
  exact q

include hV in
lemma polar₁ (a b t x y : A) :
    defect V a b (x * (a*t-t*a) * y) = 0 := by
  apply remove_one _ (def_cont V a b) (a*t-t*a) _ x y
  intro u v w
  have h := mixed V hV a b t u (v*(a*t-t*a)*w)
  have l := once V hV a t (u*(a*b-b*a)*v) w
  simp only [mul_assoc] at h l ⊢
  rwa [l, add_zero] at h

include hV in
lemma polar₂ (a b t s x y : A) :
    defect V a b (x * (t*s-s*t) * y) = 0 := by
  apply remove_one _ (def_cont V a b) (t*s-s*t) _ x y
  intro u v w
  have eq (p q r i j : A) := polar₁ V hV p q r i j
  have h := eq (a+t) b s u (v*(t*s-s*t)*w)
  rw [show (a+t)*s-s*(a+t) = (a*s-s*a)+(t*s-s*t) by noncomm_ring, mul_add, add_mul,
      flip_defect V hV, def_add, flip_defect V hV b a, flip_defect V hV b t,
      def_add₃, def_add₃, eq a b s, eq t b s, zero_add, add_zero] at h
  have l := eq t b s (u*(a*s-s*a)*v) w
  simp only [mul_assoc] at h l ⊢
  simpa only [l, neg_zero, add_zero, neg_neg] using h

include hV in
lemma def_swap (a b c d : A) : defect V a b (c*d) = defect V a b (d*c) := by
  have h := polar₂ V hV a b c d 1 1
  simpa only [one_mul, mul_one, def_sub₃, sub_eq_zero] using h

lemma four (a b c d : A) :
    defect V (a*b) c d - defect V a (b*c) d +
      defect V a b (c*d) - defect V b c (d*a) = 0 := by
  simp only [defect, mul_assoc]
  ring

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]
  (V : A →L[ℂ] StrongDual ℂ A)
  (hV : ∀ a b : A, a * b = b * a → V a b = 0)

include hV in
lemma def_swap₁ (a b c d : A) : defect V (a*b) c d = defect V (b*a) c d := by
  rw [cyclic V hV (a*b), cyclic V hV (b*a), def_swap V hV c d a b]

include hV in
lemma bider (a b c d : A) :
    defect V (a*b) c d = defect V b c (a*d) + defect V a c (b*d) := by
  have p := four V a b c d
  have q := four V b a c d
  have r := four V a c b d
  rw [flip_defect V hV a (b*c), def_swap V hV b c d a] at p
  rw [def_swap₁ V hV b a, flip_defect V hV b (a*c), flip_defect V hV b a,
    def_swap V hV a c d b] at q
  rw [flip_defect V hV a (c*b), def_swap₁ V hV c b, flip_defect V hV c b,
    def_swap V hV b c d a] at r
  linear_combination (p + q - r) / 2

include hV in
lemma power_law (a c d : A) (n : ℕ) :
    defect V (a^(n+1)) c d = ((n+1 : ℕ) : ℂ) * defect V a c (a^n * d) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, bider V hV, ih, ← mul_assoc, ← pow_succ]
    push_cast
    ring

lemma bil_bound (a b : A) : ‖V a b‖ ≤ ‖V‖ * ‖a‖ * ‖b‖ :=
  (V a).le_opNorm b |>.trans (mul_le_mul_of_nonneg_right (V.le_opNorm a) (norm_nonneg _))

lemma bound_def (a b c : A) : ‖defect V a b c‖ ≤ 3 * ‖V‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ (‖V‖ * ‖a*b‖ * ‖c‖ + ‖V‖ * ‖a‖ * ‖b*c‖) + ‖V‖ * ‖b‖ * ‖c*a‖ :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (bil_bound V _ _) (bil_bound V _ _)))
        (bil_bound V _ _)
    _ ≤ (‖V‖ * (‖a‖ * ‖b‖) * ‖c‖ + ‖V‖ * ‖a‖ * (‖b‖ * ‖c‖)) +
            ‖V‖ * ‖b‖ * (‖c‖ * ‖a‖) := by
      gcongr <;> exact norm_mul_le _ _
    _ = _ := by ring

include hV in
lemma def_unit (a : A) (ha : a ∈ unitary A) (c d : A) : defect V a c d = 0 := by
  obtain h | h := subsingleton_or_nontrivial A
  · simp [defect, Subsingleton.elim a 0]
  by_contra hh
  have hp := norm_pos_iff.mpr hh
  obtain ⟨n,hn⟩ := exists_nat_gt (3 * ‖V‖ * ‖c‖ * ‖d‖ / ‖defect V a c d‖)
  have l := bound_def V (a^(n+1)) c (star (a^n)*d)
  rw [power_law V hV, ← mul_assoc, Unitary.mul_star_self_of_mem (pow_mem ha n), one_mul,
    norm_mul, Complex.norm_natCast, CStarRing.norm_of_mem_unitary (pow_mem ha (n+1)), mul_one] at l
  have m : ‖star (a^n)*d‖ ≤ ‖d‖ := by
    simpa only [norm_star, CStarRing.norm_of_mem_unitary (pow_mem ha n), one_mul] using norm_mul_le (star (a^n)) d
  have t := l.trans (mul_le_mul_of_nonneg_left m (by positivity))
  push_cast at t
  linarith [(div_lt_iff₀ hp).mp hn]

include hV in
lemma def_zero (a b c : A) : defect V a b c = 0 := by
  have h : a ∈ Submodule.span ℂ (unitary A : Set A) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx => exact def_unit V hV x hx b c
  | zero => simp [defect]
  | add x y _ _ hx hy =>
    simp only [defect, add_mul, mul_add, map_add, add_apply] at hx hy ⊢
    linear_combination hx + hy
  | smul r x _ hx =>
    simp only [defect, smul_mul_assoc, mul_smul_comm, map_smul, smul_apply, smul_eq_mul] at hx ⊢
    linear_combination r * hx

include hV in
lemma derivation (a b c : A) : V (a*b) c = V a (b*c) + V b (c*a) := by
  have h := def_zero V hV a b c
  unfold defect at h
  linear_combination h

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

lemma two_columns (u v : ℂ) (x y : A) :
    star (conj u • x + conj v • y) * (conj u • x + conj v • y) +
      star (v • x - u • y) * (v • x - u • y) =
    ((↑(‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ)) • (star x * x + star y * y) := by
  simp only [Complex.ofReal_add, Complex.sq_norm, ← Complex.mul_conj, star_add, star_sub,
    star_smul, Complex.star_def, starRingEnd_self_apply, add_mul, sub_mul, mul_add, mul_sub,
    smul_mul_assoc, mul_smul_comm]
  module

lemma two_bound [PartialOrder A] [StarOrderedRing A] (f : StrongDual ℂ A) (hf : ‖f‖ ≤ 1)
    (x y : A) :
    ‖f x‖ ^ 2 + ‖f y‖ ^ 2 ≤ ‖star x * x + star y * y‖ := by
  let z := conj (f x) • x + conj (f y) • y
  let c := ‖f x‖ ^ 2 + ‖f y‖ ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hz : f z = ↑c := by
    simp only [z, c, map_add, map_smul, smul_eq_mul, Complex.ofReal_add,
      Complex.sq_norm, ← Complex.mul_conj]
    ring
  have l : c ≤ ‖z‖ := calc
    _ = ‖f z‖ := by rw [hz, Complex.norm_real, Real.norm_of_nonneg hc]
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) hf
  rcases hc.eq_or_lt with h|h
  · change c ≤ _
    exact h ▸ norm_nonneg _
  have hs : star z * z ≤ (↑c : ℂ) • (star x * x + star y * y) := by
    rw [show (↑c : ℂ) • (star x * x + star y * y) = _ from (two_columns (f x) (f y) x y).symm]
    exact le_add_of_nonneg_right (star_mul_self_nonneg _)
  have e := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg z) hs
  rw [CStarRing.norm_star_mul_self, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at e
  exact le_of_mul_le_mul_left ((mul_self_le_mul_self hc l).trans e) h

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

noncomputable def row (f : StrongDual ℂ A) : A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A A ℂ f).comp (ContinuousLinearMap.mul ℂ A).flip

noncomputable def col (f : StrongDual ℂ A) : A →L[ℂ] StrongDual ℂ A :=
  (ContinuousLinearMap.compL ℂ A A ℂ f).comp (ContinuousLinearMap.mul ℂ A)

lemma row_ap (f : StrongDual ℂ A) (a b : A) : row f b a = f (a*b) := rfl
lemma col_ap (f : StrongDual ℂ A) (a b : A) : col f a b = f (a*b) := rfl

lemma row_one (f : StrongDual ℂ A) : row f 1 = f := by
  ext x
  simp only [row_ap, mul_one]

lemma less_square [PartialOrder A] [StarOrderedRing A] (x z a : A) (ha : ‖a‖ ≤ 1) :
    ‖star (a*z) * (a*z) + star x * x‖ ≤ ‖star z * z + star x * x‖ := by
  have h : star a * a ≤ 1 := by
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg (star a * a) (star_mul_self_nonneg a), CStarRing.norm_star_mul_self]
    exact mul_le_one₀ ha (norm_nonneg _) ha
  apply CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
  apply add_le_add_left
  simpa only [star_mul, mul_one, mul_assoc] using star_left_conjugate_le_conjugate h z

lemma slide (x : A) (t : ℝ) (ht : 0 < t) :
    star (1 - t • (star x*x)) * (1 - t • (star x*x)) +
    star (Real.sqrt (2*t) • x) * (Real.sqrt (2*t) • x) =
    1 + t^2 • ((star x*x)*(star x*x)) := by
  simp only [star_sub, star_one, star_smul, star_trivial, star_mul, star_star, sub_mul, mul_sub,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq (Real.sqrt (2*t)),
    Real.sq_sqrt (show 0 ≤ 2*t by positivity)]
  module

lemma row_bound [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
    (f : StrongDual ℂ A) (hf : ‖f‖ ≤ 1) (x : A) (t : ℝ) (ht : 0 < t) :
    ‖row f (1-t • (star x * x))‖ ^ 2 + 2*t*‖f x‖ ^ 2 ≤ 1+t^2*‖(star x*x)*(star x*x)‖ := by
  let z := 1-t • (star x * x)
  let w := Real.sqrt (2*t) • x
  let m := 1+t^2*‖(star x*x)*(star x*x)‖ - 2*t*‖f x‖ ^ 2
  have h (a : A) (ha : ‖a‖ ≤ 1) : ‖row f z a‖ ^ 2 ≤ m := by
    have l := (two_bound f hf (a*z) w).trans (less_square w z a ha)
    unfold w z at l
    rw [slide x t ht, f.map_smul_of_tower, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)] at l
    apply le_sub_iff_add_le.mpr
    refine l.trans ((norm_add_le _ _).trans ?_)
    rw [norm_one, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hm : 0 ≤ m := (sq_nonneg _).trans (h 0 (by simp))
  have r : ‖row f z‖ ≤ Real.sqrt m := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
    intro a ha
    exact Real.le_sqrt_of_sq_le (h a ha.le)
  apply le_sub_iff_add_le.mp
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr r |>.trans (Real.sq_sqrt hm).le

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

lemma derivative_bound {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → (1-t*a)^2 + 2*t*b ≤ 1+t^2*c) : b ≤ a := by
  by_contra! hba
  let t := (b-a) / (|c|+1)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have e : t * (|c|+1) = b-a := div_mul_cancel₀ _ (by positivity)
  have s : t*c < b-a := e ▸ by gcongr; linarith [le_abs_self c]
  nlinarith [h t ht, mul_lt_mul_of_pos_left s ht, mul_pos ht (sub_pos.mpr hba), sq_nonneg (t*a)]

lemma majorize [Nontrivial A] [PartialOrder A] [StarOrderedRing A]
    (f : StrongDual ℂ A) (hf : ‖f‖ = 1) :
    ∃ g : StrongDual ℂ A, g 1 = 1 ∧ ∀ x : A, ‖f x‖ ^ 2 ≤ (g (star x*x)).re := by
  obtain ⟨G,hG,he⟩ := exists_dual_vector ℂ f (by rw [hf]; exact one_ne_zero)
  let g := G.comp (row f)
  have h : g 1 = 1 := by simp only [g, ContinuousLinearMap.comp_apply, row_one, he, hf,
    RCLike.ofReal_one]
  refine ⟨g, h, fun x => derivative_bound (c := ‖(star x*x)*(star x*x)‖) fun t ht => ?_⟩
  let z := 1-t • (star x*x)
  have l : (g z).re ^ 2 ≤ ‖g z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (g z).im]
  have k : ‖g z‖ ≤ ‖row f z‖ := by
    simpa only [g, ContinuousLinearMap.comp_apply, hG, one_mul] using G.le_opNorm (row f z)
  have s : (g z).re = 1-t*(g (star x*x)).re := by
    simp only [z, map_sub, h, g.map_smul_of_tower, Complex.sub_re, Complex.one_re,
      Complex.smul_re, smul_eq_mul]
  rw [← s]
  exact (add_le_add_left (l.trans (pow_le_pow_left₀ (norm_nonneg _) k 2)) _).trans
    (row_bound f hf.le x t ht)

noncomputable def herm (g : StrongDual ℂ A) : A →ₗ[ℂ] ℂ where
  toFun x := (g x + conj (g (star x))) / 2
  map_add' a b := by simp only [star_add, map_add]; ring
  map_smul' t x := by
    simp only [RingHom.id_apply, star_smul, map_smul, smul_eq_mul, map_mul, Complex.star_def,
      starRingEnd_self_apply]
    ring

lemma herm_ap (g : StrongDual ℂ A) (x : A) (hx : IsSelfAdjoint x) :
    herm g x = ↑(g x).re := by
  change (g x + conj (g (star x))) / 2 = _
  rw [hx.star_eq]
  apply Complex.ext <;> simp

lemma state [Nontrivial A] [PartialOrder A] [StarOrderedRing A] (f : StrongDual ℂ A)
    (hf : ‖f‖ = 1) :
    ∃ ρ : A →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ ∀ x : A, ‖f x‖ ^ 2 ≤ (ρ (star x * x)).re := by
  obtain ⟨g, hg, hb⟩ := majorize f hf
  have hn (a : A) (ha : 0 ≤ a) : 0 ≤ herm g a := by
    rw [herm_ap _ _ ha.isSelfAdjoint]
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re]
    have hh := (sq_nonneg _).trans (hb (CFC.sqrt a))
    rwa [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha] at hh
  refine ⟨PositiveLinearMap.mk₀ (herm g) hn, ?_, ?_⟩
  · change herm g 1 = 1
    rw [herm_ap _ _ (IsSelfAdjoint.one A), hg]
    simp
  · intro x
    change _ ≤ (herm g (star x*x)).re
    rw [herm_ap _ _ (IsSelfAdjoint.star_mul_self x), Complex.ofReal_re]
    exact hb x

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma action_bound (a : A) (y : H) : ‖π a y‖ ≤ ‖a‖ * ‖y‖ :=
  ((π a).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg _))

noncomputable def vcoef (x y : H) : StrongDual ℂ A :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟪x, π a y⟫_ℂ
      map_add' := by intros; simp only [map_add, add_apply, inner_add_right]
      map_smul' := by intros; simp only [map_smul, smul_apply, inner_smul_right,
        RingHom.id_apply, smul_eq_mul] }
    (‖x‖ * ‖y‖) fun a => by
      change ‖⟪x, π a y⟫_ℂ‖ ≤ _
      calc
        _ ≤ ‖x‖ * ‖π a y‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖a‖ * ‖y‖) := by gcongr; exact action_bound π a y
        _ = _ := by ring

lemma vcoef_ap (x y : H) (a : A) : vcoef π x y a = ⟪x, π a y⟫_ℂ := rfl

lemma vcoef_le (x y : H) : ‖vcoef π x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [vcoef_ap, mul_right_comm]
  exact (norm_inner_le_norm _ _).trans (by rw [mul_assoc]; gcongr; exact action_bound π a y)

open UniformSpace Completion in
lemma represent (f : StrongDual ℂ A) (hf : ‖f‖ = 1) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (v w : K), ‖v‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ f = vcoef σ v w := by
  let : Nontrivial A := by
    by_contra! hs
    have he : f = 0 := by ext a; simp [Subsingleton.elim a 0]
    simp [he] at hf
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  obtain ⟨ρ,hρ,h⟩ := state f hf
  let g := f.toLinearMap.comp ρ.ofPreGNS.toLinearMap
  have hb (v : ρ.PreGNS) : ‖g v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul, ρ.preGNS_norm_def]
    exact Real.le_sqrt_of_sq_le (h _)
  let F := g.mkContinuous 1 hb
  have hF : ‖F.fromCompletion‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    induction z using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_le <;> fun_prop
    | ih a =>
      rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
      exact hb _
  let v := (InnerProductSpace.toDual ℂ ρ.GNS).symm F.fromCompletion
  let w : ρ.GNS := ρ.toPreGNS 1
  refine ⟨ρ.GNS, inferInstance, inferInstance, inferInstance, ρ.gnsStarAlgHom, v, w, ?_, ?_, ?_⟩
  · exact (LinearIsometryEquiv.norm_map _ _).le.trans hF
  · simp only [w, UniformSpace.Completion.norm_coe, ρ.preGNS_norm_def, ρ.ofPreGNS_toPreGNS,
      star_one, one_mul, hρ, Complex.one_re, Real.sqrt_one, le_refl]
  · ext a
    rw [vcoef_ap]
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    have eq : ρ.gnsStarAlgHom a w = ((ρ.toPreGNS a : ρ.PreGNS) : ρ.GNS) := by
      change ρ.gnsNonUnitalStarAlgHom a (ρ.toPreGNS 1) = _
      rw [ρ.gnsNonUnitalStarAlgHom_apply_coe]
      change ((ρ.toPreGNS (a*1) : ρ.PreGNS) : ρ.GNS) = _
      rw [mul_one]
    rw [eq, ContinuousLinearMap.fromCompletion_apply_coe]
    rfl

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma vc_add (x y z : H) : vcoef π (x+y) z = vcoef π x z + vcoef π y z := by
  ext a
  rw [add_apply, vcoef_ap, vcoef_ap, vcoef_ap, inner_add_left]

lemma vc_add' (x y z : H) : vcoef π x (y+z) = vcoef π x y + vcoef π x z := by
  ext a
  rw [add_apply, vcoef_ap, vcoef_ap, vcoef_ap, map_add, inner_add_right]

lemma vc_scale (x y : H) (t : ℂ) : vcoef π (t • x) y = conj t • vcoef π x y := by
  ext a
  simp only [vcoef_ap, smul_apply, smul_eq_mul, inner_smul_left]

lemma vc_scale' (x y : H) (t : ℂ) : vcoef π x (t • y) = t • vcoef π x y := by
  ext a
  simp only [vcoef_ap, smul_apply, smul_eq_mul, map_smul, inner_smul_right]

noncomputable def rieszEval (F : Bidual A) (y : H) : StrongDual ℂ H :=
  LinearMap.mkContinuous
    { toFun := fun x => conj (F (vcoef π x y))
      map_add' := by intros; rw [vc_add, map_add, map_add]
      map_smul' := by
        intros
        simp only [vc_scale, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply] }
    (‖F‖ * ‖y‖) fun x => by
      change ‖conj (F (vcoef π x y))‖ ≤ _
      rw [RCLike.norm_conj, mul_right_comm, mul_assoc]
      exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (vcoef_le π _ _) (norm_nonneg _))

noncomputable def evalVec (F : Bidual A) (y : H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (rieszEval π F y)

lemma vec_ap (F : Bidual A) (x y : H) :
    ⟪x, evalVec π F y⟫_ℂ = F (vcoef π x y) := by
  rw [← inner_conj_symm, evalVec, InnerProductSpace.toDual_symm_apply]
  exact starRingEnd_self_apply (F (vcoef π x y))

lemma vec_bound (F : Bidual A) (y : H) : ‖evalVec π F y‖ ≤ ‖F‖ * ‖y‖ := by
  rw [evalVec, LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖conj (F (vcoef π x y))‖ ≤ _
  rw [RCLike.norm_conj, mul_right_comm, mul_assoc]
  exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (vcoef_le π _ _) (norm_nonneg _))

noncomputable def liftRep (F : Bidual A) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := evalVec π F
      map_add' := by
        intro x y
        apply ext_inner_left ℂ
        intro z
        rw [vec_ap, inner_add_right, vec_ap, vec_ap, vc_add', map_add]
      map_smul' := by
        intro r y
        apply ext_inner_left ℂ
        intro x
        rw [vec_ap, inner_smul_right, vec_ap, vc_scale', map_smul, smul_eq_mul, RingHom.id_apply] }
    ‖F‖ (vec_bound π F)

lemma coeff (F : Bidual A) (x y : H) : ⟪x, liftRep π F y⟫_ℂ = F (vcoef π x y) :=
  vec_ap π _ _ _

lemma lift_le (F : Bidual A) : ‖liftRep π F‖ ≤ ‖F‖ :=
  (liftRep π F).opNorm_le_bound (norm_nonneg F) (vec_bound π F)

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma lift_control {F : Bidual A} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)), ‖liftRep σ F‖ ≤ r) : ‖F‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hr
  intro f hf
  obtain ⟨K,i,j,k,σ,v,w,hv,hw,rfl⟩ := represent f hf
  rw [← coeff]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (((liftRep σ F).le_opNorm w).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (h σ))))

lemma lift_diff (F G : Bidual A) :
    liftRep π (F-G) = liftRep π F - liftRep π G := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [sub_apply, inner_sub_right, coeff, coeff, coeff, sub_apply]

lemma lift_ext {F G : Bidual A}
    (h : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)), liftRep σ F = liftRep σ G) : F = G := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
  apply lift_control le_rfl
  intro K i j k σ
  rw [lift_diff, h σ, sub_self, norm_zero]

lemma vc_left (a : A) (x y : H) : col (vcoef π x y) a = vcoef π (star (π a) x) y := by
  ext b
  simp only [col_ap, vcoef_ap, map_mul, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma vc_right (a : A) (x y : H) : row (vcoef π x y) a = vcoef π x (π a y) := by
  ext b
  rw [row_ap, vcoef_ap, vcoef_ap, map_mul, mul_apply_eq_comp]

lemma slice_right (G : Bidual A) (x y : H) :
    G.comp (col (vcoef π x y)) = vcoef π x (liftRep π G y) := by
  ext a
  rw [ContinuousLinearMap.comp_apply, vc_left, ← coeff, vcoef_ap,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma slice_left (F : Bidual A) (x y : H) :
    F.comp (row (vcoef π x y)) = vcoef π (star (liftRep π F) x) y := by
  ext a
  rw [ContinuousLinearMap.comp_apply, vc_right, ← coeff, vcoef_ap,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

lemma arens_ap (F G : Bidual A) (f : StrongDual ℂ A) :
    arensMul F G f = F (G.comp (col f)) := rfl

lemma lift_mul (F G : Bidual A) :
    liftRep π (arensMul F G) = liftRep π F * liftRep π G := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [mul_apply_eq_comp, coeff, coeff, arens_ap, slice_right]

lemma regular (F G : Bidual A) (f : StrongDual ℂ A) :
    arensMul F G f = G (F.comp (row f)) := by
  let L := (ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ F).comp
    (((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
      (ContinuousLinearMap.mul ℂ A).flip).comp (ContinuousLinearMap.compL ℂ A A ℂ))
  suffices e : arensMul F G = G.comp L by rw [e]; rfl
  apply lift_ext
  intro K i j k σ
  rw [lift_mul]
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [mul_apply_eq_comp, coeff, coeff]
  change F (vcoef σ x (liftRep σ G y)) = G (F.comp (row (vcoef σ x y)))
  rw [slice_left, ← coeff, ← coeff, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate ComplexOrder

variable {A : Type} [CStarAlgebra A]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

noncomputable def flipStar (f : StrongDual ℂ A) : StrongDual ℂ A where
  toFun x := conj (f (star x))
  map_add' := by intros; simp only [star_add, map_add]
  map_smul' := by
    intros
    simp only [star_smul, map_smul, smul_eq_mul, Complex.star_def, map_mul,
      starRingEnd_self_apply, RingHom.id_apply]
  cont := by fun_prop

lemma flipStar_ap (f : StrongDual ℂ A) (a : A) : flipStar f a = conj (f (star a)) := rfl

lemma flipStar_le (f : StrongDual ℂ A) : ‖flipStar f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  rw [flipStar_ap, RCLike.norm_conj]
  simpa only [norm_star] using f.le_opNorm (star x)

noncomputable def bidStar (F : Bidual A) : Bidual A := LinearMap.mkContinuous
    { toFun := fun f => conj (F (flipStar f))
      map_add' := by
        intro f g
        have h : flipStar (f+g) = flipStar f + flipStar g := by
          ext x
          simp only [flipStar_ap, add_apply, map_add]
        rw [h, map_add, map_add]
      map_smul' := by
        intro r f
        have h : flipStar (r • f) = conj r • flipStar f := by
          ext x
          simp only [flipStar_ap, smul_apply, smul_eq_mul, map_mul]
        rw [h, map_smul, smul_eq_mul, map_mul, starRingEnd_self_apply, RingHom.id_apply,
          smul_eq_mul] }
    ‖F‖ fun f => by
      change ‖conj (F (flipStar f))‖ ≤ _
      rw [RCLike.norm_conj]
      exact (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (flipStar_le f) (norm_nonneg F))

lemma bidStar_ap (F : Bidual A) (f : StrongDual ℂ A) :
    bidStar F f = conj (F (flipStar f)) := rfl

lemma lift_star (F : Bidual A) : liftRep π (bidStar F) = star (liftRep π F) := by
  have eq (x y : H) : flipStar (vcoef π x y) = vcoef π y x := by
    ext a
    rw [flipStar_ap, vcoef_ap, vcoef_ap, map_star, ContinuousLinearMap.star_eq_adjoint,
      inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [coeff, bidStar_ap, eq, ← coeff, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

lemma lift_embed (a : A) :
    liftRep π (NormedSpace.inclusionInDoubleDual ℂ A a) = π a := by
  ext y
  apply ext_inner_left ℂ
  intro x
  exact coeff π _ x y

lemma lift_add (F G : Bidual A) :
    liftRep π (F+G) = liftRep π F + liftRep π G := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [add_apply, inner_add_right, coeff, coeff, coeff, add_apply]

lemma lift_smul (r : ℂ) (F : Bidual A) : liftRep π (r • F) = r • liftRep π F := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [smul_apply, inner_smul_right, coeff, coeff, smul_apply, smul_eq_mul]

lemma lift_zero : liftRep π 0 = 0 := by
  rw [← sub_self (0 : Bidual A), lift_diff, sub_self]

lemma cstar_le (F : Bidual A) :
    ‖F‖ * ‖F‖ ≤ ‖arensMul (bidStar F) F‖ := by
  rw [← sq, ← Real.le_sqrt (norm_nonneg F) (norm_nonneg (arensMul (bidStar F) F))]
  apply lift_control (Real.sqrt_nonneg _)
  intro K i j k σ
  apply Real.le_sqrt_of_sq_le
  have h := lift_le σ (arensMul (bidStar F) F)
  rwa [lift_mul, lift_star, CStarRing.norm_star_mul_self, ← sq] at h

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped ComplexConjugate
open NormedSpace
variable {A : Type} [CStarAlgebra A]

lemma arens_le (F G : Bidual A) : ‖arensMul F G‖ ≤ ‖F‖ * ‖G‖ := by
  apply lift_control (by positivity)
  intro K i j k σ
  rw [lift_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (lift_le σ F) (lift_le σ G)
    (norm_nonneg _) (norm_nonneg F))

lemma bid_smul (r : ℂ) (f : Bidual A) : ‖r • f‖ ≤ ‖r‖ * ‖f‖ :=
  by
    apply lift_control (by positivity)
    intro K i j k σ
    rw [lift_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (lift_le σ f) (norm_nonneg r)

namespace Env

noncomputable scoped instance mulB : Mul (Bidual A) := ⟨arensMul⟩
noncomputable scoped instance oneB : One (Bidual A) := ⟨inclusionInDoubleDual ℂ A 1⟩
noncomputable scoped instance starB : Star (Bidual A) := ⟨bidStar⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))

lemma act_mul (F G : Bidual A) :
    liftRep π (F*G) = liftRep π F * liftRep π G := lift_mul π F G
lemma act_star (F : Bidual A) :
    liftRep π (star F) = star (liftRep π F) := lift_star π F
lemma act_one : liftRep π 1 = 1 := (lift_embed π 1).trans (map_one π)

noncomputable scoped instance ringB : NormedRing (Bidual A) where
  __ := (inferInstance : NormedAddCommGroup (Bidual A))
  mul := arensMul
  one := inclusionInDoubleDual ℂ A 1
  left_distrib f g h := by
    apply lift_ext
    intros
    rw [act_mul, lift_add, lift_add, act_mul, act_mul, mul_add]
  right_distrib f g h := by
    apply lift_ext
    intros
    rw [act_mul, lift_add, lift_add, act_mul, act_mul, add_mul]
  zero_mul f := by
    apply lift_ext
    intros
    rw [act_mul, lift_zero, zero_mul]
  mul_zero f := by
    apply lift_ext
    intros
    rw [act_mul, lift_zero, mul_zero]
  mul_assoc f g h := by
    apply lift_ext
    intros
    rw [act_mul, act_mul, act_mul, act_mul, mul_assoc]
  one_mul f := by
    apply lift_ext
    intros
    rw [act_mul, act_one, one_mul]
  mul_one f := by
    apply lift_ext
    intros
    rw [act_mul, act_one, mul_one]
  norm_mul_le := arens_le

noncomputable scoped instance starRingB : StarRing (Bidual A) where
  star_involutive f := by
    apply lift_ext
    intros
    rw [act_star, act_star, star_star]
  star_mul f g := by
    apply lift_ext
    intros
    rw [act_star, act_mul, act_mul, act_star, act_star, star_mul]
  star_add f g := by
    apply lift_ext
    intros
    rw [act_star, lift_add, lift_add, act_star, act_star, star_add]

noncomputable scoped instance algB : NormedAlgebra ℂ (Bidual A) where
  toAlgebra := Algebra.ofModule
    (fun r f g => by
      apply lift_ext
      intros
      rw [act_mul, lift_smul, lift_smul, act_mul, smul_mul_assoc])
    (fun r f g => by
      apply lift_ext
      intros
      rw [act_mul, lift_smul, lift_smul, act_mul, mul_smul_comm])
  norm_smul_le := bid_smul

noncomputable scoped instance cstarB : CStarAlgebra (Bidual A) where
  norm_mul_self_le := cstar_le
  star_smul r f := by
    apply lift_ext
    intros
    rw [act_star, lift_smul, lift_smul, act_star, star_smul]

end Env

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped Env ComplexConjugate
open NormedSpace Filter Topology
variable {A : Type} [CStarAlgebra A]

noncomputable abbrev put {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    X →L[ℂ] StrongDual ℂ (StrongDual ℂ X) := inclusionInDoubleDual ℂ X

lemma put_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) :
    ‖put x‖ = ‖x‖ := (inclusionInDoubleDualLi ℂ).norm_map x

def invisible (z : Bidual (Bidual A)) : Prop := ∀ f : StrongDual ℂ A, z (put f) = 0

lemma first_ap (x y : Bidual A) (f : StrongDual ℂ A) : (x*y) f = x (y.comp (col f)) :=
  arens_ap x y f

lemma second_ap (x y : Bidual A) (f : StrongDual ℂ A) : (x*y) f = y (x.comp (row f)) :=
  regular x y f

lemma put_row (f : StrongDual ℂ A) (a : Bidual A) :
    row (put f) a = put (a.comp (col f)) := by
  apply ContinuousLinearMap.ext
  intro b
  exact first_ap b a f

lemma put_col (f : StrongDual ℂ A) (a : Bidual A) :
    col (put f) a = put (a.comp (row f)) := by
  apply ContinuousLinearMap.ext
  intro b
  exact second_ap a b f

lemma put_star (f : StrongDual ℂ A) :
    flipStar (put f) = put (flipStar f) := by
  apply ContinuousLinearMap.ext
  intro a
  change conj (bidStar a f) = a (flipStar f)
  rw [bidStar_ap, starRingEnd_self_apply]

lemma inv_l (x y : Bidual (Bidual A)) (hy : invisible y) : invisible (x*y) := by
  intro f
  rw [first_ap]
  have e : y.comp (col (put f)) = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    rw [ContinuousLinearMap.comp_apply, put_col, hy, zero_apply]
  rw [e, map_zero]

lemma inv_r (x y : Bidual (Bidual A)) (hx : invisible x) : invisible (x*y) := by
  intro f
  rw [second_ap]
  have e : x.comp (row (put f)) = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    rw [ContinuousLinearMap.comp_apply, put_row, hx, zero_apply]
  rw [e, map_zero]

lemma inv_star (x : Bidual (Bidual A)) (hx : invisible x) : invisible (star x) := by
  intro f
  change conj (x (flipStar (put f))) = 0
  rw [put_star, hx, map_zero]

def ideal (A : Type) [CStarAlgebra A] : NonUnitalStarSubalgebra ℂ (Bidual (Bidual A)) where
  carrier := {x | invisible x}
  zero_mem' := fun _ => rfl
  add_mem' {x y} hx hy := by
    intro f
    change x (put f) + y (put f) = 0
    rw [hx f, hy f, add_zero]
  mul_mem' {x y} _ hy := inv_l x y hy
  smul_mem' r x hx := by
    intro f
    change r • x (put f) = (0 : ℂ)
    rw [hx f, smul_zero]
  star_mem' {x} := inv_star x

lemma closed_ideal : IsClosed (ideal A : Set (Bidual (Bidual A))) := by
  change IsClosed {x : Bidual (Bidual A) | ∀ f : StrongDual ℂ A, x (put f) = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_eq (by fun_prop) continuous_const

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped Env ComplexConjugate
open NormedSpace Filter Topology
variable {A : Type} [CStarAlgebra A]

/-- A bounded filter of functionals has a cluster point agreeing with each coordinate
whose limit is already determined. -/
lemma choose_limit {X I : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : Filter I) [l.NeBot] (u : I → StrongDual ℂ X)
    (b : ℝ) (h : ∀ᶠ i in l, ‖u i‖ ≤ b) :
    ∃ w : StrongDual ℂ X, ∀ (x : X) (c : ℂ), Tendsto (fun i => u i x) l (𝓝 c) → w x = c := by
  let t := fun i => StrongDual.toWeakDual (u i)
  have he : ∀ᶠ i in l, t i ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ X) b := by
    filter_upwards [h] with i hi
    change dist (u i) 0 ≤ b
    rwa [dist_zero_right]
  obtain ⟨w,_,hw⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) b).exists_mapClusterPt_of_frequently he.frequently
  refine ⟨w.toStrongDual, fun x c hc => ?_⟩
  have m : MapClusterPt (w x) l (fun i => u i x) :=
    hw.continuousAt_comp (WeakDual.eval_continuous x).continuousAt
  exact eq_of_nhds_neBot (m.clusterPt.mono hc)

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped Env ComplexConjugate
open NormedSpace Filter Topology
variable {A : Type} [CStarAlgebra A]

set_option maxHeartbeats 1600000 in
lemma subalg_identity (J : NonUnitalStarSubalgebra ℂ (Bidual A))
    [IsClosed (J : Set (Bidual A))]
    (hJ : ∀ e : Bidual A, (∀ f : StrongDual ℂ A, (∀ z ∈ J, z f = 0) → e f = 0) → e ∈ J) :
    ∃ e ∈ J, ∀ x ∈ J, e*x=x ∧ x*e=x := by
  let := CStarAlgebra.spectralOrder (↥J)
  let := CStarAlgebra.spectralOrderedRing (↥J)
  let l := CStarAlgebra.approximateUnit J
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit J
  let u := fun i : J => (i.val : Bidual A)
  obtain ⟨e,he⟩ := choose_limit l u 1 hl.eventually_norm
  have lt (x : J) (g : StrongDual ℂ A) :
      Tendsto (fun i : J => (u i * u x) g) l (𝓝 (u x g)) := by
    have c : Continuous (fun i : J => u i g) := ((ContinuousLinearMap.apply ℂ ℂ g).continuous.comp continuous_subtype_val)
    exact (c.tendsto x).comp (hl.tendsto_mul_right x)
  have rt (x : J) (g : StrongDual ℂ A) :
      Tendsto (fun i : J => (u x * u i) g) l (𝓝 (u x g)) := by
    have c : Continuous (fun i : J => u i g) := ((ContinuousLinearMap.apply ℂ ℂ g).continuous.comp continuous_subtype_val)
    exact (c.tendsto x).comp (hl.tendsto_mul_left x)
  refine ⟨e, ?_, ?_⟩
  · apply hJ
    intro f hf
    apply he
    exact tendsto_const_nhds.congr (fun i : J => (hf _ i.property).symm)
  · intro x hx
    let v : J := ⟨x,hx⟩
    constructor
    · apply ContinuousLinearMap.ext
      intro g
      rw [first_ap]
      apply he
      exact (lt v g).congr (fun i : J => first_ap (u i) (u v) g)
    · apply ContinuousLinearMap.ext
      intro g
      rw [second_ap]
      apply he
      exact (rt v g).congr (fun i : J => second_ap (u v) (u i) g)

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped Env ComplexConjugate
open NormedSpace Filter Topology
variable {A : Type} [CStarAlgebra A]

/-- The annihilator of the canonical predual has a central projection as its unit. -/
lemma centralUnit (A : Type) [CStarAlgebra A] :
    ∃ e : Bidual (Bidual A), invisible e ∧ e*e = e ∧ star e = e ∧
      (∀ x, e*x=x*e) ∧ ∀ z, invisible z → z*e=z := by
  have : IsClosed (ideal A : Set (Bidual (Bidual A))) := closed_ideal
  have h (e : Bidual (Bidual A))
      (h0 : ∀ f : StrongDual ℂ (Bidual A), (∀ z ∈ ideal A, z f = 0) → e f = 0) :
      e ∈ ideal A := fun f => h0 (put f) fun _ hz => hz f
  obtain ⟨e,he,hm⟩ := subalg_identity (ideal A) h
  refine ⟨e, he, (hm e he).1, ?_, ?_, fun z hz => (hm z hz).2⟩
  · have hs := (hm (star e) (inv_star e he)).2
    have h' := congrArg star hs
    rw [star_mul, star_star, hs] at h'
    exact h'
  · intro x
    calc
      e*x = e*x*e := (hm _ (inv_r e x he)).2.symm
      _ = e*(x*e) := mul_assoc _ _ _
      _ = x*e := (hm _ (inv_l x e he)).1

lemma sq_le_one [PartialOrder A] [StarOrderedRing A] {x : A} (hx : ‖x‖ ≤ 1) :
    star x*x ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg (star x*x) (star_mul_self_nonneg x),
    CStarRing.norm_star_mul_self]
  exact mul_le_one₀ hx (norm_nonneg _) hx

lemma corner [PartialOrder A] [StarOrderedRing A] {e : A}
    (hs : star e=e) (he : e*e=e) {x : A} (hx : ‖x‖ ≤ 1) :
    star (x*e)*(x*e) ≤ e := by
  have h := star_left_conjugate_le_conjugate (sq_le_one hx) e
  rw [hs, mul_one, he] at h
  rwa [star_mul, hs, ← mul_assoc, mul_assoc e (star x) x]

lemma block_le {e : A} (he : e*e=e) (hs : star e=e) (hc : ∀ x, e*x=x*e)
    {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*(1-e) + y*e‖ ≤ 1 := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hq : star (1-e) = 1-e := by rw [star_sub, star_one, hs]
  have hh : (1-e)*(1-e) = 1-e := by rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  have disj : star (y*e) * (x*(1-e)) = 0 := by
    rw [star_mul, hs, ← mul_assoc, mul_assoc e (star y) x, hc (star y*x), mul_assoc, mul_sub, mul_one,
      he, sub_self, mul_zero]
  have disj' := congrArg star disj
  rw [star_mul, star_star, star_zero] at disj'
  have b : star (x*(1-e)+y*e) * (x*(1-e)+y*e) ≤ 1 := by
    rw [star_add, add_mul, mul_add, mul_add, disj, disj', add_zero, zero_add]
    exact (add_le_add (corner hq hh hx) (corner hs he hy)).trans_eq (sub_add_cancel _ _)
  have m := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr b
  rw [CStarRing.norm_star_mul_self] at m
  nlinarith

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open scoped Env ComplexConjugate
open NormedSpace Filter Topology
variable {A : Type} [CStarAlgebra A]

lemma separate {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Submodule ℂ X) (hS : IsClosed (S : Set X)) (x : X) (hx : x ∉ S) :
    ∃ f : StrongDual ℂ X, ‖f‖ ≤ 1 ∧ f x ≠ 0 ∧ ∀ y ∈ S, f y = 0 := by
  have hn : S.mkQL x ≠ 0 := by
    exact mt (Submodule.Quotient.mk_eq_zero S).mp hx
  obtain ⟨g, hg, he⟩ := exists_dual_vector ℂ (S.mkQL x) (norm_ne_zero_iff.mpr hn)
  refine ⟨g.comp S.mkQL, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    refine (g.le_opNorm _).trans ?_
    rw [hg, one_mul, one_mul]
    exact Submodule.Quotient.norm_mk_le S z
  · rw [ContinuousLinearMap.comp_apply, he]
    exact (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  · intro y hy
    have l : S.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
    rw [ContinuousLinearMap.comp_apply, l, map_zero]

lemma detect (w : StrongDual ℂ (Bidual A))
    (h : ¬ ∃ f : StrongDual ℂ A, put f = w) :
    ∃ z : Bidual (Bidual A), invisible z ∧ ‖z‖ ≤ 1 ∧ z w ≠ 0 := by
  let S := LinearMap.range (put (X := StrongDual ℂ A)).toLinearMap
  have hs : IsClosed (S : Set (StrongDual ℂ (Bidual A))) := by
    exact (inclusionInDoubleDualLi ℂ (E := StrongDual ℂ A)).isometry.isClosedEmbedding.isClosed_range
  obtain ⟨z,hz,hne,hv⟩ := separate S hs w h
  exact ⟨z,fun f => hv _ ⟨f,rfl⟩, hz, hne⟩

lemma parallelogram {a b : ℂ} {r : ℝ} (hp : ‖a+b‖ ≤ r) (hn : ‖a-b‖ ≤ r) :
    ‖a‖ ^ 2 ≤ r^2 - ‖b‖ ^ 2 := by
  nlinarith [parallelogram_law_with_norm ℂ a b, norm_nonneg (a+b), norm_nonneg (a-b)]

lemma improve (w : StrongDual ℂ (Bidual A))
    (h : ¬ ∃ f : StrongDual ℂ A, put f = w) :
    ∃ (w' : StrongDual ℂ (Bidual A)) (δ : ℝ), 0 < δ ∧
      ∀ f : StrongDual ℂ A, ‖w' - put f‖^2 ≤ ‖w - put f‖^2 - δ := by
  obtain ⟨z,hz,hb,hw⟩ := detect w h
  obtain ⟨e,he,hi,hs,hc,hr⟩ := centralUnit A
  let v := (1-e).comp (col w)
  refine ⟨v, ‖z w‖^2, pow_pos (norm_pos_iff.mpr hw) _, fun f => ?_⟩
  have test (x : Bidual A) (hx : ‖x‖ ≤ 1) :
      ‖(v - put f) x‖^2 ≤ ‖w - put f‖^2 - ‖z w‖^2 := by
    let p := put x * (1-e)
    have hp : ‖p + z‖ ≤ 1 := by
      have t := block_le hi hs hc (x := put x) (by rwa [put_norm]) hb
      rwa [hr z hz] at t
    have hn : ‖p - z‖ ≤ 1 := by
      have t := block_le hi hs hc (x := put x) (y := -z) (by rwa [put_norm]) (by rwa [norm_neg])
      have hneg : invisible (-z) := by intro g; rw [neg_apply, hz, neg_zero]
      rw [hr _ hneg] at t
      rw [sub_eq_add_neg]
      exact t
    have hpw : p w = v x := by
      unfold p
      rw [first_ap]
      rfl
    have hpf : p (put f) = x f := by
      unfold p
      rw [mul_sub, mul_one, sub_apply, inv_l _ _ he f, sub_zero]
      rfl
    have hv : p (w-put f) = (v-put f) x := by
      rw [map_sub, hpw, hpf, sub_apply]
      rfl
    have hz' : z (w-put f) = z w := by rw [map_sub,hz,sub_zero]
    have b₁ := (p+z).le_opNorm (w-put f)
    have b₂ := (p-z).le_opNorm (w-put f)
    rw [add_apply, hv, hz'] at b₁
    rw [sub_apply, hv, hz'] at b₂
    exact parallelogram (b₁.trans (mul_le_of_le_one_left (norm_nonneg _) hp))
      (b₂.trans (mul_le_of_le_one_left (norm_nonneg _) hn))
  have hm := (sq_nonneg _).trans (test 0 (by simp))
  rw [← Real.le_sqrt (norm_nonneg (v - put f)) hm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  exact fun x hx => Real.le_sqrt_of_sq_le (test x hx.le)

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open NormedSpace
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {I : Type} [Nonempty I]

noncomputable def lens (f : I → X) (r : ℝ) : Set (WeakDual ℂ (StrongDual ℂ X)) :=
  ⋂ i : I, WeakDual.toStrongDual ⁻¹' Metric.closedBall (put (f i)) r

omit [Nonempty I] in
lemma lens_iff (f : I → X) (r : ℝ) (z : WeakDual ℂ (StrongDual ℂ X)) :
    z ∈ lens f r ↔ ∀ i, ‖z.toStrongDual - put (f i)‖ ≤ r := by
  simp only [lens, Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall]
  exact forall_congr' fun i => by rw [dist_eq_norm z.toStrongDual (put (f i))]

lemma lens_compact (f : I → X) (r : ℝ) : IsCompact (lens f r) := by
  let i : I := Classical.arbitrary I
  exact (WeakDual.isCompact_closedBall (put (f i)) r).of_isClosed_subset
    (isClosed_iInter fun j => WeakDual.isClosed_closedBall (put (f j)) r)
    (Set.iInter_subset _ i)

lemma best (f : I → X) (M : ℝ) (hf : ∀ i, ‖f i‖ ≤ M) :
    ∃ r : ℝ, IsLeast {t | (lens f t).Nonempty} r := by
  classical
  let S : Set ℝ := {t | (lens f t).Nonempty}
  have h0 : M ∈ S := by
    refine ⟨0, (lens_iff _ _ _).mpr fun i => ?_⟩
    change ‖(0 : StrongDual ℂ (StrongDual ℂ X)) - put (f i)‖ ≤ M
    rw [zero_sub (put (f i)), norm_neg (put (f i)), put_norm]
    exact hf i
  have hnn {t : ℝ} (h : t ∈ S) : 0 ≤ t := by
    obtain ⟨w,hw⟩ := h
    exact (norm_nonneg (w.toStrongDual - put (f (Classical.arbitrary I)))).trans ((lens_iff f t w).mp hw (Classical.arbitrary I))
  have hb : BddBelow S := ⟨0, fun _ => hnn⟩
  let l := fun s : S => lens f s.val
  have : Nonempty S := ⟨⟨M,h0⟩⟩
  have hm : Monotone l := by
    intro a b hab w hw
    exact (lens_iff _ _ _).mpr fun i => le_trans ((lens_iff _ _ _).mp hw i) hab
  have hd : Directed (· ⊇ ·) l := by
    intro a b
    rcases le_total a b with h | h
    · exact ⟨a, Set.Subset.rfl, hm h⟩
    · exact ⟨b, hm h, Set.Subset.rfl⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed l hd
    (fun a => a.property) (fun a => lens_compact _ _) (fun a => (lens_compact _ _).isClosed)
  refine ⟨sInf S, ⟨w, (lens_iff _ _ _).mpr fun i => ?_⟩, fun _ h => csInf_le hb h⟩
  exact le_csInf ⟨M,h0⟩ fun r hr => (lens_iff f r w).mp (Set.mem_iInter.mp hw ⟨r,hr⟩) i

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

open NormedSpace
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def asWeak (s : Set X) := (toWeakSpace ℂ X).symm ⁻¹' s
def WC (s : Set X) : Prop := IsCompact (asWeak s)
def WCl (s : Set X) : Prop := IsClosed (asWeak s)

def balls {I : Type} (f : I → X) (r : ℝ) : Set X := {x | ∀ i, ‖x - f i‖ ≤ r}

lemma from_lens {I : Type} (f : I → X) (r : ℝ) :
    asWeak (balls f r) = (inclusionInDoubleDualWeak ℂ X) ⁻¹' lens f r := by
  ext x
  rw [Set.mem_preimage, lens_iff]
  let y := (toWeakSpace ℂ X).symm x
  change (∀ i, ‖y - f i‖ ≤ r) ↔ ∀ i, ‖put y - put (f i)‖ ≤ r
  exact forall_congr' (fun i => by rw [← map_sub put y (f i), put_norm])

lemma exclude {J : Type} [Nonempty J] (f : J → X) (r : ℝ)
    (hr : IsLeast {t | (lens f t).Nonempty} r)
    (z : WeakDual ℂ (StrongDual ℂ X)) (hz : z ∈ lens f r)
    (v : StrongDual ℂ (StrongDual ℂ X)) (δ : ℝ) (hd : 0 < δ)
    (hl : ∀ x : X, ‖v - put x‖^2 ≤ ‖z.toStrongDual - put x‖^2 - δ) : False := by
  have hb (i : J) := (lens_iff f r z).mp hz i
  have h0 := (norm_nonneg (z.toStrongDual - put (f (Classical.arbitrary J)))).trans
    (hb (Classical.arbitrary J))
  have hle (i : J) : ‖v - put (f i)‖ ^ 2 ≤ r^2 - δ :=
    (hl _).trans (sub_le_sub (pow_le_pow_left₀ (norm_nonneg (z.toStrongDual - put (f i))) (hb i) 2) le_rfl)
  have ht : 0 ≤ r^2-δ := (sq_nonneg _).trans (hle (Classical.arbitrary J))
  have hmin : r ≤ Real.sqrt (r^2-δ) := by
    apply hr.2
    exact ⟨v.toWeakDual,(lens_iff _ _ _).mpr fun i => Real.le_sqrt_of_sq_le (hle i)⟩
  have bound := (Real.le_sqrt h0 ht).mp hmin
  linarith

variable {A : Type} [CStarAlgebra A] {I : Type} [Nonempty I]

lemma only_normal (f : I → StrongDual ℂ A) (r : ℝ)
    (hr : IsLeast {t | (lens f t).Nonempty} r) :
    lens f r ⊆ Set.range (inclusionInDoubleDualWeak ℂ (StrongDual ℂ A)) := by
  intro z hz
  by_cases h : ∃ g : StrongDual ℂ A, put g = z.toStrongDual
  · obtain ⟨g,hg⟩ := h
    exact ⟨toWeakSpace ℂ _ g, WeakDual.toStrongDual.injective hg⟩
  obtain ⟨v,δ,hd,hl⟩ := improve z.toStrongDual h
  exact (exclude f r hr z hz v δ hd hl).elim

lemma weak_center (f : I → StrongDual ℂ A) (M : ℝ) (hf : ∀ i, ‖f i‖ ≤ M) :
    ∃ r, (balls f r).Nonempty ∧ WC (balls f r) := by
  obtain ⟨r,hr⟩ := best f M hf
  have sub := only_normal f r hr
  refine ⟨r, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := hr.1
    obtain ⟨x,rfl⟩ := sub hz
    have h : x ∈ (inclusionInDoubleDualWeak ℂ _) ⁻¹' lens f r := hz
    rw [← from_lens] at h
    exact ⟨_, h⟩
  · unfold WC
    rw [from_lens]
    exact (isEmbedding_inclusionInDoubleDualWeak _ _).isCompact_preimage'
      (lens_compact _ _) sub

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A group acting by affine isometries with complex-linear linear parts. -/
structure Motion (G X : Type) [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X] where
  run : G → X → X
  one : ∀ x, run 1 x = x
  mul : ∀ g h x, run (g*h) x = run g (run h x)
  dis : ∀ g x y, dist (run g x) (run g y) = dist x y
  lin : ∀ g, ∃ L : X →L[ℂ] X, ∀ x, run g x = L x + run g 0

namespace Motion

variable (T : Motion G X)

def stable (s : Set X) := ∀ g x, x ∈ s → T.run g x ∈ s

lemma undo (g : G) (x : X) : T.run g (T.run g⁻¹ x) = x := by
  rw [← T.mul, mul_inv_cancel, T.one]

noncomputable def liftW (g : G) (x : WeakSpace ℂ X) : WeakSpace ℂ X :=
  toWeakSpace ℂ X (T.run g ((toWeakSpace ℂ X).symm x))

lemma weak (g : G) : Continuous (T.liftW g) := by
  obtain ⟨L,hL⟩ := T.lin g
  have eq : T.liftW g = fun x => WeakSpace.map L x + toWeakSpace ℂ X (T.run g 0) := by
    funext x
    exact hL _
  rw [eq]
  exact (WeakSpace.map L).continuous.add continuous_const

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

lemma weak_closed {s : Set X} (hc : Convex ℝ s) (hs : IsClosed s) : WCl s := by
  unfold WCl asWeak
  rw [← LinearEquiv.image_eq_preimage_symm, ← closure_eq_iff_isClosed, ← hc.toWeakSpace_closure ℂ, hs.closure_eq]

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedSpace ℝ X]

namespace Motion
variable (T : Motion G X)

def good (p : Prop) (s : Set X) : Prop :=
  s.Nonempty ∧ WC s ∧ T.stable s ∧ (p → Convex ℝ s)

lemma smallest (p : Prop) {s : Set X} (hs : T.good p s) :
    ∃ m ⊆ s, Minimal (T.good p) m := by
  refine zorn_superset_nonempty {x | T.good p x} ?_ s hs
  intro c hc hch hn
  let F : c → Set X := fun i => i.val
  have H (i : c) : T.good p (F i) := hc i.property
  have C (i : c) : IsCompact (asWeak (F i)) := (H i).2.1
  have D : Directed (· ⊇ ·) (fun i => asWeak (F i)) := by
    intro i j
    rcases hch.total i.property j.property with h | h
    · exact ⟨i, Set.Subset.rfl, Set.preimage_mono h⟩
    · exact ⟨j, Set.preimage_mono h, Set.Subset.rfl⟩
  let u : Set X := ⋂ i, F i
  have E : asWeak u = ⋂ i, asWeak (F i) := Set.preimage_iInter
  have N (i : c) : (asWeak (F i)).Nonempty := by
    obtain ⟨x,hx⟩ := (H i).1
    exact ⟨toWeakSpace ℂ X x,hx⟩
  have : Nonempty c := hn.to_subtype
  have W := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ D N C (fun i => (C i).isClosed)
  rw [← E] at W
  refine ⟨u, ⟨?_, ?_, ?_, ?_⟩, fun y hy => Set.iInter_subset F ⟨y,hy⟩⟩
  · obtain ⟨x,hx⟩ := W
    exact ⟨_,hx⟩
  · unfold WC
    rw [E]
    exact (C (Classical.arbitrary c)).of_isClosed_subset
      (isClosed_iInter fun i => (C i).isClosed) (Set.iInter_subset _ _)
  · exact fun g x hx => Set.mem_iInter.mpr fun i =>
      (H i).2.2.1 g x (Set.mem_iInter.mp hx i)
  · exact fun h => convex_iInter fun i => (H i).2.2.2 h

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedSpace ℝ X]

namespace Motion
variable (T : Motion G X) {m : Set X}

lemma orbit (h : Minimal (T.good False) m) {x : X} (hx : x ∈ m)
    {s : Set X} (hs : WCl s) (ho : ∀ g, T.run g x ∈ s) : m ⊆ s := by
  let u : Set X := ⋂ g, T.run g ⁻¹' s
  have hu : WCl u := by
    unfold WCl asWeak u
    rw [Set.preimage_iInter]
    exact isClosed_iInter fun g => IsClosed.preimage (T.weak g) hs
  have F : T.good False (m ∩ u) := by
    refine ⟨⟨x, hx, Set.mem_iInter.mpr ho⟩, ?_, ?_, fun v => v.elim⟩
    · exact IsCompact.inter_right h.prop.2.1 hu
    · intro g y hy
      refine ⟨h.prop.2.2.1 g y hy.1, Set.mem_iInter.mpr fun g' => ?_⟩
      rw [Set.mem_preimage, ← T.mul]
      exact Set.mem_iInter.mp hy.2 (g'*g)
  have H : m ⊆ m ∩ u := h.le_of_le F Set.inter_subset_left
  intro y hy
  have h1 : T.run 1 y ∈ s := Set.mem_iInter.mp (H hy).2 1
  rwa [T.one] at h1

variable [IsScalarTower ℝ ℂ X]

lemma separable [Countable G] (h : Minimal (T.good False) m) :
    TopologicalSpace.IsSeparable m := by
  obtain ⟨x,hx⟩ := h.prop.1
  let o := Set.range (fun g => T.run g x)
  let V := Submodule.span ℝ o
  have hs : TopologicalSpace.IsSeparable (V : Set X) :=
    (Set.countable_range _).isSeparable.span
  apply hs.closure.mono
  apply T.orbit h hx (weak_closed V.convex.closure isClosed_closure)
  exact fun g => subset_closure (Submodule.subset_span (Set.mem_range_self g))

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

namespace Motion

lemma small_open {m : Set X} (hc : WC m) (hn : m.Nonempty)
    (hs : TopologicalSpace.IsSeparable m) (ε : ℝ) (hp : 0 < ε) :
    ∃ (u : Set (WeakSpace ℂ X)) (x : X), IsOpen u ∧ x ∈ m ∧ toWeakSpace ℂ X x ∈ u ∧
      ∀ y ∈ m, toWeakSpace ℂ X y ∈ u → dist y x ≤ ε := by
  let M := asWeak m
  have : CompactSpace M := isCompact_iff_compactSpace.mp hc
  have : Nonempty M := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨⟨toWeakSpace ℂ X x,hx⟩⟩
  obtain ⟨c,hc',hd⟩ := hs
  have : Countable c := hc'.to_subtype
  let f : c → Set M := fun i => Subtype.val ⁻¹' asWeak (Metric.closedBall i.val (ε/2))
  have hf (i : c) : IsClosed (f i) :=
    IsClosed.preimage continuous_subtype_val
      (weak_closed (convex_closedBall i.val (ε/2)) Metric.isClosed_closedBall)
  have cov : ⋃ i, f i = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have h : (toWeakSpace ℂ X).symm y.val ∈ closure c := hd y.property
    obtain ⟨b,hb,he⟩ := Metric.mem_closure_iff.mp h _ (half_pos hp)
    exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩, Metric.mem_closedBall.mpr he.le⟩
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hf cov
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := f i))
  let x' := (toWeakSpace ℂ X).symm x.val
  refine ⟨U,x',hU,x.property,?_,?_⟩
  · exact (show x ∈ Subtype.val ⁻¹' U from he.symm ▸ hx)
  intro y hy hyu
  have hy' : (⟨toWeakSpace ℂ X y,hy⟩ : M) ∈ interior (f i) := by rw [← he]; exact hyu
  have hdx := interior_subset hx
  have dx : dist x' i.val ≤ ε/2 := Metric.mem_closedBall.mp hdx
  have hdy := interior_subset hy'
  have dy : dist y i.val ≤ ε/2 := Metric.mem_closedBall.mp hdy
  exact (dist_triangle_right y x' i.val).trans (by linarith)

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

namespace Motion

variable (T : Motion G X)

lemma net [Countable G] {m : Set X} (h : Minimal (T.good False) m)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ s : Finset X, (s : Set X) ⊆ m ∧ ∀ y ∈ m, ∃ x ∈ s, dist y x ≤ ε := by
  classical
  obtain ⟨U,x,hU,hx,hxu,hd⟩ := small_open h.prop.2.1 h.prop.1 (T.separable h) ε hp
  let F := fun g => T.liftW g ⁻¹' U
  have cov : asWeak m ⊆ ⋃ g, F g := by
    intro y hy
    by_contra hyu
    have hu : WCl (toWeakSpace ℂ X ⁻¹' Uᶜ) := hU.isClosed_compl
    apply T.orbit h hy hu _ hx hxu
    exact fun g hg => hyu (Set.mem_iUnion.mpr ⟨g,hg⟩)
  have hc : IsCompact (asWeak m) := h.prop.2.1
  obtain ⟨l,hl⟩ := hc.elim_finite_subcover F (fun g => hU.preimage (T.weak g)) cov
  refine ⟨l.image (fun g => T.run g⁻¹ x), ?_, ?_⟩
  · intro y hy
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hy
    exact h.prop.2.2.1 _ x hx
  · intro y hy
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (hl (show toWeakSpace ℂ X y ∈ asWeak m from hy))
    obtain ⟨hgl,hgu⟩ := Set.mem_iUnion.mp hg
    refine ⟨_,Finset.mem_image_of_mem _ hgl,?_⟩
    rw [← T.dis g, T.undo]
    exact hd _ (h.prop.2.2.1 g y hy) hgu

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace Motion

/-- DeMarr's radius argument, with repeated midpoints in place of a finite average. -/
lemma shrink {K m : Set X} (hc : Convex ℝ K) (hm : m ⊆ K) (hn : m.Nonempty)
    (hb : Bornology.IsBounded m) (hd : 0 < Metric.diam m)
    (s : Finset X) (hs : (s : Set X) ⊆ m) :
    ∃ p ∈ K, ∃ r < Metric.diam m, ∀ x ∈ m,
      dist x p ≤ Metric.diam m ∧
      (∀ y ∈ s, dist x y ≤ Metric.diam m / 2 → dist x p ≤ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := hn
    exact ⟨p,hm hp,0,hd,fun x hx =>
      ⟨Metric.dist_le_diam_of_mem hb hx hp, fun _ hy => (Finset.notMem_empty _ hy).elim⟩⟩
  | @insert y s _ ih =>
    have hy : y ∈ m := hs (Finset.mem_insert_self y s)
    obtain ⟨p,hp,r,hr,h⟩ := ih (fun _ hx => hs (Finset.mem_insert_of_mem hx))
    let D := Metric.diam m
    let b := max r (D/2)
    have br : r ≤ b := le_max_left _ _
    have bh : D/2 ≤ b := le_max_right _ _
    have bD : b < D := max_lt hr (half_lt_self hd)
    refine ⟨_,hc.midpoint_mem hp (hm hy),(b+D)/2,by change _ < D; linarith,?_⟩
    intro x hx
    have he : dist x (midpoint ℝ p y) ≤ (dist x p + dist x y)/2 := by
      simpa only [midpoint_self] using dist_midpoint_midpoint_le x x p y
    have h1 : dist x p ≤ D := (h x hx).1
    have h2 : dist x y ≤ D := Metric.dist_le_diam_of_mem hb hx hy
    refine ⟨by change _ ≤ D; linarith, ?_⟩
    intro z hz hd'
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hh := hd'.trans bh
      linarith
    · have hh := ((h x hx).2 _ hz hd').trans br
      linarith

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Motion
variable (T : Motion G X) {I : Type} (f : I → X) (r : ℝ)

omit [NormedSpace ℂ X] in
lemma balls_iff (x : X) : x ∈ balls f r ↔ ∀ i, dist x (f i) ≤ r := by
  simp only [balls, Set.mem_ofPred_eq, dist_eq_norm]

omit [NormedSpace ℂ X] in
lemma balls_eq : balls f r = ⋂ i, Metric.closedBall (f i) r := by
  ext x
  simp only [balls_iff, Set.mem_iInter, Metric.mem_closedBall]

lemma balls_stable (h : ∀ g i, ∃ j, T.run g (f j) = f i) : T.stable (balls f r) := by
  intro g x hx
  apply (balls_iff _ _ _).mpr
  intro i
  obtain ⟨j,hj⟩ := h g i
  rw [← hj, T.dis]
  exact (balls_iff _ _ _).mp hx j

variable [NormedSpace ℝ X]

omit [NormedSpace ℂ X] in
lemma balls_convex : Convex ℝ (balls f r) := by
  rw [balls_eq]
  exact convex_iInter (fun i => convex_closedBall _ _)

variable [IsScalarTower ℝ ℂ X]

lemma common [Countable G] {s : Set X} (hs : T.good True s) (hb : Bornology.IsBounded s) :
    ∃ x ∈ s, ∀ g, T.run g x = x := by
  obtain ⟨K,hK,h⟩ := T.smallest True hs
  obtain ⟨n,c,t,k⟩ := h.prop
  obtain ⟨m,hm,H⟩ := T.smallest False (s := K) ⟨n,c,t,fun e => e.elim⟩
  obtain ⟨n',_,t',_⟩ := H.prop
  rcases m.subsingleton_or_nontrivial with q | q
  · obtain ⟨x,hx⟩ := n'
    exact ⟨x,hK (hm hx),fun g => q (t' g x hx) hx⟩
  have b := hb.subset (hm.trans hK)
  have d := Metric.diam_pos q b
  obtain ⟨u,hu,cover⟩ := T.net H _ (half_pos d)
  obtain ⟨p,hp,r,hr,near⟩ := shrink (k trivial) hm n' b d u hu
  let v : m → X := Subtype.val
  have hcv := balls_convex v r
  have ht := T.balls_stable v r fun g i =>
    ⟨⟨_,t' g⁻¹ i.val i.property⟩,T.undo g i.val⟩
  have he : T.good True (K ∩ balls v r) := by
    refine ⟨⟨p,hp,(balls_iff _ _ _).mpr fun i => ?_⟩,?_,
      fun g x hx => ⟨t g x hx.1,ht g x hx.2⟩, fun e => (k e).inter hcv⟩
    · obtain ⟨y,hy,hd⟩ := cover i.val i.property
      rw [dist_comm]
      exact (near _ i.property).2 _ hy hd
    · apply IsCompact.inter_right c
      apply weak_closed hcv
      rw [balls_eq]
      exact isClosed_iInter fun _ => Metric.isClosed_closedBall
  have hsub : K ⊆ K ∩ balls v r := h.le_of_le he Set.inter_subset_left
  exfalso
  apply hr.not_ge
  exact Metric.diam_le_of_forall_dist_le_of_nonempty n' fun _ hx y hy =>
    (balls_iff v r _).mp (hsub (hm hx)).2 ⟨y,hy⟩

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {G X : Type} [Group G] [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace Motion
variable (T : Motion G X)

def pull {H : Type} [Group H] (f : H →* G) : Motion H X where
  run g := T.run (f g)
  one := by rw [map_one]; exact T.one
  mul g h := by rw [map_mul]; exact T.mul _ _
  dis g := T.dis (f g)
  lin g := T.lin (f g)

variable [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]

lemma point {s : Set X} (hs : T.good True s) (hb : Bornology.IsBounded s) :
    ∃ x ∈ s, ∀ g, T.run g x = x := by
  classical
  let F := fun g => {x | T.liftW g x = x}
  have hF (g : G) : IsClosed (F g) := isClosed_eq (T.weak g) continuous_id
  have hc : IsCompact (asWeak s) := hs.2.1
  suffices (asWeak s ∩ ⋂ g, F g).Nonempty by
    obtain ⟨x,hx,hfx⟩ := this
    exact ⟨(toWeakSpace ℂ X).symm x,hx,fun g => Set.mem_iInter.mp hfx g⟩
  apply hc.inter_iInter_nonempty F hF
  intro u
  let f := FreeGroup.lift (fun i : u => i.val)
  have : Countable (FreeGroup u) := by unfold FreeGroup; infer_instance
  have h : (T.pull f).good True s :=
    ⟨hs.1,hs.2.1,fun g => hs.2.2.1 (f g),hs.2.2.2⟩
  obtain ⟨x,hx,hfix⟩ := (T.pull f).common h hb
  refine ⟨toWeakSpace ℂ X x,hx,Set.mem_iInter.mpr fun g => Set.mem_iInter.mpr fun hg => ?_⟩
  have eq : T.run (f (FreeGroup.of ⟨g,hg⟩)) x = x := hfix _
  rw [FreeGroup.lift_apply_of] at eq
  exact eq

lemma bounded_point {A : Type} [CStarAlgebra A] (L : Motion G (StrongDual ℂ A))
    (M : ℝ) (h : ∀ g, ‖L.run g 0‖ ≤ M) : ∃ x, ∀ g, L.run g x = x := by
  let f := fun g => L.run g 0
  obtain ⟨r,n,hc⟩ := weak_center f M h
  have st : L.stable (balls f r) := by
    apply L.balls_stable f
    intro g i
    exact ⟨g⁻¹*i,by unfold f; rw [← L.mul, mul_inv_cancel_left]⟩
  have hb : Bornology.IsBounded (balls f r) := by
    rw [balls_eq]
    exact (Metric.isBounded_closedBall (x := f 1) (r := r)).subset (Set.iInter_subset _ 1)
  obtain ⟨x,_,hx⟩ := L.point ⟨n,hc,st,fun _ => balls_convex _ _⟩ hb
  exact ⟨x,hx⟩

end Motion

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]
  (V : A →L[ℂ] StrongDual ℂ A)
  (hV : ∀ a b : A, a * b = b * a → V a b = 0)

noncomputable def turn (u : unitary A) : StrongDual ℂ A →L[ℂ] StrongDual ℂ A :=
  dualMap (((ContinuousLinearMap.mul ℂ A).flip (u : A)).comp
    (ContinuousLinearMap.mul ℂ A (star (u : A))))

noncomputable def act (u : unitary A) (f : StrongDual ℂ A) : StrongDual ℂ A :=
  turn u f + col (V u) (star (u : A))

lemma act_ap (u : unitary A) (f : StrongDual ℂ A) (a : A) :
    act V u f a = f (star (u : A) * a * u) + V u (star (u : A) * a) := rfl

include hV in
lemma act_one (f : StrongDual ℂ A) : act V 1 f = f := by
  apply ContinuousLinearMap.ext
  intro a
  rw [act_ap]
  change f (star (1 : A) * a * 1) + V 1 (star (1 : A) * a) = _
  rw [star_one, one_mul, mul_one, hV 1 a (by rw [one_mul, mul_one]), add_zero]

include hV in
lemma act_mul (u v : unitary A) (f : StrongDual ℂ A) :
    act V (u*v) f = act V u (act V v f) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [act_ap, act_ap, act_ap]
  let x := (u : A)
  let y := (v : A)
  change f (star (x*y) * a * (x*y)) + V (x*y) (star (x*y) * a) =
    f (star y * (star x * a * x) * y) + V y (star y * (star x * a * x)) + V x (star x * a)
  rw [derivation V hV, star_mul, ← mul_assoc y (star y * star x), ← mul_assoc y,
    Unitary.mul_star_self_of_mem v.property, one_mul]
  simp only [mul_assoc]
  abel

lemma dist_act_le (u : unitary A) (f g : StrongDual ℂ A) :
    dist (act V u f) (act V u g) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [sub_apply, act_ap, act_ap, add_sub_add_right_eq_sub]
  have h := (f-g).le_opNorm (star (u : A)*a*u)
  rwa [sub_apply, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_mem_unitary_mul _ (show star (u : A) ∈ unitary A from (star u).property)] at h

include hV in
lemma dist_act (u : unitary A) (f g : StrongDual ℂ A) :
    dist (act V u f) (act V u g) = dist f g := by
  apply le_antisymm (dist_act_le _ _ _ _)
  have h := dist_act_le V u⁻¹ (act V u f) (act V u g)
  rwa [← act_mul V hV, ← act_mul V hV, inv_mul_cancel, act_one V hV, act_one V hV] at h

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A : Type} [CStarAlgebra A]
  (V : A →L[ℂ] StrongDual ℂ A)
  (hV : ∀ a b : A, a * b = b * a → V a b = 0)

lemma act_bound (u : unitary A) : ‖act V u 0‖ ≤ ‖V‖ * ‖(1 : A)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [act_ap, zero_apply, zero_add]
  have he : ‖(u : A)‖ = ‖(1 : A)‖ := by
    simpa only [mul_one] using CStarRing.norm_coe_unitary_mul u (1 : A)
  have hl := (V u).le_opNorm (star (u : A) * a)
  rw [CStarRing.norm_mem_unitary_mul _ (show star (u : A) ∈ unitary A from (star u).property)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (he ▸ V.le_opNorm u) (norm_nonneg _))

include hV in
lemma implement : ∃ g, ∀ u : unitary A, act V u g = g := by
  let T : Motion (unitary A) (StrongDual ℂ A) :=
    { run := act V
      one := act_one V hV
      mul := act_mul V hV
      dis := dist_act V hV
      lin := fun u => ⟨turn u,fun f => by unfold act; rw [map_zero, zero_add]⟩ }
  exact Motion.bounded_point T _ (act_bound V)

include hV in
lemma factor : ∃ g : StrongDual ℂ A, ∀ a b : A, V a b = g (a*b) - g (b*a) := by
  obtain ⟨g,hg⟩ := implement V hV
  refine ⟨g,fun a b => ?_⟩
  have h : a ∈ Submodule.span ℂ (unitary A : Set A) := by
    rw [CStarAlgebra.span_unitary]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem u hu =>
    have h := act_ap V ⟨u,hu⟩ g (u*b)
    rw [hg] at h
    change g (u*b) = g (star u * (u*b) * u) + V u (star u * (u*b)) at h
    rw [← mul_assoc (star u), Unitary.star_mul_self_of_mem hu, one_mul] at h
    rw [h]
    abel
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul, mul_add, map_add, add_apply, hx, hy]
    abel
  | smul r x _ hx =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_apply, hx, smul_sub]

end Gold

namespace Gold

open OMA.S_mo_223592
open scoped InnerProductSpace

variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (T : A →L[ℂ] B)

lemma pull_commutator (h : ∀ a b : A, a * b = b * a → T a * T b = T b * T a)
    (f : StrongDual ℂ B) :
    ∃ g : StrongDual ℂ A, ∀ a b, f (T a * T b) - f (T b * T a) = g (a*b) - g (b*a) := by
  let V := (dualMap T).comp ((col f - row f).comp T)
  have e (a b : A) : V a b = f (T a * T b) - f (T b * T a) := rfl
  have hv : ∀ a b : A, a * b = b * a → V a b = 0 := by
    intro a b hab
    rw [e, h a b hab, sub_self]
  exact factor V hv

lemma extend (F G : Bidual A) (f : StrongDual ℂ B) (g : StrongDual ℂ A)
    (h : ∀ a b, f (T a * T b) - f (T b * T a) = g (a*b) - g (b*a)) :
    arensMul (bidualMap T F) (bidualMap T G) f - arensMul (bidualMap T G) (bidualMap T F) f =
    arensMul F G g - arensMul G F g := by
  rw [arens_ap, regular (bidualMap T G), arens_ap, regular G]
  change F (dualMap T _) - F (dualMap T _) = F _ - F _
  rw [← map_sub F, ← map_sub F]
  apply congrArg F
  apply ContinuousLinearMap.ext
  intro a
  rw [sub_apply, sub_apply]
  change G (dualMap T (col f (T a))) - G (dualMap T (row f (T a))) =
    G (col g a) - G (row g a)
  rw [← map_sub G, ← map_sub G]
  apply congrArg G
  apply ContinuousLinearMap.ext
  exact fun b => h a b

/-- Bijectivity is unnecessary. -/
lemma preserve (h : ∀ a b : A, a * b = b * a → T a * T b = T b * T a)
    (F G : Bidual A) (hc : arensMul F G = arensMul G F) :
    arensMul (bidualMap T F) (bidualMap T G) = arensMul (bidualMap T G) (bidualMap T F) := by
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨g,hg⟩ := pull_commutator T h f
  exact sub_eq_zero.mp ((extend T F G f g hg).trans (by rw [hc, sub_self]))

end Gold

theorem OMA.solution : type_of% @OMA.S_mo_223592.main := by
  intro A _ B _ T _ h
  exact Gold.preserve T h
