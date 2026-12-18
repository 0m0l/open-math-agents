import OMAStatements.S_mo_340031
import Mathlib.RingTheory.Derivation.Lie

/- Crux. Let R = ℤ[1/11]. For every universe u, take the plane conics C₁
and C₂ in Scheme.{u} over R defined by q₁ = x² + y² + yz + 3z² and
q₂ = x² + y² + 4z² + xy + xz. For every scheme isomorphism e : C₁ ≅ C₂,
there exist M : GL₃(R) and m : Rˣ such that for every v : Fin 3 → R,
q₁(Mv) = (m : R) * q₂(v).
-/

namespace ConicAlgebraAux

open Polynomial LaurentPolynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

section Laurent

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K]
variable (i : B →+* K) (z : Kˣ) (x : K)

theorem laurent_eval_invert (p : B[X]) :
    eval₂ i z (LaurentPolynomial.invert p.toLaurent) = Polynomial.eval₂ i z.inv p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq, Polynomial.eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [Polynomial.toLaurent_C_mul_X_pow, eval₂_C_mul_T_neg_n, Polynomial.eval₂_mul]

theorem laurent_linear_independent
    (h : ∀ p q : B[X], Polynomial.eval₂ i z.val p + x * Polynomial.eval₂ i z.val q = 0 →
      p = 0 ∧ q = 0) (p q : B[T;T⁻¹]) :
    eval₂ i z p + x * eval₂ i z q = 0 → p = 0 ∧ q = 0 := by
  intro hz
  obtain ⟨n,a,ha⟩ := exists_T_pow p
  obtain ⟨m,b,hb⟩ := exists_T_pow q
  have h1 : eval₂ i z a.toLaurent = eval₂ i z p * z.val^n := by
    rw [ha, map_mul, eval₂_T_n]
  have h2 : eval₂ i z b.toLaurent = eval₂ i z q * z.val^m := by
    rw [hb, map_mul, eval₂_T_n]
  have he := h (a * X^m) (b * X^n) (by
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← eval₂_toLaurent,
      h1, h2]
    linear_combination (z.val ^ m * z.val ^ n) * hz)
  have ha0 : a = 0 := (mul_eq_zero.mp he.1).resolve_right (pow_ne_zero _ X_ne_zero)
  have hb0 : b = 0 := (mul_eq_zero.mp he.2).resolve_right (pow_ne_zero _ X_ne_zero)
  rw [ha0, map_zero] at ha
  rw [hb0, map_zero] at hb
  refine ⟨?_, ?_⟩
  · have := congrArg (fun f : B[T;T⁻¹] ↦ f * T (-(n : ℤ))) ha
    simpa [← sub_eq_add_neg] using this.symm
  · have := congrArg (fun f : B[T;T⁻¹] ↦ f * T (-(m : ℤ))) hb
    simpa [← sub_eq_add_neg] using this.symm

theorem laurent_coeff_nat (p : B[X]) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ _

theorem laurent_coeff_neg (p : B[X]) (n : ℤ) (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨j,hj⟩
  change (j : ℤ) = n at hj
  omega

theorem laurent_coeff_mul_T (p : B[T;T⁻¹]) (t n : ℤ) :
    (p * T t).coeff n = p.coeff (n-t) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

theorem polynomial_linear_of_reciprocal {a b c d : B[X]}
    (ha : a.toLaurent = LaurentPolynomial.invert c.toLaurent * T 1)
    (hb : b.toLaurent = LaurentPolynomial.invert d.toLaurent) :
    a = Polynomial.C (a.coeff 0) + Polynomial.C (a.coeff 1) * X ∧
    b = Polynomial.C (b.coeff 0) := by
  constructor
  · ext n
    obtain _ | _ | n := n
    · simp
    · simp
    · have h := congrArg (fun f : B[T;T⁻¹] ↦ f.coeff ((n+2 : ℕ) : ℤ)) ha
      simp only [laurent_coeff_nat, laurent_coeff_mul_T, LaurentPolynomial.invert_apply,
        laurent_coeff_neg _ _ (by omega : -(((n+2 : ℕ) : ℤ)-1) < 0)] at h
      simpa using h
  · ext n
    obtain _ | n := n
    · simp
    · have h := congrArg (fun f : B[T;T⁻¹] ↦ f.coeff ((n+1 : ℕ) : ℤ)) hb
      simp only [laurent_coeff_nat, LaurentPolynomial.invert_apply,
        laurent_coeff_neg _ _ (by omega : -(((n+1 : ℕ) : ℤ)) < 0)] at h
      simpa using h

theorem two_chart_linear
    (h : ∀ p q : B[X], Polynomial.eval₂ i z.val p + x * Polynomial.eval₂ i z.val q = 0 →
      p = 0 ∧ q = 0) {a b c d : B[X]}
    (he : Polynomial.eval₂ i z.val a + x * Polynomial.eval₂ i z.val b =
      z.val * (Polynomial.eval₂ i z.inv c + (x * z.inv) * Polynomial.eval₂ i z.inv d)) :
    ∃ v : Fin 3 → B, Polynomial.eval₂ i z.val a + x * Polynomial.eval₂ i z.val b =
      i (v 0) * x + i (v 1) + i (v 2) * z.val := by
  obtain ⟨h1,h2⟩ := laurent_linear_independent i z x h
    (a.toLaurent - LaurentPolynomial.invert c.toLaurent * T 1)
    (b.toLaurent - LaurentPolynomial.invert d.toLaurent) (by
      simp only [map_sub, map_mul, eval₂_toLaurent, laurent_eval_invert]
      have hz : eval₂ i z (T 1) = z.val := by simpa using eval₂_T_n i z 1
      rw [hz]
      have hu : z.val * z.inv = 1 := z.val_inv
      linear_combination he + (x * Polynomial.eval₂ i z.inv d) * hu)
  obtain ⟨ha,hb⟩ := polynomial_linear_of_reciprocal (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  refine ⟨![b.coeff 0,a.coeff 0,a.coeff 1], ?_⟩
  conv_lhs => rw [ha,hb]
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul]
  ring

end Laurent

section Quadratic

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K]
variable {g : B[X][X]} (hg : g.Monic) (hdeg : g.natDegree = 2)
variable (j : AdjoinRoot g →+* K)

def chartCoefficient : B →+* K := j.comp ((AdjoinRoot.of g).comp Polynomial.C)

def chartParameter : K := j (AdjoinRoot.of g X)

def chartRoot : K := j (AdjoinRoot.root g)

theorem chart_eval (p : B[X]) :
    j (AdjoinRoot.of g p) = Polynomial.eval₂ (chartCoefficient j) (chartParameter j) p := by
  have h : (j.comp (AdjoinRoot.of g)) = Polynomial.eval₂RingHom (chartCoefficient j) (chartParameter j) := by
    apply Polynomial.ringHom_ext <;> simp [chartCoefficient, chartParameter]
  exact DFunLike.congr_fun h p

include hg hdeg in
theorem quadratic_expansion (a : AdjoinRoot g) :
    ∃ p q : B[X], j a = Polynomial.eval₂ (chartCoefficient j) (chartParameter j) p +
      chartRoot j * Polynomial.eval₂ (chartCoefficient j) (chartParameter j) q := by
  let r := AdjoinRoot.modByMonicHom hg a
  have hr : r.natDegree ≤ 1 := by
    induction a using AdjoinRoot.induction_on with
    | ih f =>
      dsimp [r]
      have h1 : g ≠ 1 := by intro h; simp [h] at hdeg
      have h := natDegree_modByMonic_lt f hg h1
      omega
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  have he := AdjoinRoot.mk_leftInverse hg a
  change AdjoinRoot.mk g r = a at he
  have hn := eq_X_add_C_of_natDegree_le_one hr
  rw [← he]
  conv_lhs => rw [hn]
  rw [
    map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    map_add, map_mul, chart_eval, chart_eval, chartRoot]
  ring

include hg hdeg in
theorem quadratic_independence (hj : Function.Injective j) (p q : B[X])
    (h : Polynomial.eval₂ (chartCoefficient j) (chartParameter j) p +
      chartRoot j * Polynomial.eval₂ (chartCoefficient j) (chartParameter j) q = 0) :
    p = 0 ∧ q = 0 := by
  have hz : AdjoinRoot.mk g (Polynomial.C q * X + Polynomial.C p) = 0 := by
    apply hj
    rw [map_zero, map_add, map_mul, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X, chart_eval, chart_eval, ← chartRoot, add_comm, mul_comm]
    exact h
  have hh : Polynomial.C q * X + Polynomial.C p = 0 := by
    by_contra hn
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hg hn _ hz
    rw [hdeg]
    exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le (by simpa only [pow_one] using natDegree_C_mul_X_pow_le q 1) (by rw [natDegree_C]; decide))) (by decide)
  have h0 := congrArg (fun a : B[X][X] ↦ a.coeff 0) hh
  have h1 := congrArg (fun a : B[X][X] ↦ a.coeff 1) hh
  simp [coeff_C_mul_X] at h0 h1
  exact ⟨h0,h1⟩

end Quadratic

section Dual

open TrivSqZeroExt
open scoped TrivSqZeroExt

variable {K : Type*} [Field K]

def sqPair (x y : K) : TrivSqZeroExt K K := ⟨x,y⟩

@[simp] theorem sqPair_fst (x y : K) : (sqPair x y).fst = x := rfl
@[simp] theorem sqPair_snd (x y : K) : (sqPair x y).snd = y := rfl

def derivationDual (D : Derivation ℤ K K) : K →+* TrivSqZeroExt K K where
  toFun t := sqPair t (D t)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    ext
    · rfl
    · exact map_add D x y
  map_mul' x y := by
    ext
    · rfl
    · change D (x*y) = (sqPair x (D x) * sqPair y (D y)).snd
      rw [snd_mul, op_smul_eq_smul]
      exact D.leibniz x y

theorem derivationDual_fst (D : Derivation ℤ K K) (t : K) :
    (derivationDual D t).fst = t := rfl

theorem derivationDual_snd (D : Derivation ℤ K K) (t : K) :
    (derivationDual D t).snd = D t := rfl

def dualDerivation (J : K →+* TrivSqZeroExt K K) (hJ : ∀ k, (J k).fst = k) :
    Derivation ℤ K K :=
  ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun t ↦ (J t).snd
      map_zero' := by rw [map_zero, snd_zero]
      map_add' := by intros; rw [map_add, snd_add] },
    by change (J 1).snd = 0; rw [map_one, snd_one],
    by intro x y; change (J (x*y)).snd = x • (J y).snd + y • (J x).snd
       rw [map_mul, snd_mul, hJ, hJ]
       simp [smul_eq_mul, mul_comm]⟩

theorem derivation_inv (D : Derivation ℤ K K) {z : K} (hz : z ≠ 0) :
    D z⁻¹ = -D z / z^2 := by
  have h := D.leibniz z z⁻¹
  rw [mul_inv_cancel₀ hz, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  apply (eq_div_iff (pow_ne_zero _ hz)).mpr
  have h1 : z * D z⁻¹ = -(z⁻¹ * D z) := by linear_combination -h
  calc
    D z⁻¹ * z^2 = z * (z * D z⁻¹) := by ring
    _ = -D z := by rw [h1, mul_neg, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

theorem derivation_div (D : Derivation ℤ K K) (x : K) {z : K} (hz : z ≠ 0) :
    D (x / z) = (D x * z - x * D z) / z^2 := by
  rw [div_eq_mul_inv, D.leibniz, derivation_inv D hz]
  simp only [smul_eq_mul]
  field_simp
  ring

end Dual

section FieldDerivations

open TrivSqZeroExt

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K]
variable {g : B[X][X]} (j : AdjoinRoot g →+* K)



theorem adjoinRoot_hom_eq {T : Type*} [CommRing T] (f₁ f₂ : AdjoinRoot g →+* T)
    (hC : ∀ b : B, f₁ (AdjoinRoot.of g (Polynomial.C b)) = f₂ (AdjoinRoot.of g (Polynomial.C b)))
    (hz : f₁ (AdjoinRoot.of g X) = f₂ (AdjoinRoot.of g X))
    (hx : f₁ (AdjoinRoot.root g) = f₂ (AdjoinRoot.root g)) : f₁ = f₂ := by
  apply AdjoinRoot.ringHom_ext _ hx
  apply Polynomial.ringHom_ext
  · exact hC
  · exact hz

theorem derivation_agree (hfraction : @IsFractionRing (AdjoinRoot g) _ K _ j.toAlgebra) (D E : Derivation ℤ K K)
    (hC : ∀ b : B, D (chartCoefficient j b) = E (chartCoefficient j b))
    (hz : D (chartParameter j) = E (chartParameter j))
    (hx : D (chartRoot j) = E (chartRoot j)) : D = E := by
  letI : Algebra (AdjoinRoot g) K := j.toAlgebra
  letI : IsFractionRing (AdjoinRoot g) K := hfraction
  have h : (derivationDual D).comp j = (derivationDual E).comp j := by
    apply adjoinRoot_hom_eq
    · intro b
      ext
      · rfl
      · exact hC b
    · ext
      · rfl
      · exact hz
    · ext
      · rfl
      · exact hx
  have h' : derivationDual D = derivationDual E :=
    IsLocalization.ringHom_ext (nonZeroDivisors (AdjoinRoot g)) h
  ext t
  exact congrArg (fun J : K →+* TrivSqZeroExt K K ↦ (J t).snd) h'

def dualChartCoeff (z' : K) : B[X] →+* TrivSqZeroExt K K :=
  Polynomial.eval₂RingHom ((inlHom K K).comp (chartCoefficient j)) (sqPair (chartParameter j) z')

def extendChartDual (hfraction : @IsFractionRing (AdjoinRoot g) _ K _ j.toAlgebra) (J : AdjoinRoot g →+* TrivSqZeroExt K K)
    (hJ : ∀ a, (J a).fst = j a) : K →+* TrivSqZeroExt K K := by
  letI : Algebra (AdjoinRoot g) K := j.toAlgebra
  letI : IsFractionRing (AdjoinRoot g) K := hfraction
  exact IsLocalization.lift (M := nonZeroDivisors (AdjoinRoot g)) (g := J) fun a ↦
    isUnit_iff_isUnit_fst.mpr (hJ _ ▸ (IsLocalization.map_units K a))

theorem extendChartDual_apply (hfraction : @IsFractionRing (AdjoinRoot g) _ K _ j.toAlgebra) (J : AdjoinRoot g →+* TrivSqZeroExt K K)
    (hJ : ∀ a, (J a).fst = j a) (a : AdjoinRoot g) :
    extendChartDual j hfraction J hJ (j a) = J a := by
  letI : Algebra (AdjoinRoot g) K := j.toAlgebra
  letI : IsFractionRing (AdjoinRoot g) K := hfraction
  exact IsLocalization.lift_eq _ _

theorem extendChartDual_fst (hfraction : @IsFractionRing (AdjoinRoot g) _ K _ j.toAlgebra) (J : AdjoinRoot g →+* TrivSqZeroExt K K)
    (hJ : ∀ a, (J a).fst = j a) (x : K) :
    (extendChartDual j hfraction J hJ x).fst = x := by
  letI : Algebra (AdjoinRoot g) K := j.toAlgebra
  letI : IsFractionRing (AdjoinRoot g) K := hfraction
  have h : (fstHom K K K).toRingHom.comp (extendChartDual j hfraction J hJ) = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (AdjoinRoot g))
    apply RingHom.ext
    intro a
    change (extendChartDual j hfraction J hJ (j a)).fst = j a
    rw [extendChartDual_apply, hJ]
  exact DFunLike.congr_fun h x

theorem mkChartDerivation (hfraction : @IsFractionRing (AdjoinRoot g) _ K _ j.toAlgebra) (z' x' : K)
    (h : g.eval₂ (dualChartCoeff j z') (sqPair (chartRoot j) x') = 0) :
    ∃ D : Derivation ℤ K K, (∀ b, D (chartCoefficient j b) = 0) ∧
      D (chartParameter j) = z' ∧ D (chartRoot j) = x' := by
  let J := AdjoinRoot.lift (dualChartCoeff j z') (sqPair (chartRoot j) x') h
  have hh : (fstHom K K K).toRingHom.comp J = j := by
    apply adjoinRoot_hom_eq
    · intro b
      change (J (AdjoinRoot.of g (Polynomial.C b))).fst = chartCoefficient j b
      simp [J, dualChartCoeff]
    · change (J (AdjoinRoot.of g X)).fst = chartParameter j
      simp [J, dualChartCoeff]
    · change (J (AdjoinRoot.root g)).fst = chartRoot j
      simp [J]
  have hf (a : AdjoinRoot g) : (J a).fst = j a := DFunLike.congr_fun hh a
  refine ⟨dualDerivation (extendChartDual j hfraction J hf) (extendChartDual_fst j hfraction J hf), ?_, ?_, ?_⟩
  · intro b
    change (extendChartDual j hfraction J hf (j (AdjoinRoot.of g (Polynomial.C b)))).snd = 0
    simp [extendChartDual_apply, J, dualChartCoeff]
  · change (extendChartDual j hfraction J hf (j (AdjoinRoot.of g X))).snd = z'
    simp [extendChartDual_apply, J, dualChartCoeff]
  · change (extendChartDual j hfraction J hf (j (AdjoinRoot.root g))).snd = x'
    simp [extendChartDual_apply, J]

private theorem eval₂_in_subring {S T : Type*} [CommRing S] [CommRing T]
    (U : Subring T) (f : S →+* T) (t : T) (hf : ∀ a, f a ∈ U) (ht : t ∈ U)
    (p : S[X]) : Polynomial.eval₂ f t p ∈ U := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add]
    exact U.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact U.mul_mem (hf a) (U.pow_mem ht n)

theorem derivation_preserves_chart (D : Derivation ℤ K K)
    (hC : ∀ b, D (chartCoefficient j b) = 0)
    (hz : D (chartParameter j) ∈ j.range)
    (hx : D (chartRoot j) ∈ j.range) :
    Set.MapsTo D j.range j.range := by
  let S : Subring K :=
    { carrier := {t ∈ j.range | D t ∈ j.range}
      zero_mem' := ⟨j.range.zero_mem, by simp⟩
      one_mem' := ⟨j.range.one_mem, by simp⟩
      add_mem' a b := ⟨j.range.add_mem a.1 b.1, by
        rw [map_add]
        exact j.range.add_mem a.2 b.2⟩
      neg_mem' a := ⟨j.range.neg_mem a.1, by
        rw [map_neg]
        exact j.range.neg_mem a.2⟩
      mul_mem' {a b} ha hb := ⟨j.range.mul_mem ha.1 hb.1, by
        rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        exact j.range.add_mem (j.range.mul_mem ha.1 hb.2) (j.range.mul_mem hb.1 ha.2)⟩ }
  have hc (b : B) : chartCoefficient j b ∈ S := ⟨⟨_, rfl⟩, by simp [hC]⟩
  have hp : chartParameter j ∈ S := ⟨⟨_, rfl⟩, hz⟩
  have hr : chartRoot j ∈ S := ⟨⟨_, rfl⟩, hx⟩
  have hcoeff (p : B[X]) : j (AdjoinRoot.of g p) ∈ S := by
    rw [chart_eval]
    exact eval₂_in_subring S _ _ hc hp p
  rintro _ ⟨a, rfl⟩
  suffices j a ∈ S by exact this.2
  induction a using AdjoinRoot.induction_on with
  | ih f =>
    have he : j (AdjoinRoot.mk g f) =
        f.eval₂ (j.comp (AdjoinRoot.of g)) (chartRoot j) := by
      have heq : (j.comp (AdjoinRoot.mk g)) =
          Polynomial.eval₂RingHom (j.comp (AdjoinRoot.of g)) (chartRoot j) := by
        apply Polynomial.ringHom_ext <;> simp [AdjoinRoot.mk_C, AdjoinRoot.mk_X, chartRoot]
      exact DFunLike.congr_fun heq f
    rw [he]
    exact eval₂_in_subring S _ _ hcoeff hr f

end FieldDerivations

section ConicAlgebra

open TrivSqZeroExt

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K]

def conicForm (a b c d x y z : B) : B := x^2 + y^2 + d*z^2 + a*x*y + b*x*z + c*y*z

def conicGradient (a b c d x y z : B) : Fin 3 → B :=
  ![2*x+a*y+b*z, 2*y+a*x+c*z, 2*d*z+b*x+c*y]

def conicPoly (a b c d e : B) : B[X][X] :=
  Polynomial.X^2 + Polynomial.C (Polynomial.C a + Polynomial.C b * Polynomial.X) * Polynomial.X +
    Polynomial.C (Polynomial.C e + Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X^2)

theorem conicPoly_monic (a b c d e : B) : (conicPoly a b c d e).Monic := by
  have h : (Polynomial.C (Polynomial.C a + Polynomial.C b * Polynomial.X) * Polynomial.X +
      Polynomial.C (Polynomial.C e + Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X^2)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le
      (by simpa only [pow_one] using natDegree_C_mul_X_pow_le (Polynomial.C a + Polynomial.C b * Polynomial.X) 1)
      (by rw [natDegree_C]; decide))
  rw [conicPoly, add_assoc]
  apply (monic_X_pow 2).add_of_left
  rw [degree_X_pow]
  exact lt_of_le_of_lt (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr h)) (by decide)

theorem conicPoly_degree (a b c d e : B) : (conicPoly a b c d e).natDegree = 2 := by
  have h : (Polynomial.C (Polynomial.C a + Polynomial.C b * Polynomial.X) * Polynomial.X +
      Polynomial.C (Polynomial.C e + Polynomial.C c * Polynomial.X + Polynomial.C d * Polynomial.X^2)).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le
      (by simpa only [pow_one] using natDegree_C_mul_X_pow_le (Polynomial.C a + Polynomial.C b * Polynomial.X) 1)
      (by rw [natDegree_C]; decide))
  rw [conicPoly, add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

theorem conicPoly_eval {T : Type*} [CommRing T] (i : B →+* T) (a b c d e : B) (x z : T) :
    (conicPoly a b c d e).eval₂ (Polynomial.eval₂RingHom i z) x =
      x^2 + (i a + i b*z)*x + i e + i c*z + i d*z^2 := by
  simp [conicPoly, conicForm, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  ring

variable {a b c d e : B} (j : AdjoinRoot (conicPoly a b c d e) →+* K)

theorem conicChart_relation :
    chartRoot j ^ 2 + (chartCoefficient j a + chartCoefficient j b * chartParameter j) *
      chartRoot j + chartCoefficient j e + chartCoefficient j c * chartParameter j +
      chartCoefficient j d * chartParameter j ^ 2 = 0 := by
  rw [← conicPoly_eval]
  have h : j.comp (AdjoinRoot.mk _) =
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (chartCoefficient j) (chartParameter j)) (chartRoot j) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa only [RingHom.comp_apply, AdjoinRoot.mk_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] using chart_eval j p
    · simp [chartRoot, AdjoinRoot.mk_X]
  exact (DFunLike.congr_fun h (conicPoly a b c d e)).symm.trans (by simp)

theorem derivation_conicRelation (D : Derivation ℤ K K)
    (hC : ∀ b, D (chartCoefficient j b) = 0) :
    (2*chartRoot j+chartCoefficient j a+chartCoefficient j b*chartParameter j) * D (chartRoot j) +
    (2*chartCoefficient j d*chartParameter j+chartCoefficient j b*chartRoot j+chartCoefficient j c) *
      D (chartParameter j) = 0 := by
  have h := congrArg D (conicChart_relation j)
  simp only [map_add, map_zero, D.leibniz, smul_eq_mul, D.map_one_eq_zero,
    pow_two, hC] at h
  linear_combination h



theorem conicChart_derivation (hfraction : @IsFractionRing (AdjoinRoot (conicPoly a b c d e)) _ K _ j.toAlgebra) :
    ∃ D : Derivation ℤ K K, (∀ t, D (chartCoefficient j t) = 0) ∧
      D (chartParameter j) =
        2*chartRoot j+chartCoefficient j a+chartCoefficient j b*chartParameter j ∧
      D (chartRoot j) =
        -(2*chartCoefficient j d*chartParameter j+chartCoefficient j b*chartRoot j+chartCoefficient j c) := by
  apply mkChartDerivation j hfraction
  rw [dualChartCoeff, conicPoly_eval]
  apply TrivSqZeroExt.ext
  · simpa [fst_add, fst_mul, fst_pow] using conicChart_relation j
  · simp only [pow_two, fst_mul, fst_add, fst_inl, fst_one, sqPair_fst, snd_add,
      snd_mul, snd_inl, snd_one, sqPair_snd, RingHom.comp_apply, inlHom_apply, op_smul_eq_smul, smul_eq_mul, snd_zero]
    ring

theorem chart_zero_of_int_localization (i : B →+* K)
    (h : ∀ b : B, ∃ n : ℕ, ∃ k : ℤ, b * (11 : B)^n = k)
    (hu : IsUnit (11 : B)) (D : Derivation ℤ K K) (t : B) : D (i t) = 0 := by
  obtain ⟨n,k,hk⟩ := h t
  have he := congrArg (fun b : B ↦ D (i b)) hk
  simp only [map_mul, map_pow, map_ofNat, map_intCast, D.leibniz, smul_eq_mul,
    Derivation.map_intCast, Derivation.map_natCast, Nat.cast_pow, Nat.cast_ofNat,
    mul_zero, zero_add] at he
  have hd : D ((11 : K)^n) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.map_natCast ((11 : ℕ)^n)
  rw [hd, mul_zero, zero_add] at he
  have hn := ((hu.map i).pow n).ne_zero
  rw [map_ofNat] at hn
  exact (mul_eq_zero.mp he).resolve_left hn

end ConicAlgebra

section RegularConicDerivations

open Matrix
open scoped Matrix

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K] [CharZero K]
variable {a b c d : B}
variable (j : AdjoinRoot (conicPoly a b c d 1) →+* K)
variable (k : AdjoinRoot (conicPoly b a c 1 d) →+* K)

private abbrev cBase := chartCoefficient j
private abbrev cX := chartRoot j
private abbrev cZ := chartParameter j
private abbrev cDx := 2*cX j + cBase j a + cBase j b*cZ j
private abbrev cDy := 2 + cBase j a*cX j + cBase j c*cZ j
private abbrev cDz := 2*cBase j d*cZ j + cBase j b*cX j + cBase j c

def conicLinearForm (v : Fin 3 → B) : K :=
  cBase j (v 0)*cX j + cBase j (v 1) + cBase j (v 2)*cZ j

def conicHessian (a b c d : B) : Matrix (Fin 3) (Fin 3) B :=
  !![2, a, b; a, 2, c; b, c, 2*d]

theorem conicEuler :
    cX j * cDx j + cDy j + cZ j * cDz j = 0 := by
  have h := conicChart_relation j
  rw [map_one] at h
  linear_combination 2*h

theorem conicDx_ne_zero (hj : Function.Injective j) : cDx j ≠ 0 := by
  intro h
  have h' := quadratic_independence (conicPoly_monic a b c d 1) (conicPoly_degree a b c d 1) j
    hj (Polynomial.C a + Polynomial.C b * Polynomial.X) (Polynomial.C (1+1)) (by
      simp only [eval₂_add, eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one, map_add, map_one]
      unfold cDx at h
      linear_combination h)
  have hh : (2 : B) = 0 := by simpa [one_add_one_eq_two] using congrArg (fun p : B[X] ↦ p.coeff 0) h'.2
  have hn : (2 : K) ≠ 0 := by norm_num
  have he := congrArg (cBase j) hh
  rw [map_ofNat, map_zero] at he
  exact hn he

theorem conicLinearForm_injective (hj : Function.Injective j) :
    Function.Injective (conicLinearForm j) := by
  intro v w h
  have he : conicLinearForm j (v-w) = 0 := by
    simp only [conicLinearForm, Pi.sub_apply, map_sub]
    unfold conicLinearForm at h
    linear_combination h
  have hh := quadratic_independence (conicPoly_monic a b c d 1) (conicPoly_degree a b c d 1) j
    hj (Polynomial.C (v 1 - w 1) + Polynomial.C (v 2 - w 2)*Polynomial.X)
    (Polynomial.C (v 0 - w 0)) (by
      simp only [eval₂_add, eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
      unfold conicLinearForm at he
      linear_combination he)
  have h0 := congrArg (fun p : B[X] ↦ p.coeff 0) hh.2
  have h1 := congrArg (fun p : B[X] ↦ p.coeff 0) hh.1
  have h2 := congrArg (fun p : B[X] ↦ p.coeff 1) hh.1
  simp [coeff_C_mul_X] at h0 h1 h2
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2

theorem conicBracket (δ : Derivation ℤ K K)
    (hc : ∀ t : B, δ (cBase j t) = 0)
    (hδz : δ (cZ j) = cDx j) (hδx : δ (cX j) = -cDz j)
    (v w : Fin 3 → B) :
    ⁅conicLinearForm j v • δ, conicLinearForm j w • δ⁆ =
      conicLinearForm j (conicHessian a b c d *ᵥ (v ⨯₃ w)) • δ := by
  have hδ (v : Fin 3 → B) :
      δ (conicLinearForm j v) = -(cBase j (v 0)*cDz j) + cBase j (v 2)*cDx j := by
    simp only [conicLinearForm, map_add, δ.leibniz, hc, smul_eq_mul, mul_zero, add_zero, hδz, hδx]
    ring
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, δ.leibniz, hδ]
  simp [conicLinearForm, conicHessian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    cross_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, map_ofNat]
  linear_combination
    (cBase j (v 0)*cBase j (w 2) - cBase j (v 2)*cBase j (w 0)) *
      δ t * conicEuler j

variable (hz : cZ j ≠ 0)
variable (hbase : chartCoefficient k = cBase j)
variable (hr : chartRoot k = cX j / cZ j) (hw : chartParameter k = (cZ j)⁻¹)

include hz hbase hr hw in
theorem conicDerivation_preserves (δ : Derivation ℤ K K) (hc : ∀ t : B, δ (cBase j t) = 0)
    (hδz : δ (cZ j) = cDx j) (hδx : δ (cX j) = -cDz j) (v : Fin 3 → B) :
    Set.MapsTo (conicLinearForm j v • δ) j.range j.range ∧
    Set.MapsTo (conicLinearForm j v • δ) k.range k.range := by
  let S := j.range
  let T := k.range
  have jC (v : B) : cBase j v ∈ S := ⟨_, rfl⟩
  have jX : cX j ∈ S := ⟨_, rfl⟩
  have jZ : cZ j ∈ S := ⟨_, rfl⟩
  have jL : conicLinearForm j v ∈ S :=
    S.add_mem (S.add_mem (S.mul_mem (jC _) jX) (jC _)) (S.mul_mem (jC _) jZ)
  have kC (v : B) : cBase j v ∈ T := hbase ▸ ⟨_, rfl⟩
  have kR : chartRoot k ∈ T := ⟨_, rfl⟩
  have kW : chartParameter k ∈ T := ⟨_, rfl⟩
  have kL : cBase j (v 0)*chartRoot k + cBase j (v 1)*chartParameter k + cBase j (v 2) ∈ T :=
    T.add_mem (T.add_mem (T.mul_mem (kC _) kR) (T.mul_mem (kC _) kW)) (kC _)
  constructor
  · apply derivation_preserves_chart j
    · intro b
      simp [hc]
    · rw [Derivation.smul_apply, smul_eq_mul, hδz]
      exact S.mul_mem jL (S.add_mem (S.add_mem (S.mul_mem (by simpa only [one_add_one_eq_two] using S.add_mem S.one_mem S.one_mem) jX) (jC _)) (S.mul_mem (jC _) jZ))
    · rw [Derivation.smul_apply, smul_eq_mul, hδx]
      exact S.mul_mem jL (S.neg_mem (S.add_mem
        (S.add_mem (S.mul_mem (S.mul_mem (by simpa only [one_add_one_eq_two] using S.add_mem S.one_mem S.one_mem) (jC _)) jZ) (S.mul_mem (jC _) jX)) (jC _)))
  · apply derivation_preserves_chart k
    · intro b
      rw [hbase]
      simp [hc]
    · have he : (conicLinearForm j v • δ) (chartParameter k) =
          -((cBase j (v 0)*chartRoot k + cBase j (v 1)*chartParameter k + cBase j (v 2)) *
          (2*chartRoot k + cBase j b + cBase j a*chartParameter k)) := by
        rw [hw, hr, Derivation.smul_apply, smul_eq_mul, derivation_inv δ hz, hδz]
        unfold conicLinearForm
        field_simp
        ring
      rw [he]
      exact T.neg_mem (T.mul_mem kL (T.add_mem (T.add_mem (T.mul_mem (by simpa only [one_add_one_eq_two] using T.add_mem T.one_mem T.one_mem) kR)
        (kC _)) (T.mul_mem (kC _) kW)))
    · have he : (conicLinearForm j v • δ) (chartRoot k) =
          (cBase j (v 0)*chartRoot k + cBase j (v 1)*chartParameter k + cBase j (v 2)) *
          (2*chartParameter k + cBase j a*chartRoot k + cBase j c) := by
        rw [hw, hr, Derivation.smul_apply, smul_eq_mul, derivation_div δ _ hz, hδz, hδx]
        unfold conicLinearForm
        field_simp
        linear_combination -(cBase j (v 0)*cX j + cBase j (v 1) + cBase j (v 2)*cZ j) * (conicEuler j)
      rw [he]
      exact T.mul_mem kL (T.add_mem (T.add_mem (T.mul_mem (by simpa only [one_add_one_eq_two] using T.add_mem T.one_mem T.one_mem) kW)
        (T.mul_mem (kC _) kR)) (kC _))

end RegularConicDerivations

section ConicDerivationSurjectivity

variable {B K : Type*} [CommRing B] [IsDomain B] [Field K] [CharZero K]
variable {a b c d : B}
variable (j : AdjoinRoot (conicPoly a b c d 1) →+* K)
variable (k : AdjoinRoot (conicPoly b a c 1 d) →+* K)
variable (hj : Function.Injective j)
variable (hz : cZ j ≠ 0)
variable (hbase : chartCoefficient k = cBase j)
variable (hr : chartRoot k = cX j / cZ j) (hw : chartParameter k = (cZ j)⁻¹)

private theorem chartSyzygy (S : Subring K) {α β r s : K}
    (hb : ∃ u ∈ S, ∃ v ∈ S, u*α + v*β = 1)
    (hr : r ∈ S) (hs : s ∈ S) (h : α*r+β*s = 0) :
    ∃ t ∈ S, s = t*α ∧ r = -t*β := by
  obtain ⟨u,hu,v,hv,huv⟩ := hb
  refine ⟨u*s-v*r, S.sub_mem (S.mul_mem hu hs) (S.mul_mem hv hr), ?_, ?_⟩
  · linear_combination -s*huv + v*h
  · linear_combination -r*huv + u*h

include hj hz hbase hr hw in
theorem conicDerivation_surjective
    (hfrac : @IsFractionRing (AdjoinRoot (conicPoly a b c d 1)) _ K _ j.toAlgebra)
    (δ : Derivation ℤ K K) (hδC : ∀ t : B, δ (cBase j t) = 0)
    (hδz : δ (cZ j) = cDx j) (hδx : δ (cX j) = -cDz j)
    (hY : ∃ u ∈ j.range, ∃ v ∈ j.range, u*cDx j + v*cDz j = 1)
    (hZ : ∃ u ∈ k.range, ∃ v ∈ k.range,
      u*(2*chartRoot k+cBase j b+cBase j a*chartParameter k) +
        v*(2*chartParameter k+cBase j a*chartRoot k+cBase j c) = 1)
    (D : Derivation ℤ K K) (hDC : ∀ t : B, D (cBase j t) = 0)
    (hDY : Set.MapsTo D j.range j.range) (hDZ : Set.MapsTo D k.range k.range) :
    ∃ v : Fin 3 → B, D = conicLinearForm j v • δ := by
  obtain ⟨t,ht,htz,htx⟩ := chartSyzygy j.range hY
    (hDY ⟨_,rfl⟩ : D (cX j) ∈ j.range) (hDY ⟨_,rfl⟩ : D (cZ j) ∈ j.range)
    (derivation_conicRelation j D hDC)
  have hDk (a : B) : D (chartCoefficient k a) = 0 := by rw [hbase, hDC]
  have hrel := derivation_conicRelation k D hDk
  rw [hbase, map_one] at hrel
  have hrel' :
    (2*chartRoot k+cBase j b+cBase j a*chartParameter k)*D (chartRoot k) +
      (2*chartParameter k+cBase j a*chartRoot k+cBase j c)*D (chartParameter k) = 0 := by
    linear_combination hrel
  obtain ⟨s,hs,hsw,hsr⟩ := chartSyzygy k.range hZ
    (hDZ ⟨_,rfl⟩ : D (chartRoot k) ∈ k.range) (hDZ ⟨_,rfl⟩ : D (chartParameter k) ∈ k.range) hrel'
  have hst : t = -(cZ j*s) := by
    rw [hw, hr, derivation_inv D hz, htz] at hsw
    apply mul_right_cancel₀ (conicDx_ne_zero j hj)
    have he : 2 * (cX j / cZ j) + cBase j b + cBase j a * (cZ j)⁻¹ = cDx j / cZ j := by
      field_simp [hz]
      ring
    rw [he] at hsw
    field_simp [hz] at hsw ⊢
    linear_combination -hsw
  obtain ⟨t₀,rfl⟩ := ht
  obtain ⟨s₀,rfl⟩ := hs
  obtain ⟨p,q,hpq⟩ := quadratic_expansion (conicPoly_monic a b c d 1)
    (conicPoly_degree a b c d 1) j t₀
  obtain ⟨r,w,hrw⟩ := quadratic_expansion (conicPoly_monic b a c 1 d)
    (conicPoly_degree b a c 1 d) k (-s₀)
  rw [hbase, hr, hw, map_neg] at hrw
  let z : Kˣ := Units.mk0 (cZ j) hz
  have he := two_chart_linear (cBase j) z (cX j)
    (quadratic_independence (conicPoly_monic a b c d 1) (conicPoly_degree a b c d 1) j hj)
    (a := p) (b := q) (c := r) (d := w) (by
      change Polynomial.eval₂ (cBase j) (cZ j) p + cX j * Polynomial.eval₂ (cBase j) (cZ j) q =
        cZ j * (Polynomial.eval₂ (cBase j) (cZ j)⁻¹ r +
          (cX j * (cZ j)⁻¹) * Polynomial.eval₂ (cBase j) (cZ j)⁻¹ w)
      rw [← hpq, hst]
      rw [div_eq_mul_inv] at hrw
      rw [← hrw]
      ring)
  obtain ⟨v,hv⟩ := he
  have hv' : j t₀ = conicLinearForm j v := hpq.trans hv
  refine ⟨v, derivation_agree j hfrac _ _ ?_ ?_ ?_⟩
  · intro b
    simp [hDC, hδC]
  · rw [Derivation.smul_apply, smul_eq_mul, hδz, htz, hv']
  · rw [Derivation.smul_apply, smul_eq_mul, hδx, htx, hv']
    ring

end ConicDerivationSurjectivity

end

end ConicAlgebraAux

open AlgebraicGeometry CategoryTheory MvPolynomial DirectSum
open OMA.S_mo_340031

universe u

private abbrev R := Localization.Away (11 : ℤ)

local instance : CharZero R :=
  charZero_of_injective_algebraMap
    (IsLocalization.injective R (M := Submonoid.powers (11 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num)))

private def q₁ {A : Type*} [CommRing A] (x y z : A) : A :=
  x ^ 2 + y ^ 2 + y * z + 3 * z ^ 2

private def q₂ {A : Type*} [CommRing A] (x y z : A) : A :=
  x ^ 2 + y ^ 2 + 4 * z ^ 2 + x * y + x * z

private theorem q₁_identity {A : Type*} [CommRing A] (x y z : A) :
    4 * q₁ x y z = (2 * x) ^ 2 + (2 * y + z) ^ 2 + 11 * z ^ 2 := by
  unfold q₁
  ring

private theorem q₁_change (x y z : ℚ) :
    q₁ (x + (y + z) / 2) (2 * z) ((y - z) / 2) = q₂ x y z := by
  unfold q₁ q₂
  ring


private theorem squares_mod_eleven :
    ∀ a b : ZMod 11, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

private theorem dvd_of_dvd_sq (a : ℤ) (h : (11 : ℤ) ∣ a ^ 2) : (11 : ℤ) ∣ a := by
  apply Prime.dvd_of_dvd_pow _ h
  exact Int.prime_iff_natAbs_prime.mpr (by decide)

private theorem q₁_dvd (x y z : ℤ) (h : (11 : ℤ)^2 ∣ q₁ x y z) :
    (11 : ℤ) ∣ x ∧ (11 : ℤ) ∣ y ∧ (11 : ℤ) ∣ z := by
  obtain ⟨k, hk⟩ := h
  have he := q₁_identity x y z
  rw [hk] at he
  have hzmod := congrArg (fun t : ℤ ↦ (t : ZMod 11)) he
  push_cast at hzmod
  rw [show (11 : ZMod 11) = 0 by decide, show (121 : ZMod 11) = 0 by decide] at hzmod
  simp only [zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero, mul_zero] at hzmod
  have hxy := squares_mod_eleven _ _ hzmod.symm
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * x) 11).mp (by push_cast; exact hxy.1)
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * y + z) 11).mp (by push_cast; exact hxy.2)
  change 2 * x = (11 : ℤ) * a at ha
  change 2 * y + z = (11 : ℤ) * b at hb
  rw [ha, hb] at he
  have hz : (11 : ℤ) ∣ z := dvd_of_dvd_sq z ⟨4*k-a^2-b^2, by
    apply mul_left_cancel₀ (a := (11 : ℤ)) (by norm_num)
    linear_combination -he⟩
  obtain ⟨c, hc⟩ := hz
  have hx : (11 : ℤ) ∣ x := ⟨6*a-x, by linarith only [ha]⟩
  have hy : (11 : ℤ) ∣ y := ⟨6*(b-c)-y, by linarith only [hb,hc]⟩
  exact ⟨hx, hy, c, hc⟩

private theorem q₁_eq_one_int (x y z : ℤ) (h : q₁ x y z = 1) :
    (x = 1 ∧ y = 0 ∧ z = 0) ∨ (x = -1 ∧ y = 0 ∧ z = 0) ∨
    (x = 0 ∧ y = 1 ∧ z = 0) ∨ (x = 0 ∧ y = -1 ∧ z = 0) := by
  have he := q₁_identity x y z
  rw [h] at he
  have hz : z = 0 := by
    by_contra hz
    have hz' : 1 ≤ z^2 := by
      rcases lt_or_gt_of_ne hz with hneg | hpos
      · have : z ≤ -1 := by omega
        nlinarith only [sq_nonneg (z + 1), this]
      · have : 1 ≤ z := by omega
        nlinarith only [sq_nonneg (z - 1), this]
    nlinarith only [he, hz', sq_nonneg (2*x), sq_nonneg (2*y+z)]
  subst z
  simp only [q₁, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra hi <;> push_neg at hi
    · have hh : x ≤ -2 := by omega
      nlinarith only [h, sq_nonneg y, sq_nonneg (x+2), hh]
    · have hh : 2 ≤ x := by omega
      nlinarith only [h, sq_nonneg y, sq_nonneg (x-2), hh]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra hi <;> push_neg at hi
    · have hh : y ≤ -2 := by omega
      nlinarith only [h, sq_nonneg x, sq_nonneg (y+2), hh]
    · have hh : 2 ≤ y := by omega
      nlinarith only [h, sq_nonneg x, sq_nonneg (y-2), hh]
  obtain ⟨hxlow, hxhigh⟩ := hx
  obtain ⟨hylow, hyhigh⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at h <;> norm_num

private theorem q₁_scale {A : Type*} [CommRing A] (d x y z : A) :
    q₁ (d*x) (d*y) (d*z) = d^2 * q₁ x y z := by
  unfold q₁
  ring

private theorem q₁_power_descend (k : ℕ) (x y z : ℤ)
    (h : q₁ x y z = (11 : ℤ) ^ (2*k)) :
    ∃ a b c : ℤ, x = 11^k*a ∧ y = 11^k*b ∧ z = 11^k*c ∧ q₁ a b c = 1 := by
  induction k generalizing x y z with
  | zero =>
    exact ⟨x,y,z,by simp,by simp,by simp,by simpa using h⟩
  | succ k ih =>
    have hpow : (11 : ℤ) ^ (2*(k+1)) = 11^2 * 11^(2*k) := by
      rw [Nat.mul_succ, pow_add, mul_comm]
    rw [hpow] at h
    obtain ⟨⟨x', hx⟩, ⟨y', hy⟩, ⟨z', hz⟩⟩ :=
      q₁_dvd x y z (h ▸ dvd_mul_right _ _)
    have h' : q₁ x' y' z' = 11^(2*k) := by
      rw [hx,hy,hz,q₁_scale] at h
      exact mul_left_cancel₀ (by norm_num) h
    obtain ⟨a,b,c,ha,hb,hc,hq⟩ := ih x' y' z' h'
    refine ⟨a,b,c,?_,?_,?_,hq⟩
    · rw [hx,ha,pow_succ',mul_assoc]
    · rw [hy,hb,pow_succ',mul_assoc]
    · rw [hz,hc,pow_succ',mul_assoc]

private theorem clear_denominator (r : R) : ∃ n : ℕ, ∃ a : ℤ, r*(11:R)^n = a := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (11 : ℤ) r
  exact ⟨n,a,by simpa using ha⟩

private theorem extend_denominator (r : R) (n k : ℕ) (a : ℤ)
    (h : r * (11:R)^n = a) : r*(11:R)^(n+k) = (a * 11^k : ℤ) := by
  rw [pow_add, ← mul_assoc, h]
  push_cast
  norm_num

private theorem q₁_integral (x y z : R) (h : q₁ x y z = 1) :
    ∃ a b c : ℤ, x = a ∧ y = b ∧ z = c ∧ q₁ a b c = 1 := by
  obtain ⟨i,a,ha⟩ := clear_denominator x
  obtain ⟨j,b,hb⟩ := clear_denominator y
  obtain ⟨k,c,hc⟩ := clear_denominator z
  let n := i+j+k
  let d := (11 : R)^n
  have hx : x*d = (a*11^(j+k) : ℤ) := by
    simpa only [d,n,Nat.add_assoc] using extend_denominator x i (j+k) a ha
  have hy : y*d = (b*11^(i+k) : ℤ) := by
    simpa only [d,n,Nat.add_assoc,Nat.add_left_comm] using extend_denominator y j (i+k) b hb
  have hz : z*d = (c*11^(i+j) : ℤ) := by
    simpa only [d,n,Nat.add_comm k (i+j)] using extend_denominator z k (i+j) c hc
  have he := q₁_scale d x y z
  rw [h,mul_one,mul_comm d x,mul_comm d y,mul_comm d z,hx,hy,hz] at he
  have he' : q₁ (a*11^(j+k)) (b*11^(i+k)) (c*11^(i+j)) = (11 : ℤ)^(2*n) := by
    apply (Int.cast_injective (α := R))
    simpa [q₁,d,pow_mul,Nat.mul_comm 2 n] using he
  obtain ⟨a',b',c',ha',hb',hc',he'⟩ := q₁_power_descend n _ _ _ he'
  have hu : IsUnit d := by
    simpa [d] using (IsLocalization.Away.algebraMap_isUnit (S := R) (11 : ℤ)).pow n
  refine ⟨a',b',c',hu.mul_right_cancel ?_,hu.mul_right_cancel ?_,hu.mul_right_cancel ?_,he'⟩
  · rw [hx,ha']
    push_cast
    exact mul_comm _ _
  · rw [hy,hb']
    push_cast
    exact mul_comm _ _
  · rw [hz,hc']
    push_cast
    exact mul_comm _ _

private def form₁ {A : Type*} [CommRing A] (v : Fin 3 → A) : A := q₁ (v 0) (v 1) (v 2)
private def form₂ {A : Type*} [CommRing A] (v : Fin 3 → A) : A := q₂ (v 0) (v 1) (v 2)

open Matrix

private def hessian₁ (A : Type*) [CommRing A] : Matrix (Fin 3) (Fin 3) A :=
  !![2, 0, 0; 0, 2, 1; 0, 1, 6]

private def hessian₂ (A : Type*) [CommRing A] : Matrix (Fin 3) (Fin 3) A :=
  !![2, 1, 1; 1, 2, 0; 1, 0, 8]

private theorem hessian_similar {A : Type*} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A)
    (m : A) (h : ∀ v, form₁ (M *ᵥ v) = m * form₂ v) :
    Mᵀ * hessian₁ A * M = m • hessian₂ A := by
  classical
  ext i j
  let e (k : Fin 3) : Fin 3 → A := Pi.single k 1
  have hi := h (e i)
  have hj := h (e j)
  have hij := h (e i + e j)
  fin_cases i <;> fin_cases j <;>
    simp [e, form₁, form₂, q₁, q₂, hessian₁, hessian₂, Pi.single_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hi hj hij ⊢ <;>
    linear_combination hij - hi - hj

private theorem hessian₁_det {A : Type*} [CommRing A] : (hessian₁ A).det = 22 := by
  rw [Matrix.det_fin_three]
  norm_num [hessian₁, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem hessian₂_det {A : Type*} [CommRing A] : (hessian₂ A).det = 22 := by
  rw [Matrix.det_fin_three]
  norm_num [hessian₂, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem similarity_determinant (M : Matrix (Fin 3) (Fin 3) R)
    (m : R) (h : ∀ v, form₁ (M *ᵥ v) = m * form₂ v) : M.det ^ 2 = m ^ 3 := by
  have hdet := congrArg Matrix.det (hessian_similar M m h)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hessian₁_det, hessian₂_det,
    Fintype.card_fin] at hdet
  apply mul_right_cancel₀ (show (22 : R) ≠ 0 by norm_num)
  linear_combination hdet

private def fourVectors : Fin 4 → (Fin 3 → R) :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0]]

private theorem mem_fourVectors (v : Fin 3 → R) (h : form₁ v = 1) :
    ∃ i, fourVectors i = v := by
  obtain ⟨a,b,c,ha,hb,hc,hq⟩ := q₁_integral (v 0) (v 1) (v 2) h
  rcases q₁_eq_one_int a b c hq with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  case' inl => refine ⟨0, ?_⟩
  case' inr.inl => refine ⟨1, ?_⟩
  case' inr.inr.inl => refine ⟨2, ?_⟩
  case' inr.inr.inr => refine ⟨3, ?_⟩
  all_goals
    funext i
    fin_cases i <;> simp [fourVectors, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, ha, hb, hc]

private def sixVectors : Fin 6 → (Fin 3 → R) :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![1, -1, 0], ![-1, 1, 0]]

private theorem sixVectors_norm (i : Fin 6) : form₂ (sixVectors i) = 1 := by
  fin_cases i <;> norm_num [sixVectors, form₂, q₂, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem sixVectors_inj : Function.Injective sixVectors := by
  intro i j h
  have h₀ := congrFun h (0 : Fin 3)
  have h₁ := congrFun h (1 : Fin 3)
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | norm_num [sixVectors] at h₀ <;> contradiction
    | norm_num [sixVectors] at h₁ <;> contradiction

private theorem no_isometry : ¬ ∃ e : (Fin 3 → R) ↪ (Fin 3 → R),
    ∀ v, form₁ (e v) = form₂ v := by
  rintro ⟨e, he⟩
  have h : ∀ i, ∃ j, fourVectors j = e (sixVectors i) := fun i ↦
    mem_fourVectors _ ((he _).trans (sixVectors_norm i))
  choose f hf using h
  have fi : Function.Injective f := by
    intro i j hij
    apply sixVectors_inj
    apply e.injective
    rw [← hf i, ← hf j, hij]
  have := Fintype.card_le_of_injective f fi
  simp at this

private theorem no_similarity : ¬ ∃ (M : Matrix.GeneralLinearGroup (Fin 3) R) (m : Rˣ),
    ∀ v, form₁ (M.val *ᵥ v) = (m : R) * form₂ v := by
  rintro ⟨M,m,h⟩
  let d := Matrix.GeneralLinearGroup.det M
  have hdet : (d : R)^2 = (m : R)^3 := similarity_determinant _ _ h
  let s : Rˣ := m * d⁻¹
  have hs : (s : R)^2 * (m : R) = 1 := by
    change ((m : R) * (↑d⁻¹ : R))^2 * (m : R) = 1
    calc
      _ = (↑d⁻¹ : R)^2 * (m : R)^3 := by ring
      _ = ((↑d⁻¹ : R) * (d : R))^2 := by rw [← hdet, mul_pow]
      _ = 1 := by simp
  apply no_isometry
  refine ⟨⟨fun v ↦ (s : R) • (M.val *ᵥ v), ?_⟩, ?_⟩
  · intro v w hvw
    have hh := congrArg (fun v : Fin 3 → R ↦ (↑M⁻¹ : Matrix (Fin 3) (Fin 3) R) *ᵥ v)
      (s.isUnit.smul_left_cancel.mp hvw)
    simpa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul] using hh
  · intro v
    change q₁ ((s : R) * (M.val *ᵥ v) 0) ((s : R) * (M.val *ᵥ v) 1)
      ((s : R) * (M.val *ᵥ v) 2) = form₂ v
    rw [q₁_scale, ← form₁, h, ← mul_assoc, hs, one_mul]

private abbrev projectiveGrading :=
  MvPolynomial.homogeneousSubmodule (Fin 3) (BaseRing.{u} 11)

noncomputable local instance : GradedAlgebra (projectiveGrading.{u}) :=
  MvPolynomial.gradedAlgebra

private noncomputable abbrev ambient : Scheme.{u} := projectiveSpace (BaseRing.{u} 11) 2

private noncomputable def conicIdeal
    (q : MvPolynomial (Fin 3) (BaseRing.{u} 11)) : ambient.{u}.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨ProjectiveSpectrum.zeroLocus projectiveGrading {q},
      ProjectiveSpectrum.isClosed_zeroLocus projectiveGrading {q}⟩

private noncomputable def conic (q : MvPolynomial (Fin 3) (BaseRing.{u} 11)) : Scheme.{u} :=
  (conicIdeal q).subscheme

private noncomputable def projection (q : MvPolynomial (Fin 3) (BaseRing.{u} 11)) :
    conic q ⟶ Spec (BaseRing.{u} 11) :=
  (conicIdeal q).subschemeι ≫ projectiveSpaceProjection (BaseRing.{u} 11) 2

private theorem subscheme_closed {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsClosedImmersion I.subschemeι := inferInstance

private theorem conic_projective (q : MvPolynomial (Fin 3) (BaseRing.{u} 11)) :
    ProjectiveOverAffine (projection q) := by
  exact ⟨2, (conicIdeal q).subschemeι, subscheme_closed (conicIdeal q), rfl⟩

private noncomputable abbrev equation₁ : MvPolynomial (Fin 3) (BaseRing.{u} 11) :=
  q₁ (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

private noncomputable abbrev equation₂ : MvPolynomial (Fin 3) (BaseRing.{u} 11) :=
  q₂ (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

private theorem affine_base_unique {n : ℕ} {X : Scheme.{u}}
    (f g : X ⟶ Spec (BaseRing.{u} n)) : f = g := by
  apply AlgebraicGeometry.ext_to_Spec
  apply CommRingCat.hom_ext
  let e : Localization.Away (n : ℤ) ≃+* ULift.{u} (Localization.Away (n : ℤ)) :=
    ULift.ringEquiv.symm
  have h (a b : ULift.{u} (Localization.Away (n : ℤ)) →+* Γ(X, ⊤)) : a = b := by
    have hc : a.comp e.toRingHom = b.comp e.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (n : ℤ))
      ext z
      simp
    ext x
    exact DFunLike.congr_fun hc (e.symm x) |>.trans (by simp)
  exact h _ _

private theorem reducedVanishingSubscheme {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro i
  let U : X.affineOpens := i
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

private theorem integralVanishingSubscheme {X : Scheme.{u}} (Z : TopologicalSpace.Closeds X)
    (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨?_, reducedVanishingSubscheme Z⟩
  change IrreducibleSpace (I.support : Set X)
  rw [← isIrreducible_iff_irreducibleSpace]
  simpa only [I, Scheme.IdealSheafData.coe_support_vanishingIdeal] using hZ

private theorem functionFieldOfClosure {X : Scheme.{u}} {x : X}
    {Z : TopologicalSpace.Closeds X}
    (hx : IsGenericPoint x (Z : Set X)) :
    letI := integralVanishingSubscheme Z hx.isIrreducible
    Nonempty ((Scheme.IdealSheafData.vanishingIdeal Z).subscheme.functionField ≃+* X.residueField x) := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let Y := I.subscheme
  letI : IsIntegral Y := integralVanishingSubscheme Z hx.isIrreducible
  let y : Y := ⟨x, by
    change x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx.mem⟩
  have hy : IsGenericPoint y (Set.univ : Set Y) := by
    rw [isGenericPoint_def, I.subschemeι.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    change Subtype.val ⁻¹' closure {x} = Set.univ
    rw [hx.def]
    apply Set.eq_univ_of_forall
    intro t
    have ht : t.val ∈ I.support := t.property
    change t.val ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) at ht
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at ht
  have hg : genericPoint Y = y := (genericPoint_spec Y).eq hy
  let i := I.subschemeι
  have hi : i (genericPoint Y) = x := by rw [hg]; rfl
  let f : X.presheaf.stalk x →+* Y.functionField :=
    ((X.presheaf.stalkCongr (.of_eq hi.symm)).hom ≫ i.stalkMap (genericPoint Y)).hom
  haveI : IsLocalHom f := by dsimp [f]; infer_instance
  have hf : Function.Surjective f := by
    apply (i.stalkMap_surjective (genericPoint Y)).comp
    exact (X.presheaf.stalkCongr (.of_eq hi.symm)).commRingCatIsoToRingEquiv.surjective
  let l := IsLocalRing.ResidueField.lift f
  have hl : Function.Surjective l := by
    intro b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨IsLocalRing.residue _ a, IsLocalRing.ResidueField.lift_residue_apply f a⟩
  exact ⟨(RingEquiv.ofBijective l ⟨l.injective, hl⟩).symm⟩

private theorem zeroLocus_eq_closure_of_span {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (grading : ℕ → Submodule R A) [GradedRing grading] {q : A} (p : ProjectiveSpectrum grading)
    (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) :
    ProjectiveSpectrum.zeroLocus grading {q} = closure {p} := by
  have h : (ProjectiveSpectrum.vanishingIdeal {p} : Set A) = Ideal.span {q} := by
    rw [ProjectiveSpectrum.coe_vanishingIdeal, ← hp]
    ext a
    simp
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, h,
    ProjectiveSpectrum.zeroLocus_span]

private abbrev P (R : Type*) [CommRing R] := MvPolynomial (Fin 3) R
private abbrev gr (R : Type*) [CommRing R] := homogeneousSubmodule (Fin 3) R

noncomputable local instance (R : Type*) [CommRing R] : GradedAlgebra (gr R) :=
  MvPolynomial.gradedAlgebra

private noncomputable def gradedSubstitution {R : Type*} [CommRing R]
    (v : Fin 3 → P R) (hv : ∀ i, (v i).IsHomogeneous 1) : gr R →+*ᵍ gr R where
  toRingHom := MvPolynomial.eval₂Hom MvPolynomial.C v
  map_mem {i p} hp := by
    change (eval₂ C v p).IsHomogeneous i
    have h : p.IsHomogeneous i := hp
    simpa only [one_mul] using h.eval₂ C v (isHomogeneous_C (Fin 3)) hv

@[simp] private theorem gradedSubstitution_X {R : Type*} [CommRing R]
    (v : Fin 3 → P R) (hv : ∀ i, (v i).IsHomogeneous 1) (i : Fin 3) :
    gradedSubstitution v hv (X i) = v i := by
  change eval₂Hom C v (X i) = v i
  exact MvPolynomial.eval₂_X _ _ _

private theorem gradedSubstitution_scale {R : Type*} [CommRing R]
    (c : R) (d : ℕ) (p : P R) (hp : p.IsHomogeneous d) :
    eval₂Hom C (fun i ↦ C c * X i) p = C (c^d) * p := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmd : (∑ i ∈ m.support, m i) = d := by
    simpa [IsHomogeneous, IsWeightedHomogeneous, Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
  rw [eval₂Hom_monomial, MvPolynomial.monomial_eq, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← Finset.prod_pow_eq_pow_sum,
    hmd]
  simp only [Finsupp.prod]
  rw [Finset.prod_pow_eq_pow_sum, hmd]
  ring

private noncomputable def s {R : Type*} [CommRing R] : Fin 3 → P R :=
  ![2 * X 0 + X 1 + X 2, 4 * X 2, X 1 - X 2]

private noncomputable def t {R : Type*} [CommRing R] : Fin 3 → P R :=
  ![2 * X 0 - X 1 - 2 * X 2, X 1 + 4 * X 2, X 1]

private theorem s_homogeneous {R : Type*} [CommRing R] (i : Fin 3) :
    (s (R := R) i).IsHomogeneous 1 := by
  have h (j : Fin 3) := isHomogeneous_X R j
  have h₂ (j : Fin 3) : (2 * X j : P R).IsHomogeneous 1 := by
    simpa only [map_ofNat] using (h j).C_mul (2 : R)
  have h₄ (j : Fin 3) : (4 * X j : P R).IsHomogeneous 1 := by
    simpa only [map_ofNat] using (h j).C_mul (4 : R)
  fin_cases i
  · exact ((h₂ 0).add (h 1)).add (h 2)
  · exact h₄ 2
  · exact (h 1).sub (h 2)

private theorem t_homogeneous {R : Type*} [CommRing R] (i : Fin 3) :
    (t (R := R) i).IsHomogeneous 1 := by
  have h (j : Fin 3) := isHomogeneous_X R j
  have h₂ (j : Fin 3) : (2 * X j : P R).IsHomogeneous 1 := by
    simpa only [map_ofNat] using (h j).C_mul (2 : R)
  have h₄ (j : Fin 3) : (4 * X j : P R).IsHomogeneous 1 := by
    simpa only [map_ofNat] using (h j).C_mul (4 : R)
  fin_cases i
  · exact ((h₂ 0).sub (h 1)).sub (h₂ 2)
  · exact (h 1).add (h₄ 2)
  · exact h 1

private noncomputable abbrev F (R : Type*) [CommRing R] : gr R →+*ᵍ gr R :=
  gradedSubstitution s s_homogeneous

private noncomputable abbrev G (R : Type*) [CommRing R] : gr R →+*ᵍ gr R :=
  gradedSubstitution t t_homogeneous

private theorem fg_homogeneous {R : Type*} [CommRing R] (p : P R) (d : ℕ)
    (hp : p.IsHomogeneous d) : G R (F R p) = C ((4 : R)^d) * p := by
  have h : (G R).toRingHom.comp (F R).toRingHom = eval₂Hom C (fun i ↦ C 4 * X i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom C t (eval₂Hom C s (C r)) = _
      simp
    · intro i
      change G R (F R (X i)) = _
      fin_cases i <;> simp [s, t, map_ofNat] <;> ring
  exact (DFunLike.congr_fun h p).trans (gradedSubstitution_scale 4 d p hp)

private theorem gf_homogeneous {R : Type*} [CommRing R] (p : P R) (d : ℕ)
    (hp : p.IsHomogeneous d) : F R (G R p) = C ((4 : R)^d) * p := by
  have h : (F R).toRingHom.comp (G R).toRingHom = eval₂Hom C (fun i ↦ C 4 * X i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom C s (eval₂Hom C t (C r)) = _
      simp
    · intro i
      change F R (G R (X i)) = _
      fin_cases i <;> simp [s, t, map_ofNat] <;> ring
  exact (DFunLike.congr_fun h p).trans (gradedSubstitution_scale 4 d p hp)

private noncomputable def polynomial₁ {R : Type*} [CommRing R] : P R :=
  X 0 ^ 2 + X 1 ^ 2 + X 1 * X 2 + 3 * X 2 ^ 2

private noncomputable def polynomial₂ {R : Type*} [CommRing R] : P R :=
  X 0 ^ 2 + X 1 ^ 2 + 4 * X 2 ^ 2 + X 0 * X 1 + X 0 * X 2

private theorem F_q₁ {R : Type*} [CommRing R] : F R polynomial₁ = 4 * polynomial₂ := by
  simp [polynomial₁, polynomial₂, s, map_ofNat]
  ring

private theorem G_q₂ {R : Type*} [CommRing R] : G R polynomial₂ = 4 * polynomial₁ := by
  simp [polynomial₁, polynomial₂, t, map_ofNat]
  ring

private theorem homComponent_subst {R : Type*} [CommRing R]
    (f : gr R →+*ᵍ gr R) (d : ℕ) (a : P R) :
    f (homogeneousComponent d a) = homogeneousComponent d (f a) := by
  have h := map_directSumDecompose (gr R) (gr R) f (x := a) (i := d)
  change f (decomposition.decompose' a d : P R) = (decomposition.decompose' (f a) d : P R) at h
  simpa only [decomposition.decompose'_apply] using h

private theorem comap_of_scale {R : Type*} [CommRing R] {c : R}
    {I J : Ideal (P R)} [I.IsPrime] (hI : I.IsHomogeneous (gr R)) (hc : C c ∉ I)
    (f g : gr R →+*ᵍ gr R)
    (hf : I ≤ J.comap f.toRingHom) (hg : J ≤ I.comap g.toRingHom)
    (hgf : ∀ d (p : P R), p.IsHomogeneous d → g (f p) = C (c^d) * p) :
    I = J.comap f.toRingHom := by
  apply le_antisymm hf
  intro x hx
  have h : g (f x) ∈ I := hg hx
  rw [mem_iff_homogeneousComponent_mem hI]
  intro d
  have hd := homogeneousComponent_mem_of_mem hI h d
  rw [← homComponent_subst g, ← homComponent_subst f,
    hgf d _ (homogeneousComponent_mem d x)] at hd
  exact (Ideal.IsPrime.mem_or_mem inferInstance hd).resolve_left fun hh ↦
    hc (Ideal.IsPrime.mem_of_pow_mem inferInstance d (by simpa only [map_pow] using hh))

set_option maxHeartbeats 2000000 in
open HomogeneousLocalization in
private theorem localRingHom_scale_inv {R : Type*} [CommRing R] {c : R}
    {I J : Ideal (P R)} [I.IsPrime] [J.IsPrime]
    (f g : gr R →+*ᵍ gr R) (hf : I = J.comap f.toRingHom) (hg : J = I.comap g.toRingHom)
    (hgf : ∀ d (p : P R), p.IsHomogeneous d → g (f p) = C (c^d) * p)
    (x : AtPrime (gr R) I) :
    localRingHom g J I hg (localRingHom f I J hf x) = x := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  let hf' : I.primeCompl ≤ J.primeCompl.comap f :=
    Localization.le_comap_primeCompl_iff.mpr (hf ▸ le_rfl)
  let hg' : J.primeCompl ≤ I.primeCompl.comap g :=
    Localization.le_comap_primeCompl_iff.mpr (hg ▸ le_rfl)
  let z' := (z.map f hf').map g hg'
  change HomogeneousLocalization.mk z' = HomogeneousLocalization.mk z
  apply val_injective _
  change Localization.mk (↑z'.num : P R) ⟨↑z'.den,z'.den_mem⟩ =
    Localization.mk (↑z.num : P R) ⟨↑z.den,z.den_mem⟩
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq']
  apply congrArg (algebraMap (P R) (Localization I.primeCompl))
  change g (f z.num) * z.den = z.num * g (f z.den)
  rw [hgf _ _ z.num.property, hgf _ _ z.den.property]
  ring

open HomogeneousLocalization in
private noncomputable def atPrimeEquiv {R : Type*} [CommRing R]
    {I J : Ideal (P R)} [I.IsPrime] [J.IsPrime]
    (hf : I = J.comap (F R).toRingHom) (hg : J = I.comap (G R).toRingHom) :
    AtPrime (gr R) I ≃+* AtPrime (gr R) J where
  __ := localRingHom (F R) I J hf
  invFun := localRingHom (G R) J I hg
  left_inv := localRingHom_scale_inv _ _ hf hg fun d p hp ↦ fg_homogeneous p d hp
  right_inv := localRingHom_scale_inv _ _ hg hf fun d p hp ↦ gf_homogeneous p d hp

private theorem span_le_comap {R : Type*} [CommRing R]
    (f : gr R →+*ᵍ gr R) (p q : P R) (h : f p = 4*q) :
    Ideal.span {p} ≤ (Ideal.span {q}).comap f.toRingHom := by
  apply Ideal.span_le.mpr
  intro a ha
  have ha' : a = p := ha
  subst a
  change f p ∈ Ideal.span {q}
  rw [h]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private abbrev B := Localization.Away (11 : ℤ)
private abbrev A := ULift.{u} B
local instance : IsDomain B :=
  IsLocalization.isDomain_of_le_nonZeroDivisors B (powers_le_nonZeroDivisors_of_noZeroDivisors
    (show (11 : ℤ) ≠ 0 by decide))

local instance : IsDomain A :=
  (ULift.ringEquiv : A ≃+* B).isDomain_iff.mpr inferInstance

private abbrev poly (A : Type*) [CommRing A] := MvPolynomial (Fin 3) A

private noncomputable def toMod (p : ℕ) (hp : IsUnit (11 : ZMod p)) : A →+* ZMod p :=
  (IsLocalization.Away.lift (S := B) (g := Int.castRingHom (ZMod p)) 11
    (by simpa using hp)).comp (ULift.ringEquiv : A ≃+* B).toRingHom

open Polynomial in
private theorem monic_quadratic {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).Monic := by
  rw [add_assoc]
  exact monic_X_pow_add (by compute_degree!)

private noncomputable def toPolynomial :=
  MvPolynomial.finSuccEquiv A 2

private theorem toPolynomial_q₁ :
    toPolynomial (q₁ (X 0) (X 1) (X 2)) =
      Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (X 0 ^ 2 + X 0 * X 1 + 3 * X 1 ^ 2) := by
  unfold q₁
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, zero_mul, add_zero]
  rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, show (2 : Fin 3) = (1 : Fin 2).succ by rfl]
  simp only [toPolynomial, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem toPolynomial_q₂ :
    toPolynomial (q₂ (X 0) (X 1) (X 2)) =
      Polynomial.X ^ 2 + Polynomial.C (X 0 + X 1) * Polynomial.X +
        Polynomial.C (X 0 ^ 2 + 4 * X 1 ^ 2) := by
  unfold q₂
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, zero_mul, add_zero]
  rw [show (1 : Fin 3) = (0 : Fin 2).succ by rfl, show (2 : Fin 3) = (1 : Fin 2).succ by rfl]
  simp only [toPolynomial, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ,
    map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem natDegree_monicQuadratic {S : Type*} [CommRing S] [Nontrivial S] (b c : S) :
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree = 2 := by
  simpa only [map_one, one_mul] using
    Polynomial.natDegree_quadratic (b := b) (c := c) (one_ne_zero : (1 : S) ≠ 0)

private theorem irreducible_monicQuadratic {S K : Type*} [CommRing S] [IsDomain S] [Field K]
    (f : S →+* K) (b c : S) (h : ∀ x : K, x^2 + f b * x + f c ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
  refine Polynomial.Monic.irreducible_of_irreducible_map _ (monic_quadratic b c) (φ := f) ?_
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_monicQuadratic]
    decide
  · intro x
    simpa [Polynomial.IsRoot] using h x

private theorem irreducible_q₁ : Irreducible (q₁ (X 0 : poly A) (X 1) (X 2)) := by
  apply (MulEquiv.irreducible_iff toPolynomial.toRingEquiv.toMulEquiv).mp
  change Irreducible (toPolynomial _)
  rw [toPolynomial_q₁]
  let f : MvPolynomial (Fin 2) A →+* ZMod 3 := MvPolynomial.eval₂Hom (toMod 3 (by decide)) ![1,0]
  have h₀ : f (X 0) = 1 := by
    exact MvPolynomial.eval₂Hom_X' (toMod 3 (by decide)) ![1, 0] 0
  have h₁ : f (X 1) = 0 := by
    exact MvPolynomial.eval₂Hom_X' (toMod 3 (by decide)) ![1, 0] 1
  refine irreducible_monicQuadratic (S := MvPolynomial (Fin 2) A) (K := ZMod 3)
    f 0 (X 0 ^ 2 + X 0 * X 1 + 3 * X 1 ^ 2) ?_
  intro x
  simpa only [map_zero, map_add, map_mul, map_pow, map_ofNat, h₀, h₁, zero_mul,
    mul_zero, zero_pow (show 2 ≠ 0 by decide), add_zero, one_pow] using
    (show ∀ x : ZMod 3, x^2+1 ≠ 0 by decide) x

private theorem irreducible_q₂ : Irreducible (q₂ (X 0 : poly A) (X 1) (X 2)) := by
  apply (MulEquiv.irreducible_iff toPolynomial.toRingEquiv.toMulEquiv).mp
  change Irreducible (toPolynomial _)
  rw [toPolynomial_q₂]
  let f : MvPolynomial (Fin 2) A →+* ZMod 2 := MvPolynomial.eval₂Hom (toMod 2 (by decide)) ![1,0]
  have h₀ : f (X 0) = 1 := by
    exact MvPolynomial.eval₂Hom_X' (toMod 2 (by decide)) ![1, 0] 0
  have h₁ : f (X 1) = 0 := by
    exact MvPolynomial.eval₂Hom_X' (toMod 2 (by decide)) ![1, 0] 1
  refine irreducible_monicQuadratic (S := MvPolynomial (Fin 2) A) (K := ZMod 2)
    f (X 0 + X 1) (X 0 ^ 2 + 4 * X 1 ^ 2) ?_
  intro x
  simpa only [map_add, map_mul, map_pow, map_ofNat, h₀, h₁, zero_mul,
    mul_zero, zero_pow (show 2 ≠ 0 by decide), add_zero, one_pow, one_mul] using
    (show ∀ x : ZMod 2, x^2+x+1 ≠ 0 by decide) x

private theorem homogeneous_q₁ :
    MvPolynomial.IsHomogeneous (q₁ (X 0 : poly A) (X 1) (X 2)) 2 := by
  have hxy (i j : Fin 3) : MvPolynomial.IsHomogeneous ((X i : poly A) * X j) 2 :=
    (MvPolynomial.isHomogeneous_X A i).mul (MvPolynomial.isHomogeneous_X A j)
  exact ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add (hxy 1 2)
    |>.add (by simpa only [map_ofNat] using (isHomogeneous_X_pow (R := A) 2 2).C_mul 3)

private theorem homogeneous_q₂ :
    MvPolynomial.IsHomogeneous (q₂ (X 0 : poly A) (X 1) (X 2)) 2 := by
  have hxy (i j : Fin 3) : MvPolynomial.IsHomogeneous ((X i : poly A) * X j) 2 :=
    (MvPolynomial.isHomogeneous_X A i).mul (MvPolynomial.isHomogeneous_X A j)
  exact ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add
    (by simpa only [map_ofNat] using (isHomogeneous_X_pow (R := A) 2 2).C_mul 4)
    |>.add (hxy 0 1) |>.add (hxy 0 2)

local instance : UniqueFactorizationMonoid A :=
  (ULift.ringEquiv : A ≃+* B).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

private theorem quadraticIdeal_prime {q : poly A} (hq : Irreducible q) :
    (Ideal.span {q}).IsPrime :=
  (Ideal.span_singleton_prime hq.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq)

private theorem quadraticIdeal_not_mem {q r : poly A} {b c : MvPolynomial (Fin 2) A}
    (hq : toPolynomial q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (hr : r ≠ 0) (hd : (toPolynomial r).natDegree < 2) :
    r ∉ Ideal.span {q} := by
  intro h
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp h
  have hs₀ : toPolynomial s ≠ 0 := by
    intro e
    apply hr
    apply toPolynomial.injective
    rw [hs, map_mul, e, mul_zero, map_zero]
  have hdeg : (toPolynomial q).natDegree = 2 := by
    rw [hq]
    exact natDegree_monicQuadratic b c
  have hq₀ : toPolynomial q ≠ 0 := by
    intro e
    simp [e] at hdeg
  rw [hs, map_mul, Polynomial.natDegree_mul hq₀ hs₀, hdeg] at hd
  omega

private abbrev grading := homogeneousSubmodule (Fin 3) A

private noncomputable def conicPoint {q : poly A} (h : q.IsHomogeneous 2) (hprime : Irreducible q)
    (hx : X 0 ∉ Ideal.span {q}) : ProjectiveSpectrum grading where
  asHomogeneousIdeal := ⟨Ideal.span {q}, Ideal.homogeneous_span grading _ (by
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨2, h⟩)⟩
  isPrime := quadraticIdeal_prime hprime
  not_irrelevant_le := fun hh ↦ hx (hh (HomogeneousIdeal.mem_irrelevant_of_mem grading
    (show 0 < (1 : ℕ) by decide) (isHomogeneous_X A 0)))

private theorem not_mem_X₀ {q : poly A} {b c : MvPolynomial (Fin 2) A}
    (hq : toPolynomial q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) :
    X 0 ∉ Ideal.span {q} := by
  apply quadraticIdeal_not_mem hq (MvPolynomial.X_ne_zero 0)
  rw [toPolynomial, MvPolynomial.finSuccEquiv_X_zero, Polynomial.natDegree_X]
  decide

private noncomputable abbrev conicPoint₁ :=
  conicPoint homogeneous_q₁ irreducible_q₁ (not_mem_X₀ toPolynomial_q₁)

private noncomputable abbrev conicPoint₂ :=
  conicPoint homogeneous_q₂ irreducible_q₂ (not_mem_X₀ toPolynomial_q₂)

private noncomputable def conicClosed
    (q : MvPolynomial (Fin 3) (BaseRing.{u} 11)) : TopologicalSpace.Closeds ambient.{u} :=
  ⟨ProjectiveSpectrum.zeroLocus projectiveGrading {q},
    ProjectiveSpectrum.isClosed_zeroLocus projectiveGrading {q}⟩

private theorem conicPoint_generic {q : poly A.{u}}
    (p : ProjectiveSpectrum (projectiveGrading.{u}))
    (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) :
    IsGenericPoint (p : ambient.{u}) (conicClosed q : Set ambient.{u}) := by
  exact (zeroLocus_eq_closure_of_span (R := A.{u}) (A := poly A.{u}) projectiveGrading.{u} p hp).symm

private theorem equation₁_generic :
    IsGenericPoint (conicPoint₁ : ambient.{u}) (conicClosed equation₁ : Set ambient.{u}) :=
  conicPoint_generic _ rfl

private theorem equation₂_generic :
    IsGenericPoint (conicPoint₂ : ambient.{u}) (conicClosed equation₂ : Set ambient.{u}) :=
  conicPoint_generic _ rfl

private theorem integralConic₁ : IsIntegral (conic equation₁.{u}) :=
  integralVanishingSubscheme _ equation₁_generic.isIrreducible

private theorem integralConic₂ : IsIntegral (conic equation₂.{u}) :=
  integralVanishingSubscheme _ equation₂_generic.isIrreducible

private theorem not_mem_C₄ {q : poly A} {b c : MvPolynomial (Fin 2) A}
    (hq : toPolynomial q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) :
    MvPolynomial.C (4 : A) ∉ Ideal.span {q} := by
  have h4 : (4 : A) ≠ 0 := by
    intro h
    have hh := congrArg (ULift.ringEquiv : A ≃+* R) h
    apply (show (4 : R) ≠ 0 by norm_num)
    simpa only [map_ofNat, map_zero] using hh
  apply quadraticIdeal_not_mem hq (fun h ↦ h4 (MvPolynomial.C_eq_zero.mp h))
  have hC : MvPolynomial.C (4 : A) = (4 : poly A) := map_ofNat _ _
  rw [hC, map_ofNat, ← map_ofNat Polynomial.C]
  simp

private theorem ambientResidueEquiv :
    Nonempty (ambient.{u}.residueField conicPoint₁.{u} ≃+* ambient.{u}.residueField conicPoint₂.{u}) := by
  let I : Ideal (poly A.{u}) := conicPoint₁.{u}.asHomogeneousIdeal.toIdeal
  let J : Ideal (poly A.{u}) := conicPoint₂.{u}.asHomogeneousIdeal.toIdeal
  haveI : I.IsPrime := conicPoint₁.{u}.isPrime
  haveI : J.IsPrime := conicPoint₂.{u}.isPrime
  have hi : I.IsHomogeneous (gr A) := conicPoint₁.{u}.asHomogeneousIdeal.isHomogeneous
  have hj : J.IsHomogeneous (gr A) := conicPoint₂.{u}.asHomogeneousIdeal.isHomogeneous
  have h4i : MvPolynomial.C (4 : A) ∉ I := not_mem_C₄ toPolynomial_q₁
  have h4j : MvPolynomial.C (4 : A) ∉ J := not_mem_C₄ toPolynomial_q₂
  have hf : I ≤ J.comap (F A).toRingHom := span_le_comap (F A) _ _ F_q₁
  have hg : J ≤ I.comap (G A).toRingHom := span_le_comap (G A) _ _ G_q₂
  have hf' := comap_of_scale hi h4i (F A) (G A) hf hg (fun d p hp ↦ fg_homogeneous p d hp)
  have hg' := comap_of_scale hj h4j (G A) (F A) hg hf (fun d p hp ↦ gf_homogeneous p d hp)
  let E := atPrimeEquiv hf' hg'
  let E₁ : (ambient.{u}.presheaf.stalk conicPoint₁.{u}) ≃+*
      HomogeneousLocalization.AtPrime (gr A.{u}) I := Proj.stalkIso' (gr A.{u}) conicPoint₁.{u}
  let E₂ : (ambient.{u}.presheaf.stalk conicPoint₂.{u}) ≃+*
      HomogeneousLocalization.AtPrime (gr A.{u}) J := Proj.stalkIso' (gr A.{u}) conicPoint₂.{u}
  letI : IsLocalRing (ambient.{u}.presheaf.stalk conicPoint₁.{u}) :=
    ambient.{u}.toLocallyRingedSpace.isLocalRing conicPoint₁.{u}
  letI : IsLocalRing (ambient.{u}.presheaf.stalk conicPoint₂.{u}) :=
    ambient.{u}.toLocallyRingedSpace.isLocalRing conicPoint₂.{u}
  exact ⟨IsLocalRing.ResidueField.mapEquiv ((E₁.trans E).trans E₂.symm)⟩

private theorem conicFieldEquiv :
    letI := integralConic₁.{u}
    letI := integralConic₂.{u}
    Nonempty ((conic equation₁.{u}).functionField ≃+* (conic equation₂.{u}).functionField) := by
  letI := integralConic₁.{u}
  letI := integralConic₂.{u}
  obtain ⟨e₁⟩ := functionFieldOfClosure (X := ambient.{u}) (Z := conicClosed equation₁) equation₁_generic
  obtain ⟨e₂⟩ := functionFieldOfClosure (X := ambient.{u}) (Z := conicClosed equation₂) equation₂_generic
  obtain ⟨e⟩ := ambientResidueEquiv
  exact ⟨(e₁.trans e).trans e₂.symm⟩


open DirectSum HomogeneousLocalization
noncomputable section

variable {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
variable (G : ℕ → Submodule B S) [GradedAlgebra G]
variable {x : S} (hx : x ∈ G 1)

private def degOneFrac (n : ℕ) : G n →+ Away G x where
  toFun z := Away.mk G hx n z (by simpa using z.2)
  map_zero' := by
    apply val_injective
    simp [val_zero, Localization.mk_zero]
  map_add' a b := by
    apply val_injective
    simp only [val_add, Away.val_mk]
    let d : Submonoid.powers x := ⟨x^n, n, rfl⟩
    change Localization.mk ((↑a : S) + (↑b : S)) d = Localization.mk (↑a : S) d + Localization.mk (↑b : S) d
    conv_lhs => rw [← mul_one (Localization.mk _ d), ← Localization.mk_self d]
    rw [Localization.mk_mul, Localization.add_mk]
    congr 1
    ring

private def degOneNorm : S →+* Away G x :=
  (DirectSum.toSemiring (degOneFrac G hx) (by
    apply val_injective
    simp [degOneFrac, val_one])
    (by
     intro i j a b
     apply val_injective
     simp [degOneFrac, val_mul, Localization.mk_mul, pow_add])).comp
    (DirectSum.decomposeRingEquiv G).toRingHom

private lemma degOneNorm_apply {n : ℕ} {s : S} (hs : s ∈ G n) :
    degOneNorm G hx s = degOneFrac G hx n ⟨s,hs⟩ := by
  unfold degOneNorm
  rw [RingHom.comp_apply]
  change DirectSum.toSemiring (degOneFrac G hx) _ _
    ((DirectSum.decomposeRingEquiv G) s) = _
  rw [show (DirectSum.decomposeRingEquiv G) s = DirectSum.decompose G s from rfl]
  rw [DirectSum.decompose_of_mem G hs, DirectSum.toSemiring_of]

private lemma degOneNorm_x : degOneNorm G hx x = 1 := by
  rw [degOneNorm_apply G hx hx]
  apply val_injective
  simp [degOneFrac, val_one]

end

open AlgebraicGeometry CategoryTheory TopologicalSpace
open HomogeneousLocalization

section ChartIdeal

variable {B S : Type u} [CommRing B] [CommRing S] [Algebra B S]
variable (G : ℕ → Submodule B S) [GradedAlgebra G]
variable {x : S} (hx : x ∈ G 1)

private noncomputable abbrev chartOpen : (Proj G).affineOpens :=
  ⟨Proj.basicOpen G x, Proj.isAffineOpen_basicOpen G x hx (by decide)⟩

private theorem mem_chartIdeal (p : Proj G) (hp : p ∈ Proj.basicOpen G x)
    (z : NumDenSameDeg G (.powers x)) :
    Proj.awayToSection G x (HomogeneousLocalization.mk z) ∈
      ((chartOpen G hx).2.primeIdealOf ⟨p,hp⟩).asIdeal ↔
      (z.num : S) ∈ p.asHomogeneousIdeal := by
  erw [IsAffineOpen.primeIdealOf_eq_map_closedPoint]
  change ¬ IsUnit ((Proj G).presheaf.germ _ p hp (Proj.awayToSection G x (HomogeneousLocalization.mk z))) ↔ _
  let a := (Proj.stalkIso' G p).toCommRingCatIso.inv
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (ProjectiveSpectrum.Proj.awayToSection_germ G x p hp)) (HomogeneousLocalization.mk z)
  have h' : (Proj G).presheaf.germ _ p hp (Proj.awayToSection G x (HomogeneousLocalization.mk z)) =
      a (mapId G (Submonoid.powers_le.mpr hp) (HomogeneousLocalization.mk z)) := h
  rw [h']
  change ¬ IsUnit ((Proj.stalkIso' G p).symm (mapId G _ (HomogeneousLocalization.mk z))) ↔ _
  rw [isUnit_map_iff, ← HomogeneousLocalization.isUnit_iff_isUnit_val]
  letI : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  let hd : (z.den : S) ∈ p.asHomogeneousIdeal.toIdeal.primeCompl :=
    (Submonoid.powers_le.mpr hp) z.den_mem
  change ¬ IsUnit (Localization.mk (↑z.num : S) ⟨↑z.den,hd⟩) ↔ _
  rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff, Ideal.mem_primeCompl_iff]
  exact not_not

private theorem affineVanishingIdealOfGeneric {T : Scheme.{u}} (U : T.affineOpens)
    {Z : Closeds T} {p : T} (hp : p ∈ U.1) (hZ : IsGenericPoint p (Z : Set T)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal U = (U.2.primeIdealOf ⟨p,hp⟩).asIdeal := by
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, ← hZ.def]
  erw [U.2.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    U.2.fromSpec.continuous]
  have he : U.2.fromSpec ⁻¹' {p} = {U.2.primeIdealOf ⟨p,hp⟩} := by
    have hpx : U.2.fromSpec (U.2.primeIdealOf ⟨p,hp⟩) = p := U.2.fromSpec_primeIdealOf ⟨p,hp⟩
    ext z
    change U.2.fromSpec z = p ↔ z = U.2.primeIdealOf ⟨p,hp⟩
    exact ⟨fun h ↦ U.2.fromSpec.isOpenEmbedding.injective (h.trans hpx.symm),
       fun h ↦ (congrArg U.2.fromSpec h).trans hpx⟩
  erw [he, PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]

private theorem chartIdeal_span {p : Proj G} (hp : p ∈ Proj.basicOpen G x)
    {q : S} {d : ℕ} (hq : q ∈ G d) (hI : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) :
    ((chartOpen G hx).2.primeIdealOf ⟨p,hp⟩).asIdeal.comap
      (Proj.awayToSection G x).hom = Ideal.span {degOneNorm G hx q} := by
  ext a
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective G hx a
  have he := mem_chartIdeal G hx p hp ⟨n • 1, ⟨b,hb⟩,
    ⟨x^n, SetLike.pow_mem_graded n hx⟩, ⟨n,rfl⟩⟩
  change (Proj.awayToSection G x (Away.mk G hx n b hb) ∈
    ((chartOpen G hx).2.primeIdealOf ⟨p,hp⟩).asIdeal) ↔ _
  erw [he]
  change b ∈ p.asHomogeneousIdeal.toIdeal ↔ _
  have hn : degOneNorm G hx b = Away.mk G hx n b hb := by
    rw [degOneNorm_apply G hx (show b ∈ G n by simpa using hb)]
    rfl
  rw [hI, ← hn]
  refine ⟨?_, ?_⟩
  · intro hb
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    exact Ideal.mem_span_singleton.mpr ⟨degOneNorm G hx c, map_mul _ _ _⟩
  · intro hb'
    have hc : Proj.awayToSection G x (degOneNorm G hx q) ∈
        ((chartOpen G hx).2.primeIdealOf ⟨p,hp⟩).asIdeal := by
      rw [degOneNorm_apply G hx hq]
      apply (mem_chartIdeal G hx p hp _).2
      change q ∈ p.asHomogeneousIdeal.toIdeal
      rw [hI]
      exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton.mp hb'
    rw [← hI]
    apply he.mp
    change (Proj.awayToSection G x).hom (Away.mk G hx n b hb) ∈
      ((chartOpen G hx).2.primeIdealOf ⟨p,hp⟩).asIdeal
    rw [← hn, hc', map_mul]
    exact Ideal.mul_mem_right _ _ hc
end ChartIdeal


open MvPolynomial
noncomputable section
variable {B ι : Type*} [CommRing B] [DecidableEq ι] (i : ι)

private abbrev mvGr (B ι : Type*) [CommRing B] := MvPolynomial.homogeneousSubmodule ι B
local instance : GradedAlgebra (mvGr B ι) := MvPolynomial.gradedAlgebra

private abbrev mvHX : X (R := B) i ∈ mvGr B ι 1 := isHomogeneous_X B i

private def dehom : MvPolynomial ι B →ₐ[B] MvPolynomial {j // j ≠ i} B :=
  aeval fun j ↦ if h : j = i then 1 else X ⟨j,h⟩

private lemma dehom_i : dehom i (X (R := B) i) = 1 := by simp [dehom]

private lemma dehom_C (t : B) : dehom i (C t) = C t :=
  (dehom i).commutes t

private def dehomAway : Away (mvGr B ι) (X (R := B) i) →+* MvPolynomial {j // j ≠ i} B :=
  (Localization.awayLift (dehom i).toRingHom _ (by change IsUnit (dehom i (X i)); rw [dehom_i]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (X (R := B) i)))

private lemma dehomAway_mk (n : ℕ) (a : MvPolynomial ι B) (ha : a ∈ mvGr B ι (n • 1)) :
    dehomAway i (Away.mk _ (mvHX i) n a ha) = dehom i a := by
  simp only [dehomAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.awayLift_mk ((dehom i).toRingHom) (X i) a 1
    (by change dehom i (X i) * 1 = 1; simp [dehom_i]) n]
  simp

private lemma dehomAway_norm {n : ℕ} {p : MvPolynomial ι B} (hp : p ∈ mvGr B ι n) :
    dehomAway i (degOneNorm _ (mvHX i) p) = dehom i p := by
  have hp' : p ∈ mvGr B ι (n • 1) := by simpa using hp
  have hh : degOneNorm (mvGr B ι) (mvHX i) p = Away.mk (mvGr B ι) (mvHX i) n p hp' := by
    rw [degOneNorm_apply _ (mvHX i) hp]
    rfl
  rw [hh]
  exact dehomAway_mk i n p hp'

private def dehomAwayInv : MvPolynomial {j // j ≠ i} B →+*
    Away (mvGr B ι) (X (R := B) i) :=
  (degOneNorm _ (mvHX i)).comp (rename Subtype.val).toRingHom

private lemma dehom_rename : (dehom i (B := B)).comp (rename Subtype.val) = AlgHom.id B _ := by
  ext j
  simp [dehom, j.2]

private lemma dehomAway_left :
    (dehomAwayInv i (B := B)).comp (dehomAway i) = RingHom.id _ := by
  apply RingHom.ext
  intro a
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective _ (mvHX i) a
  have hn : degOneNorm _ (mvHX i) b = Away.mk _ (mvHX i) n b hb := by
    rw [degOneNorm_apply _ (mvHX i) (show b ∈ mvGr B ι n by simpa using hb)]
    rfl
  have h : (dehomAwayInv i).comp (dehom i (B := B)).toRingHom = degOneNorm _ (mvHX i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [dehomAwayInv, dehom]
    · intro j
      by_cases hj : j = i
      · subst j
        simp [dehomAwayInv, dehom_i, degOneNorm_x]
      · simp [dehomAwayInv, dehom, hj]
  change dehomAwayInv i (dehomAway i (Away.mk _ (mvHX i) n b hb)) =
    Away.mk _ (mvHX i) n b hb
  rw [dehomAway_mk, ← hn]
  exact DFunLike.congr_fun h b

private lemma dehomAway_right :
    (dehomAway i (B := B)).comp (dehomAwayInv i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change dehomAway i (degOneNorm _ (mvHX i) (rename Subtype.val (C c))) = C c
    rw [rename_C, dehomAway_norm i (isHomogeneous_C _ c)]
    simp [dehom]
  · intro j
    simp only [RingHom.comp_apply, dehomAwayInv, AlgHom.coe_toRingHom, rename_X, RingHom.id_apply]
    rw [show (rename (R := B) (Subtype.val : {j // j ≠ i} → ι)).toRingHom (X j) = X j.1 from rename_X _ _]
    rw [dehomAway_norm i (isHomogeneous_X B j.1)]
    simp [dehom, j.2]

private def chartEquiv : Away (mvGr B ι) (X (R := B) i) ≃+* MvPolynomial {j // j ≠ i} B :=
  RingEquiv.ofRingHom (dehomAway i) (dehomAwayInv i) (dehomAway_right i) (dehomAway_left i)

end


open MvPolynomial Algebra
noncomputable section

variable {B : Type*} [CommRing B] {ι : Type*} [Finite ι]

private abbrev hypersurfaceRing (p : MvPolynomial ι B) :=
  MvPolynomial ι B ⧸ Ideal.span {p}

private def hypersurfacePresentation (p : MvPolynomial ι B) :
    Presentation B (hypersurfaceRing p) ι Unit := by
  let q : MvPolynomial ι B →ₐ[B] hypersurfaceRing p := Ideal.Quotient.mkₐ B _
  have hq : aeval (q ∘ X) = q := by
    ext i
    simp
  let G : Generators B (hypersurfaceRing p) ι := Generators.ofSurjective (q ∘ X)
    (hq.symm ▸ Ideal.Quotient.mk_surjective)
  refine ⟨G, fun _ ↦ p, ?_⟩
  rw [Generators.ker_eq_ker_aeval_val]
  change Ideal.span (Set.range (fun _ : Unit ↦ p)) = RingHom.ker (aeval (q ∘ X)).toRingHom
  rw [hq, Set.range_const]
  exact Ideal.mk_ker.symm

private def hypersurfacePreSub (p : MvPolynomial ι B) (i : ι) :
    PreSubmersivePresentation B (hypersurfaceRing p) ι Unit :=
  ⟨hypersurfacePresentation p, fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private lemma hypersurfaceJacobian (p : MvPolynomial ι B) (i : ι) :
    (hypersurfacePreSub p i).jacobian = Ideal.Quotient.mk _ (pderiv i p) := by
  let P := hypersurfacePreSub p i
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique,
    PreSubmersivePresentation.jacobiMatrix_apply]
  change aeval (Ideal.Quotient.mkₐ B (Ideal.span {p}) ∘ X) (pderiv i p) =
    Ideal.Quotient.mk _ (pderiv i p)
  rw [show aeval (Ideal.Quotient.mkₐ B (Ideal.span {p}) ∘ X) =
      Ideal.Quotient.mkₐ B (Ideal.span {p}) by ext j; simp]
  rfl

private theorem hypersurfaceStdSmooth (p : MvPolynomial ι B) (i : ι) :
    IsStandardSmoothOfRelativeDimension (Nat.card ι - 1) B
       (Localization.Away ((Ideal.Quotient.mk (Ideal.span {p})) (pderiv i p))) := by
  let S := hypersurfaceRing p
  let d : S := Ideal.Quotient.mk _ (pderiv i p)
  let T := Localization.Away d
  let P := hypersurfacePreSub p i
  let Q := (SubmersivePresentation.localizationAway T d).toPreSubmersivePresentation
  let E : SubmersivePresentation B T (Unit ⊕ ι) (Unit ⊕ Unit) :=
    ⟨Q.comp P, by
      change IsUnit (Q.comp P).jacobian
      rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
      have hP : P.jacobian = d := hypersurfaceJacobian p i
      rw [hP]
      exact (IsLocalization.Away.algebraMap_isUnit (S := T) d).mul
        (SubmersivePresentation.localizationAway T d).jacobian_isUnit⟩
  refine E.isStandardSmoothOfRelativeDimension ?_
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [P, Q, Presentation.dimension]

end

private theorem quadratic₁_nonsingular {K : Type*} [Field K] (h11 : (11 : K) ≠ 0)
    (x y z : K) (hq : q₁ x y z = 0)
    (_ : 2*x = 0) (hy : 2*y + z = 0) (hz : y + 6*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : 11*z = 0 := by linear_combination 2*hz-hy
  have ez : z = 0 := (mul_eq_zero.mp e).resolve_left h11
  have ey : y = 0 := by simpa [ez] using hz
  have ex : x = 0 := by simpa [q₁,ey,ez] using hq
  exact ⟨ex,ey,ez⟩

private theorem quadratic₂_nonsingular {K : Type*} [Field K] (h11 : (11 : K) ≠ 0)
    (x y z : K) (hq : q₂ x y z = 0)
    (hx : 2*x+y+z = 0) (hy : x+2*y = 0) (hz : x+8*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : 11 * (2*y) = 0 := by linear_combination hz-8*hx+15*hy
  have e2 : 2*y = 0 := (mul_eq_zero.mp e).resolve_left h11
  have ex : x = 0 := by simpa [e2] using hy
  have ez : z = -y := by rwa [ex, mul_zero, zero_add, add_eq_zero_iff_eq_neg'] at hx
  have ey2 : y^2 = 0 := by
    rw [ex, ez, q₂] at hq
    linear_combination hq - (2*y)*e2
  have ey : y = 0 := by simpa using ey2
  exact ⟨ex,ey,by simpa [ey] using ez⟩


open AlgebraicGeometry CategoryTheory
open OMA.S_mo_340031
noncomputable section


private lemma pderiv_dehom {B ι : Type*} [CommRing B] [DecidableEq ι] (i : ι)
    (j : {j // j ≠ i}) (p : MvPolynomial ι B) :
    pderiv j (dehom i p) = dehom i (pderiv j.1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [dehom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, pderiv_mul, hp, map_add]
    by_cases hk : k = i
    · subst k
      simp [dehom, pderiv_one, pderiv_X_of_ne (Ne.symm j.2)]
    · by_cases hj : k = j.1
      · subst k
        simp [dehom, j.2, pderiv_X_self]
      · have hs : (⟨k,hk⟩ : {k // k ≠ i}) ≠ j := fun h ↦ hj (congrArg Subtype.val h)
        simp [dehom, hk, pderiv_X_of_ne hj, pderiv_X_of_ne hs]


private theorem base_11_unit : IsUnit (11 : A.{u}) := by
  have h : IsUnit (11 : Localization.Away (11 : ℤ)) := by
    simpa only [map_ofNat] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (11 : ℤ)) (11 : ℤ)
  let e : Localization.Away (11 : ℤ) ≃+* A.{u} := ULift.ringEquiv.symm
  have he := h.map e
  rwa [map_ofNat] at he

private theorem derivativeSpan {p : MvPolynomial (Fin 3) A.{u}}
    (heuler : ∑ j, X j * pderiv j p = 2 * p)
    (hns : ∀ {K : Type u} [Field K] (f : A.{u} →+* K) (v : Fin 3 → K),
      eval₂ f v p = 0 → (∀ j, eval₂ f v (pderiv j p) = 0) → ∀ j, v j = 0)
    (i : Fin 3) :
    Ideal.span (Set.range (fun j : {j // j ≠ i} ↦
      Ideal.Quotient.mk (Ideal.span {dehom i p}) (pderiv j (dehom i p)))) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  letI := Ideal.Quotient.field M
  let e := (Ideal.Quotient.mk M).comp (Ideal.Quotient.mk (Ideal.span {dehom i p}))
  let v : Fin 3 → _ := fun j ↦ e (dehom i (X j))
  let f := e.comp C
  have hr : eval₂Hom f v = e.comp (dehom i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, dehom]
    · intro j
      simp [v]
  have hval (r : MvPolynomial (Fin 3) A.{u}) : eval₂ f v r = e (dehom i r) :=
    DFunLike.congr_fun hr r
  have hi : v i = 1 := by simp [v, dehom]
  have hp : eval₂ f v p = 0 := by
    rw [hval]
    change Ideal.Quotient.mk M (Ideal.Quotient.mk (Ideal.span {dehom i p}) (dehom i p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hj (j : Fin 3) (hne : j ≠ i) : eval₂ f v (pderiv j p) = 0 := by
    rw [hval, ← pderiv_dehom i ⟨j,hne⟩ p]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact hle (Ideal.subset_span ⟨⟨j,hne⟩, rfl⟩)
  have hs := congrArg (eval₂Hom f v) heuler
  simp only [map_sum, map_mul, coe_eval₂Hom, eval₂_X, hp, mul_zero] at hs
  have hi' : eval₂ f v (pderiv i p) = 0 := by
    rw [Finset.sum_eq_single i (fun j _ hne ↦ by rw [hj j hne, mul_zero])
       (by simp), hi, one_mul] at hs
    exact hs
  exact one_ne_zero (hi.symm.trans (hns f v hp (fun j ↦ by
    by_cases hji : j = i
    · simpa [hji] using hi'
    · exact hj j hji) i))

private theorem dehomSpecSmooth {p : MvPolynomial (Fin 3) A.{u}}
    (heuler : ∑ j, X j * pderiv j p = 2 * p)
    (hns : ∀ {K : Type u} [Field K] (f : A.{u} →+* K) (v : Fin 3 → K),
      eval₂ f v p = 0 → (∀ j, eval₂ f v (pderiv j p) = 0) → ∀ j, v j = 0)
    (i : Fin 3) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap A.{u} (hypersurfaceRing (dehom i p))))) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  refine ⟨_, derivativeSpan heuler hns i, ?_⟩
  rintro _ ⟨j,rfl⟩
  have hc : Nat.card {j // j ≠ i} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  let S := hypersurfaceRing (dehom i p)
  let T := Localization.Away (Ideal.Quotient.mk (Ideal.span {dehom i p}) (pderiv j (dehom i p)))
  have he : ((algebraMap S T).comp (algebraMap A.{u} S)).toAlgebra =
      (inferInstance : Algebra A.{u} T) := by
    apply Algebra.algebra_ext
    intro a
    exact DFunLike.congr_fun (IsScalarTower.algebraMap_eq A.{u} S T).symm a
  change @IsStandardSmoothOfRelativeDimension 1 A.{u} T _ _
    (((algebraMap S T).comp (algebraMap A.{u} S)).toAlgebra)
  rw [he]
  simpa only [hc, show 2 - 1 = 1 by decide] using hypersurfaceStdSmooth (dehom i p) j

private abbrev Q₁ : MvPolynomial (Fin 3) A.{u} := q₁ (X 0) (X 1) (X 2)
private abbrev Q₂ : MvPolynomial (Fin 3) A.{u} := q₂ (X 0) (X 1) (X 2)

private theorem grad₁ (j : Fin 3) :
    pderiv j Q₁.{u} = ![2 * X 0, 2 * X 1 + X 2, X 1 + 6 * X 2] j := by
  have h3 (k : Fin 3) : pderiv k (3 : MvPolynomial (Fin 3) A.{u}) = 0 := (pderiv k).map_natCast 3
  fin_cases j <;> simp [q₁, pderiv_pow, pderiv_mul, Pi.single_apply, h3] <;> ring

private theorem grad₂ (j : Fin 3) :
    pderiv j Q₂.{u} = ![2 * X 0 + X 1 + X 2, X 0 + 2 * X 1, X 0 + 8 * X 2] j := by
  have h4 (k : Fin 3) : pderiv k (4 : MvPolynomial (Fin 3) A.{u}) = 0 := (pderiv k).map_natCast 4
  fin_cases j <;> simp [q₂, pderiv_pow, pderiv_mul, Pi.single_apply, h4] <;> ring

private theorem dehom₁_smooth (i : Fin 3) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap A.{u} (hypersurfaceRing (dehom i Q₁.{u}))))) := by
  apply dehomSpecSmooth
  · rw [Fin.sum_univ_three, grad₁ 0, grad₁ 1, grad₁ 2]
    simp [q₁]
    ring
  · intro K _ f v hq hd j
    have hu : (11 : K) ≠ 0 := by simpa only [map_ofNat] using (base_11_unit.{u}.map f).ne_zero
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    rw [grad₁ 0] at h₀
    rw [grad₁ 1] at h₁
    rw [grad₁ 2] at h₂
    simp [eval₂_add, eval₂_mul] at h₀ h₁ h₂
    have h := quadratic₁_nonsingular hu (v 0) (v 1) (v 2)
      (by simpa [q₁, eval₂_add, eval₂_mul, eval₂_pow] using hq) (mul_eq_zero.mpr h₀) h₁ h₂
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private theorem dehom₁_derivativeSpan (i : Fin 3) :
    Ideal.span (Set.range (fun j : {j // j ≠ i} ↦
      Ideal.Quotient.mk (Ideal.span {dehom i Q₁.{u}}) (pderiv j (dehom i Q₁.{u})))) = ⊤ := by
  apply derivativeSpan
  · rw [Fin.sum_univ_three, grad₁ 0, grad₁ 1, grad₁ 2]
    simp [q₁]
    ring
  · intro K _ f v hq hd j
    have hu : (11 : K) ≠ 0 := by simpa only [map_ofNat] using (base_11_unit.{u}.map f).ne_zero
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    rw [grad₁ 0] at h₀
    rw [grad₁ 1] at h₁
    rw [grad₁ 2] at h₂
    simp [eval₂_add, eval₂_mul] at h₀ h₁ h₂
    have h := quadratic₁_nonsingular hu (v 0) (v 1) (v 2)
      (by simpa [q₁, eval₂_add, eval₂_mul, eval₂_pow] using hq) (mul_eq_zero.mpr h₀) h₁ h₂
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2


private theorem dehom₂_smooth (i : Fin 3) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap A.{u} (hypersurfaceRing (dehom i Q₂.{u}))))) := by
  apply dehomSpecSmooth
  · rw [Fin.sum_univ_three, grad₂ 0, grad₂ 1, grad₂ 2]
    simp [q₂]
    ring
  · intro K _ f v hq hd j
    have hu : (11 : K) ≠ 0 := by simpa only [map_ofNat] using (base_11_unit.{u}.map f).ne_zero
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    rw [grad₂ 0] at h₀
    rw [grad₂ 1] at h₁
    rw [grad₂ 2] at h₂
    simp [eval₂_add, eval₂_mul] at h₀ h₁ h₂
    have h := quadratic₂_nonsingular hu (v 0) (v 1) (v 2)
      (by simpa [q₂, eval₂_add, eval₂_mul, eval₂_pow] using hq) h₀ h₁ h₂
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
private theorem dehom₂_derivativeSpan (i : Fin 3) :
    Ideal.span (Set.range (fun j : {j // j ≠ i} ↦
      Ideal.Quotient.mk (Ideal.span {dehom i Q₂.{u}}) (pderiv j (dehom i Q₂.{u})))) = ⊤ := by
  apply derivativeSpan
  · rw [Fin.sum_univ_three, grad₂ 0, grad₂ 1, grad₂ 2]
    simp [q₂]
    ring
  · intro K _ f v hq hd j
    have hu : (11 : K) ≠ 0 := by simpa only [map_ofNat] using (base_11_unit.{u}.map f).ne_zero
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := hd 2
    rw [grad₂ 0] at h₀
    rw [grad₂ 1] at h₁
    rw [grad₂ 2] at h₂
    simp [eval₂_add, eval₂_mul] at h₀ h₁ h₂
    have h := quadratic₂_nonsingular hu (v 0) (v 1) (v 2)
      (by simpa [q₂, eval₂_add, eval₂_mul, eval₂_pow] using hq) h₀ h₁ h₂
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2

end

local instance : AddSubgroupClass (Submodule A.{u} (poly A.{u})) (poly A.{u}) :=
  Submodule.addSubgroupClass

noncomputable local instance : GradedAlgebra (projectiveGrading.{u}) := MvPolynomial.gradedAlgebra


private theorem irrelevant_le_coordinates :
    (HomogeneousIdeal.irrelevant (projectiveGrading.{u})).toIdeal ≤
      Ideal.span (Set.range (X : Fin 3 → poly A.{u})) := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro p hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨n, hn, hp⟩ := hp
  have hh : p.IsHomogeneous n := hp
  suffices p ∈ MvPolynomial.idealOfVars (Fin 3) A.{u} by exact this
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 3) A.{u}), MvPolynomial.mem_pow_idealOfVars_iff]
  intro d hd
  have he : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hh (mem_support_iff.mp hd)
  rw [he]
  exact hn

private theorem not_mem_X {q : poly A.{u}} {b c : MvPolynomial (Fin 2) A.{u}}
    (hq : toPolynomial q = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)
    (i : Fin 3) :
    X (R := A.{u}) i ∉ Ideal.span {q} := by
  change (X (R := A.{u}) i) ∉ Ideal.span {q}
  refine Fin.cases (not_mem_X₀ hq) (fun j ↦ ?_) i
  apply quadraticIdeal_not_mem hq (MvPolynomial.X_ne_zero _)
  rw [toPolynomial, MvPolynomial.finSuccEquiv_X_succ, Polynomial.natDegree_C]
  decide

private noncomputable abbrev conicChartOpen (i : Fin 3) : ambient.{u}.affineOpens :=
  chartOpen (B := A.{u}) (S := poly A.{u}) projectiveGrading.{u} (mvHX (B := A.{u}) i)

private noncomputable def conicChartRingEquiv {q : poly A.{u}}
    (hDegree : q.IsHomogeneous 2)
    (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
    (i : Fin 3) (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal) :
    (Γ(ambient.{u}, (conicChartOpen i).1) ⧸ (conicIdeal q).ideal (conicChartOpen i)) ≃+*
      hypersurfaceRing (dehom i q) := by
  let U := conicChartOpen.{u} i
  let I := (conicIdeal q).ideal U
  let e : Away (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i) ≃+* Γ(ambient.{u}, U.1) :=
    (Proj.basicOpenIsoAway (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
      (mvHX (B := A.{u}) i) (by decide)).commRingCatIsoToRingEquiv
  have hI : I.comap e.toRingHom = Ideal.span {degOneNorm (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) q} := by
    change ((Scheme.IdealSheafData.vanishingIdeal (conicClosed q)).ideal U).comap e.toRingHom = _
    rw [affineVanishingIdealOfGeneric U (p := p) hi (conicPoint_generic p hp)]
    exact chartIdeal_span (B := A.{u}) (S := poly A.{u}) (mvGr A.{u} (Fin 3))
      (mvHX (B := A.{u}) i) (p := p) hi hDegree hp
  let a := Ideal.span {degOneNorm (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) q}
  let z : Away (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i) ≃+* MvPolynomial {j // j ≠ i} A.{u} := chartEquiv i
  have h₁ : I = a.map e.toRingHom := by
    change I = Ideal.map e.toRingHom (Ideal.span {degOneNorm (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) q})
    rw [← hI]
    exact (Ideal.map_comap_of_surjective (f := e.toRingHom) e.surjective I).symm
  have h₂ : Ideal.span {dehom i q} = a.map z.toRingHom := by
    rw [show a = Ideal.span {degOneNorm (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) q} from rfl,
      Ideal.map_span, Set.image_singleton]
    congr 2
    exact (dehomAway_norm i hDegree).symm
  exact (Ideal.quotientEquiv a I e h₁).symm.trans (Ideal.quotientEquiv a _ z h₂)

private noncomputable abbrev conicOpen (q : poly A.{u}) (i : Fin 3) : (conic q).Opens :=
  (conicIdeal q).subschemeι ⁻¹ᵁ (conicChartOpen i).1

private theorem conicOpen_affine (q : poly A.{u}) (i : Fin 3) :
    IsAffineOpen (conicOpen q i) := by
  let f := (conicIdeal q).subschemeι
  letI : IsClosedImmersion f := subscheme_closed _
  exact (conicChartOpen i).2.preimage f

private noncomputable def conicChartSections {q : poly A.{u}}
    (hDegree : q.IsHomogeneous 2)
    (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
    (i : Fin 3) (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal) :
    Γ(conic q, conicOpen q i) ≃+* hypersurfaceRing (dehom i q) :=
  (((conicIdeal q).subschemeObjIso (conicChartOpen i)).commRingCatIsoToRingEquiv).trans
    (conicChartRingEquiv hDegree p hp i hi)

private theorem smooth_via_affine_iso {T : Scheme.{u}} (f : T ⟶ Spec (BaseRing.{u} 11))
    {S : Type u} [CommRing S] [Algebra A.{u} S] (e : Spec (CommRingCat.of S) ≅ T)
    (hs : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap A.{u} S)))) :
    SmoothOfRelativeDimension 1 f := by
  have h : SmoothOfRelativeDimension 1 (e.hom ≫ f) := by
    rwa [affine_base_unique (e.hom ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap A.{u} S)))]
  letI : SmoothOfRelativeDimension 1 (e.hom ≫ f) := h
  letI : IsOpenImmersion e.inv := inferInstance
  letI : SmoothOfRelativeDimension 0 e.inv := inferInstance
  have hh : SmoothOfRelativeDimension (0 + 1) (e.inv ≫ (e.hom ≫ f)) := inferInstance
  simpa only [Nat.zero_add, ← Category.assoc, e.inv_hom_id, Category.id_comp] using hh

private theorem smooth_via_cover {T S : Scheme.{u}} (f : T ⟶ S) {I : Type} (U : I → T.Opens)
    (hU : ⨆ i, U i = ⊤) (h : ∀ i, SmoothOfRelativeDimension 1 ((U i).ι ≫ f)) :
    SmoothOfRelativeDimension 1 f := by
  let P : MorphismProperty Scheme.{u} := @SmoothOfRelativeDimension 1
  letI : HasRingHomProperty P (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)) := inferInstanceAs
    (HasRingHomProperty (@SmoothOfRelativeDimension 1) (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)))
  letI : IsZariskiLocalAtSource P := inferInstance
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := P) (T.openCoverOfIsOpenCover U hU)).mpr h

private theorem ambientChartCover (x : ambient.{u}) :
    ∃ i : Fin 3, x ∈ (conicChartOpen.{u} i).1 := by
  have hcover : ⨆ i : Fin 3, Proj.basicOpen (A := poly A.{u}) (mvGr A.{u} (Fin 3))
      (X (R := A.{u}) i) = ⊤ := Proj.iSup_basicOpen_eq_top _ _ irrelevant_le_coordinates
  have hx : x ∈ ⨆ i : Fin 3, Proj.basicOpen (A := poly A.{u}) (mvGr A.{u} (Fin 3))
      (X (R := A.{u}) i) := by rw [hcover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp hx

set_option maxHeartbeats 800000 in
private theorem conicSmooth {q : poly A.{u}}
    (hDegree : q.IsHomogeneous 2)
    (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
    (hi : ∀ i : Fin 3, X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal)
    (hs : ∀ i : Fin 3, SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap A.{u} (hypersurfaceRing (dehom i q)))))) :
    SmoothOfRelativeDimension 1 (projection q) := by
  let U : Fin 3 → (conic q).Opens := conicOpen q
  have hU : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (ambientChartCover ((conicIdeal q).subschemeι x))
  apply smooth_via_cover _ U hU
  intro i
  let e := conicChartSections hDegree p hp i (hi i)
  exact smooth_via_affine_iso ((U i).ι ≫ projection q)
    (Scheme.Spec.mapIso e.toCommRingCatIso.op ≪≫ (conicOpen_affine q i).isoSpec.symm) (hs i)

private theorem conicSmooth₁ : SmoothOfRelativeDimension 1 (projection equation₁.{u}) :=
  conicSmooth homogeneous_q₁ conicPoint₁ rfl (not_mem_X toPolynomial_q₁) dehom₁_smooth

private theorem conicSmooth₂ : SmoothOfRelativeDimension 1 (projection equation₂.{u}) :=
  conicSmooth homogeneous_q₂ conicPoint₂ rfl (not_mem_X toPolynomial_q₂) dehom₂_smooth

section IntrinsicVectorFields

noncomputable section


variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

def regularVectorFields (X : Scheme.{u}) [IsIntegral X] :
    LieSubalgebra ℤ (Derivation ℤ X.functionField X.functionField) where
  carrier := {D | ∀ x : X, Set.MapsTo D
    (Set.range (algebraMap (X.presheaf.stalk x) X.functionField))
    (Set.range (algebraMap (X.presheaf.stalk x) X.functionField))}
  zero_mem' := by
    intro x z hz
    exact ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb x z hz
    obtain ⟨aa,haa⟩ := ha x hz
    obtain ⟨bb,hbb⟩ := hb x hz
    exact ⟨aa + bb, by simp [haa, hbb]⟩
  smul_mem' := by
    intro r a ha x z hz
    obtain ⟨aa,haa⟩ := ha x hz
    exact ⟨r • aa, by simp [haa]⟩
  lie_mem' := by
    intro a b ha hb x z hz
    obtain ⟨aa,haa⟩ := ha x (hb x hz)
    obtain ⟨bb,hbb⟩ := hb x (ha x hz)
    exact ⟨aa - bb, by simp [Derivation.commutator_apply, haa, hbb]⟩

def genericStalkIso (e : X ≅ Y) : Y.functionField ≅ X.functionField := by
  letI : IsOpenImmersion e.hom := inferInstance
  let h := genericPoint_eq_of_isOpenImmersion e.hom
  exact (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)) ≪≫
    asIso (e.hom.stalkMap (genericPoint X))

theorem genericStalkIso_comp (e : X ≅ Y) (x : X) (a : Y.presheaf.stalk (e.hom x)) :
    (genericStalkIso e).hom (algebraMap (Y.presheaf.stalk (e.hom x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (e.hom.stalkMap x a) := by
  letI : IsOpenImmersion e.hom := inferInstance
  let h := genericPoint_eq_of_isOpenImmersion e.hom
  let p := (genericPoint_spec X).specializes (show x ∈ (Set.univ : Set X) by trivial)
  have hcomp := e.hom.stalkSpecializes_stalkMap_apply (genericPoint X) x p a
  change (e.hom.stalkMap (genericPoint X))
    ((Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom
      (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) a)) =
    (X.presheaf.stalkSpecializes p) (e.hom.stalkMap x a)
  rw [← hcomp]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr_hom, ← ConcreteCategory.comp_apply]
  let q : e.hom (genericPoint X) ⤳ genericPoint Y := specializes_of_eq h
  let r : genericPoint Y ⤳ e.hom x := (genericPoint_spec Y).specializes trivial
  exact ConcreteCategory.congr_hom (Y.presheaf.stalkSpecializes_comp q r) a

variable {A B : Type*} [CommRing A] [CommRing B]

def conjugateDerivation (e : A ≃+* B) (D : Derivation ℤ A A) : Derivation ℤ B B := by
  let E := e.toIntAlgEquiv.toLinearEquiv
  refine ⟨E.toLinearMap.comp (D.toLinearMap.comp E.symm.toLinearMap), ?_, ?_⟩
  · change e (D (e.symm 1)) = 0
    simp
  · intro a b
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    simp [Derivation.leibniz, smul_eq_mul]

theorem conjugateDerivation_apply (e : A ≃+* B) (D : Derivation ℤ A A) (a : B) :
    conjugateDerivation e D a = e (D (e.symm a)) := rfl

def genericRingEquiv (e : X ≅ Y) : Y.functionField ≃+* X.functionField :=
  (genericStalkIso e).commRingCatIsoToRingEquiv

theorem genericRingEquiv_mapsTo (e : X ≅ Y) (x : X) :
    Set.MapsTo (genericRingEquiv e)
      (Set.range (algebraMap (Y.presheaf.stalk (e.hom x)) Y.functionField))
      (Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨e.hom.stalkMap x a, (genericStalkIso_comp e x a).symm⟩

theorem genericRingEquiv_symm_mapsTo (e : X ≅ Y) (x : X) :
    Set.MapsTo (genericRingEquiv e).symm
      (Set.range (algebraMap (X.presheaf.stalk x) X.functionField))
      (Set.range (algebraMap (Y.presheaf.stalk (e.hom x)) Y.functionField)) := by
  rintro _ ⟨a, rfl⟩
  let a' := (asIso (e.hom.stalkMap x)).inv a
  refine ⟨a', (RingEquiv.eq_symm_apply _).mpr ?_⟩
  change (genericStalkIso e).hom (algebraMap (Y.presheaf.stalk (e.hom x)) Y.functionField a') = _
  rw [genericStalkIso_comp]
  congr 1
  exact (ConcreteCategory.congr_hom (asIso (e.hom.stalkMap x)).inv_hom_id a)

def regularVectorFieldsIso (e : X ≅ Y) : regularVectorFields Y ≃ₗ⁅ℤ⁆ regularVectorFields X where
  toFun D := ⟨conjugateDerivation (genericRingEquiv e) D.val, by
    intro x z hz
    exact genericRingEquiv_mapsTo e x (D.property (e.hom x) (genericRingEquiv_symm_mapsTo e x hz))⟩
  invFun D := ⟨conjugateDerivation (genericRingEquiv e).symm D.val, by
    intro y z hz
    obtain ⟨x, hx⟩ := (Scheme.homeoOfIso e).surjective y
    change e.hom x = y at hx
    subst y
    exact genericRingEquiv_symm_mapsTo e x (D.property x (genericRingEquiv_mapsTo e x hz))⟩
  left_inv D := by
    apply Subtype.ext
    ext a
    simp [conjugateDerivation_apply]
  right_inv D := by
    apply Subtype.ext
    ext a
    simp [conjugateDerivation_apply]
  map_add' a b := by
    apply Subtype.ext
    ext z
    simp [conjugateDerivation_apply]
  map_smul' r a := by
    apply Subtype.ext
    ext z
    simp [conjugateDerivation_apply]
  map_lie' {a b} := by
    apply Subtype.ext
    ext z
    simp [conjugateDerivation_apply, Derivation.commutator_apply]

section AffinePreservation

variable (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U]
  (hU : IsAffineOpen U) (D : Derivation ℤ X.functionField X.functionField)

include hU

theorem regularToAffine (h : D ∈ regularVectorFields X) :
    Set.MapsTo D (Set.range (X.germToFunctionField U)) (Set.range (X.germToFunctionField U)) := by
  rintro _ ⟨s, rfl⟩
  let F := X.functionField
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  let t := D (X.germToFunctionField U s)
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(X,U)) t
  change t * X.germToFunctionField U b = X.germToFunctionField U a at hab
  have ha : a ∈ Ideal.span ({(b : Γ(X,U))} : Set Γ(X,U)) := by
    apply (hU.mem_ideal_iff).mpr
    intro x hx
    let i := X.presheaf.germ U x hx
    obtain ⟨zx, hz⟩ := h x ⟨i s, X.algebraMap_germ_eq_germToFunctionField hx s⟩
    rw [Ideal.map_span, Set.image_singleton]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨zx, ?_⟩
    apply IsFractionRing.injective (X.presheaf.stalk x) F
    rw [map_mul, X.algebraMap_germ_eq_germToFunctionField hx a,
      X.algebraMap_germ_eq_germToFunctionField hx b, hz]
    exact hab.symm.trans (mul_comm _ _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
  have hb : X.germToFunctionField U b ≠ 0 := (IsLocalization.map_units F b).ne_zero
  refine ⟨c, mul_right_cancel₀ hb ?_⟩
  calc
    X.germToFunctionField U c * X.germToFunctionField U b =
        X.germToFunctionField U a := by rw [hc, map_mul, mul_comm]
    _ = t * X.germToFunctionField U b := hab.symm

theorem affineToRegularAt (x : X) (hx : x ∈ U)
    (h : Set.MapsTo D (Set.range (X.germToFunctionField U))
      (Set.range (X.germToFunctionField U))) :
    Set.MapsTo D (Set.range (algebraMap (X.presheaf.stalk x) X.functionField))
      (Set.range (algebraMap (X.presheaf.stalk x) X.functionField)) := by
  rintro _ ⟨s, rfl⟩
  let F := X.functionField
  let x' : U := ⟨x,hx⟩
  let M := (hU.primeIdealOf x').asIdeal.primeCompl
  letI := X.presheaf.algebra_section_stalk x'
  letI := hU.isLocalization_stalk x'
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj M s
  let i := X.presheaf.germ U x hx
  let j := algebraMap (X.presheaf.stalk x) F
  change s * i b = i a at hab
  have hab' := congrArg j hab
  rw [map_mul] at hab'
  obtain ⟨da, hda⟩ := h ⟨a, rfl⟩
  obtain ⟨db, hdb⟩ := h ⟨b, rfl⟩
  obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) b
  change (↑u : X.presheaf.stalk x) = i b at hu
  have hdiff := congrArg D hab'
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hdiff
  have hdiff' : j (i b) * D (j s) = j (i da) - j s * j (i db) := by
    rw [X.algebraMap_germ_eq_germToFunctionField hx a,
      X.algebraMap_germ_eq_germToFunctionField hx b] at hdiff
    rw [X.algebraMap_germ_eq_germToFunctionField hx da,
      X.algebraMap_germ_eq_germToFunctionField hx db, X.algebraMap_germ_eq_germToFunctionField hx b, hda, hdb]
    linear_combination hdiff
  refine ⟨(i da - s * i db) * ↑u⁻¹, ?_⟩
  rw [map_mul, map_sub, map_mul, ← hdiff', ← hu]
  calc
    j (u : X.presheaf.stalk x) * D (j s) * j (↑u⁻¹ : X.presheaf.stalk x) =
        D (j s) * j (u : X.presheaf.stalk x) * j (↑u⁻¹ : X.presheaf.stalk x) := by
      rw [mul_comm (j (u : X.presheaf.stalk x))]
    _ = D (j s) := by rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

end AffinePreservation

end

end IntrinsicVectorFields

section Cross
open scoped Matrix
variable {B : Type*} [CommRing B]


private theorem cross_transform (T : Matrix (Fin 3) (Fin 3) B) (x y : Fin 3 → B) :
    Tᵀ *ᵥ ((T *ᵥ x) ⨯₃ (T *ᵥ y)) = T.det • (x ⨯₃ y) := by
  funext i
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Matrix.det_fin_three, Fin.sum_univ_three] <;> ring

private theorem cross_basis (i : Fin 3) :
    ∃ a b : Fin 3 → B, a ⨯₃ b = Pi.single i 1 := by
  fin_cases i
  · refine ⟨![0,1,0], ![0,0,1], ?_⟩
    funext j
    fin_cases j <;> simp [cross_apply, Pi.single_apply]
  · refine ⟨![0,0,1], ![1,0,0], ?_⟩
    funext j
    fin_cases j <;> simp [cross_apply, Pi.single_apply]
  · refine ⟨![1,0,0], ![0,1,0], ?_⟩
    funext j
    fin_cases j <;> simp [cross_apply, Pi.single_apply]

private theorem bracket_congruence
    (H₁ H₂ : Matrix (Fin 3) (Fin 3) B)
    (U : Matrix.GeneralLinearGroup (Fin 3) B)
    (h : ∀ a b : Fin 3 → B, U.val *ᵥ (H₁ *ᵥ (a ⨯₃ b)) =
      H₂ *ᵥ ((U.val *ᵥ a) ⨯₃ (U.val *ᵥ b))) :
    U.val * H₁ * U.valᵀ = U.val.det • H₂ := by
  let T := U.val
  let V := (U⁻¹).val
  have hTV : T * V = 1 := U.mul_inv
  have hVT : V * T = 1 := U.inv_mul
  have hVV (a : Fin 3 → B) : T *ᵥ (V *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, hTV, Matrix.one_mulVec]
  have hd : T.det * V.det = 1 := by rw [← Matrix.det_mul, hTV, Matrix.det_one]
  have hcross (a b : Fin 3 → B) :
      V.det • (Tᵀ *ᵥ (a ⨯₃ b)) = (V *ᵥ a) ⨯₃ (V *ᵥ b) := by
    have hs := congrArg (fun z ↦ Tᵀ *ᵥ z) (cross_transform V a b)
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hVT, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hs
    exact hs.symm
  ext i j
  obtain ⟨a,b,hj⟩ := cross_basis (B := B) j
  have hs := h (V *ᵥ a) (V *ᵥ b)
  change T *ᵥ (H₁ *ᵥ ((V *ᵥ a) ⨯₃ (V *ᵥ b))) =
    H₂ *ᵥ ((T *ᵥ (V *ᵥ a)) ⨯₃ (T *ᵥ (V *ᵥ b))) at hs
  rw [hVV, hVV, ← hcross, hj, Matrix.mulVec_smul, Matrix.mulVec_smul] at hs
  have ht := congrArg (fun z : Fin 3 → B ↦ T.det • z) hs
  change T.det • (V.det • (T *ᵥ (H₁ *ᵥ (Tᵀ *ᵥ Pi.single j 1)))) =
    T.det • (H₂ *ᵥ Pi.single j 1) at ht
  rw [smul_smul, hd, one_smul, ← Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at ht
  simpa only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.smul_apply, Pi.smul_apply] using congrFun ht i


end Cross

open scoped Matrix

set_option maxHeartbeats 3000000 in
private theorem bracket_equiv_similarity
    (T : (Fin 3 → R) ≃ₗ[ℤ] (Fin 3 → R))
    (h : ∀ a b, T (hessian₁ R *ᵥ (a ⨯₃ b)) =
      hessian₂ R *ᵥ ((T a) ⨯₃ (T b))) :
    ∃ (M : Matrix.GeneralLinearGroup (Fin 3) R) (m : Rˣ), ∀ v,
      form₁ (M.val *ᵥ v) = (m : R) * form₂ v := by
  have hscalar (r : R) (v : Fin 3 → R) : T (r • v) = r • T v := by
    obtain ⟨n,k,hk⟩ := clear_denominator r
    have hi (a : ℤ) (v : Fin 3 → R) : T ((a : R) • v) = (a : R) • T v := by
      have heq (w : Fin 3 → R) : a • w = (a : R) • w := by
        funext i
        change a • w i = (a : R) • w i
        exact (Int.cast_smul_eq_zsmul R a (w i)).symm
      rw [← heq, ← heq]
      exact T.map_smul a v
    have he (w : Fin 3 → R) : (11 : R)^n • (r • w) = (k : R) • w := by
      rw [smul_smul, mul_comm, hk]
    have hh := congrArg T (he v)
    rw [hi k] at hh
    have hh' : (11 : R)^n • T (r • v) = (k : R) • T v := by
      rw [← hh]
      have H := hi ((11 : ℤ)^n) (r • v)
      push_cast at H
      rw [← H, he]
    funext i
    apply mul_left_cancel₀ (pow_ne_zero n (show (11 : R) ≠ 0 by norm_num))
    exact (congrFun (hh'.trans (he (T v)).symm) i)
  let E : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R) :=
    { toEquiv := T.toEquiv
      map_add' := T.map_add
      map_smul' := hscalar }
  let F := LinearMap.toMatrix' (R := R) (m := Fin 3) (n := Fin 3)
  let U : Matrix.GeneralLinearGroup (Fin 3) R :=
    { val := F E.toLinearMap
      inv := F E.symm.toLinearMap
      val_inv := by
        change LinearMap.toMatrix' E.toLinearMap * LinearMap.toMatrix' E.symm.toLinearMap = _
        rw [← LinearMap.toMatrix'_comp]
        simp [F]
      inv_val := by
        change LinearMap.toMatrix' E.symm.toLinearMap * LinearMap.toMatrix' E.toLinearMap = _
        rw [← LinearMap.toMatrix'_comp]
        simp [F] }
  have hu (v : Fin 3 → R) : U.val *ᵥ v = T v := by
    change LinearMap.toMatrix' E.toLinearMap *ᵥ v = E v
    exact LinearMap.toMatrix'_mulVec E.toLinearMap v
  have hb := bracket_congruence (hessian₁ R) (hessian₂ R) U (by simpa only [hu] using h)
  let M : Matrix.GeneralLinearGroup (Fin 3) R :=
    { val := U.valᵀ
      inv := U.invᵀ
      val_inv := by rw [← Matrix.transpose_mul, U.inv_val, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, U.val_inv, Matrix.transpose_one] }
  refine ⟨M, Matrix.GeneralLinearGroup.det U, fun v ↦ ?_⟩
  have he₁ (w : Fin 3 → R) : dotProduct w (hessian₁ R *ᵥ w) = 2 * form₁ w := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessian₁, form₁, q₁,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring
  have he₂ (w : Fin 3 → R) : dotProduct w (hessian₂ R *ᵥ w) = 2 * form₂ w := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hessian₂, form₂, q₂,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring
  have hc := congrArg (fun N : Matrix (Fin 3) (Fin 3) R ↦ dotProduct v (N *ᵥ v)) hb
  change dotProduct v ((U.val * hessian₁ R * U.valᵀ) *ᵥ v) =
    dotProduct v ((U.val.det • hessian₂ R) *ᵥ v) at hc
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm (hessian₁ R *ᵥ _), he₁, Matrix.smul_mulVec, dotProduct_smul, he₂] at hc
  change form₁ (U.valᵀ *ᵥ v) = U.val.det * form₂ v
  apply mul_left_cancel₀ (a := (2 : R)) (by norm_num)
  rw [smul_eq_mul, ← mul_assoc, mul_comm U.val.det 2, mul_assoc] at hc
  exact hc

private theorem vanishingGeneric_image {T : Scheme.{u}} {x : T}
    {Z : TopologicalSpace.Closeds T} (hx : IsGenericPoint x (Z : Set T))
    [IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme] :
    (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal Z).subscheme) = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let Y := I.subscheme
  let y : Y := ⟨x, by
    change x ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set T)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx.mem⟩
  have hy : IsGenericPoint y (Set.univ : Set Y) := by
    rw [isGenericPoint_def, I.subschemeι.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton]
    change Subtype.val ⁻¹' closure {x} = Set.univ
    rw [hx.def]
    apply Set.eq_univ_of_forall
    intro t
    have ht : t.val ∈ I.support := t.property
    change t.val ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set T) at ht
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at ht
  have hg : genericPoint Y = y := (genericPoint_spec Y).eq hy
  change I.subschemeι (genericPoint Y) = x
  rw [hg]
  rfl

private theorem conicGeneric_image {q : poly A.{u}} [IsIntegral (conic q)]
    (p : ProjectiveSpectrum projectiveGrading.{u})
    (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) :
    (conicIdeal q).subschemeι (genericPoint (conic q)) = p := by
  letI : IsIntegral (Scheme.IdealSheafData.vanishingIdeal (conicClosed q)).subscheme :=
    (inferInstance : IsIntegral (conic q))
  exact vanishingGeneric_image (T := ambient.{u}) (Z := conicClosed q) (conicPoint_generic p hp)

noncomputable section

section CoordinateRatios

local instance : AddSubgroupClass (Submodule (BaseRing.{u} 11) (poly A.{u})) (poly A.{u}) :=
  Submodule.addSubgroupClass

noncomputable local instance : GradedAlgebra
    (MvPolynomial.homogeneousSubmodule (Fin 3) (BaseRing.{u} 11)) := MvPolynomial.gradedAlgebra

variable {q : poly A.{u}} [IsIntegral (conic q)]

private def conicRatios (i : Fin 3) [Nonempty (conicOpen q i)] :
    poly A.{u} →+* (conic q).functionField :=
  ((conic q).germToFunctionField (conicOpen q i)).hom.comp
    (((conicIdeal q).subschemeι.app (conicChartOpen i).1).hom.comp
      ((Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)).hom.comp
        (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i))))

private theorem conicRatios_self (i : Fin 3) [Nonempty (conicOpen q i)] :
    conicRatios (q := q) i (X i) = 1 := by
  let F := ((conic q).germToFunctionField (conicOpen q i)).hom.comp
    (((conicIdeal q).subschemeι.app (conicChartOpen i).1).hom.comp
      (Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)).hom)
  have h := degOneNorm_x (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i)
  exact (congrArg F h).trans (map_one F)

private def conicBasePoint : ProjectiveSpectrum (mvGr A.{u} (Fin 3)) :=
  (conicIdeal q).subschemeι (genericPoint (conic q))

private def ratiosAtGeneric :
    AtPrime (mvGr A.{u} (Fin 3)) (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal →+*
        (conic q).functionField :=
  (((conicIdeal q).subschemeι.stalkMap (genericPoint (conic q))).hom).comp
    (Proj.stalkIso' (A := poly A.{u}) (mvGr A.{u} (Fin 3)) _).symm.toRingHom

private theorem conicRatios_eq (i : Fin 3) [Nonempty (conicOpen q i)]
    (z : poly A.{u}) :
    conicRatios (q := q) i z =
      ratiosAtGeneric (mapId (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (Submonoid.powers_le.mpr
        (((genericPoint_spec (conic q)).mem_open_set_iff (conicOpen q i).isOpen).mpr (by simpa using (inferInstance : Nonempty (conicOpen q i)))))
        (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) z)) := by
  let y := genericPoint (conic q)
  let a := Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
    (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) z)
  have h : y ∈ conicOpen q i := ((genericPoint_spec (conic q)).mem_open_set_iff (conicOpen q i).isOpen).mpr (by simpa using (inferInstance : Nonempty (conicOpen q i)))
  change (conic q).presheaf.germ (conicOpen q i) y h
     ((conicIdeal q).subschemeι.app (conicChartOpen i).1 a) = _
  refine (Scheme.Hom.germ_stalkMap_apply ((conicIdeal q).subschemeι) (conicChartOpen i).1 y h a).symm.trans ?_
  have he := ConcreteCategory.congr_hom
    (ProjectiveSpectrum.Proj.awayToSection_germ (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
      ((conicIdeal q).subschemeι y) h)
    (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) z)
  change (ambient.{u}).presheaf.germ (conicChartOpen i).1 ((conicIdeal q).subschemeι y) h a = _ at he
  exact congrArg ((conicIdeal q).subschemeι.stalkMap y) he

private theorem conicSection_ratios
    (hDegree : q.IsHomogeneous 2) (p : ProjectiveSpectrum projectiveGrading.{u})
    (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) (i : Fin 3)
    (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal)
    {n : ℕ} {r : poly A.{u}} (hr : r.IsHomogeneous n) :
    conicChartSections hDegree p hp i hi
      ((conicIdeal q).subschemeι.app (conicChartOpen i).1
        (Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
          (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) r))) =
      Ideal.Quotient.mk _ (dehom i r) := by
  let I := conicIdeal q
  let U := conicChartOpen.{u} i
  let e := (I.subschemeObjIso U).commRingCatIsoToRingEquiv
  let a : Γ(ambient.{u},U.1) := Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
    (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) r)
  have he : I.subschemeι.app U.1 a = e.symm (Ideal.Quotient.mk (I.ideal U) a) :=
    ConcreteCategory.congr_hom (I.subschemeι_app U) a
  change conicChartRingEquiv hDegree p hp i hi (e (I.subschemeι.app U.1 a)) = _
  rw [he, RingEquiv.apply_symm_apply]
  unfold conicChartRingEquiv
  simp only [RingEquiv.trans_apply, Ideal.quotientEquiv_symm_mk, Ideal.quotientEquiv_mk]
  change Ideal.Quotient.mk _ ((chartEquiv i)
    ((Proj.basicOpenIsoAway (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
      (mvHX (B := A.{u}) i) (by decide)).commRingCatIsoToRingEquiv.symm a)) = _
  have ha : (Proj.basicOpenIsoAway (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
      (mvHX (B := A.{u}) i) (by decide)).commRingCatIsoToRingEquiv.symm a =
      degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) r :=
    RingEquiv.symm_apply_apply _ _
  rw [ha]
  exact congrArg (Ideal.Quotient.mk _) (dehomAway_norm i hr)

end CoordinateRatios

section PolynomialCoordinates

open scoped Polynomial

variable {B : Type*} [CommRing B]

open ConicAlgebraAux

private def coordinatePoly (i : Fin 3) : MvPolynomial {j // j ≠ i} B ≃+* B[X][X] :=
  (renameEquiv B (finSuccAboveEquiv i).symm).toRingEquiv.trans
    ((MvPolynomial.finSuccEquiv B 1).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv B (Fin 1)).toRingEquiv))

private theorem coordinatePoly_C (i : Fin 3) (a : B) :
    coordinatePoly i (C a) = Polynomial.C (Polynomial.C a) := by
  unfold coordinatePoly
  simp only [RingEquiv.trans_apply]
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv B 1)
    ((renameEquiv B (finSuccAboveEquiv i).symm) (C a))) = _
  rw [renameEquiv_apply, rename_C, MvPolynomial.finSuccEquiv_apply, eval₂Hom_C]
  rw [RingHom.comp_apply, Polynomial.map_C]
  change Polynomial.C (MvPolynomial.uniqueAlgEquiv B (Fin 1) (C a)) = _
  congr 1
  exact (MvPolynomial.uniqueAlgEquiv B (Fin 1)).commutes a

private theorem coordinatePoly_X (i : Fin 3) (k : Fin 2) :
    coordinatePoly (B := B) i (X (finSuccAboveEquiv i k)) =
      if k = 0 then Polynomial.X else Polynomial.C Polynomial.X := by
  unfold coordinatePoly
  simp only [RingEquiv.trans_apply]
  change Polynomial.map _ ((MvPolynomial.finSuccEquiv B 1)
    ((renameEquiv B (finSuccAboveEquiv i).symm) (X (finSuccAboveEquiv i k)))) = _
  rw [renameEquiv_apply, rename_X, Equiv.symm_apply_apply]
  fin_cases k
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv B 1 (X 0)) = _
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
    rfl
  · change Polynomial.map _ (MvPolynomial.finSuccEquiv B 1 (X (Fin.succ (0 : Fin 1)))) = _
    rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    simp [MvPolynomial.uniqueAlgEquiv]
private theorem coordinatePoly_dehom₁ (a b c d : B) :
    coordinatePoly (1 : Fin 3) (dehom (1 : Fin 3) (conicForm (C a) (C b) (C c) (C d) (X 0) (X 1) (X 2))) =
      conicPoly a b c d 1 := by
  have h0 : (⟨0, by decide⟩ : {j : Fin 3 // j ≠ 1}) = finSuccAboveEquiv (1 : Fin 3) 0 := rfl
  have h2 : (⟨2, by decide⟩ : {j : Fin 3 // j ≠ 1}) = finSuccAboveEquiv (1 : Fin 3) 1 := rfl
  simp [conicForm, conicPoly, dehom, h0, h2, coordinatePoly_C, coordinatePoly_X]
  ring

private theorem coordinatePoly_dehom₂ (a b c d : B) :
    coordinatePoly (2 : Fin 3) (dehom (2 : Fin 3) (conicForm (C a) (C b) (C c) (C d) (X 0) (X 1) (X 2))) =
      conicPoly b a c 1 d := by
  have h0 : (⟨0, by decide⟩ : {j : Fin 3 // j ≠ 2}) = finSuccAboveEquiv (2 : Fin 3) 0 := rfl
  have h1 : (⟨1, by decide⟩ : {j : Fin 3 // j ≠ 2}) = finSuccAboveEquiv (2 : Fin 3) 1 := rfl
  simp [conicForm, conicPoly, dehom, h0, h1, coordinatePoly_C, coordinatePoly_X]
  ring

private def coordinateQuotient {i : Fin 3} {r : MvPolynomial {j // j ≠ i} B} {p : B[X][X]}
    (hp : coordinatePoly i r = p) : hypersurfaceRing r ≃+* AdjoinRoot p :=
  Ideal.quotientEquiv _ _ (coordinatePoly i) (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {p} = Ideal.span {coordinatePoly i r}
    rw [hp])

end PolynomialCoordinates

section ChartTransition

local instance : AddSubgroupClass (Submodule (BaseRing.{u} 11) (poly A.{u})) (poly A.{u}) :=
  Submodule.addSubgroupClass
noncomputable local instance : GradedAlgebra
    (MvPolynomial.homogeneousSubmodule (Fin 3) (BaseRing.{u} 11)) := MvPolynomial.gradedAlgebra

open HomogeneousLocalization

variable {q : poly A.{u}} [IsIntegral (conic q)]

private theorem conicChart_nonempty (p : ProjectiveSpectrum projectiveGrading.{u})
    (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q}) (i : Fin 3)
    (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal) :
    Nonempty (conicOpen q i) := by
  refine ⟨⟨genericPoint (conic q), ?_⟩⟩
  have he : conicBasePoint (q := q) = p := conicGeneric_image p hp
  change X (R := A.{u}) i ∉ (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal
  rwa [he]

private def chartGenMem (i : Fin 3) [Nonempty (conicOpen q i)] :
    X (R := A.{u}) i ∈ (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal.primeCompl :=
  ((genericPoint_spec (conic q)).mem_open_set_iff (conicOpen q i).isOpen).mpr
    (by simpa using (inferInstance : Nonempty (conicOpen q i)))

private noncomputable def chartHomFrac (i : Fin 3) [Nonempty (conicOpen q i)] :
    poly A.{u} →+* AtPrime (mvGr A.{u} (Fin 3)) (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal :=
  (mapId (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (Submonoid.powers_le.mpr (chartGenMem (q := q) i))).comp
    (degOneNorm (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i))

private theorem chartHomFrac_val (i : Fin 3) [Nonempty (conicOpen q i)]
    {n : ℕ} {r : poly A.{u}} (hr : r.IsHomogeneous n) :
    (chartHomFrac (q := q) i r).val =
      Localization.mk r (⟨X (R := A.{u}) i ^ n, (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal.primeCompl.pow_mem
        (chartGenMem (q := q) i) n⟩ :
          (conicBasePoint (q := q)).asHomogeneousIdeal.toIdeal.primeCompl) := by
  unfold chartHomFrac
  have h : r ∈ mvGr A.{u} (Fin 3) n := hr
  rw [RingHom.comp_apply, degOneNorm_apply _ _ h]
  rfl

private theorem conicRatios_transition [Nonempty (conicOpen q 1)] [Nonempty (conicOpen q 2)] :
    (∀ b : A.{u}, conicRatios (q := q) 1 (C b) = conicRatios (q := q) 2 (C b)) ∧
    conicRatios (q := q) 2 (X 1) * conicRatios (q := q) 1 (X 2) = 1 ∧
    conicRatios (q := q) 2 (X 0) * conicRatios (q := q) 1 (X 2) =
      conicRatios (q := q) 1 (X 0) := by
  have hv (i : Fin 3) [Nonempty (conicOpen q i)] (r : poly A.{u}) :
      conicRatios i r = ratiosAtGeneric (chartHomFrac (q := q) i r) := conicRatios_eq i r
  refine ⟨?_, ?_, ?_⟩
  · intro b
    rw [hv, hv]
    congr 1
    apply val_injective
    rw [chartHomFrac_val _ (isHomogeneous_C (Fin 3) b), chartHomFrac_val _ (isHomogeneous_C (Fin 3) b)]
    rfl
  · rw [hv, hv, ← map_mul, ← map_one ratiosAtGeneric]
    congr 1
    apply val_injective
    rw [val_mul, val_one, chartHomFrac_val _ (isHomogeneous_X _ _),
      chartHomFrac_val _ (isHomogeneous_X _ _), Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  · rw [hv, hv, hv, ← map_mul]
    congr 1
    apply val_injective
    rw [val_mul, chartHomFrac_val _ (isHomogeneous_X _ _),
      chartHomFrac_val _ (isHomogeneous_X _ _), chartHomFrac_val _ (isHomogeneous_X _ _),
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm, mul_left_comm]⟩

end ChartTransition

section AdjoinChart

open scoped Polynomial

variable {q : poly A.{u}} [IsIntegral (conic q)]
variable (hDegree : q.IsHomogeneous 2)
variable (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
variable (i : Fin 3) (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal)
variable {P : A.{u}[X][X]} (hP : coordinatePoly i (dehom i q) = P)

private noncomputable def chartAdjoinEquiv : Γ(conic q, conicOpen q i) ≃+* AdjoinRoot (R := Polynomial A.{u}) P :=
  (conicChartSections hDegree p hp i hi).trans (coordinateQuotient hP)

variable [Nonempty (conicOpen q i)]

private noncomputable def chartMap : AdjoinRoot (R := Polynomial A.{u}) P →+* (conic q).functionField :=
  ((conic q).germToFunctionField (conicOpen q i)).hom.comp
    (chartAdjoinEquiv hDegree p hp i hi hP).symm.toRingHom

private theorem chartMap_injective : Function.Injective (chartMap hDegree p hp i hi hP) :=
  ((conic q).germToFunctionField_injective (conicOpen q i)).comp
    (chartAdjoinEquiv hDegree p hp i hi hP).symm.injective

private theorem chartMap_range :
    ((chartMap hDegree p hp i hi hP).range : Set (conic q).functionField) =
      Set.range ((conic q).germToFunctionField (conicOpen q i)) := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨chartAdjoinEquiv hDegree p hp i hi hP s, ?_⟩
    change (conic q).germToFunctionField (conicOpen q i)
      ((chartAdjoinEquiv hDegree p hp i hi hP).symm (chartAdjoinEquiv hDegree p hp i hi hP s)) = _
    rw [RingEquiv.symm_apply_apply]

set_option maxHeartbeats 1400000 in
private theorem chartMap_fraction :
    letI := (chartMap hDegree p hp i hi hP).toAlgebra
    IsFractionRing (AdjoinRoot (R := Polynomial A.{u}) P) (conic q).functionField := by
  letI := functionField_isFractionRing_of_isAffineOpen (conic q) (conicOpen q i) (conicOpen_affine q i)
  letI := (chartMap hDegree p hp i hi hP).toAlgebra
  exact IsFractionRing.of_ringEquiv_left (chartAdjoinEquiv hDegree p hp i hi hP).symm (fun _ ↦ rfl)

set_option maxHeartbeats 1400000 in
private theorem chartMap_mk {n : ℕ} {r : poly A.{u}} (hr : r.IsHomogeneous n) :
    chartMap hDegree p hp i hi hP (AdjoinRoot.mk (R := Polynomial A.{u}) P (coordinatePoly i (dehom i r))) =
      conicRatios (q := q) i r := by
  let a : Γ(conic q, conicOpen q i) := (conicIdeal q).subschemeι.app (conicChartOpen i).1
    (Proj.awayToSection (A := poly A.{u}) (mvGr A.{u} (Fin 3)) (X (R := A.{u}) i)
      (degOneNorm (S := poly A.{u}) (mvGr A.{u} (Fin 3)) (mvHX (B := A.{u}) i) r))
  have ha : chartAdjoinEquiv hDegree p hp i hi hP a =
      AdjoinRoot.mk (R := Polynomial A.{u}) P (coordinatePoly i (dehom i r)) := by
    change coordinateQuotient hP (conicChartSections hDegree p hp i hi a) = _
    rw [conicSection_ratios hDegree p hp i hi hr]
    exact Ideal.quotientEquiv_mk _ _ _ _ _
  rw [← ha]
  change (conic q).germToFunctionField (conicOpen q i)
    ((chartAdjoinEquiv hDegree p hp i hi hP).symm (chartAdjoinEquiv hDegree p hp i hi hP a)) =
      (conic q).germToFunctionField (conicOpen q i) a
  rw [RingEquiv.symm_apply_apply]

end AdjoinChart

section IdentifyRegularDerivations

open ConicAlgebraAux
open scoped Matrix

variable {T : Scheme.{u}} [IsIntegral T] [CharZero T.functionField]
variable {B : Type*} [CommRing B] [IsDomain B]
variable {a b c d : B}
variable {U V : T.Opens} [Nonempty U] [Nonempty V]
variable (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcover : ∀ x : T, x ∈ U ∨ x ∈ V)
variable (j : AdjoinRoot (conicPoly a b c d 1) →+* T.functionField)
variable (k : AdjoinRoot (conicPoly b a c 1 d) →+* T.functionField)
variable (hj : Function.Injective j)
variable (hfrac : @IsFractionRing (AdjoinRoot (conicPoly a b c d 1)) _ T.functionField _ j.toAlgebra)
variable (hjU : (j.range : Set T.functionField) = Set.range (T.germToFunctionField U))
variable (hkV : (k.range : Set T.functionField) = Set.range (T.germToFunctionField V))
variable (hz : cZ j ≠ 0)
variable (hbase : chartCoefficient k = cBase j)
variable (hr : chartRoot k = cX j / cZ j) (hw : chartParameter k = (cZ j)⁻¹)
variable (hcoeff : ∀ D : Derivation ℤ T.functionField T.functionField, ∀ t : B, D (cBase j t) = 0)
variable (hY : ∃ u ∈ j.range, ∃ v ∈ j.range, u*cDx j + v*cDz j = 1)
variable (hZ : ∃ u ∈ k.range, ∃ v ∈ k.range,
  u*(2*chartRoot k+cBase j b+cBase j a*chartParameter k) +
    v*(2*chartParameter k+cBase j a*chartRoot k+cBase j c) = 1)

include hU hV hcover hj hfrac hjU hkV hz hbase hr hw hcoeff hY hZ in
private theorem identifyRegularDerivations :
    ∃ E : (Fin 3 → B) ≃ₗ[ℤ] regularVectorFields T,
      ∀ v w, ⁅E v, E w⁆ = E (conicHessian a b c d *ᵥ (v ⨯₃ w)) := by
  obtain ⟨δ, hδC, hδz, hδx⟩ := conicChart_derivation j hfrac
  have hD (v : Fin 3 → B) : conicLinearForm j v • δ ∈ regularVectorFields T := by
    have ⟨hY', hZ'⟩ := conicDerivation_preserves j k hz hbase hr hw δ hδC hδz hδx v
    intro x
    rcases hcover x with hx | hx
    · exact affineToRegularAt T U hU _ x hx (hjU ▸ hY')
    · exact affineToRegularAt T V hV _ x hx (hkV ▸ hZ')
  let F : (Fin 3 → B) →ₗ[ℤ] regularVectorFields T :=
    { toFun := fun v ↦ ⟨conicLinearForm j v • δ, hD v⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        ext x
        change (conicLinearForm j (v + w) * δ x) =
          conicLinearForm j v * δ x + conicLinearForm j w * δ x
        simp only [conicLinearForm, Pi.add_apply, map_add]
        ring
      map_smul' := by
        intro r v
        apply Subtype.ext
        ext x
        change conicLinearForm j (r • v) * δ x = r • (conicLinearForm j v * δ x)
        simp only [conicLinearForm, Pi.smul_apply, ← Int.cast_smul_eq_zsmul B,
          ← Int.cast_smul_eq_zsmul T.functionField, smul_eq_mul, map_mul, map_intCast]
        ring }
  have hF : Function.Bijective F := by
    constructor
    · intro v w h
      have he := congrArg (fun D : regularVectorFields T ↦ D.val (cZ j)) h
      change conicLinearForm j v * δ (cZ j) = conicLinearForm j w * δ (cZ j) at he
      rw [hδz] at he
      exact conicLinearForm_injective j hj (mul_right_cancel₀ (conicDx_ne_zero j hj) he)
    · intro D
      have hDY := regularToAffine T U hU D.val D.property
      have hDZ := regularToAffine T V hV D.val D.property
      obtain ⟨v, hv⟩ := conicDerivation_surjective j k hj hz hbase hr hw hfrac δ hδC hδz hδx hY hZ
        D.val (hcoeff D.val) (hjU.symm ▸ hDY) (hkV.symm ▸ hDZ)
      exact ⟨v, Subtype.ext hv.symm⟩
  refine ⟨LinearEquiv.ofBijective F hF, fun v w ↦ Subtype.ext ?_⟩
  exact conicBracket j δ hδC hδz hδx v w

end IdentifyRegularDerivations

section ConicRegular

open ConicAlgebraAux
open scoped Polynomial Matrix

private theorem base_clear_denominator (x : A.{u}) :
    ∃ (n : ℕ) (k : ℤ), x * (11 : A.{u})^n = k := by
  let e : R ≃+* A.{u} := ULift.ringEquiv.symm
  obtain ⟨n,k,h⟩ := clear_denominator (e.symm x)
  refine ⟨n,k,?_⟩
  simpa only [map_mul, map_pow, map_ofNat, map_intCast, RingEquiv.apply_symm_apply] using congrArg e h

private theorem conicTwoCover {q : poly A.{u}} {a b c d : A.{u}}
    (hq : q = conicForm (C a) (C b) (C c) (C d) (X 0) (X 1) (X 2))
    (x : conic q) : x ∈ conicOpen q 1 ∨ x ∈ conicOpen q 2 := by
  let y : ProjectiveSpectrum projectiveGrading.{u} := (conicIdeal q).subschemeι x
  let I := y.asHomogeneousIdeal.toIdeal
  by_contra h
  push_neg at h
  have hm₁ : X (R := A.{u}) 1 ∈ I := by
    by_contra hn
    exact h.1 (show x ∈ conicOpen q 1 from hn)
  have hm₂ : X (R := A.{u}) 2 ∈ I := by
    by_contra hn
    exact h.2 (show x ∈ conicOpen q 2 from hn)
  have hqmem : q ∈ I := by
    have ht : (y : ambient.{u}) ∈ ((conicIdeal q).support : Set ambient.{u}) := x.property
    have hs : ((conicIdeal q).support : Set ambient.{u}) = (conicClosed q : Set ambient.{u}) :=
      Scheme.IdealSheafData.coe_support_vanishingIdeal (conicClosed q)
    have hm := (congrArg (fun S : Set ambient.{u} ↦ (y : ambient.{u}) ∈ S) hs).mp ht
    exact hm (Set.mem_singleton q)
  have hI : I.IsPrime := y.isPrime
  have h0 : X (R := A.{u}) 0 ∈ I := by
    apply hI.mem_of_pow_mem 2
    have h1 := I.pow_mem_of_mem hm₁ 2 (by decide)
    have h2 := I.mul_mem_left (C d) (I.pow_mem_of_mem hm₂ 2 (by decide))
    have ha := I.mul_mem_left (C a * X 0) hm₁
    have hb := I.mul_mem_left (C b * X 0) hm₂
    have hc := I.mul_mem_left (C c * X 1) hm₂
    convert I.sub_mem (I.sub_mem (I.sub_mem (I.sub_mem (I.sub_mem hqmem h1) h2) ha) hb) hc using 1
    rw [hq]
    unfold conicForm
    ring
  obtain ⟨i, hi⟩ := ambientChartCover (y : ambient.{u})
  change X (R := A.{u}) i ∉ I at hi
  exact hi (by fin_cases i; exact h0; exact hm₁; exact hm₂)

private theorem conicGradient {B : Type*} [CommRing B] (a b c d : B) (j : Fin 3) :
    pderiv j (conicForm (C a) (C b) (C c) (C d) (X 0) (X 1) (X 2)) =
      ![2*X 0 + C a*X 1 + C b*X 2, 2*X 1 + C a*X 0 + C c*X 2,
        2*C d*X 2 + C b*X 0 + C c*X 1] j := by
  fin_cases j <;> simp [conicForm, pderiv_pow, pderiv_mul, Pi.single_apply] <;> ring

set_option maxHeartbeats 1000000 in
private theorem chartBezout {q : poly A.{u}} [IsIntegral (conic q)]
    (hd : q.IsHomogeneous 2)
    (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
    (i : Fin 3) (hi : X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal)
    [Nonempty (conicOpen q i)] {P : A.{u}[X][X]} (hP : coordinatePoly i (dehom i q) = P)
    (hs : Ideal.span (Set.range (fun j : {j // j ≠ i} ↦
      Ideal.Quotient.mk (Ideal.span {dehom i q}) (pderiv j (dehom i q)))) = ⊤)
    (j₀ j₁ : {j // j ≠ i}) (h : ∀ j : {j // j ≠ i}, j = j₀ ∨ j = j₁) :
    ∃ u ∈ (chartMap hd p hp i hi hP).range, ∃ v ∈ (chartMap hd p hp i hi hP).range,
      u * conicRatios (q := q) i (pderiv j₀.1 q) +
        v * conicRatios (q := q) i (pderiv j₁.1 q) = 1 := by
  let J := chartMap hd p hp i hi hP
  let e := coordinateQuotient hP
  let s (j : {j // j ≠ i}) := Ideal.Quotient.mk (Ideal.span {dehom i q}) (pderiv j (dehom i q))
  have he : Set.range s = {s j₀, s j₁} := by
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      rcases h j with rfl | rfl <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨j₀, rfl⟩
      · exact ⟨j₁, rfl⟩
  change Ideal.span (Set.range s) = ⊤ at hs
  rw [he, Ideal.eq_top_iff_one, Ideal.mem_span_pair] at hs
  obtain ⟨u,v,huv⟩ := hs
  have hval (j : {j // j ≠ i}) : J (e (s j)) = conicRatios (q := q) i (pderiv j.1 q) := by
    change J (coordinateQuotient hP (Ideal.Quotient.mk _ (pderiv j (dehom i q)))) = _
    rw [pderiv_dehom i j q]
    exact chartMap_mk hd p hp i hi hP (hd.pderiv (i := j.1))
  refine ⟨J (e u), ⟨_,rfl⟩, J (e v), ⟨_,rfl⟩, ?_⟩
  simpa only [map_add, map_mul, map_one, hval] using congrArg (fun z ↦ J (e z)) huv

end ConicRegular

section ConcreteLieModels

open ConicAlgebraAux
open scoped Polynomial Matrix

set_option maxHeartbeats 2600000 in
private theorem conicLieModel (a b c d : A.{u})
    {q : poly A.{u}} [IsIntegral (conic q)]
    (hq : q = conicForm (C a) (C b) (C c) (C d) (X 0) (X 1) (X 2))
    (hd : q.IsHomogeneous 2)
    (p : ProjectiveSpectrum projectiveGrading.{u}) (hp : p.asHomogeneousIdeal.toIdeal = Ideal.span {q})
    (hn : ∀ i : Fin 3, X (R := A.{u}) i ∉ p.asHomogeneousIdeal.toIdeal)
    (hs : ∀ i : Fin 3, Ideal.span (Set.range (fun j : {j // j ≠ i} ↦
      Ideal.Quotient.mk (Ideal.span {dehom i q}) (pderiv j (dehom i q)))) = ⊤) :
    ∃ E : (Fin 3 → A.{u}) ≃ₗ[ℤ] regularVectorFields (conic q),
      ∀ v w, ⁅E v, E w⁆ = E (conicHessian a b c d *ᵥ (v ⨯₃ w)) := by
  letI := conicChart_nonempty p hp 1 (hn 1)
  letI := conicChart_nonempty p hp 2 (hn 2)
  have hP₁ : coordinatePoly (1 : Fin 3) (dehom (1 : Fin 3) q) = conicPoly a b c d 1 := by
    rw [hq]
    exact coordinatePoly_dehom₁ a b c d
  have hP₂ : coordinatePoly (2 : Fin 3) (dehom (2 : Fin 3) q) = conicPoly b a c 1 d := by
    rw [hq]
    exact coordinatePoly_dehom₂ a b c d
  let j := chartMap hd p hp 1 (hn 1) hP₁
  let k := chartMap hd p hp 2 (hn 2) hP₂
  have hj := chartMap_injective hd p hp 1 (hn 1) hP₁
  have hf := chartMap_fraction hd p hp 1 (hn 1) hP₁
  have hC₁ (t : A.{u}) : cBase j t = conicRatios (q := q) 1 (C t) := by
    have h := chartMap_mk hd p hp 1 (hn 1) hP₁ (isHomogeneous_C (Fin 3) t)
    rw [dehom_C, coordinatePoly_C] at h
    exact h
  have hC₂ (t : A.{u}) : chartCoefficient k t = conicRatios (q := q) 2 (C t) := by
    have h := chartMap_mk hd p hp 2 (hn 2) hP₂ (isHomogeneous_C (Fin 3) t)
    rw [dehom_C, coordinatePoly_C] at h
    exact h
  have h0₁ : cX j = conicRatios (q := q) 1 (X 0) := by
    have h := chartMap_mk hd p hp 1 (hn 1) hP₁ (isHomogeneous_X A.{u} 0)
    simpa [dehom, show (⟨0, by decide⟩ : {r : Fin 3 // r ≠ 1}) = finSuccAboveEquiv (1 : Fin 3) 0 from rfl,
      coordinatePoly_X, chartRoot] using h
  have h2₁ : cZ j = conicRatios (q := q) 1 (X 2) := by
    have h := chartMap_mk hd p hp 1 (hn 1) hP₁ (isHomogeneous_X A.{u} 2)
    simpa [dehom, show (⟨2, by decide⟩ : {r : Fin 3 // r ≠ 1}) = finSuccAboveEquiv (1 : Fin 3) 1 from rfl,
      coordinatePoly_X, chartParameter] using h
  have h0₂ : chartRoot k = conicRatios (q := q) 2 (X 0) := by
    have h := chartMap_mk hd p hp 2 (hn 2) hP₂ (isHomogeneous_X A.{u} 0)
    simpa [dehom, show (⟨0, by decide⟩ : {r : Fin 3 // r ≠ 2}) = finSuccAboveEquiv (2 : Fin 3) 0 from rfl,
      coordinatePoly_X, chartRoot] using h
  have h1₂ : chartParameter k = conicRatios (q := q) 2 (X 1) := by
    have h := chartMap_mk hd p hp 2 (hn 2) hP₂ (isHomogeneous_X A.{u} 1)
    simpa [dehom, show (⟨1, by decide⟩ : {r : Fin 3 // r ≠ 2}) = finSuccAboveEquiv (2 : Fin 3) 1 from rfl,
      coordinatePoly_X, chartParameter] using h
  have h1₁ := conicRatios_self (q := q) 1
  have h2₂ := conicRatios_self (q := q) 2
  obtain ⟨hC, hI, hX⟩ := conicRatios_transition (q := q)
  rw [← h1₂, ← h2₁] at hI
  rw [← h0₂, ← h2₁, ← h0₁] at hX
  have hz : cZ j ≠ 0 := by intro h; simp [h] at hI
  have hbase : chartCoefficient k = cBase j := RingHom.ext fun t ↦ (hC₂ t).trans ((hC t).symm.trans (hC₁ t).symm)
  have hr : chartRoot k = cX j / cZ j := (eq_div_iff_mul_eq hz).mpr hX
  have hw : chartParameter k = (cZ j)⁻¹ := by
    apply mul_right_cancel₀ hz
    rw [hI, inv_mul_cancel₀ hz]
  let i : R ≃+* A.{u} := ULift.ringEquiv.symm
  letI : CharZero A.{u} := charZero_of_injective_ringHom (f := i.toRingHom) i.injective
  have hdeg : (conicPoly a b c d 1).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (conicPoly_monic a b c d 1)),
      conicPoly_degree]
    decide
  have hjC : Function.Injective (cBase j) :=
    hj.comp ((AdjoinRoot.of.injective_of_degree_ne_zero hdeg).comp Polynomial.C_injective)
  letI : CharZero (conic q).functionField :=
    charZero_of_injective_ringHom (f := cBase j) hjC
  have hgrad (t : Fin 3) := (congrArg (pderiv t) hq).trans (conicGradient a b c d t)
  have hdx : pderiv (0 : Fin 3) q = 2 * X 0 + C a * X 1 + C b * X 2 := hgrad 0
  have hdy : pderiv (1 : Fin 3) q = 2 * X 1 + C a * X 0 + C c * X 2 := hgrad 1
  have hdz : pderiv (2 : Fin 3) q = 2 * C d * X 2 + C b * X 0 + C c * X 1 := hgrad 2
  have hY : ∃ u ∈ j.range, ∃ v ∈ j.range, u * cDx j + v * cDz j = 1 := by
    obtain ⟨u,hu,v,hv,he⟩ := chartBezout hd p hp 1 (hn 1) hP₁ (hs 1)
      ⟨0, by decide⟩ ⟨2, by decide⟩ (by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl rfl
        · exact (hi rfl).elim
        · exact Or.inr rfl)
    refine ⟨u,hu,v,hv,?_⟩
    rw [hdx, hdz] at he
    simpa only [map_add, map_mul, map_ofNat, h1₁, ← hC₁, ← h0₁, ← h2₁, mul_one] using he
  have hZ : ∃ u ∈ k.range, ∃ v ∈ k.range,
      u*(2*chartRoot k+cBase j b+cBase j a*chartParameter k) +
        v*(2*chartParameter k+cBase j a*chartRoot k+cBase j c) = 1 := by
    obtain ⟨u,hu,v,hv,he⟩ := chartBezout hd p hp 2 (hn 2) hP₂ (hs 2)
      ⟨0, by decide⟩ ⟨1, by decide⟩ (by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hi rfl).elim)
    refine ⟨u,hu,v,hv,?_⟩
    rw [hdx, hdy] at he
    simp only [map_add, map_mul, map_ofNat, h2₂, ← hC₂, hbase, ← h0₂, ← h1₂, mul_one] at he
    rw [add_right_comm (2 * chartRoot k) (cBase j a * chartParameter k) (cBase j b)] at he
    exact he
  exact identifyRegularDerivations (T := conic q) (B := A.{u})
    (conicOpen_affine q 1) (conicOpen_affine q 2) (conicTwoCover hq) j k hj hf
    (chartMap_range hd p hp 1 (hn 1) hP₁) (chartMap_range hd p hp 2 (hn 2) hP₂) hz hbase hr hw
    (chart_zero_of_int_localization (cBase j) base_clear_denominator base_11_unit) hY hZ

end ConcreteLieModels

open ConicAlgebraAux
open scoped Matrix

private noncomputable def liftVectors : (Fin 3 → R) ≃ₗ[ℤ] (Fin 3 → A.{u}) where
  toFun v i := ULift.up (v i)
  invFun v i := (v i).down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' n v := by
    funext i
    apply ULift.down_injective
    rfl

private theorem liftVectors_bracket (a b c d : R) (v w : Fin 3 → R) :
    liftVectors.{u} (conicHessian a b c d *ᵥ (v ⨯₃ w)) =
      conicHessian (ULift.up a : A.{u}) (ULift.up b) (ULift.up c) (ULift.up d) *ᵥ
        (liftVectors.{u} v ⨯₃ liftVectors.{u} w) := by
  let i : R ≃+* A.{u} := ULift.ringEquiv.symm
  funext j
  change i ((conicHessian a b c d *ᵥ (v ⨯₃ w)) j) = _
  have hi (v : Fin 3 → R) (j : Fin 3) : liftVectors.{u} v j = i (v j) := rfl
  fin_cases j <;> simp [hi, conicHessian, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    cross_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, map_ofNat] <;> rfl

private theorem conic_similarity :
    ∀ _ : conic equation₁.{u} ≅ conic equation₂.{u},
      ∃ (M : Matrix.GeneralLinearGroup (Fin 3) R) (m : Rˣ),
        ∀ v, form₁ (M.val *ᵥ v) = (m : R) * form₂ v := by
  intro e
  letI := integralConic₁.{u}
  letI := integralConic₂.{u}
  have h₁ : equation₁.{u} = conicForm (C 0) (C 0) (C 1) (C 3) (X 0) (X 1) (X 2) := by
    simp [conicForm, q₁, map_ofNat] <;> ring
  have h₂ : equation₂.{u} = conicForm (C 1) (C 1) (C 0) (C 4) (X 0) (X 1) (X 2) := by
    simp [conicForm, q₂, map_ofNat] <;> ring
  obtain ⟨E₁, hE₁⟩ := conicLieModel 0 0 1 3 h₁ homogeneous_q₁ conicPoint₁ rfl
    (not_mem_X toPolynomial_q₁) dehom₁_derivativeSpan
  obtain ⟨E₂, hE₂⟩ := conicLieModel 1 1 0 4 h₂ homogeneous_q₂ conicPoint₂ rfl
    (not_mem_X toPolynomial_q₂) dehom₂_derivativeSpan
  let F := (regularVectorFieldsIso e.symm).toLinearEquiv
  let T := ((liftVectors.trans E₁).trans F).trans (liftVectors.trans E₂).symm
  apply bracket_equiv_similarity T
  intro v w
  have hh₁ (v w : Fin 3 → R) :
      liftVectors.{u} (hessian₁ R *ᵥ (v ⨯₃ w)) =
        conicHessian (0 : A.{u}) 0 1 3 *ᵥ (liftVectors.{u} v ⨯₃ liftVectors.{u} w) := by
    have h := liftVectors_bracket.{u} 0 0 1 3 v w
    change _ = conicHessian (0 : A.{u}) 0 1 3 *ᵥ _ at h
    convert h using 2
    norm_num [hessian₁, conicHessian]
  have hh₂ (v w : Fin 3 → R) :
      liftVectors.{u} (hessian₂ R *ᵥ (v ⨯₃ w)) =
        conicHessian (1 : A.{u}) 1 0 4 *ᵥ (liftVectors.{u} v ⨯₃ liftVectors.{u} w) := by
    have h := liftVectors_bracket.{u} 1 1 0 4 v w
    change _ = conicHessian (1 : A.{u}) 1 0 4 *ᵥ _ at h
    convert h using 2
    norm_num [hessian₂, conicHessian]
  apply (liftVectors.trans E₂).injective
  have hT (x : Fin 3 → R) : E₂ (liftVectors (T x)) = F (E₁ (liftVectors x)) :=
    (liftVectors.trans E₂).apply_symm_apply _
  change E₂ (liftVectors (T _)) = E₂ (liftVectors (hessian₂ R *ᵥ _))
  rw [hT, hh₁, ← hE₁, hh₂, ← hE₂, hT, hT]
  exact (regularVectorFieldsIso e.symm).map_lie _ _

set_option maxHeartbeats 2000000 in
private theorem disproof_aux : ¬ (
    ∀ (n : ℕ) (_ : 0 < n) (X Y : Scheme.{u})
      [ConnectedSpace X] [ConnectedSpace Y] [IsIntegral X] [IsIntegral Y]
      (f : X ⟶ Spec (BaseRing n)) (g : Y ⟶ Spec (BaseRing n)),
      SmoothOfRelativeDimension 1 f → SmoothOfRelativeDimension 1 g →
      ProjectiveOverAffine f → ProjectiveOverAffine g →
      Nonempty (X.functionField ≃+* Y.functionField) → Nonempty (X ≅ Y)) := by
  intro h
  letI : IsIntegral (conic equation₁.{u}) := integralConic₁
  letI : IsIntegral (conic equation₂.{u}) := integralConic₂
  letI : IrreducibleSpace (conic equation₁.{u}) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _ |>.mp integralConic₁).1
  letI : IrreducibleSpace (conic equation₂.{u}) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _ |>.mp integralConic₂).1
  obtain ⟨e⟩ :=
    h 11 (by decide) (conic equation₁.{u}) (conic equation₂.{u})
      (projection equation₁.{u}) (projection equation₂.{u}) conicSmooth₁ conicSmooth₂
      (conic_projective _) (conic_projective _) conicFieldEquiv
  exact no_similarity (conic_similarity e)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340031.main) :=
  disproof_aux
