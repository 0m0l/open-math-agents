import OMAStatements.S_mo_355810
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.NormNum

/-!
# An affine curve with more rational points than the projective plane

Source: https://mathoverflow.net/questions/355810
Credit: @tangodelta217

For earlier uses of the rational-point obstruction, see B. Poonen,
Sieve methods for varieties over finite fields and arithmetic schemes,
https://math.mit.edu/~poonen/papers/sieve.pdf. See also his Bertini
theorems over finite fields, section 3.3, for space filling curves.
Here we give an explicit tower, without any Bertini theorem.
PartTwo.canonical_trivial and PartThree.counterexample address the
two follow-up questions in the source.

Start with the affine line over the field of two elements. Take three
successive double covers given by y² + y = a, starting from a = X³ + X
and replacing a by ay after each step. The trace of ay is a. This
prevents an Artin-Schreier root in the new fraction field. Both marked
points split at every stage, yielding sixteen distinct rational points.

On each of the three standard charts of the projective plane the ratios
of the other two coordinates determine any rational point. Even counting
all overlaps, this gives at most twelve points. Immersions are monic.
-/
noncomputable section

namespace MO355810

open Polynomial QuadraticAlgebra

abbrev K := ZMod 2

/-- The Artin-Schreier equation for a has no solution in the fraction field. -/
def Obstruction {R : Type} [CommRing R] (a : R) : Prop :=
  ∀ x y : R, y ≠ 0 → x ^ 2 + x * y ≠ a * y ^ 2

lemma first : Obstruction ((X : K[X]) ^ 3 + X) := by
  intro x y hy h
  have ha : ((X : K[X]) ^ 3 + X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have ha' : (X : K[X]) ^ 3 + X ≠ 0 := by
    intro he
    simp [he] at ha
  have hd := congrArg natDegree h
  rw [natDegree_mul ha' (pow_ne_zero 2 hy), ha, natDegree_pow] at hd
  have hx : x ≠ 0 := by
    intro he
    simp [he] at hd
    omega
  by_cases hxy : y.natDegree < x.natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow] at hd
    · omega
    · rw [natDegree_mul hx hy, natDegree_pow]
      omega
  · have hu := natDegree_add_le (x ^ 2) (x * y)
    rw [natDegree_mul hx hy, natDegree_pow] at hu
    omega

variable {R : Type} [CommRing R] {a : R}

abbrev Cover (a : R) := QuadraticAlgebra R a 1

lemma norm_zero_imp [IsDomain R] (ha : Obstruction a) (z : Cover a)
    (hz : z.norm = 0) : z = 0 := by
  rw [norm_def, one_mul, sub_eq_zero] at hz
  have hi : z.im = 0 := by
    by_contra hn
    exact ha z.re z.im hn (by simpa only [sq, mul_assoc] using hz)
  apply QuadraticAlgebra.ext
  · simp [hi] at hz
    exact hz
  · exact hi

lemma cover_domain [IsDomain R] (ha : Obstruction a) : IsDomain (Cover a) := by
  have : NoZeroDivisors (Cover a) := by
    constructor
    intro x y h
    have e := congrArg QuadraticAlgebra.norm h
    rw [map_mul, norm_zero] at e
    exact (mul_eq_zero.mp e).imp (norm_zero_imp ha x) (norm_zero_imp ha y)
  exact NoZeroDivisors.to_isDomain _

/-- Multiply the right-hand side by the newly adjoined root. -/
def next (a : R) : Cover a := ⟨0, a⟩

lemma cover_obstruction [IsDomain R] (h₂ : (2 : R) = 0) (ha : Obstruction a) :
    Obstruction (next a) := by
  intro x y hy h
  let z := x * star y
  let n := algebraMap R (Cover a) y.norm
  have e : z ^ 2 + z * n = next a * n ^ 2 := by
    dsimp [n, z]
    rw [algebraMap_norm_eq_mul_star]
    linear_combination (star y) ^ 2 * h
  apply ha z.im y.norm (fun he => hy (norm_zero_imp ha y he))
  have ee := congrArg QuadraticAlgebra.im e
  have hh : z.re * z.im + z.im * z.re = 0 := by
    rw [mul_comm z.im, ← two_mul, h₂, zero_mul]
  simp [sq, n, next, hh] at ee ⊢
  exact ee

lemma cover_smooth [IsNoetherianRing R] (a : R) (h₂ : (2 : R) = 0) :
    Algebra.Smooth R (Cover a) where
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  formallySmooth := by
    rw [Algebra.FormallySmooth.iff_comp_surjective]
    intro B _ _ I hI f
    let π := Ideal.Quotient.mkₐ R I
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f omega)
    change π x = f omega at hx
    let e := x ^ 2 - algebraMap R B a - x
    have he : π e = 0 := by
      dsimp [e]
      rw [map_sub, map_sub, map_pow, hx, π.commutes, sq, ← map_mul,
        omega_mul_omega_eq_algebraMap, map_one, one_mul, map_add, f.commutes]
      ring
    have hei : e ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp he
    have he2 : e ^ 2 = 0 := by
      have hh := Ideal.mul_mem_mul hei hei
      rw [← sq, ← sq, hI, Ideal.mem_bot] at hh
      exact hh
    have hB : (2 : B) = 0 := by
      rw [← one_add_one_eq_two] at h₂ ⊢
      simpa only [map_add, map_one, map_zero] using congrArg (algebraMap R B) h₂
    have hr : (x + e) * (x + e) = a • (1 : B) + (1 : R) • (x + e) := by
      rw [← sq, add_sq, he2, hB, ← Algebra.algebraMap_eq_smul_one, one_smul]
      dsimp [e]
      ring
    refine ⟨QuadraticAlgebra.lift ⟨x + e, hr⟩, ?_⟩
    apply QuadraticAlgebra.algHom_ext
    change π ((0 : R) • (1 : B) + (1 : R) • (x + e)) = _
    rw [zero_smul, one_smul, zero_add, map_add, he, add_zero, hx]


lemma cover_dimension [IsDomain R] (ha : Obstruction a)
    (hd : ringKrullDim R = 1) : ringKrullDim (Cover a) = 1 := by
  have : IsDomain (Cover a) := cover_domain ha
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simp [hd])
  have : Algebra.IsIntegral R (Cover a) := Algebra.IsIntegral.of_finite _ _
  apply le_antisymm
  · have hu : Ring.KrullDimLE 1 (Cover a) := by
      apply Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
      intro I hI hi
      apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
      apply Ideal.isMaximal_of_isPrime_of_ne_bot
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff I).mp hI
      refine (Submodule.ne_bot_iff _).mpr ⟨z.norm, ?_, fun h => hz0 (norm_zero_imp ha z h)⟩
      change algebraMap R (Cover a) z.norm ∈ I
      rw [algebraMap_norm_eq_mul_star]
      exact Ideal.mul_mem_right _ _ hz
    simpa using Ring.krullDimLE_iff.mp hu
  · by_contra! h
    have hu : Ring.KrullDimLE 0 (Cover a) :=
      Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp (by simpa using h))
    have hbm : (⊥ : Ideal (Cover a)).IsMaximal :=
      Ring.krullDimLE_zero_iff.mp hu _ inferInstance
    have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) (⊥ : Ideal (Cover a))
    have hinj : Function.Injective (algebraMap R (Cover a)) :=
      fun x y hxy => by simpa using congrArg QuadraticAlgebra.re hxy
    rw [Ideal.comap_bot_of_injective _ hinj] at hm
    have hz : Ring.KrullDimLE 0 R := by
      apply Ring.krullDimLE_zero_iff.mpr
      intro I hi
      exact (hm.eq_of_le hi.ne_top bot_le) ▸ hm
    have := Ring.krullDimLE_iff.mp hz
    simp [hd] at this
    exact (not_le_of_gt zero_lt_one) this

lemma bit : ∀ b : K, b = 0 ∨ b = 1 := by decide

def point (f : R →+* K) (hf : f a = 0) (b : K) : Cover a →+* K where
  toFun z := f z.re + f z.im * b
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    rcases bit b with rfl | rfl
    · simp [hf]
    · simp [hf]
      ring

/-- An affine curve with marked points in a fully split fiber of the next cover. -/
def Many (α : Type) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (a : R) (p : α → R →+* K),
    IsDomain R ∧ ringKrullDim R = 1 ∧ Algebra.Smooth K R ∧
    Obstruction a ∧ Function.Injective p ∧ ∀ i, p i a = 0

lemma start : Many K := by
  refine ⟨K[X], inferInstance, inferInstance, X ^ 3 + X, evalRingHom,
    inferInstance, ?_, ?_, first, ?_, ?_⟩
  · rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  · exact {}
  · intro x y he
    simpa using RingHom.congr_fun he X
  · intro i
    rcases bit i with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]

lemma step {α : Type} (hm : Many α) : Many (α × K) := by
  obtain ⟨R, _, _, a, p, hdom, hd, hs, ha, hp, hp0⟩ := hm
  have h₂ : (2 : R) = 0 := by
    have h : (2 : K) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K R) h
  have : Algebra.FiniteType K R :=
    Algebra.FinitePresentation.of_finiteType.mpr inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : Algebra.Smooth R (Cover a) := cover_smooth a h₂
  refine ⟨Cover a, inferInstance, inferInstance, next a, fun i => point (p i.1) (hp0 i.1) i.2,
    cover_domain ha, cover_dimension ha hd, Algebra.Smooth.comp K R _,
    cover_obstruction h₂ ha, ?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ he
    apply Prod.ext
    · apply hp
      apply RingHom.ext
      intro t
      have hh := RingHom.congr_fun he ⟨t, 0⟩
      simpa [point] using hh
    · have hh := RingHom.congr_fun he ⟨0, 1⟩
      simpa [point] using hh
  · rintro ⟨i, b⟩
    simp [point, next, hp0]

lemma many : Many (((K × K) × K) × K) := step (step (step start))

end MO355810

namespace MO355810

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open OMA.S_mo_355810

local instance : GradedAlgebra (homogeneousSubmodule (Fin 3) K) :=
  MvPolynomial.gradedAlgebra

abbrev P := MvPolynomial (Fin 3) K
abbrev V := homogeneousSubmodule (Fin 3) K
abbrev Chart (i : Fin 3) := HomogeneousLocalization.Away V (X i)

lemma mem_X (i : Fin 3) : X i ∈ V 1 := isHomogeneous_X K i

def factor (i : Fin 3) : Submonoid.powers (X i : P) := ⟨X i, Submonoid.mem_powers _⟩

def ratio (i j : Fin 3) : Chart i :=
  Away.mk V (mem_X i) 1 (X j) (by simpa using mem_X j)

lemma ratio_val (i j : Fin 3) :
    (ratio i j).val = Localization.mk (X j) (factor i) := by
  rw [ratio, Away.val_mk]
  congr 1
  apply Subtype.ext
  exact pow_one _

lemma ratio_self (i : Fin 3) : ratio i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [ratio_val, val_one]
  exact Localization.mk_self (factor i)

variable {i : Fin 3} (f g : Chart i →+* K)

def Agree (n : ℕ) (p : P) : Prop :=
  ∃ x : Chart i, x.val = Localization.mk p (factor i ^ n) ∧ f x = g x

variable {f g} {n m : ℕ} {p q : P}

lemma agree_add (hp : Agree f g n p) (hq : Agree f g n q) :
    Agree f g n (p + q) := by
  obtain ⟨x, hx, ex⟩ := hp
  obtain ⟨y, hy, ey⟩ := hq
  refine ⟨x + y, ?_, by rw [map_add, map_add, ex, ey]⟩
  rw [val_add, hx, hy, Localization.add_mk_self]

lemma agree_mul (hp : Agree f g n p) (hq : Agree f g m q) :
    Agree f g (n + m) (p * q) := by
  obtain ⟨x, hx, ex⟩ := hp
  obtain ⟨y, hy, ey⟩ := hq
  refine ⟨x * y, ?_, by rw [map_mul, map_mul, ex, ey]⟩
  rw [val_mul, hx, hy, Localization.mk_mul, pow_add]

lemma agree_zero : Agree f g n 0 :=
  ⟨0, by rw [val_zero, Localization.mk_zero], by rw [map_zero, map_zero]⟩

lemma agree_one : Agree f g 0 1 :=
  ⟨1, by rw [val_one, pow_zero, Localization.mk_one], by rw [map_one, map_one]⟩

lemma agree_linear (h : ∀ j, f (ratio i j) = g (ratio i j)) (hp : p ∈ V 1) :
    Agree f g 1 p := by
  rw [V, homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨ratio i j, by rw [ratio_val, pow_one], h j⟩
  | zero => exact agree_zero
  | add x y _ _ hx hy => exact agree_add hx hy
  | smul a x _ hx =>
    rcases bit a with rfl | rfl
    · rw [zero_smul]
      exact agree_zero
    · rwa [one_smul]

lemma agree_power (h : ∀ j, f (ratio i j) = g (ratio i j)) (hp : p ∈ V 1 ^ n) :
    Agree f g n p := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hp
    obtain ⟨a, rfl⟩ := hp
    rcases bit a with rfl | rfl
    · rw [map_zero]
      exact agree_zero
    · rw [map_one]
      exact agree_one
  | succ n ih =>
    rw [pow_succ] at hp
    exact Submodule.mul_induction_on hp
      (fun x hx y hy => agree_mul (ih hx) (agree_linear h hy)) (fun _ _ => agree_add)

/-- A ring map on a standard chart is determined by the two coordinate ratios. -/
lemma chart_ext (h : ∀ j : Fin 2, f (ratio i (i.succAbove j)) = g (ratio i (i.succAbove j))) :
    f = g := by
  have hall : ∀ j, f (ratio i j) = g (ratio i j) := by
    intro j
    by_cases hj : j = i
    · rw [hj, ratio_self, map_one, map_one]
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact h k
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective V (mem_X i) x
  have hd : p ∈ V 1 ^ n := by
    rw [V, homogeneousSubmodule_one_pow]
    simpa [V] using hp
  obtain ⟨y, hy, he⟩ := agree_power hall hd
  have hx : Away.mk V (mem_X i) n p hp = y := by
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, hy]
    rfl
  rw [hx, he]

/-- The three standard affine charts cover the projective plane. -/
lemma standard_cover : (⨆ i : Fin 3, Proj.basicOpen V (X i)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' V X (fun i => ⟨1, mem_X i⟩) ?_
  apply top_unique
  intro p hp0
  clear hp0
  induction p using MvPolynomial.induction_on with
  | C a =>
    rcases bit a with rfl | rfl
    · rw [map_zero]
      exact zero_mem _
    · rw [map_one]
      exact one_mem _
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp => exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

abbrev Pt := Spec (.of K)
abbrev Place := Pt ⟶ plane K

def chartMap (i : Fin 3) : Spec (.of (Chart i)) ⟶ plane K :=
  Proj.awayι V (X i) (mem_X i) (by decide)

def paste (i : Fin 3) (f : Chart i →+* K) : Place :=
  Spec.map (CommRingCat.ofHom f) ≫ chartMap i

lemma factorization (u : Place) : ∃ (i : Fin 3) (f : Chart i →+* K), paste i f = u := by
  have : Subsingleton ↥Pt := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let x : Pt := Classical.arbitrary _
  have hx : u x ∈ ⨆ j : Fin 3, Proj.basicOpen V (X j) := by
    rw [standard_cover]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have : IsOpenImmersion (chartMap j) := by unfold chartMap; infer_instance
  have hr : Set.range ⇑u ⊆ Set.range ⇑(chartMap j) := by
    rintro _ ⟨y, rfl⟩
    change u y ∈ (chartMap j).opensRange
    have hor : (chartMap j).opensRange = Proj.basicOpen V (X j) :=
      Proj.opensRange_awayι V _ (mem_X j) (by decide)
    rw [Subsingleton.elim y x, hor]
    exact hj
  let v := IsOpenImmersion.lift (chartMap j) u hr
  refine ⟨j, (Spec.preimage v).hom, ?_⟩
  change Spec.map (Spec.preimage v) ≫ chartMap j = u
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

abbrev Code := Fin 3 × (Fin 2 → K)

def code (i : Fin 3) (f : Chart i →+* K) : Code :=
  (i, fun j => f (ratio i (i.succAbove j)))

lemma same_code {i j : Fin 3} {f : Chart i →+* K} {g : Chart j →+* K}
    (h : code i f = code j g) : paste i f = paste j g := by
  have he : i = j := congrArg Prod.fst h
  subst j
  have hfg : f = g := by
    apply chart_ext
    intro k
    exact congrFun (congrArg Prod.snd h) k
  rw [hfg]

/-- At most three choices of affine chart and four pairs of coordinates. -/
lemma encode : ∃ c : Place → Code, Function.Injective c := by
  choose i f hf using factorization
  refine ⟨fun u => code (i u) (f u), ?_⟩
  intro u v h
  exact (hf u).symm.trans ((same_code h).trans (hf v))

lemma no_immersion {R : Type} [CommRing R] (p : (((K × K) × K) × K) → R →+* K)
    (hp : Function.Injective p) (φ : Spec (.of R) ⟶ plane K) (hφ : IsImmersion φ) : False := by
  obtain ⟨c, hc⟩ := encode
  let u := fun a => c (Spec.map (CommRingCat.ofHom (p a)) ≫ φ)
  have hu : Function.Injective u := by
    intro a b he
    have hab := (cancel_mono φ).mp (hc he)
    apply hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hab)
  have hle := Fintype.card_le_of_injective u hu
  simp [Code, K, ZMod.card] at hle

end MO355810

/-!
# The reason for the necessary condition in part (2)

The conormal sequence splits by smoothness. The conormal line is trivial
because the curve is a principal divisor in D(q). Cancel it in the free
module of rank two.
-/

namespace MO355810.PartTwo

open Polynomial

abbrev PlaneRing (k : Type) [Field k] := MvPolynomial (Fin 2) k

variable {k : Type} [Field k]

/-- Every closed point of the affine plane has height two. -/
lemma plane_height (M : Ideal (PlaneRing k)) [M.IsMaximal] : M.height = 1 + 1 := by
  let e : PlaneRing k ≃+* (k[X])[X] :=
    (MvPolynomial.finSuccEquiv k 1).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv)
  let N := M.map e
  have : N.IsMaximal := Ideal.map_isMaximal_of_equiv e
  have : (N.under k[X]).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  rw [← e.height_map M, Polynomial.height_eq_height_add_one (N.under k[X]) N,
    IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField k)]

lemma open_height (q : PlaneRing k) (M : Ideal (Localization.Away q)) [hM : M.IsMaximal] :
    M.height = 1 + 1 := by
  have : (M.under (PlaneRing k)).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint _ q M).mp hM).1
  rw [← IsLocalization.height_under (Submonoid.powers q), plane_height]

lemma open_nonzero {q : PlaneRing k} {R : Type} [CommRing R] [Nontrivial R]
    (f : Localization.Away q →+* R) : q ≠ 0 := by
  have h := (IsLocalization.map_units (Localization.Away q)
    (⟨q, Submonoid.mem_powers q⟩ : Submonoid.powers q)).map f
  intro hq
  change IsUnit (f (algebraMap (PlaneRing k) (Localization.Away q) q)) at h
  have he := congrArg (algebraMap (PlaneRing k) (Localization.Away q)) hq
  rw [he, map_zero, map_zero] at h
  exact h.ne_zero rfl

/-- A nonempty smooth curve closed in D(q) is cut out by one nonzero equation.
Only integrality and dimension are needed here. -/
lemma principal_equation (q : PlaneRing k) {R : Type} [CommRing R] [IsDomain R]
    (f : Localization.Away q →+* R) (hf : Function.Surjective f) (hd : ringKrullDim R = 1) :
    ∃ g : Localization.Away q, g ≠ 0 ∧ RingHom.ker f = Ideal.span {g} := by
  have : IsDomain (Localization.Away q) :=
    IsLocalization.Away.isDomain _ (open_nonzero f)
  have : UniqueFactorizationMonoid (Localization.Away q) :=
    UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers q) _
  let I := RingHom.ker f
  have hI : I.IsPrime := RingHom.ker_isPrime _
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hI.ne_top
  have hm := open_height q M
  have hn : I ≠ ⊥ := by
    intro he
    have e := RingEquiv.ofBijective f ⟨(RingHom.injective_iff_ker_eq_bot _).mpr he, hf⟩
    have hdim := Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
    rw [hm, ringKrullDim_eq_of_ringEquiv e, hd, WithBot.coe_add, WithBot.coe_one] at hdim
    exact (not_le_of_gt (show (1 : WithBot ℕ∞) < 1 + 1 by
      exact_mod_cast (show (1 : ℕ∞) < 1 + 1 by norm_num))) hdim
  have hlt : I < M := by
    apply lt_of_le_of_ne hle
    intro he
    have hmi : I.IsMaximal := he ▸ hM
    have hd' := ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp hmi)
    change ringKrullDim (Localization.Away q ⧸ RingHom.ker f) = 0 at hd'
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf), hd] at hd'
    exact one_ne_zero hd'
  have hei : I.height = 1 := by
    apply le_antisymm
    · have h := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hm] at h
      exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h
    · by_contra! h
      exact hn (Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp h))
  have : I.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hei
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
  refine ⟨g, ?_, hg⟩
  exact fun h => hn (hg.trans (Ideal.span_singleton_eq_bot.mpr h))

end MO355810.PartTwo

namespace MO355810.PartTwo

open KaehlerDifferential

/-- Elementary rank-two cancellation. In coordinates, write the retraction
as (a,b) and take (-b,a) as complementary vector. -/
lemma cancel_line {R T N : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup N] [Module R N] (e : T ≃ₗ[R] R × R)
    (j : R →ₗ[R] T) (l : T →ₗ[R] R) (π : T →ₗ[R] N)
    (hl : ∀ r, l (j r) = r) (hex : Function.Exact j π) (hs : Function.Surjective π) :
    Nonempty (N ≃ₗ[R] R) := by
  let a := l (e.symm (1, 0))
  let b := l (e.symm (0, 1))
  have hl' (x : T) : l x = (e x).1 * a + (e x).2 * b := by
    have hx : x = (e x).1 • e.symm (1, 0) + (e x).2 • e.symm (0, 1) := by
      apply e.injective
      simp
    calc
      l x = l ((e x).1 • e.symm (1, 0) + (e x).2 • e.symm (0, 1)) := congrArg l hx
      _ = _ := by simp [a, b]
  let v := j 1
  let t := e.symm (-b, a)
  have ht : l t = 0 := by rw [hl']; simp [t, mul_comm]
  have hv : (e v).1 * a + (e v).2 * b = 1 := (hl' v).symm.trans (hl 1)
  let d := fun x : T => (e v).1 * (e x).2 - (e v).2 * (e x).1
  have split (x : T) : x = l x • v + d x • t := by
    apply e.injective
    rw [hl']
    apply Prod.ext
    · simp [t, d]
      linear_combination -(e x).1 * hv
    · simp [t, d]
      linear_combination -(e x).2 * hv
  let u := LinearMap.toSpanSingleton R N (π t)
  have hi : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    change r • π t = 0 at hr
    rw [← map_smul] at hr
    obtain ⟨s, hs⟩ := (hex _).mp hr
    have hsz : s = 0 := by
      rw [← hl s, hs, map_smul, ht, smul_zero]
    rw [hsz, map_zero] at hs
    have hrt := congrArg e hs
    have hx := congrArg Prod.fst hrt
    have hy := congrArg Prod.snd hrt
    simp [t] at hx hy
    calc
      r = r * 1 := (mul_one r).symm
      _ = r * ((e v).1 * a + (e v).2 * b) := by rw [hv]
      _ = 0 := by
        linear_combination -(e v).1 * hy + (e v).2 * hx
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨x, rfl⟩ := hs z
    refine ⟨d x, ?_⟩
    have hvz : π v = 0 := (hex v).mpr ⟨1, rfl⟩
    have h := congrArg π (split x)
    rw [map_add, map_smul, map_smul, hvz, smul_zero, zero_add] at h
    exact h.symm
  exact ⟨(LinearEquiv.ofBijective u ⟨hi, hu⟩).symm⟩

/-- For a principal ideal (g) generated by a nonzerodivisor, the class of g
identifies its conormal module with the quotient ring. -/
lemma conormal_line {A R : Type} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    (hf : Function.Surjective (algebraMap A R)) (g : A) (hg : g ≠ 0)
    (hi : RingHom.ker (algebraMap A R) = Ideal.span {g}) :
    Nonempty (R ≃ₗ[A] (RingHom.ker (algebraMap A R)).Cotangent) := by
  let I := RingHom.ker (algebraMap A R)
  have hgI : g ∈ I := by
    change g ∈ RingHom.ker (algebraMap A R)
    rw [hi]
    exact Ideal.subset_span (by simp)
  let t : I := ⟨g, hgI⟩
  let f := LinearMap.toSpanSingleton A I.Cotangent (I.toCotangent t)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, rfl⟩ := I.toCotangent_surjective x
    have hy : (y : A) ∈ Ideal.span {g} := hi ▸ y.property
    obtain ⟨s, hys⟩ := Ideal.mem_span_singleton.mp hy
    refine ⟨s, ?_⟩
    change s • I.toCotangent t = _
    rw [← map_smul]
    exact congrArg I.toCotangent (Subtype.ext ((mul_comm s g).trans hys.symm))
  have hk : LinearMap.ker (Algebra.linearMap A R) = LinearMap.ker f := by
    ext x
    change x ∈ I ↔ x • I.toCotangent t = 0
    rw [← map_smul, I.toCotangent_eq_zero]
    change x ∈ I ↔ x * g ∈ I ^ 2
    have he : I = Ideal.span {g} := hi
    rw [he, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      Ideal.mem_span_singleton, sq, mul_comm x]
    exact (mul_dvd_mul_iff_left hg).symm
  exact ⟨((Algebra.linearMap A R).quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs))⟩

/-- Adjunction for a smooth principal divisor on a smooth affine surface with
free cotangent module of rank two. -/
lemma adjunction (k A R : Type) [Field k] [CommRing A] [IsDomain A] [CommRing R]
    [Algebra k A] [Algebra k R] [Algebra A R] [IsScalarTower k A R]
    [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k R]
    (hf : Function.Surjective (algebraMap A R)) (g : A) (hg : g ≠ 0)
    (hi : RingHom.ker (algebraMap A R) = Ideal.span {g})
    (b : Module.Basis (Fin 2) A Ω[A⁄k]) : Nonempty (Ω[R⁄k] ≃ₗ[R] R) := by
  obtain ⟨u⟩ := conormal_line hf g hg hi
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) hf).mp inferInstance
  let t := kerCotangentToTensor k A R
  let j := LinearMap.extendScalarsOfSurjective hf (t.comp u.toLinearMap)
  let r := LinearMap.extendScalarsOfSurjective hf (u.symm.toLinearMap.comp l)
  let e := (b.baseChange R).equivFun.trans (LinearEquiv.finTwoArrow R R)
  apply cancel_line e j r (mapBaseChange k A R) _ _ (mapBaseChange_surjective k A R hf)
  · intro x
    change u.symm (l (t (u x))) = x
    have h : l (t (u x)) = u x := DFunLike.congr_fun hl (u x)
    rw [h, u.symm_apply_apply]
  · intro x
    rw [exact_kerCotangentToTensor_mapBaseChange k A R hf x]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨u.symm y, ?_⟩
      change t (u (u.symm y)) = t y
      rw [u.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      exact ⟨u y, rfl⟩

end MO355810.PartTwo

namespace MO355810.PartTwo

open AlgebraicGeometry CategoryTheory KaehlerDifferential

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  [IsDomain R] [Algebra.Smooth k R]

lemma quotient_differentials (q : PlaneRing k) (f : Localization.Away q →ₐ[k] R)
    (hf : Function.Surjective f) (hd : ringKrullDim R = 1) : Nonempty (Ω[R⁄k] ≃ₗ[R] R) := by
  let A := Localization.Away q
  let : Algebra A R := f.toRingHom.toAlgebra
  have : IsScalarTower k A R :=
    IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  have : IsDomain A := IsLocalization.Away.isDomain _ (open_nonzero f.toRingHom)
  have : Algebra.FormallyEtale (PlaneRing k) A :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers q)
  have : Algebra.FormallySmooth k A :=
    Algebra.FormallySmooth.comp k (PlaneRing k) A
  obtain ⟨g, hg, hi⟩ := principal_equation q f.toRingHom hf hd
  let e := tensorKaehlerEquivOfFormallyEtale k (PlaneRing k) A
  let b := ((mvPolynomialBasis k (Fin 2)).baseChange A).map e
  exact adjunction k A R hf g hg hi b

lemma surjective_spec {A B : CommRingCat} (f : A ⟶ B) (hf : IsClosedImmersion (Spec.map f)) :
    Function.Surjective f := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2
  have h' : Function.Surjective ⇑((Spec.map f).appTop ≫ (Scheme.ΓSpecIso B).hom) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2.comp h
  rw [Scheme.ΓSpecIso_naturality] at h'
  intro b
  obtain ⟨a, ha⟩ := h' b
  exact ⟨(Scheme.ΓSpecIso A).hom a, ha⟩

/-- Part (2). Every smooth integral affine curve closed in a principal
open D(q) of the affine plane has trivial cotangent line. -/
theorem canonical_trivial (hd : ringKrullDim R = 1) (q : PlaneRing k)
    (φ : Spec (.of R) ⟶ Spec (.of (Localization.Away q))) (hφ : IsClosedImmersion φ)
    (hbase : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away q))) =
      Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    Nonempty (Ω[R⁄k] ≃ₗ[R] R) := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective φ
  rw [← Spec.map_comp] at hbase
  have he := Spec.map_injective hbase
  let g : Localization.Away q →ₐ[k] R :=
    { f.hom with
      commutes' := fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) t }
  exact quotient_differentials q g (surjective_spec f hφ) hd

end MO355810.PartTwo

/-!
# An additional answer to part (3) of MathOverflow 355810

The three double covers used in the proof of part (1) are étale.
Consequently the canonical bundle is trivial, yet no principal open
of the affine plane admits a closed immersion from this curve.
-/

namespace MO355810.PartThree

open AlgebraicGeometry CategoryTheory QuadraticAlgebra Polynomial
open KaehlerDifferential

variable {R : Type} [CommRing R]

lemma cover_unramified (a : R) (h₂ : (2 : R) = 0) :
    Algebra.FormallyUnramified R (Cover a) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f g h
  have he : f omega - g omega ∈ I :=
    Ideal.Quotient.eq.mp (DFunLike.congr_fun h omega)
  have he2 : (f omega - g omega) ^ 2 = 0 := by
    have hh := Ideal.mul_mem_mul he he
    rw [← sq, ← sq, hI, Ideal.mem_bot] at hh
    exact hh
  have hB : (2 : B) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap R B) h₂
  have hh (u : Cover a →ₐ[R] B) :
      u omega ^ 2 = algebraMap R B a + u omega := by
    rw [sq, ← map_mul, omega_mul_omega_eq_algebraMap, map_one, one_mul, map_add, u.commutes]
  apply QuadraticAlgebra.algHom_ext
  rw [sub_sq, hh, hh, hB] at he2
  have hsub : f omega - g omega = 0 := by
    linear_combination he2 - (algebraMap R B a + g omega) * hB
  exact sub_eq_zero.mp hsub

lemma cover_differentials [Algebra K R] [IsNoetherianRing R]
    (a : R) (h₂ : (2 : R) = 0) (e : Ω[R⁄K] ≃ₗ[R] R) :
    Nonempty (Ω[Cover a⁄K] ≃ₗ[Cover a] Cover a) := by
  have : Algebra.Smooth R (Cover a) := cover_smooth a h₂
  have : Algebra.FormallyUnramified R (Cover a) := cover_unramified a h₂
  have : Algebra.FormallyEtale R (Cover a) :=
    Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
  exact ⟨(tensorKaehlerEquivOfFormallyEtale K R (Cover a)).symm.trans
    ((e.baseChange R (Cover a) _ _).trans
      (TensorProduct.AlgebraTensorModule.rid R (Cover a) (Cover a)))⟩

/-- An affine curve with a trivial canonical bundle and splitting marked points. -/
def TrivialCanonical (α : Type) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (a : R) (p : α → R →+* K),
    IsDomain R ∧ ringKrullDim R = 1 ∧ Algebra.Smooth K R ∧
    Obstruction a ∧ Function.Injective p ∧ (∀ i, p i a = 0) ∧ Nonempty (Ω[R⁄K] ≃ₗ[R] R)

lemma start : TrivialCanonical K := by
  refine ⟨K[X], inferInstance, inferInstance, X ^ 3 + X, evalRingHom,
    inferInstance, ?_, ?_, first, ?_, ?_, ⟨polynomialEquiv K⟩⟩
  · rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  · exact {}
  · intro x y he
    simpa using RingHom.congr_fun he X
  · intro i
    rcases bit i with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]

lemma step {α : Type} (hm : TrivialCanonical α) : TrivialCanonical (α × K) := by
  obtain ⟨R, _, _, a, p, hdom, hd, hs, ha, hp, hp0, ⟨e⟩⟩ := hm
  have h₂ : (2 : R) = 0 := by
    have h : (2 : K) = 0 := by decide
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K R) h
  have : Algebra.FiniteType K R :=
    Algebra.FinitePresentation.of_finiteType.mpr inferInstance
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have : Algebra.Smooth R (Cover a) := cover_smooth a h₂
  refine ⟨Cover a, inferInstance, inferInstance, next a, fun i => point (p i.1) (hp0 i.1) i.2,
    cover_domain ha, cover_dimension ha hd, Algebra.Smooth.comp K R _,
    cover_obstruction h₂ ha, ?_, ?_, cover_differentials a h₂ e⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ he
    apply Prod.ext
    · apply hp
      apply RingHom.ext
      intro t
      have hh := RingHom.congr_fun he ⟨t, 0⟩
      simpa [point] using hh
    · have hh := RingHom.congr_fun he ⟨0, 1⟩
      simpa [point] using hh
  · rintro ⟨i, b⟩
    simp [point, next, hp0]

lemma many : TrivialCanonical (((K × K) × K) × K) := step (step (step start))

abbrev S := MvPolynomial (Fin 2) K

/-- D(q) = Spec K[x,y,1/q]. Its K-points are determined by two values. -/
lemma chart_injective (q : S) :
    Function.Injective (fun f : Localization.Away q →+* K =>
      fun i : Fin 2 => f (algebraMap S (Localization.Away q) (MvPolynomial.X i))) := by
  intro f g h
  apply IsLocalization.ringHom_ext (Submonoid.powers q)
  apply MvPolynomial.ringHom_ext
  · intro r
    rcases bit r with rfl | rfl <;> simp
  · intro i
    exact congrFun h i

lemma no_closed_immersion (p : (((K × K) × K) × K) → R →+* K)
    (hp : Function.Injective p) (q : S)
    (φ : Spec (.of R) ⟶ Spec (.of (Localization.Away q))) (hφ : IsClosedImmersion φ) : False := by
  let v := fun a => Spec.map (CommRingCat.ofHom (p a)) ≫ φ
  let u := fun a (i : Fin 2) =>
    (Spec.preimage (v a)).hom (algebraMap S (Localization.Away q) (MvPolynomial.X i))
  have hu : Function.Injective u := by
    intro a b he
    have hab : Spec.preimage (v a) = Spec.preimage (v b) :=
      CommRingCat.hom_ext (chart_injective q he)
    have hv : v a = v b := by rw [← Spec.map_preimage (v a), hab, Spec.map_preimage]
    apply hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono φ).mp hv))
  have hle := Fintype.card_le_of_injective u hu
  simp [K, ZMod.card] at hle

/-- Negative answer to the proposed converse, over the allowed field K = 𝔽₂.
The same example simultaneously excludes immersions in the projective plane. -/
theorem counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R),
      IsDomain R ∧ ringKrullDim R = 1 ∧ Algebra.FiniteType K R ∧ Algebra.Smooth K R ∧
      Nonempty (Ω[R⁄K] ≃ₗ[R] R) ∧
      (¬ ∃ f : Spec (.of R) ⟶ OMA.S_mo_355810.plane K, IsImmersion f) ∧
      ¬ ∃ (q : S) (f : Spec (.of R) ⟶ Spec (.of (Localization.Away q))), IsClosedImmersion f := by
  obtain ⟨R, _, _, a, p, hdom, hd, hs, _, hp, _, e⟩ := many
  refine ⟨R, inferInstance, inferInstance, hdom, hd,
    Algebra.FinitePresentation.of_finiteType.mpr inferInstance, hs, e, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    exact no_immersion p hp φ hφ
  · rintro ⟨q, φ, hφ⟩
    exact no_closed_immersion p hp q φ hφ

end MO355810.PartThree

open MO355810

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  obtain ⟨R, _, _, a, p, hdom, hd, hs, _, hp, _⟩ := many
  refine ⟨K, inferInstance, R, inferInstance, inferInstance, hdom, hd,
    Algebra.FinitePresentation.of_finiteType.mpr inferInstance, hs, ?_⟩
  rintro ⟨φ, hφ, _⟩
  exact no_immersion p hp φ hφ
