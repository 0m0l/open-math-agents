import Mathlib.Analysis.Complex.Circle
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Isomorphism between Galois cohomology with `μ_{p^∞}` and a Galois group without `μ_p`

Source: https://mathoverflow.net/questions/496781

Let `p > 2` be a rational prime, `K` a CM number field not necessarily containing `μ_p`, `K⁺` its
totally real subfield, `K_∞ / K` the cyclotomic `ℤ_p`-extension, `K_Σ` the maximal extension of
`K` unramified outside `p`, and `K_Σ(p) / K` the maximal Galois pro-`p` subextension of `K_Σ / K`.
Does there exist an isomorphism

  `(H¹(K_Σ / K_∞, μ_{p^∞})⁻)^∨ ≃ Gal(K_Σ(p) / K_∞)^{ab, +}(-1)`,

where `+` and `-` denote the `+1` and `-1` parts under the CM action, `∨` denotes the Pontryagin
dual, and `(-1)` denotes the Tate twist (as asserted during the proof of Theorem XI.4.12 in
Neukirch, Schmidt, and Wingberg, *Cohomology of Number Fields*, 2nd ed., p. 759)?

Formalization notes:
* All algebraic extensions are taken inside a fixed algebraic closure `Qbar = AlgebraicClosure ℚ`.
* `galoisH1Minus` is the `-1`-eigenspace of continuous first Galois cohomology
  `H¹(K_Σ / K_∞, μ_{p^∞})` (with discrete `μ_{p^∞}` and Krull topology on `Gal(K_Σ / K_∞)`) under
  the CM involution lifting the unique nontrivial element of `Gal(K_∞ / K⁺_∞) ≃ Gal(K / K⁺)`, and
  `pontryaginDual` is its Pontryagin dual of characters into `Circle` with the compact-open
  (equivalently, pointwise-convergence) topology.
* `galAbPlus` is the `+1`-eigenspace of the topological abelianization
  `Gal(K_Σ(p) / K_∞) / cl([Gal(K_Σ(p) / K_∞), Gal(K_Σ(p) / K_∞)])` under the CM involution, and
  `tateTwistNegOne` is `Hom_{ℤ_p, cts}(T_p(μ), ·)` for the `p`-adic cyclotomic Tate module
  `T_p(μ) = lim_n μ_{p^n}` (for abelian pro-`p` targets, continuous homomorphisms from `T_p(μ)`
  coincide with continuous `ℤ_p`-module homomorphisms, and the induced topology from `T_p(μ) → ·`
  coincides with the compact-open topology). Because the question highlights the ambiguity of the
  `Gal(K(μ_p) / K)`-action on `(-1)` when `μ_p ⊈ K`, `main` asks for existence of a topological
  group isomorphism (`≃ₜ*`), which holds in particular whenever a canonical or
  `Gal(K_∞ / K)`-equivariant isomorphism exists (including whenever `μ_p ⊆ K`).
-/

namespace OMA.S_mo_496781

/-- A fixed algebraic closure of `ℚ`. -/
abbrev Qbar : Type := AlgebraicClosure ℚ

/-- `K` is a CM number field with totally real subfield `K⁺`: `K⁺ ≤ K`, `K⁺` is totally real,
`K` is totally imaginary (totally complex), and `[K : K⁺] = 2`. -/
def IsCMFieldPair (K Kplus : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ Kplus] : Prop :=
  Kplus ≤ K ∧
  NumberField.IsTotallyReal Kplus ∧
  NumberField.IsTotallyComplex K ∧
  Module.finrank ℚ K = 2 * Module.finrank ℚ Kplus

/-- The cyclotomic `ℤ_p`-extension `ℚ_∞ / ℚ` (for an odd prime `p`), realized as the compositum of
all finite Galois `p`-extensions of `ℚ` contained in `ℚ(μ_{p^∞})`. -/
noncomputable def ratCyclotomicZp (p : ℕ) : IntermediateField ℚ Qbar :=
  sSup {F : IntermediateField ℚ Qbar |
    F ≤ IntermediateField.adjoin ℚ {z : Qbar | ∃ n : ℕ, z ^ (p ^ n) = 1} ∧
    FiniteDimensional ℚ F ∧ IsGalois ℚ F ∧ IsPGroup p Gal(F/ℚ)}

/-- The cyclotomic `ℤ_p`-extension `K_∞ = K · ℚ_∞` of a number field `K`. -/
noncomputable def cyclotomicZp (p : ℕ) (K : IntermediateField ℚ Qbar) :
    IntermediateField ℚ Qbar :=
  K ⊔ ratCyclotomicZp p

/-- A finite extension `E / K` in `Qbar` is unramified outside `p`: every nonzero prime ideal `Q`
of `𝓞 E` not dividing `p` has ramification index `e(Q | Q ∩ 𝓞 K) = 1` (all archimedean places of a
CM field are complex, hence automatically unramified). -/
def IsUnramifiedOutside (p : ℕ) (K : IntermediateField ℚ Qbar)
    (E : IntermediateField K Qbar) : Prop :=
  FiniteDimensional K E ∧
  ∀ Q : Ideal (NumberField.RingOfIntegers E),
    Q.IsPrime → Q ≠ ⊥ → (p : NumberField.RingOfIntegers E) ∉ Q →
      Q.ramificationIdx (NumberField.RingOfIntegers K) = 1

/-- The maximal algebraic extension `K_Σ / K` in `Qbar` unramified outside `p`. -/
noncomputable def maxUnramifiedOutside (p : ℕ) (K : IntermediateField ℚ Qbar) :
    IntermediateField ℚ Qbar :=
  (sSup {E : IntermediateField K Qbar | IsUnramifiedOutside p K E}).restrictScalars ℚ

/-- The maximal Galois pro-`p` subextension `K_Σ(p) / K` of `K_Σ / K`. -/
noncomputable def maxProPUnramifiedOutside (p : ℕ) (K : IntermediateField ℚ Qbar) :
    IntermediateField ℚ Qbar :=
  (sSup {E : IntermediateField K Qbar |
    IsUnramifiedOutside p K E ∧ IsGalois K E ∧ IsPGroup p Gal(E/K)}).restrictScalars ℚ

/-- For `L ≤ M` in `Qbar`, the Galois group `Gal(M / L)` realized as the closed subgroup of
`Gal(M / ℚ)` fixing `L` pointwise, with the induced Krull topology. -/
def relGal (L M : IntermediateField ℚ Qbar) : Subgroup Gal(M/ℚ) where
  carrier := {σ | ∀ x : M, (x : Qbar) ∈ L → σ x = x}
  mul_mem' {σ _} hσ hτ x hx := (congrArg σ (hτ x hx)).trans (hσ x hx)
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ x hx := (congrArg σ.symm (hσ x hx)).symm.trans (σ.symm_apply_apply x)

/-- `c ∈ Gal(M / K⁺)` is a lift to `M` of the unique nontrivial CM involution in
`Gal(K_∞ / K⁺_∞) ≃ Gal(K / K⁺)`: `c` fixes `K⁺_∞ = K⁺ · ℚ_∞` pointwise, acts nontrivially on `K`,
and normalizes `Gal(M / K_∞)` (automatic whenever `(K, K⁺)` is a CM pair). -/
def IsCMLift (p : ℕ) (K Kplus M : IntermediateField ℚ Qbar) (c : Gal(M/ℚ)) : Prop :=
  (∀ x : M, (x : Qbar) ∈ cyclotomicZp p Kplus → c x = x) ∧
  (∃ x : M, (x : Qbar) ∈ K ∧ c x ≠ x) ∧
  c ∈ Subgroup.normalizer (relGal (cyclotomicZp p K) M)

/-- Conjugation topological automorphism `σ ↦ c σ c⁻¹` of `Gal(M / L)` for `c` normalizing it. -/
noncomputable def conjRelGal {L M : IntermediateField ℚ Qbar} (c : Gal(M/ℚ))
    (hc : c ∈ Subgroup.normalizer (relGal L M)) : relGal L M ≃ₜ* relGal L M where
  toFun σ := ⟨c * σ.1 * c⁻¹, (Subgroup.mem_normalizer_iff.mp hc σ.1).mp σ.2⟩
  invFun σ := ⟨c⁻¹ * σ.1 * c, (Subgroup.mem_normalizer_iff.mp hc (c⁻¹ * σ.1 * c)).mpr
    ((congrArg (· ∈ relGal L M)
      ((congrArg (· * c⁻¹) (mul_inv_cancel_left c (σ.1 * c))).trans
        (mul_inv_cancel_right σ.1 c))).mpr σ.2)⟩
  left_inv σ := Subtype.ext
    ((congrArg (· * c) (inv_mul_cancel_left c (σ.1 * c⁻¹))).trans (inv_mul_cancel_right σ.1 c))
  right_inv σ := Subtype.ext
    ((congrArg (· * c⁻¹) (mul_inv_cancel_left c (σ.1 * c))).trans (mul_inv_cancel_right σ.1 c))
  map_mul' σ τ := Subtype.ext ((MulAut.conj c).map_mul σ.1 τ.1)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val).mul continuous_const) _

/-- The subgroup `μ_{p^n}(M)` of `p^n`-th roots of unity in a field `M`. -/
def muPn (p n : ℕ) (M : Type*) [Field M] : Subgroup Mˣ where
  carrier := {z | z ^ (p ^ n) = 1}
  one_mem' := one_pow _
  mul_mem' {a b} ha hb :=
    (mul_pow a b (p ^ n)).trans ((congrArg₂ (· * ·) ha hb).trans (one_mul 1))
  inv_mem' {a} ha := (inv_pow a (p ^ n)).trans ((congrArg Inv.inv ha).trans inv_one)

/-- The subgroup `μ_{p^∞}(M)` of all `p`-power roots of unity in a field `M`. -/
def muPInfty (p : ℕ) (M : Type*) [Field M] : Subgroup Mˣ where
  carrier := {z | ∃ n : ℕ, z ^ (p ^ n) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' {a b} := fun ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨m + n, (mul_pow a b (p ^ (m + n))).trans ((congrArg₂ (· * ·)
      ((congrArg (a ^ ·) (pow_add p m n)).trans ((pow_mul a (p ^ m) (p ^ n)).trans
        ((congrArg (· ^ (p ^ n)) hm).trans (one_pow _))))
      ((congrArg (b ^ ·) ((pow_add p m n).trans (mul_comm (p ^ m) (p ^ n)))).trans
        ((pow_mul b (p ^ n) (p ^ m)).trans ((congrArg (· ^ (p ^ m)) hn).trans (one_pow _))))).trans
      (one_mul 1))⟩
  inv_mem' {a} := fun ⟨n, hn⟩ =>
    ⟨n, (inv_pow a (p ^ n)).trans ((congrArg Inv.inv hn).trans inv_one)⟩

/-- Galois action of `σ ∈ Gal(M / ℚ)` on `μ_{p^∞}(M)` as a group homomorphism. -/
noncomputable def galActMu {p : ℕ} {M : IntermediateField ℚ Qbar} (σ : Gal(M/ℚ)) :
    muPInfty p M →* muPInfty p M where
  toFun z := ⟨Units.map σ.toRingHom.toMonoidHom z.1,
    Exists.elim z.2 fun n hn =>
      ⟨n, ((Units.map σ.toRingHom.toMonoidHom).map_pow z.1 (p ^ n)).symm.trans
        ((congrArg (Units.map σ.toRingHom.toMonoidHom) hn).trans
          (Units.map σ.toRingHom.toMonoidHom).map_one)⟩⟩
  map_one' := Subtype.ext (Units.map σ.toRingHom.toMonoidHom).map_one
  map_mul' a b := Subtype.ext ((Units.map σ.toRingHom.toMonoidHom).map_mul a.1 b.1)

/-- Continuous `1`-cocycles `Z¹_cts(Gal(M / L), μ_{p^∞}(M))` with discrete `μ_{p^∞}(M)`. -/
def cocycles1 (p : ℕ) (L M : IntermediateField ℚ Qbar) :
    Subgroup (relGal L M → muPInfty p M) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ σ τ : relGal L M, f (σ * τ) = f σ * galActMu σ.1 (f τ)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun σ _ =>
    ((congrArg ((1 : muPInfty p M) * ·) (galActMu σ.1).map_one).trans (one_mul 1)).symm⟩
  mul_mem' {f g} hf hg :=
    ⟨hf.1.mul hg.1, fun σ τ =>
      (congrArg₂ (· * ·) (hf.2 σ τ) (hg.2 σ τ)).trans
        ((mul_mul_mul_comm (f σ) (galActMu σ.1 (f τ)) (g σ) (galActMu σ.1 (g τ))).trans
          (congrArg ((f σ * g σ) * ·) ((galActMu σ.1).map_mul (f τ) (g τ)).symm))⟩
  inv_mem' {f} hf :=
    ⟨hf.1.inv, fun σ τ =>
      (congrArg Inv.inv (hf.2 σ τ)).trans
        ((mul_inv (f σ) (galActMu σ.1 (f τ))).trans
          (congrArg ((f σ)⁻¹ * ·) ((galActMu σ.1).map_inv (f τ)).symm))⟩

/-- `1`-coboundaries `B¹(Gal(M / L), μ_{p^∞}(M))`. -/
def coboundaries1 (p : ℕ) (L M : IntermediateField ℚ Qbar) :
    Subgroup (cocycles1 p L M) where
  carrier := {f | ∃ ζ : muPInfty p M, ∀ σ : relGal L M, f.1 σ = galActMu σ.1 ζ * ζ⁻¹}
  one_mem' := ⟨1, fun σ =>
    ((congrArg (· * (1 : muPInfty p M)⁻¹) (galActMu σ.1).map_one).trans
      ((mul_one 1).trans inv_one)).symm⟩
  mul_mem' := fun ⟨ζ₁, h₁⟩ ⟨ζ₂, h₂⟩ =>
    ⟨ζ₁ * ζ₂, fun σ =>
      (congrArg₂ (· * ·) (h₁ σ) (h₂ σ)).trans
        ((mul_mul_mul_comm _ _ _ _).trans
          (congrArg₂ (· * ·) ((galActMu σ.1).map_mul ζ₁ ζ₂).symm (mul_inv ζ₁ ζ₂).symm))⟩
  inv_mem' := fun ⟨ζ, h⟩ =>
    ⟨ζ⁻¹, fun σ =>
      (congrArg Inv.inv (h σ)).trans
        ((mul_inv _ _).trans (congrArg₂ (· * ·) ((galActMu σ.1).map_inv ζ).symm rfl))⟩

/-- Continuous first Galois cohomology `H¹(M / L, μ_{p^∞}(M))`. -/
abbrev galoisH1 (p : ℕ) (L M : IntermediateField ℚ Qbar) : Type :=
  cocycles1 p L M ⧸ coboundaries1 p L M

/-- Conjugation action `(c • f)(σ) = c(f(c⁻¹ σ c))` on `Z¹_cts(Gal(M / L), μ_{p^∞}(M))`. -/
noncomputable def conjCocycles1 {p : ℕ} {L M : IntermediateField ℚ Qbar} (c : Gal(M/ℚ))
    (hc : c ∈ Subgroup.normalizer (relGal L M)) : cocycles1 p L M →* cocycles1 p L M where
  toFun f := ⟨fun σ => galActMu c (f.1 ((conjRelGal c hc).symm σ)),
    ⟨(f.2.1.comp_continuous (conjRelGal c hc).symm.continuous).comp (galActMu c),
      fun σ τ =>
        (congrArg (galActMu c)
          ((congrArg f.1 ((conjRelGal c hc).symm.map_mul σ τ)).trans
            (f.2.2 ((conjRelGal c hc).symm σ) ((conjRelGal c hc).symm τ)))).trans
          (((galActMu c).map_mul _ _).trans
            (congrArg (galActMu c (f.1 ((conjRelGal c hc).symm σ)) * ·)
              (Subtype.ext (Units.ext
                (congrArg (fun g : Gal(M/ℚ) => g ((f.1 ((conjRelGal c hc).symm τ)).1 : M))
                  ((mul_assoc c (c⁻¹ * σ.1) c).symm.trans
                    (congrArg (· * c) (mul_inv_cancel_left c σ.1))))))))⟩⟩
  map_one' := Subtype.ext (funext fun _ => (galActMu c).map_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => (galActMu c).map_mul _ _)

/-- Induced conjugation action of `c` on `H¹(M / L, μ_{p^∞}(M))`. -/
noncomputable def conjGaloisH1 {p : ℕ} {L M : IntermediateField ℚ Qbar} (c : Gal(M/ℚ))
    (hc : c ∈ Subgroup.normalizer (relGal L M)) : galoisH1 p L M →* galoisH1 p L M :=
  QuotientGroup.map (coboundaries1 p L M) (coboundaries1 p L M) (conjCocycles1 c hc)
    fun _ ⟨ζ, hζ⟩ => ⟨galActMu c ζ, fun σ =>
      (congrArg (galActMu c) (hζ ((conjRelGal c hc).symm σ))).trans
        (((galActMu c).map_mul _ _).trans
          (congrArg₂ (· * ·)
            (Subtype.ext (Units.ext
              (congrArg (fun g : Gal(M/ℚ) => g (ζ.1 : M))
                ((mul_assoc c (c⁻¹ * σ.1) c).symm.trans
                  (congrArg (· * c) (mul_inv_cancel_left c σ.1))))))
            ((galActMu c).map_inv ζ)))⟩

/-- The minus part `H¹(K_Σ / K_∞, μ_{p^∞})⁻` under the CM action. -/
noncomputable def galoisH1Minus (p : ℕ) (K Kplus : IntermediateField ℚ Qbar) :
    Subgroup (galoisH1 p (cyclotomicZp p K) (maxUnramifiedOutside p K)) :=
  ⨅ (c : Gal(maxUnramifiedOutside p K / ℚ))
    (hc : IsCMLift p K Kplus (maxUnramifiedOutside p K) c),
    (conjGaloisH1 (p := p) c hc.2.2).eqLocus
      (invMonoidHom (α := galoisH1 p (cyclotomicZp p K) (maxUnramifiedOutside p K)))

/-- The Pontryagin dual `A^∨ = Hom(A, S¹)` of a discrete abelian group `A`, with the compact-open
(equivalently, pointwise-convergence) topology. -/
def pontryaginDual (A : Type*) [CommGroup A] : Subgroup (A → Circle) where
  carrier := {φ | ∀ x y : A, φ (x * y) = φ x * φ y}
  one_mem' _ _ := (one_mul 1).symm
  mul_mem' hφ hψ x y :=
    (congrArg₂ (· * ·) (hφ x y) (hψ x y)).trans (mul_mul_mul_comm _ _ _ _)
  inv_mem' hφ x y := (congrArg Inv.inv (hφ x y)).trans (mul_inv _ _)

/-- The topological abelianization `Gal(M / L)^{ab} = Gal(M / L) / cl([Gal(M / L), Gal(M / L)])`,
carrying its canonical commutative group structure and quotient Krull topology. -/
structure GalAb (L M : IntermediateField ℚ Qbar) : Type where
  /-- The underlying coset in `Gal(M / L) / cl([Gal(M / L), Gal(M / L)])`. -/
  val : relGal L M ⧸ (commutator (relGal L M)).topologicalClosure

noncomputable instance (L M : IntermediateField ℚ Qbar) : CommGroup (GalAb L M) :=
  let G := relGal L M
  let _ : (commutator G).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure (commutator G)
  { mul a b := ⟨a.val * b.val⟩
    one := ⟨1⟩
    inv a := ⟨a.val⁻¹⟩
    mul_assoc a b d := congrArg GalAb.mk (mul_assoc a.val b.val d.val)
    one_mul a := congrArg GalAb.mk (one_mul a.val)
    mul_one a := congrArg GalAb.mk (mul_one a.val)
    inv_mul_cancel a := congrArg GalAb.mk (inv_mul_cancel a.val)
    mul_comm a b := congrArg GalAb.mk (Quotient.inductionOn₂' a.val b.val fun g h =>
      QuotientGroup.eq.mpr (Subgroup.le_topologicalClosure (commutator G)
        (have hmem : h⁻¹ * g⁻¹ * h * g ∈ commutator G :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top h⁻¹) (Subgroup.mem_top g⁻¹)
        have heq : h⁻¹ * g⁻¹ * h * g = (g * h)⁻¹ * (h * g) :=
          (mul_assoc (h⁻¹ * g⁻¹) h g).trans
            (congrArg (· * (h * g)) (mul_inv_rev g h).symm)
        heq ▸ hmem))) }

noncomputable instance (L M : IntermediateField ℚ Qbar) : TopologicalSpace (GalAb L M) :=
  TopologicalSpace.induced GalAb.val inferInstance

instance (L M : IntermediateField ℚ Qbar) : IsTopologicalGroup (GalAb L M) :=
  let _ : (commutator (relGal L M)).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure (commutator (relGal L M))
  { continuous_mul := continuous_induced_rng.mpr
      ((continuous_induced_dom.comp continuous_fst).mul
        (continuous_induced_dom.comp continuous_snd))
    continuous_inv := continuous_induced_rng.mpr continuous_induced_dom.inv }

/-- Canonical projection `Gal(M / L) →* Gal(M / L)^{ab}`. -/
noncomputable def mkGalAb (L M : IntermediateField ℚ Qbar) : relGal L M →* GalAb L M where
  toFun g := ⟨QuotientGroup.mk g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Induced conjugation action `σ ↦ c σ c⁻¹` on `Gal(M / L)^{ab}`. -/
noncomputable def conjGalAb {L M : IntermediateField ℚ Qbar} (c : Gal(M/ℚ))
    (hc : c ∈ Subgroup.normalizer (relGal L M)) : GalAb L M →* GalAb L M :=
  let _ : (commutator (relGal L M)).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure (commutator (relGal L M))
  let f := QuotientGroup.map (commutator (relGal L M)).topologicalClosure
    (commutator (relGal L M)).topologicalClosure (conjRelGal c hc).toMonoidHom
    ((IsClosed.closure_subset_iff
      ((commutator (relGal L M)).isClosed_topologicalClosure.preimage
        (conjRelGal c hc).continuous)).mpr fun g hg =>
      (QuotientGroup.eq_one_iff ((conjRelGal c hc) g)).mp
        (congrArg GalAb.val
          (Abelianization.commutator_subset_ker
            ((mkGalAb L M).comp (conjRelGal c hc).toMonoidHom) hg)))
  { toFun x := ⟨f x.val⟩
    map_one' := congrArg GalAb.mk f.map_one
    map_mul' x y := congrArg GalAb.mk (f.map_mul x.val y.val) }

/-- The plus part `Gal(K_Σ(p) / K_∞)^{ab, +}` under the CM conjugation action `σ ↦ c σ c⁻¹`. -/
noncomputable def galAbPlus (p : ℕ) (K Kplus : IntermediateField ℚ Qbar) :
    Subgroup (GalAb (cyclotomicZp p K) (maxProPUnramifiedOutside p K)) :=
  ⨅ (c : Gal(maxProPUnramifiedOutside p K / ℚ))
    (hc : IsCMLift p K Kplus (maxProPUnramifiedOutside p K) c),
    (conjGalAb c hc.2.2).eqLocus
      (MonoidHom.id (GalAb (cyclotomicZp p K) (maxProPUnramifiedOutside p K)))

/-- The `p`-adic cyclotomic Tate module `T_p(μ) = lim_n μ_{p^n}(Qbar)`. -/
def tateModule (p : ℕ) : Subgroup (∀ n : ℕ, muPn p n Qbar) where
  carrier := {t | ∀ n : ℕ, (t (n + 1)).1 ^ p = (t n).1}
  one_mem' _ := one_pow p
  mul_mem' {s t} hs ht n :=
    (mul_pow (s (n + 1)).1 (t (n + 1)).1 p).trans (congrArg₂ (· * ·) (hs n) (ht n))
  inv_mem' {t} ht n := (inv_pow (t (n + 1)).1 p).trans (congrArg Inv.inv (ht n))

/-- The Tate twist `M(-1) = Hom_{ℤ_p, cts}(T_p(μ), M)` of a topological abelian group `M`,
consisting of group homomorphisms `φ : T_p(μ) → M` continuous for the inverse-limit topology on
`T_p(μ)`, equipped with pointwise multiplication and the induced (compact-open) topology. -/
def tateTwistNegOne (p : ℕ) (M : Type*) [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] : Subgroup (tateModule p → M) where
  carrier := {φ | (∀ s t : tateModule p, φ (s * t) = φ s * φ t) ∧
    ∀ U ∈ nhds (1 : M), ∃ N : ℕ, ∀ t : tateModule p, t.1 N = 1 → φ t ∈ U}
  one_mem' := ⟨fun _ _ => (one_mul 1).symm, fun _ hU => ⟨0, fun _ _ => mem_of_mem_nhds hU⟩⟩
  mul_mem' {φ ψ} hφ hψ :=
    ⟨fun s t => (congrArg₂ (· * ·) (hφ.1 s t) (hψ.1 s t)).trans (mul_mul_mul_comm _ _ _ _),
      fun _ hU =>
        Exists.elim (exists_nhds_one_split hU) fun V ⟨hV, hVV⟩ =>
        Exists.elim (hφ.2 V hV) fun N₁ hN₁ =>
        Exists.elim (hψ.2 V hV) fun N₂ hN₂ =>
          ⟨max N₁ N₂, fun t ht =>
            have hstep : ∀ k d : ℕ, t.1 (k + d) = 1 → t.1 k = 1 :=
              fun k d => Nat.rec (fun h => h)
                (fun n ih h => ih (Subtype.ext
                  ((t.2 (k + n)).symm.trans
                    ((congrArg (· ^ p) (congrArg Subtype.val h)).trans (one_pow p))))) d
            hVV (φ t) (hN₁ t (hstep N₁ (max N₁ N₂ - N₁)
                ((Nat.add_sub_of_le (Nat.le_max_left N₁ N₂)).symm ▸ ht)))
              (ψ t) (hN₂ t (hstep N₂ (max N₁ N₂ - N₂)
                ((Nat.add_sub_of_le (Nat.le_max_right N₁ N₂)).symm ▸ ht)))⟩⟩
  inv_mem' hφ :=
    ⟨fun s t => (congrArg Inv.inv (hφ.1 s t)).trans (mul_inv _ _),
      fun U hU =>
        Exists.elim (hφ.2 U⁻¹ (inv_mem_nhds_one M hU)) fun N hN =>
          ⟨N, fun t ht => Set.mem_inv.mp (hN t ht)⟩⟩

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∀ (K Kplus : IntermediateField ℚ Qbar)
        [FiniteDimensional ℚ K] [FiniteDimensional ℚ Kplus],
        IsCMFieldPair K Kplus →
        Nonempty
          (pontryaginDual (galoisH1Minus p K Kplus) ≃ₜ*
            tateTwistNegOne p (galAbPlus p K Kplus)) := by
  sorry

end OMA.S_mo_496781
