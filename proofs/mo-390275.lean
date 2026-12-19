/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @deepqntm (upstream commit faa8095368a652f77bbe766d6d52b8d6d15ed206).
Proof from @titxue (PR #205358, commit f85af68b40c9564a322a745521f24ab56ecc032f).
Source: https://github.com/titxue/open-math-agents/blob/f85af68b40c9564a322a745521f24ab56ecc032f/proofs/mo-390275.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_390275

/-!
# Syzygies of the residue field cannot give global dimension three

Source: https://mathoverflow.net/questions/390275 (Question 1).
Credit: @titxue

The Frobenius algebra is k[x,y]/(x³,y³). A global dimension of at most
three for the proposed endomorphism algebra would give a length-one
approximation of the quotient A/(x). Multiplication by y on each presenting
summand factors through a projective-injective module. This forces y² on
A/(x) to factor through a projective. But every such endomorphism is zero,
whereas y² survives in k[y]/(y³). The proof permits every characteristic.
-/

namespace Trunc33

variable {R P M Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

/-- If multiplication by y factors through a projective on a quotient M, the
induced multiplication on the kernel factors through the presenting module P. -/
theorem scalar_on_kernel [Module.Projective R Q] (y : R) (p : P →ₗ[R] M)
    (hp : Function.Surjective p) (f : M →ₗ[R] Q) (g : Q →ₗ[R] M)
    (hy : ∀ m, g (f m) = y • m) :
    ∃ r : P →ₗ[R] LinearMap.ker p, ∀ z : LinearMap.ker p, r z = y • z := by
  obtain ⟨lift, hlift⟩ := Module.projective_lifting_property p g hp
  let r := y • (LinearMap.id : P →ₗ[R] P) - lift.comp (f.comp p)
  have hr (z : P) : r z ∈ LinearMap.ker p := by
    change p (y • z - lift (f (p z))) = 0
    rw [map_sub, map_smul, ← LinearMap.comp_apply, hlift, hy, sub_self]
  refine ⟨r.codRestrict _ hr, fun z ↦ Subtype.ext ?_⟩
  change y • (z : P) - lift (f (p z)) = y • (z : P)
  rw [z.property, map_zero, map_zero, sub_zero]

/-- Dually, if the first leg of a factorization on K admits an extension to
the ambient P, multiplication on P/K factors through P. Injectivity of Q
supplies this extension for a projective-injective factor. -/
theorem scalar_on_cokernel (y : R) (K : Submodule R P)
    (f : P →ₗ[R] Q) (g : Q →ₗ[R] K) (hy : ∀ z : K, g (f z) = y • z) :
    ∃ r : (P ⧸ K) →ₗ[R] P, ∀ z : P ⧸ K, K.mkQ (r z) = y • z := by
  let t := y • (LinearMap.id : P →ₗ[R] P) - K.subtype.comp (g.comp f)
  have ht : K ≤ LinearMap.ker t := by
    intro z hz
    change y • z - (g (f z) : P) = 0
    have he := congrArg Subtype.val (hy ⟨z,hz⟩)
    exact sub_eq_zero.mpr he.symm
  refine ⟨K.liftQ t ht, ?_⟩
  intro z
  obtain ⟨w,rfl⟩ := K.mkQ_surjective z
  change K.mkQ (y • w - (g (f w) : P)) = y • K.mkQ w
  have hz : K.mkQ (g (f w) : P) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (g (f w)).property
  rw [map_sub, map_smul, hz, sub_zero]

end Trunc33

/-! The quotient obstruction used for MO 390275. In the application
R=k[x,y]/(x^3,y^3), Z=R/(x), and Ann(x)=(x^2) lies in ker(q). -/

namespace Trunc33

variable {R Z P : Type*} [CommRing R] [AddCommGroup Z] [Module R Z]
  [AddCommGroup P] [Module R P]

theorem quotient_composite_zero [Module.Projective R P]
    (q : R →ₗ[R] Z) (hq : Function.Surjective q) (x : R)
    (hx : ∀ z : Z, x • z = 0) (hann : ∀ r : R, x * r = 0 → q r = 0)
    (f : Z →ₗ[R] P) (g : P →ₗ[R] Z) : g.comp f = 0 := by
  obtain ⟨lift, hlift⟩ := Module.projective_lifting_property q g hq
  ext z
  change g (f z) = 0
  rw [← hlift]
  apply hann
  change x • lift (f z) = 0
  rw [← map_smul, ← map_smul, hx, map_zero, map_zero]

theorem twice_smul_not_through_projective [Module.Projective R P]
    (q : R →ₗ[R] Z) (hq : Function.Surjective q) (x y : R)
    (hx : ∀ z : Z, x • z = 0) (hann : ∀ r : R, x * r = 0 → q r = 0)
    (z₀ : Z) (hy : y • y • z₀ ≠ 0)
    (f : Z →ₗ[R] P) (g : P →ₗ[R] Z) : ¬ ∀ z, g (f z) = y • y • z := by
  intro h
  apply hy
  rw [← h z₀]
  exact LinearMap.congr_fun (quotient_composite_zero q hq x hx hann f g) z₀

end Trunc33

/-! A concrete quotient module for MO 390275, over any field.
At exponent three the polynomial presentation below is definitionally the
upstream `OMA.S_mo_390275.Truncated k`. -/

namespace Trunc33.Concrete

open MvPolynomial

noncomputable section

variable (k : Type*) [Field k]

private abbrev Poly := MvPolynomial (Fin 2) k

/-- The two exponents needed for the ring (d = 3) and its module (d = 1). -/
def powers (d : ℕ) : Ideal (Poly k) :=
  Ideal.span {X 0 ^ d, X 1 ^ 3}

abbrev R := Poly k ⧸ powers k 3
abbrev π := Ideal.Quotient.mk (powers k 3)
abbrev x : R k := π k (X 0)
abbrev y : R k := π k (X 1)
abbrev xIdeal : Ideal (R k) := Ideal.span {x k}
abbrev Z := R k ⧸ xIdeal k
abbrev q : R k →ₗ[R k] Z k := (xIdeal k).mkQ

private theorem mem_powers (p : Poly k) (d : ℕ) :
    p ∈ powers k d ↔ ∀ m ∈ p.support, d ≤ m 0 ∨ 3 ≤ m 1 := by
  let s : Set (Fin 2 →₀ ℕ) := {Finsupp.single 0 d, Finsupp.single 1 3}
  have h := MvPolynomial.mem_ideal_span_monomial_image (x := p) (s := s)
  simpa [s, powers, X_pow_eq_monomial, Finsupp.single_le_iff, Set.image_insert_eq] using h

/-- Killing x after the first quotient imposes exactly the relations X and Y³. -/
private theorem preimage_xIdeal : (xIdeal k).comap (π k) = powers k 1 := by
  have hy₃ : π k (X 1 ^ 3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hmap : (powers k 1).map (π k) = xIdeal k := by
    calc
      _ = Ideal.span ((π k) '' {X 0 ^ 1, X 1 ^ 3}) := Ideal.map_span _ _
      _ = _ := by rw [Set.image_insert_eq, Set.image_singleton, pow_one, hy₃, Ideal.span_pair_zero]
  have hle : powers k 3 ≤ powers k 1 := by
    intro p hp
    apply (mem_powers k p 1).mpr
    intro m hm
    have := (mem_powers k p 3).mp hp m hm
    omega
  rw [← hmap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle]

/-- Every element killed by x lies in the principal ideal (x). -/
theorem ann_x_subset (r : R k) (hr : x k * r = 0) : r ∈ xIdeal k := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hp : X 0 * p ∈ powers k 3 := Ideal.Quotient.eq_zero_iff_mem.mp (by
    simpa only [map_mul] using hr)
  change p ∈ (xIdeal k).comap (π k)
  rw [preimage_xIdeal, mem_powers]
  intro m hm
  have hshift : Finsupp.single 0 1 + m ∈ (X 0 * p).support := by
    simpa only [MvPolynomial.mem_support_iff, coeff_X_mul] using hm
  have h := (mem_powers k _ 3).mp hp _ hshift
  simp at h
  omega

/-- Multiplication by x vanishes on the entire quotient module. -/
theorem x_smul_zero (z : Z k) : x k • z = 0 := by
  obtain ⟨r, rfl⟩ := (xIdeal k).mkQ_surjective z
  rw [← map_smul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self (x k)))

/-- Multiplication by y twice is nonzero on the class of one. -/
theorem y_sq_on_one : y k • y k • (1 : Z k) ≠ 0 := by
  intro h
  change y k • y k • (q k 1) = 0 at h
  rw [← map_smul, ← map_smul] at h
  simp only [smul_eq_mul, mul_one] at h
  have hmem : π k (X 1 ^ 2) ∈ xIdeal k := by
    rw [pow_two, map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  change X 1 ^ 2 ∈ (xIdeal k).comap (π k) at hmem
  rw [preimage_xIdeal, mem_powers] at hmem
  have hm : Finsupp.single 1 2 ∈ (X 1 ^ 2 : Poly k).support := by
    simp [X_pow_eq_monomial]
  simpa [Finsupp.single_apply] using hmem _ hm

/-- Arguments for Trunc33.twice_smul_not_through_projective on S/(a),
with the witness z₀ taken to be the class of one. -/
abbrev QuotientCertificate {S : Type*} [CommRing S] (a b : S) : Prop :=
  let J : Ideal S := Ideal.span {a}
  Function.Surjective J.mkQ ∧ (∀ z : S ⧸ J, a • z = 0) ∧
    (∀ r : S, a * r = 0 → J.mkQ r = 0) ∧ b • b • (1 : S ⧸ J) ≠ 0

theorem certificate : QuotientCertificate (x k) (y k) :=
  ⟨(xIdeal k).mkQ_surjective, x_smul_zero k,
    fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (ann_x_subset k r hr), y_sq_on_one k⟩

/-- Instantiate with `I := OMA.S_mo_390275.cubeIdeal k` and `hI := rfl`.
All scalar and quotient-module instances then use the original presentation. -/
theorem certificate_for_ideal (I : Ideal (MvPolynomial (Fin 2) k)) (hI : I = powers k 3) :
    QuotientCertificate (Ideal.Quotient.mk I (X 0)) (Ideal.Quotient.mk I (X 1)) := by
  subst I
  exact certificate k

end
end Trunc33.Concrete

namespace Trunc33

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category C] [Abelian C]

/-- A scalar that factors on the subobject through an injective lifts from the
quotient to the middle object. Its square on the quotient then factors through
any object through which the scalar factors on the middle object. -/
theorem square_factors (μ : ∀ X : C, X ⟶ X)
    (nat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ μ Y = μ X ≫ f) (S : ShortComplex C) (hs : S.ShortExact)
    {I P : C} [Injective I] (a : S.X₁ ⟶ I) (b : I ⟶ S.X₁)
    (c : S.X₂ ⟶ P) (d : P ⟶ S.X₂)
    (hi : a ≫ b = μ S.X₁) (hp : c ≫ d = μ S.X₂) :
    ∃ (u : S.X₃ ⟶ P) (v : P ⟶ S.X₃), u ≫ v = μ S.X₃ ≫ μ S.X₃ := by
  let := hs.mono_f
  let := hs.epi_g
  let e := Injective.factorThru a S.f
  have he : S.f ≫ e = a := Injective.comp_factorThru _ _
  let t : S.X₂ ⟶ S.X₂ := (μ S.X₂ : S.X₂ ⟶ S.X₂) - e ≫ b ≫ S.f
  have ht : S.f ≫ t = 0 := by
    dsimp only [t]
    rw [Preadditive.comp_sub, ← Category.assoc S.f e, he, ← Category.assoc, hi,
      ← nat S.f]
    exact sub_self _
  obtain ⟨l, hl⟩ := hs.exact.desc' t ht
  have hl' : l ≫ S.g = μ S.X₃ := by
    apply (cancel_epi S.g).mp
    rw [← Category.assoc, hl]
    dsimp only [t]
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, S.zero, comp_zero, comp_zero, sub_zero, nat]
  refine ⟨l ≫ c, d ≫ S.g, ?_⟩
  rw [Category.assoc, ← Category.assoc c, hp, ← nat S.g, ← Category.assoc, hl']

variable {R : Type*} [CommRing R]

def scalarNat (y : R) : 𝟭 (ModuleCat.{u} R) ⟶ 𝟭 (ModuleCat R) where
  app X := ModuleCat.ofHom (y • (LinearMap.id : X →ₗ[R] X))
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun z ↦ (f.hom.map_smul y z).symm)

end Trunc33

/-!
# Auslander's length-one approximation for MO 390275

We take left modules over the base ring. Representable Hom takes values in
right modules over the endomorphism ring, by precomposition. A copresentation
by objects of add(M) suffices for the two dimension shifts.
-/

namespace Trunc33Auslander

open CategoryTheory CategoryTheory.Limits

universe u

section DimensionShift

variable {C : Type*} [Category C] [Abelian C]

/-- An exact copresentation by projectives makes the input a second syzygy.
The global bound is used only for the cokernel of the image inclusion. -/
theorem pd_le_one_of_copresentation (S : ShortComplex C) (hs : S.Exact) [Mono S.f]
    (h₀ : Projective S.X₂) (h₁ : Projective S.X₃)
    (hpd : projectiveDimension (cokernel (Abelian.factorThruCoimage S.g)) ≤ 3) :
    projectiveDimension S.X₁ ≤ 1 := by
  let j := Abelian.factorThruCoimage S.g
  have a : (ShortComplex.mk S.f (Abelian.coimage.π S.g)
      (Abelian.comp_coimage_π_eq_zero S.zero)).ShortExact :=
    { exact := S.exact_iff_exact_coimage_π.mp hs }
  have b : (ShortComplex.mk j (cokernel.π j) (cokernel.condition j)).ShortExact :=
    { exact := ShortComplex.exact_cokernel j }
  have h₃ := (projectiveDimension_le_iff _ 3).mp hpd
  have h₂ := (b.hasProjectiveDimensionLT_X₃_iff 2 h₁).mp h₃
  exact (projectiveDimension_le_iff _ 1).mpr ((a.hasProjectiveDimensionLT_X₃_iff 1 h₀).mp h₂)

end DimensionShift

section Modules

variable {R : Type u} [Ring R]

abbrev H (M : ModuleCat.{u} R) := preadditiveCoyonedaObj M
abbrev power (M : ModuleCat.{u} R) (n : ℕ) := ModuleCat.of R (Fin n → M)

/-- The direct summands of finite direct sums of M. -/
def InAdd (M X : ModuleCat.{u} R) : Prop := ∃ n, Nonempty (Retract X (power M n))

theorem power_inAdd (M : ModuleCat.{u} R) (n : ℕ) : InAdd M (power M n) :=
  ⟨n, ⟨Retract.refl _⟩⟩

/-- Hom(M,Mⁿ) is finite free as a right End(M)-module. -/
def homPowerEquiv (M : ModuleCat.{u} R) (n : ℕ) :
    ((H M).obj (power M n)) ≃ₗ[(End M)ᵐᵒᵖ] (Fin n → (End M)ᵐᵒᵖ) where
  toFun f i := MulOpposite.op (f ≫ ModuleCat.ofHom (LinearMap.proj i))
  invFun v := ModuleCat.ofHom (LinearMap.pi fun i ↦ (v i).unop.hom)
  left_inv f := by apply ModuleCat.hom_ext; ext x i; rfl
  right_inv v := by funext i; apply MulOpposite.unop_injective; apply ModuleCat.hom_ext; ext x; rfl
  map_add' f g := by funext i; apply MulOpposite.unop_injective; apply ModuleCat.hom_ext; ext x; rfl
  map_smul' c f := by funext i; apply MulOpposite.unop_injective; apply ModuleCat.hom_ext; ext x; rfl

theorem hom_projective_of_inAdd {M X : ModuleCat.{u} R} (h : InAdd M X) :
    Projective ((H M).obj X) := by
  obtain ⟨n, ⟨r⟩⟩ := h
  have : Module.Projective (End M)ᵐᵒᵖ ((H M).obj (power M n)) :=
    Module.Projective.of_equiv (homPowerEquiv M n).symm
  have : Projective ((H M).obj (power M n)) := ModuleCat.projective_of_categoryTheory_projective _
  exact (r.map (H M)).projective

/-- Right global dimension expressed using Mathlib's categorical projective dimension. -/
noncomputable def rightGlobalDim (M : ModuleCat.{u} R) : WithBot ℕ∞ :=
  ⨆ X : ModuleCat.{u} (End M)ᵐᵒᵖ, projectiveDimension X

private theorem hom_map_exact (M : ModuleCat.{u} R) (S : ShortComplex (ModuleCat.{u} R))
    (hs : S.Exact) [Mono S.f] : (S.map (H M)).Exact :=
  (S.map (H M)).moduleCat_exact_iff.mpr fun x hx ↦ hs.lift' (A := M) x hx

private theorem hom_map_mono (M : ModuleCat.{u} R) {X Y : ModuleCat.{u} R}
    (f : X ⟶ Y) [Mono f] : Mono ((H M).map f) :=
  (ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦ (cancel_mono f).mp h

/-- Hom(M,-) preserves the kernel in the given copresentation. No exactness
at the last object of the copresentation is required. -/
theorem hom_pd_le_one_of_cokernel_bound {M : ModuleCat.{u} R} (S : ShortComplex (ModuleCat.{u} R))
    (hs : S.Exact) [Mono S.f] (h₀ : InAdd M S.X₂) (h₁ : InAdd M S.X₃)
    (hd : projectiveDimension (cokernel (Abelian.factorThruCoimage ((H M).map S.g))) ≤ 3) :
    projectiveDimension ((H M).obj S.X₁) ≤ 1 := by
  have : Mono (S.map (H M)).f := hom_map_mono M S.f
  exact pd_le_one_of_copresentation (S.map (H M)) (hom_map_exact M S hs)
    (hom_projective_of_inAdd h₀) (hom_projective_of_inAdd h₁) hd

theorem hom_pd_le_one {M : ModuleCat.{u} R} (S : ShortComplex (ModuleCat.{u} R))
    (hs : S.Exact) [Mono S.f] (h₀ : InAdd M S.X₂) (h₁ : InAdd M S.X₃)
    (hd : rightGlobalDim M ≤ 3) : projectiveDimension ((H M).obj S.X₁) ≤ 1 :=
  hom_pd_le_one_of_cokernel_bound S hs h₀ h₁ ((iSup_le_iff.mp hd) _)

/-- A finite generating set for Hom yields a map from a finite sum of M which
is surjective after applying Hom. Fullness is supplied by Gabriel–Popescu. -/
theorem exists_approximation (M X : ModuleCat.{u} R) (hM : IsSeparator M)
    [Module.Finite (End M)ᵐᵒᵖ ((H M).obj X)] :
    ∃ (n : ℕ) (p : power M n ⟶ X), Epi ((H M).map p) := by
  let H' := H M
  have : H'.Full := IsGrothendieckAbelian.GabrielPopescu.full M hM
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' (End M)ᵐᵒᵖ (H'.obj X)
  let t : H'.obj (power M n) ⟶ H'.obj X := ModuleCat.ofHom (q.comp (homPowerEquiv M n).toLinearMap)
  refine ⟨n, H'.preimage t, ?_⟩
  change Epi (H'.map (H'.preimage t))
  rw [H'.map_preimage]
  exact (ModuleCat.epi_iff_surjective t).mpr (hq.comp (homPowerEquiv M n).surjective)

/-- Projective Hom yields an actual retract of a finite power by lifting a
splitting through the full and faithful Hom functor. -/
theorem inAdd_of_hom_projective (M X : ModuleCat.{u} R) (hM : IsSeparator M)
    [Module.Finite (End M)ᵐᵒᵖ ((H M).obj X)] [Projective ((H M).obj X)] : InAdd M X := by
  let H' := H M
  have : H'.Full := IsGrothendieckAbelian.GabrielPopescu.full M hM
  have : H'.Faithful := (isSeparator_iff_faithful_preadditiveCoyonedaObj M).mp hM
  obtain ⟨n,p,hp⟩ := exists_approximation M X hM
  let s := Projective.factorThru (𝟙 (H'.obj X)) (H'.map p)
  refine ⟨n, ⟨⟨H'.preimage s, p, H'.map_injective ?_⟩⟩⟩
  rw [H'.map_comp, H'.map_preimage, H'.map_id]
  exact Projective.factorThru_comp _ _

end Modules

section FiniteModules

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem hom_finite (M X : ModuleCat.{u} R) [Module.Finite R M] [Module.Finite R X] :
    Module.Finite (End M)ᵐᵒᵖ ((H M).obj X) := by
  change Module.Finite (End M)ᵐᵒᵖ (M ⟶ X)
  have : Module.Finite R (M ⟶ X) :=
    Module.Finite.equiv (ModuleCat.homLinearEquiv (S := R) (M := M) (N := X)).symm
  let _ : SMul R (End M)ᵐᵒᵖ :=
    ⟨fun a e ↦ MulOpposite.op (a • (e.unop : M ⟶ M))⟩
  let _ : IsScalarTower R (End M)ᵐᵒᵖ (M ⟶ X) :=
    ⟨fun a e f ↦ by
      apply ModuleCat.hom_ext
      ext m
      exact f.hom.map_smul a (e.unop.hom m)⟩
  exact Module.Finite.of_restrictScalars_finite R _ _

/-- A right add(M)-approximation has kernel in add(M) when Hom(M,Z)
has projective dimension at most one. The resulting short exact sequence
also remains short exact under Hom(M,-). -/
theorem resolution_of_hom_pd (M Z : ModuleCat.{u} R) (hM : IsSeparator M)
    [Module.Finite R M] [Module.Finite R Z] (hd : projectiveDimension ((H M).obj Z) ≤ 1) :
    ∃ S : ShortComplex (ModuleCat.{u} R), S.X₃ = Z ∧ S.ShortExact ∧ (S.map (H M)).ShortExact ∧
      InAdd M S.X₁ ∧ InAdd M S.X₂ := by
  have : (H M).Faithful := (isSeparator_iff_faithful_preadditiveCoyonedaObj M).mp hM
  have := hom_finite M Z
  obtain ⟨n,p,hp⟩ := exists_approximation M Z hM
  have hepi := (H M).epi_of_epi_map hp
  let S := p.hom.shortComplexKer
  have hs : S.ShortExact :=
    p.hom.shortExact_shortComplexKer ((ModuleCat.epi_iff_surjective p).mp hepi)
  have : Mono S.f := hs.mono_f
  have hs' : (S.map (H M)).ShortExact :=
    { exact := hom_map_exact M S hs.exact
      mono_f := hom_map_mono M S.f
      epi_g := hp }
  have h₀ : InAdd M S.X₂ := power_inAdd M n
  have hU : Projective ((H M).obj S.X₁) := projective_iff_hasProjectiveDimensionLT_one.mpr
    ((hs'.hasProjectiveDimensionLT_X₃_iff 0 (hom_projective_of_inAdd h₀)).mp
      ((projectiveDimension_le_iff _ 1).mp hd))
  have : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R (LinearMap.ker p.hom))
  have := hom_finite M S.X₁
  exact ⟨S, rfl, hs, hs', inAdd_of_hom_projective M S.X₁ hM, h₀⟩

/-- The finite cogenerator condition needed here: finite modules embed in
objects of add(M). Two applications give the copresentation used for shifting. -/
def CogeneratesFinite (M : ModuleCat.{u} R) : Prop :=
  ∀ Z : ModuleCat.{u} R, Module.Finite R Z →
    ∃ (I : ModuleCat.{u} R) (i : Z ⟶ I), InAdd M I ∧ Mono i

omit [IsNoetherianRing R] in
private theorem finite_of_inAdd {M X : ModuleCat.{u} R} [Module.Finite R M] (h : InAdd M X) :
    Module.Finite R X := by
  obtain ⟨n, ⟨r⟩⟩ := h
  have : Module.Finite R (power M n) := inferInstanceAs (Module.Finite R (Fin n → M))
  apply Module.Finite.of_surjective r.r.hom
  intro x
  exact ⟨r.i x, LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x⟩

/-- Only finite right endomorphism modules need to satisfy the dimension bound. -/
theorem exists_add_resolution_of_finite_bound (M : ModuleCat.{u} R) [Module.Finite R M]
    (hM : IsSeparator M) (hc : CogeneratesFinite M)
    (hd : ∀ X : ModuleCat.{u} (End M)ᵐᵒᵖ, Module.Finite (End M)ᵐᵒᵖ X → projectiveDimension X ≤ 3)
    (Z : ModuleCat.{u} R) [Module.Finite R Z] :
    ∃ S : ShortComplex (ModuleCat.{u} R), S.X₃ = Z ∧ S.ShortExact ∧ (S.map (H M)).ShortExact ∧
      InAdd M S.X₁ ∧ InAdd M S.X₂ := by
  obtain ⟨I₀,i,hi,hm⟩ := hc Z inferInstance
  have := finite_of_inAdd hi
  let Q := ModuleCat.of R (I₀ ⧸ LinearMap.range i.hom)
  have : Module.Finite R Q := inferInstanceAs (Module.Finite R (I₀ ⧸ LinearMap.range i.hom))
  obtain ⟨I₁,j,hj,hjMono⟩ := hc Q inferInstance
  let q : I₀ ⟶ Q := ModuleCat.ofHom (LinearMap.range i.hom).mkQ
  let S := ShortComplex.mk i (q ≫ j) (by
    have hiq : i ≫ q = 0 := ModuleCat.hom_ext (LinearMap.range_mkQ_comp i.hom)
    rw [← Category.assoc, hiq, zero_comp])
  have hs : S.Exact := by
    apply S.moduleCat_exact_iff.mpr
    intro x hx
    change j (q x) = 0 at hx
    have hq : q x = 0 := ((ModuleCat.mono_iff_injective j).mp hjMono)
      (by simpa only [map_zero] using hx)
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  have := finite_of_inAdd hj
  have := hom_finite M I₁
  let j' := Abelian.factorThruCoimage ((H M).map S.g)
  let T : ModuleCat.{u} (End M)ᵐᵒᵖ := cokernel j'
  have hfin : Module.Finite (End M)ᵐᵒᵖ T :=
    Module.Finite.of_surjective (cokernel.π j').hom
      ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (cokernel.π j')))
  exact resolution_of_hom_pd M Z hM (hom_pd_le_one_of_cokernel_bound S hs hi hj (hd _ hfin))

/-- Every finite module has a Hom-exact add(M)-resolution of length at most one. -/
theorem exists_add_resolution (M : ModuleCat.{u} R) [Module.Finite R M]
    (hM : IsSeparator M) (hc : CogeneratesFinite M) (hd : rightGlobalDim M ≤ 3)
    (Z : ModuleCat.{u} R) [Module.Finite R Z] :
    ∃ S : ShortComplex (ModuleCat.{u} R), S.X₃ = Z ∧ S.ShortExact ∧ (S.map (H M)).ShortExact ∧
      InAdd M S.X₁ ∧ InAdd M S.X₂ :=
  exists_add_resolution_of_finite_bound M hM hc (fun X _ ↦ (iSup_le_iff.mp hd) X) Z

end FiniteModules

section Frobenius

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

omit [Algebra k R] in
/-- A copy of the regular module is enough for Hom(M,-) to detect maps. -/
theorem separator_of_regular_retract {M : ModuleCat.{u} R} (r : Retract (ModuleCat.of R R) M) :
    IsSeparator M := by
  rw [Preadditive.isSeparator_iff]
  intro X Y f hf
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let h : ModuleCat.of R R ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
  have hz : h ≫ f = 0 := calc
    h ≫ f = r.i ≫ (r.r ≫ h) ≫ f := by simp
    _ = 0 := by rw [hf, comp_zero]
  simpa [h] using LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hz) 1

/-- Turn a scalar functional on Z into an R-linear map to the regular module
using the Frobenius pairing. Composing this map with the trace recovers φ. -/
noncomputable def frobeniusLift (l : R →ₗ[k] k) (e : R ≃ₗ[k] (R →ₗ[k] k))
    (h : ∀ a b, e a b = l (a*b)) {Z : Type u} [AddCommGroup Z] [Module R Z]
    [Module k Z] [IsScalarTower k R Z] (φ : Z →ₗ[k] k) : Z →ₗ[R] R := by
  let t (x : Z) := φ.comp ((LinearMap.toSpanSingleton R Z x).restrictScalars k)
  have ht (x : Z) (a : R) : t x a = φ (a • x) := rfl
  refine { toFun := fun x ↦ e.symm (t x)
           map_add' := ?_
           map_smul' := ?_ }
  · intro x y
    apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    ext a
    simp [ht, smul_add]
  · intro a x
    apply e.injective
    rw [e.apply_symm_apply]
    ext b
    change t (a • x) b = e (a * e.symm (t x)) b
    rw [h, show a * e.symm (t x) * b = e.symm (t x) * (b*a) by ring,
      ← h, e.apply_symm_apply, ht, ht, mul_smul]

theorem frobeniusLift_trace (l : R →ₗ[k] k) (e : R ≃ₗ[k] (R →ₗ[k] k))
    (h : ∀ a b, e a b = l (a*b)) {Z : Type u} [AddCommGroup Z] [Module R Z]
    [Module k Z] [IsScalarTower k R Z] (φ : Z →ₗ[k] k) (x : Z) :
    l (frobeniusLift l e h φ x) = φ x := by
  rw [← mul_one (frobeniusLift l e h φ x), ← h]
  change e (e.symm _) 1 = φ x
  rw [e.apply_symm_apply]
  exact congrArg φ (one_smul R x)

/-- A finite-dimensional commutative Frobenius algebra cogenerates finite
modules. Dual basis coordinates give an explicit embedding into a finite power. -/
theorem cogeneratesFinite_of_frobenius [FiniteDimensional k R] {M : ModuleCat.{u} R}
    (r : Retract (ModuleCat.of R R) M) (l : R →ₗ[k] k) (e : R ≃ₗ[k] (R →ₗ[k] k))
    (h : ∀ a b, e a b = l (a*b)) : CogeneratesFinite M := by
  intro Z hZ
  let _ := Module.compHom Z (algebraMap k R)
  let _ : IsScalarTower k R Z := IsScalarTower.of_compHom k R Z
  have : Module.Finite k Z := Module.Finite.trans R Z
  let b := Module.finBasis k Z
  let t (i : Fin (Module.finrank k Z)) := frobeniusLift l e h (b.coord i)
  let f := LinearMap.pi fun i ↦ r.i.hom.comp (t i)
  refine ⟨power M (Module.finrank k Z), ModuleCat.ofHom f, power_inAdd _ _, ?_⟩
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  apply b.repr.injective
  ext i
  have h₁ : r.i (t i x) = r.i (t i y) := congrFun hxy i
  have hri (a : R) : r.r (r.i a) = a :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) a
  have h₂ : t i x = t i y := by simpa only [hri] using congrArg r.r.hom h₁
  exact (frobeniusLift_trace l e h (b.coord i) x).symm.trans
    ((congrArg l h₂).trans (frobeniusLift_trace l e h (b.coord i) y))

theorem exists_add_resolution_of_frobenius [FiniteDimensional k R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (r : Retract (ModuleCat.of R R) M)
    (l : R →ₗ[k] k) (e : R ≃ₗ[k] (R →ₗ[k] k)) (h : ∀ a b, e a b = l (a*b))
    (hd : rightGlobalDim M ≤ 3) (Z : ModuleCat.{u} R) [Module.Finite R Z] :
    ∃ S : ShortComplex (ModuleCat.{u} R), S.X₃ = Z ∧ S.ShortExact ∧ (S.map (H M)).ShortExact ∧
      InAdd M S.X₁ ∧ InAdd M S.X₂ := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  exact exists_add_resolution M (separator_of_regular_retract r) (cogeneratesFinite_of_frobenius r l e h)
    hd Z

end Frobenius


end Trunc33Auslander

namespace Trunc33

open CategoryTheory CategoryTheory.Limits Trunc33Auslander
open scoped ModuleCat.Algebra

universe u

theorem sup_pd_le_of_equiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    (⨆ X : ModuleCat.{u} R, projectiveDimension X) ≤
      ⨆ Y : ModuleCat.{u} S, projectiveDimension Y := by
  have : RingHomInvPair (e : R →+* S) e.symm := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair (e.symm : S →+* R) e := RingHomInvPair.of_ringEquiv e.symm
  apply iSup_le
  intro X
  let _ := Module.compHom X e.symm.toRingHom
  let Y := ModuleCat.of S X
  let t : Y ≃ₛₗ[RingHomClass.toRingHom e.symm] X :=
    { AddEquiv.refl X with map_smul' := fun _ _ ↦ rfl }
  rw [← ModuleCat.projectiveDimension_eq_of_semiLinearEquiv (M := Y) (N := X) e.symm t]
  exact le_iSup (fun Y : ModuleCat.{u} S ↦ projectiveDimension Y) Y

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]

theorem finite_end_cat (M : ModuleCat.{u} R) [Module.Finite R M] : FiniteDimensional k (End M) := by
  have : FiniteDimensional k M := Module.Finite.trans R M
  let f : (End M) →ₗ[k] (M →ₗ[k] M) :=
    { toFun u := u.hom.restrictScalars k
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective f
  intro u v h
  exact ModuleCat.hom_ext (LinearMap.ext fun m ↦ LinearMap.congr_fun h m)

end Trunc33

namespace Trunc33

open Trunc33Auslander

universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

theorem regular_injective (l : R →ₗ[k] k) (e : R ≃ₗ[k] (R →ₗ[k] k))
    (h : ∀ a b, e a b = l (a*b)) : Module.Injective R R := by
  constructor
  intro U V _ _ _ _ f hf g
  let _ := Module.compHom U (algebraMap k R)
  let _ := Module.compHom V (algebraMap k R)
  let _ : IsScalarTower k R U := IsScalarTower.of_compHom k R U
  let _ : IsScalarTower k R V := IsScalarTower.of_compHom k R V
  obtain ⟨s, hs⟩ := (f.restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hf)
  let φ := l.comp ((g.restrictScalars k).comp s)
  let lift := frobeniusLift l e h φ
  have htrace (z : U) : l (lift (f z)) = l (g z) := by
    rw [frobeniusLift_trace]
    change l (g (s (f z))) = l (g z)
    rw [show s (f z) = z from LinearMap.congr_fun hs z]
  refine ⟨lift, fun z ↦ e.injective ?_⟩
  ext r
  rw [h, h, mul_comm _ r, mul_comm _ r]
  simpa only [map_smul, smul_eq_mul] using htrace (r • z)

end Trunc33

namespace Trunc33

open CategoryTheory CategoryTheory.Limits Trunc33Auslander

universe u
variable {R : Type u} [CommRing R]

/-- A factorization of a scalar on M induces one passing through P^n on
each retract of M^n. The same n works on the incoming and outgoing legs. -/
theorem factor_on_add (y : R) {M X P : ModuleCat.{u} R}
    (a : M ⟶ P) (b : P ⟶ M) (hab : ∀ v, b (a v) = y • v)
    (h : InAdd M X) :
    ∃ (n : ℕ) (u : X ⟶ power P n) (v : power P n ⟶ X),
      u ≫ v = (scalarNat y).app X := by
  obtain ⟨n, ⟨r⟩⟩ := h
  let u : power M n ⟶ power P n :=
    ModuleCat.ofHom (LinearMap.pi fun j ↦ a.hom.comp (LinearMap.proj j))
  let v : power P n ⟶ power M n :=
    ModuleCat.ofHom (LinearMap.pi fun j ↦ b.hom.comp (LinearMap.proj j))
  refine ⟨n, r.i ≫ u, v ≫ r.r, ?_⟩
  apply ModuleCat.hom_ext
  ext x
  change r.r.hom (fun j ↦ b (a (r.i x j))) = y • x
  simp only [hab]
  change r.r.hom (y • r.i.hom x) = y • x
  rw [map_smul]
  exact congrArg (y • ·) (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x)

theorem no_resolution {Z : Type u} [AddCommGroup Z] [Module R Z]
    (q : R →ₗ[R] Z) (hq : Function.Surjective q) (x y : R)
    (hx : ∀ z : Z, x • z = 0) (hann : ∀ r : R, x * r = 0 → q r = 0)
    (z₀ : Z) (hy : y • y • z₀ ≠ 0)
    {M P : ModuleCat.{u} R} [Projective P] [Injective P]
    (a : M ⟶ P) (b : P ⟶ M) (hab : ∀ v, b (a v) = y • v)
    (S : ShortComplex (ModuleCat.{u} R))
    (hZ : S.X₃ = ModuleCat.of R Z)
    (hs : S.ShortExact) (h₁ : InAdd M S.X₁) (h₂ : InAdd M S.X₂) : False := by
  obtain ⟨n, a', b', hI⟩ := factor_on_add y a b hab h₁
  obtain ⟨m, c, d, hP⟩ := factor_on_add y a b hab h₂
  have : Module.Injective R P := Module.injective_module_of_injective_object R P
  have : Injective (power P n) := Module.injective_object_of_injective_module R (Fin n → P)
  have : Module.Projective R P := P.projective_of_module_projective
  have : Module.Projective R (Fin m → P) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun _ : Fin m ↦ P))
  let μ := scalarNat y
  obtain ⟨u, v, huv⟩ := square_factors (fun X ↦ μ.app X) (fun f ↦ μ.naturality f)
    S hs a' b' c d hI hP
  let T := ModuleCat.of R Z
  have eqZ : S.X₃ = T := hZ
  let i := eqToIso eqZ
  let f := i.inv ≫ u
  let g := v ≫ i.hom
  have hv : f ≫ g = μ.app T ≫ μ.app T := by
    calc
      _ = i.inv ≫ (u ≫ v) ≫ i.hom := by simp [f, g]
      _ = _ := by
        rw [huv, Category.assoc, ← show i.hom ≫ μ.app T = μ.app S.X₃ ≫ i.hom from μ.naturality i.hom]
        rw [← Category.assoc i.inv, show i.inv ≫ μ.app S.X₃ = μ.app T ≫ i.inv from μ.naturality i.inv]
        simp
  exact twice_smul_not_through_projective q hq x y hx hann z₀ hy
    f.hom g.hom (fun z ↦ LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hv) z)

end Trunc33

/-!
# A left global bound for finite right modules

For a finite-dimensional algebra, vector-space duality turns a finite free
right presentation into an injective left copresentation. The proof uses
the usual precomposition action on the dual and categorical homological dimensions.

For the upstream hypothesis `hd : leftGlobalDimension (Module.End R M) = 3`,
`finite_right_end_pd_le k M 3 hd.le` supplies the finite-module dimension
bound in `Trunc33Auslander.exists_add_resolution_of_finite_bound`.
-/

namespace Trunc33Opposite

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

variable (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]

private def dualAction {B : Type u} [Ring B] (ρ : B →+* Aᵐᵒᵖ) (X : ModuleCat.{u} A) :
    B →+* Module.End k (Module.Dual k X) where
  toFun b := (DistribSMul.toLinearMap k X (ρ b).unop).dualMap
  map_one' := by ext φ x; simp
  map_mul' b c := by ext φ x; simp [mul_smul]
  map_zero' := by ext φ x; simp
  map_add' b c := by ext φ x; simp [add_smul]

/-- The left A-module dual of a right A-module. -/
def leftDual (X : ModuleCat.{u} Aᵐᵒᵖ) : ModuleCat.{u} A :=
  let _ := Module.compHom (Module.Dual k X) (dualAction k (RingEquiv.opOp A).toRingHom X)
  ModuleCat.of A (Module.Dual k X)

/-- The right A-module dual of a left A-module. -/
def rightDual (Y : ModuleCat.{u} A) : ModuleCat.{u} Aᵐᵒᵖ :=
  let _ := Module.compHom (Module.Dual k Y) (dualAction k (RingHom.id Aᵐᵒᵖ) Y)
  ModuleCat.of Aᵐᵒᵖ (Module.Dual k Y)

private abbrev formL {X : ModuleCat.{u} Aᵐᵒᵖ} (φ : leftDual k X) : Module.Dual k X := φ
private abbrev formR {Y : ModuleCat.{u} A} (φ : rightDual k Y) : Module.Dual k Y := φ

private theorem scalarL {X : ModuleCat.{u} Aᵐᵒᵖ} (a : k) (φ : leftDual k X) (x : X) :
    formL k (a • φ) x = a • formL k φ x := (formL k φ).map_smul a x

private theorem scalarR {Y : ModuleCat.{u} A} (a : k) (φ : rightDual k Y) (y : Y) :
    formR k (a • φ) y = a • formR k φ y := (formR k φ).map_smul a y

private def transposeL {X : ModuleCat.{u} Aᵐᵒᵖ} {Y : ModuleCat.{u} A}
    (f : Y ⟶ leftDual k X) : X ⟶ rightDual k Y := ModuleCat.ofHom (X := X) (Y := rightDual k Y)
  { toFun := fun x ↦ (show Module.Dual k Y from
      { toFun := fun y ↦ formL k (f y) x
        map_add' := fun y z ↦ by rw [map_add]; rfl
        map_smul' := fun a y ↦
          (congrArg (fun v ↦ formL k v x) ((f.hom.restrictScalars k).map_smul a y)).trans
            (scalarL k a (f y) x) })
    map_add' := fun x z ↦ LinearMap.ext fun y ↦ (formL k (f y)).map_add x z
    map_smul' := fun a x ↦ LinearMap.ext fun y ↦ by
      change formL k (f y) (a • x) = formL k (f (a.unop • y)) x
      exact (congrArg (fun v ↦ formL k v x) (f.hom.map_smul a.unop y)).symm }

private def transposeR {X : ModuleCat.{u} Aᵐᵒᵖ} {Y : ModuleCat.{u} A}
    (f : X ⟶ rightDual k Y) : Y ⟶ leftDual k X := ModuleCat.ofHom (X := Y) (Y := leftDual k X)
  { toFun := fun y ↦ (show Module.Dual k X from
      { toFun := fun x ↦ formR k (f x) y
        map_add' := fun x z ↦ by rw [map_add]; rfl
        map_smul' := fun a x ↦
          (congrArg (fun v ↦ formR k v y) ((f.hom.restrictScalars k).map_smul a x)).trans
            (scalarR k a (f x) y) })
    map_add' := fun y z ↦ LinearMap.ext fun x ↦ (formR k (f x)).map_add y z
    map_smul' := fun a y ↦ LinearMap.ext fun x ↦ by
      change formR k (f x) (a • y) = formR k (f (MulOpposite.op a • x)) y
      exact (congrArg (fun v ↦ formR k v y) (f.hom.map_smul (MulOpposite.op a) x)).symm }

private def pullL {X Z : ModuleCat.{u} Aᵐᵒᵖ} (f : X ⟶ Z) : leftDual k Z ⟶ leftDual k X :=
  ModuleCat.ofHom (X := leftDual k Z) (Y := leftDual k X)
    { toFun := (f.hom.restrictScalars k).dualMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a φ ↦ LinearMap.ext fun x ↦ by
        change formL k φ (MulOpposite.op a • f x) = formL k φ (f (MulOpposite.op a • x))
        exact congrArg (formL k φ) (f.hom.map_smul (MulOpposite.op a) x).symm }

private def pullR {Y Z : ModuleCat.{u} A} (f : Y ⟶ Z) : rightDual k Z ⟶ rightDual k Y :=
  ModuleCat.ofHom (X := rightDual k Z) (Y := rightDual k Y)
    { toFun := (f.hom.restrictScalars k).dualMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a φ ↦ LinearMap.ext fun y ↦ by
        change formR k φ (a.unop • f y) = formR k φ (f (a.unop • y))
        exact congrArg (formR k φ) (f.hom.map_smul a.unop y).symm }

/-- The dual of a projective right module is injective on the left,
even for infinitely generated projectives. -/
theorem injective_leftDual (X : ModuleCat.{u} Aᵐᵒᵖ) [Projective X] : Injective (leftDual k X) where
  factors {Y Z} g i _ := by
    have : Epi (pullR k i) := (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.dualMap_surjective_of_injective (f := i.hom.restrictScalars k)
        ((ModuleCat.mono_iff_injective i).mp inferInstance))
    let s := Projective.factorThru (transposeL k g) (pullR k i)
    have hs : s ≫ pullR k i = transposeL k g := Projective.factorThru_comp _ _
    refine ⟨transposeR k s, ModuleCat.hom_ext (LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_)⟩
    exact congrArg (fun v ↦ formR k v y) (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hs) x)

private def dualComplex (S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ)) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (pullL k S.g) (pullL k S.f) <| ModuleCat.hom_ext <|
    LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      change formL k φ (S.g (S.f x)) = 0
      rw [S.moduleCat_zero_apply, map_zero]

private theorem dual_shortExact {S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ)} (hs : S.ShortExact) :
    (dualComplex k S).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    (LinearMap.dualMap_injective_of_surjective (f := S.g.hom.restrictScalars k) hs.moduleCat_surjective_g)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr
    (LinearMap.dualMap_surjective_of_injective (f := S.f.hom.restrictScalars k) hs.moduleCat_injective_f)
  exact := by
    apply (dualComplex k S).moduleCat_exact_iff.mpr
    intro φ hφ
    change formL k φ ∈ LinearMap.range (S.g.hom.restrictScalars k).dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨y, rfl⟩ := S.moduleCat_exact_iff.mp hs.exact x hx
    exact LinearMap.congr_fun hφ y

private def bidual (X : ModuleCat.{u} Aᵐᵒᵖ) : X ⟶ rightDual k (leftDual k X) :=
  transposeL k (𝟙 (leftDual k X))

private theorem bidual_isIso (X : ModuleCat.{u} Aᵐᵒᵖ) [FiniteDimensional k X] :
    IsIso (bidual k X) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    apply (Module.evalEquiv k X).injective
    exact LinearMap.ext fun φ ↦ LinearMap.congr_fun h φ
  · intro Φ
    let g : Module.Dual k (Module.Dual k X) :=
      { toFun := fun φ ↦ formR k Φ φ
        map_add' := fun φ ψ ↦ (formR k Φ).map_add φ ψ
        map_smul' := fun a φ ↦ by
          have heq : (a • φ : Module.Dual k X) = formL k (a • (show leftDual k X from φ)) :=
            LinearMap.ext fun x ↦ (scalarL k a φ x).symm
          rw [heq]
          exact (formR k Φ).map_smul a (show leftDual k X from φ) }
    refine ⟨(Module.evalEquiv k X).symm g, LinearMap.ext fun φ ↦ ?_⟩
    exact Module.apply_evalEquiv_symm_apply k X (formL k φ) g

/-- A surjection of finite right modules splits if its dual has injective source. -/
private theorem retract_of_injective_leftDual [FiniteDimensional k A]
    {X P : ModuleCat.{u} Aᵐᵒᵖ} [Module.Finite Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ P]
    [Injective (leftDual k X)] (p : P ⟶ X) (hq : Function.Surjective p) :
    Nonempty (Retract X P) := by
  have : FiniteDimensional k P := Module.Finite.trans Aᵐᵒᵖ P
  have : FiniteDimensional k X := Module.Finite.trans Aᵐᵒᵖ X
  have : IsIso (bidual k P) := bidual_isIso k P
  have : IsIso (bidual k X) := bidual_isIso k X
  have : Mono (pullL k p) := (ModuleCat.mono_iff_injective _).mpr
    (LinearMap.dualMap_injective_of_surjective (f := p.hom.restrictScalars k) hq)
  obtain ⟨r, hr⟩ := Injective.factors (𝟙 (leftDual k X)) (pullL k p)
  let s := bidual k X ≫ pullR k r ≫ inv (bidual k P)
  have hs : s ≫ bidual k P = bidual k X ≫ pullR k r := by simp [s]
  have hp : p ≫ bidual k X = bidual k P ≫ pullR k (pullL k p) := rfl
  have hr' : pullR k r ≫ pullR k (pullL k p) = 𝟙 _ := by
    change pullR k (pullL k p ≫ r) = _
    rw [hr]
    rfl
  refine ⟨⟨s, p, ?_⟩⟩
  apply (cancel_mono (bidual k X)).mp
  rw [Category.assoc, hp, ← Category.assoc, hs, Category.assoc, hr', Category.comp_id,
      Category.id_comp]

private theorem projective_of_injective_leftDual [FiniteDimensional k A]
    (X : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ X] [Injective (leftDual k X)] :
    Projective X := by
  obtain ⟨m, q, hq⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ X
  let P := ModuleCat.of Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ)
  let p : P ⟶ X := ModuleCat.ofHom q
  have : Module.Finite Aᵐᵒᵖ P := inferInstanceAs (Module.Finite Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ))
  obtain ⟨ret⟩ := retract_of_injective_leftDual k p hq
  have : Module.Projective Aᵐᵒᵖ P := inferInstanceAs (Module.Projective Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ))
  have := ModuleCat.projective_of_categoryTheory_projective P
  exact ret.projective

/-- A finite right module has projective dimension at most n if its vector-space
dual has injective dimension at most n as a left module. -/
theorem pd_le_of_dual_injectiveDimension [FiniteDimensional k A] (n : ℕ)
    (X : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ X]
    (h : HasInjectiveDimensionLE (leftDual k X) n) : HasProjectiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    have : Injective (leftDual k X) := injective_iff_hasInjectiveDimensionLT_one.mpr h
    exact projective_iff_hasProjectiveDimensionLT_one.mp (projective_of_injective_leftDual k X)
  | succ n ih =>
    have : IsNoetherianRing Aᵐᵒᵖ := IsNoetherianRing.of_finite k Aᵐᵒᵖ
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ X
    let S := p.shortComplexKer
    have hs : S.ShortExact := p.shortExact_shortComplexKer hp
    have : Module.Projective Aᵐᵒᵖ S.X₂ :=
      inferInstanceAs (Module.Projective Aᵐᵒᵖ (Fin m → Aᵐᵒᵖ))
    have hP : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    have : Module.Finite Aᵐᵒᵖ S.X₁ := inferInstanceAs (Module.Finite Aᵐᵒᵖ (LinearMap.ker p))
    have hK : HasInjectiveDimensionLE (leftDual k S.X₁) n :=
      ((dual_shortExact k hs).hasInjectiveDimensionLT_X₃_iff n (injective_leftDual k S.X₂)).mpr h
    exact (hs.hasProjectiveDimensionLT_X₃_iff n hP).mpr (ih S.X₁ hK)

/-- The upstream left global dimension bound suffices for every finite right
module over the same finite-dimensional algebra. -/
theorem finite_right_pd_le_of_left_globalDim [FiniteDimensional k A] (n : ℕ)
    (h : (⨆ Y : ModuleCat.{u} A, projectiveDimension Y) ≤ n)
    (X : ModuleCat.{u} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ X] :
    projectiveDimension X ≤ n := by
  apply (projectiveDimension_le_iff X n).mpr
  apply pd_le_of_dual_injectiveDimension k n X
  rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
  intro j hj Y e
  have : HasProjectiveDimensionLE Y n := (projectiveDimension_le_iff Y n).mp ((iSup_le_iff.mp h) Y)
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) hj


end Trunc33Opposite

/-! The Frobenius functional on k[x,y]/(x³,y³) takes the coefficient of x²y².
The presentation ideal is an argument so the result specializes directly to
both Trunc33.Concrete.powers k 3 and the upstream cubeIdeal k, using rfl. -/

namespace Trunc33.Frobenius

open MvPolynomial

noncomputable section

abbrev Exponents := Fin 2 → Fin 3

/-- The bidegree of one of the nine standard monomials. -/
def exponent (i : Exponents) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v ↦ (i v : ℕ))

private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  funext v
  exact Fin.ext (congrArg (fun d : Fin 2 →₀ ℕ ↦ d v) h)

variable (k : Type*) [Field k]

abbrev Poly := MvPolynomial (Fin 2) k
abbrev cubes : Ideal (Poly k) := Ideal.span {X 0 ^ 3, X 1 ^ 3}

variable (I : Ideal (Poly k)) (hI : I = cubes k)

include hI

private theorem mem_iff (p : Poly k) :
    p ∈ I ↔ ∀ i : Exponents, coeff (exponent i) p = 0 := by
  let s : Set (Fin 2 →₀ ℕ) := {Finsupp.single 0 3, Finsupp.single 1 3}
  have crit : p ∈ I ↔ ∀ m ∈ p.support, 3 ≤ m 0 ∨ 3 ≤ m 1 := by
    simpa [hI, cubes, s, X_pow_eq_monomial, Finsupp.single_le_iff, Set.image_insert_eq]
      using MvPolynomial.mem_ideal_span_monomial_image (x := p) (s := s)
  rw [crit]
  constructor
  · intro hp i
    by_contra hn
    rcases hp _ (mem_support_iff.mpr hn) with h | h
    · exact (i 0).isLt.not_ge h
    · exact (i 1).isLt.not_ge h
  · intro hp m hm
    by_contra! h
    have small (v : Fin 2) : m v < 3 := by fin_cases v <;> first | exact h.1 | exact h.2
    let i : Exponents := fun v ↦ ⟨m v, small v⟩
    have he : exponent i = m := Finsupp.ext fun _ ↦ rfl
    exact (mem_support_iff.mp hm) (he ▸ hp i)

/-- The nine monomial coefficients descend to the quotient. -/
def coordinate (i : Exponents) : (Poly k ⧸ I) →ₗ[k] k :=
  (I.restrictScalars k).liftQ (lcoeff k (exponent i)) (fun p hp ↦
    (mem_iff k I hI p).mp hp i)

private def coordinates : (Poly k ⧸ I) →ₗ[k] (Exponents → k) :=
  LinearMap.pi (coordinate k I hI)

private theorem coordinates_injective : Function.Injective (coordinates k I hI) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_iff k I hI p).mpr (fun i ↦ congrFun hz i))

/-- The quotient has independent coordinates indexed by 0 ≤ i,j < 3. -/
def coordinateEquiv : (Poly k ⧸ I) ≃ₗ[k] (Exponents → k) := by
  classical
  apply LinearEquiv.ofBijective (coordinates k I hI)
  refine ⟨coordinates_injective k I hI, fun v ↦ ?_⟩
  refine ⟨Ideal.Quotient.mk I (∑ i, monomial (exponent i) (v i)), ?_⟩
  funext j
  change coeff (exponent j) (∑ i, monomial (exponent i) (v i)) = v j
  simp [coeff_sum, coeff_monomial, exponent_injective.eq_iff]

theorem finiteDimensional : FiniteDimensional k (Poly k ⧸ I) :=
  FiniteDimensional.of_injective _ (coordinates_injective k I hI)

theorem finrank_eq_nine : Module.finrank k (Poly k ⧸ I) = 9 := by
  rw [(coordinateEquiv k I hI).finrank_eq]
  simp [Exponents]

/-- Coefficient of the socle monomial x²y². -/
def trace : (Poly k ⧸ I) →ₗ[k] k := coordinate k I hI (fun _ ↦ 2)

theorem trace_mk (p : Poly k) :
    trace k I hI (Ideal.Quotient.mk I p) = coeff (exponent fun _ ↦ 2) p := rfl

/-- The associative symmetric form (a,b) ↦ trace(ab). -/
def pairing : (Poly k ⧸ I) →ₗ[k] Module.Dual k (Poly k ⧸ I) :=
  (LinearMap.mul k (Poly k ⧸ I)).compr₂ (trace k I hI)

/-- Pairing with the complementary monomial reads off exactly one coordinate. -/
theorem pairing_complement (z : Poly k ⧸ I) (i : Exponents) :
    pairing k I hI z (Ideal.Quotient.mk I (monomial (exponent (fun _ ↦ 2) - exponent i) 1)) =
      coordinate k I hI i z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  let t := exponent (fun _ ↦ 2)
  let m := exponent i
  have hm : m ≤ t := fun j ↦ Nat.le_of_lt_succ (i j).isLt
  change trace k I hI (Ideal.Quotient.mk I p * Ideal.Quotient.mk I (monomial (t - m) 1)) =
    coeff m p
  rw [← map_mul, trace_mk]
  change coeff t (p * monomial (t - m) 1) = coeff m p
  calc
    _ = coeff (m + (t - m)) (p * monomial (t - m) 1) := by rw [add_tsub_cancel_of_le hm]
    _ = _ := by rw [coeff_mul_monomial, mul_one]

theorem pairing_injective : Function.Injective (pairing k I hI) := by
  intro a b hab
  apply coordinates_injective k I hI
  funext i
  change coordinate k I hI i a = coordinate k I hI i b
  rw [← pairing_complement, ← pairing_complement, hab]

/-- The adjoint of the trace pairing is a linear equivalence. -/
def dualEquiv : (Poly k ⧸ I) ≃ₗ[k] Module.Dual k (Poly k ⧸ I) := by
  letI := finiteDimensional k I hI
  exact (pairing k I hI).linearEquivOfInjective (pairing_injective k I hI)
    (Subspace.dual_finrank_eq (K := k) (V := Poly k ⧸ I)).symm

/-- Compatibility argument for Trunc33Auslander.exists_add_resolution_of_product. -/
theorem dualEquiv_apply (a b : Poly k ⧸ I) :
    dualEquiv k I hI a b = trace k I hI (a * b) := rfl

end
end Trunc33.Frobenius

/-! Scalar factorizations on the finite syzygy families in MO 390275. -/

namespace Trunc33

open CategoryTheory OMA.S_mo_390275

universe u
variable {R : Type u} [CommRing R]

/-- Multiplication by a scalar factors through one projective-injective object. -/
def FactorsPI (y : R) (X : ModuleCat.{u} R) : Prop :=
  ∃ (P : ModuleCat.{u} R), Projective P ∧ Injective P ∧
    ∃ (f : X →ₗ[R] P) (g : P →ₗ[R] X), ∀ x, g (f x) = y • x

namespace FactorsPI

variable {y : R} {K M N : ModuleCat.{u} R}

theorem categorical (h : FactorsPI y M) :
    ∃ (P : ModuleCat.{u} R), Projective P ∧ Injective P ∧
      ∃ (a : M ⟶ P) (b : P ⟶ M),
        a ≫ b = ModuleCat.ofHom (y • (LinearMap.id : M →ₗ[R] M)) := by
  obtain ⟨P, hp, hi, f, g, hgf⟩ := h
  exact ⟨P, hp, hi, ModuleCat.ofHom f, ModuleCat.ofHom g, ModuleCat.hom_ext (LinearMap.ext hgf)⟩

theorem of_retract (h : FactorsPI y M) (r : Retract N M) : FactorsPI y N := by
  obtain ⟨P, hp, hi, f, g, hgf⟩ := h
  refine ⟨P, hp, hi, f.comp r.i.hom, r.r.hom.comp g, fun x ↦ ?_⟩
  have hri := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) x
  change r.r.hom (g (f (r.i.hom x))) = y • x
  rw [hgf, map_smul]
  exact congrArg (y • ·) hri

theorem of_equiv (h : FactorsPI y M) (e : M ≃ₗ[R] N) : FactorsPI y N := by
  obtain ⟨P, hp, hi, f, g, hgf⟩ := h
  refine ⟨P, hp, hi, f.comp e.symm.toLinearMap, e.toLinearMap.comp g, fun x ↦ ?_⟩
  change e (g (f (e.symm x))) = y • x
  rw [hgf, map_smul, e.apply_symm_apply]

open scoped ZeroObject in
theorem of_zero (h : ∀ x : M, y • x = 0) : FactorsPI y M :=
  ⟨0, inferInstance, inferInstance, 0, 0, fun x ↦ (h x).symm⟩

/-- Both directions use the given projective-injective middle term as the new witness. -/
theorem syzygy_iff (s : IsSyzygyStep K M) : FactorsPI y K ↔ FactorsPI y M := by
  obtain ⟨P, i, p, _, hp, hi, hinj, hsurj, hex, _, _⟩ := s
  let L := LinearMap.ker p.hom
  let e : K ≃ₗ[R] L := (LinearEquiv.ofInjective i.hom hinj).trans (LinearEquiv.ofEq _ _ hex)
  let d := p.hom.quotKerEquivOfSurjective hsurj
  constructor
  · intro h
    obtain ⟨Q, _, hQ, f, g, hgf⟩ := h.of_equiv (N := ModuleCat.of R L) e
    let : Module.Injective R Q := Module.injective_module_of_injective_object R Q
    obtain ⟨F, hF⟩ := Module.Injective.extension_property R Q _ _ L.subtype Subtype.val_injective f
    obtain ⟨b, hb⟩ := scalar_on_cokernel y L F g (fun z ↦ by
      have := LinearMap.congr_fun hF z
      exact (congrArg g this).trans (hgf z))
    have hquot : FactorsPI y (ModuleCat.of R (P ⧸ L)) := ⟨P, hp, hi, b, L.mkQ, hb⟩
    exact hquot.of_equiv d
  · rintro ⟨Q, hQ, _, f, g, hgf⟩
    let : Module.Projective R Q := ModuleCat.projective_of_module_projective Q
    obtain ⟨b, hb⟩ := scalar_on_kernel y p.hom hsurj f g hgf
    have hker : FactorsPI y (ModuleCat.of R L) := ⟨P, hp, hi, L.subtype, b, hb⟩
    exact hker.of_equiv e.symm

/-- A finite product of factorizations, including the empty product. -/
theorem pi {ι : Type} [Fintype ι] {X : ι → ModuleCat.{u} R}
    (h : ∀ i, FactorsPI y (X i)) : FactorsPI y (ModuleCat.of R (∀ i, X i)) := by
  classical
  choose P hp hi f g hgf using h
  let (i : ι) : Module.Projective R (P i) := ModuleCat.projective_of_module_projective _
  let (i : ι) : Module.Injective R (P i) := Module.injective_module_of_injective_object R _
  let : Module.Projective R (∀ i, P i) := Module.Projective.of_equiv
    (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun i ↦ (P i : Type u)))
  refine ⟨ModuleCat.of R (∀ i, P i), ModuleCat.projective_of_categoryTheory_projective _,
    Module.injective_object_of_injective_module R _, LinearMap.piMap f, LinearMap.piMap g, ?_⟩
  exact fun x ↦ funext fun i ↦ hgf i (x i)

theorem prod (hM : FactorsPI y M) (hN : FactorsPI y N) :
    FactorsPI y (ModuleCat.of R (M × N)) := by
  obtain ⟨P, hp, hi, f, g, hgf⟩ := hM
  obtain ⟨Q, hq, hj, a, b, hba⟩ := hN
  let : Module.Projective R P := ModuleCat.projective_of_module_projective _
  let : Module.Projective R Q := ModuleCat.projective_of_module_projective _
  let : Module.Injective R P := Module.injective_module_of_injective_object R _
  let : Module.Injective R Q := Module.injective_module_of_injective_object R _
  let : Module.Injective R (P × Q) := ⟨fun {_ _} _ _ _ _ t ht v ↦ by
    obtain ⟨v₁, hv₁⟩ := Module.Injective.extension_property R P _ _ t ht ((LinearMap.fst R P Q).comp v)
    obtain ⟨v₂, hv₂⟩ := Module.Injective.extension_property R Q _ _ t ht ((LinearMap.snd R P Q).comp v)
    exact ⟨v₁.prod v₂, fun x ↦ Prod.ext (LinearMap.congr_fun hv₁ x) (LinearMap.congr_fun hv₂ x)⟩⟩
  exact ⟨ModuleCat.of R (P × Q), ModuleCat.projective_of_categoryTheory_projective _,
    Module.injective_object_of_injective_module R _, f.prodMap a, g.prodMap b,
    fun x ↦ Prod.ext (hgf x.1) (hba x.2)⟩

theorem regular (y : R) [Module.Injective R R] : FactorsPI y (ModuleCat.of R R) :=
  ⟨_, ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R),
    Module.injective_object_of_injective_module R R, LinearMap.id, y • LinearMap.id, fun _ ↦ rfl⟩

end FactorsPI

namespace Family

/-- The two endpoints of an upstream step are finite over a noetherian base. -/
theorem step_finite [IsNoetherianRing R] {K M : ModuleCat.{u} R} (s : IsSyzygyStep K M) :
    Module.Finite R K ∧ Module.Finite R M := by
  obtain ⟨P, i, p, hp, _, _, hi, hs, _⟩ := s
  exact ⟨Module.Finite.of_injective i.hom hi, Module.Finite.of_surjective p.hom hs⟩

variable (k : Type u) [Field k]

noncomputable abbrev y : Truncated k := Ideal.Quotient.mk (cubeIdeal k) (MvPolynomial.X 1)

theorem simple : FactorsPI (y k) (simpleModule k) ∧ Module.Finite (Truncated k) (simpleModule k) := by
  let q := Ideal.Quotient.mk (cubeIdeal k)
  let J : Ideal (Truncated k) := Ideal.span {q (MvPolynomial.X 0), q (MvPolynomial.X 1)}
  constructor
  · apply FactorsPI.of_zero
    change ∀ z : Truncated k ⧸ J, y k • z = 0
    intro z
    obtain ⟨r, rfl⟩ := J.mkQ_surjective z
    rw [← map_smul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right r (show y k ∈ J from Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · change Module.Finite (Truncated k) (Truncated k ⧸ J)
    infer_instance

variable {n : ℕ} (X : Fin (2*n+1) → ModuleCat.{u} (Truncated k))
    (center : Nonempty (X ⟨n, by omega⟩ ≅ simpleModule k))
    (steps : ∀ j : Fin (2*n), IsSyzygyStep (X j.succ) (X j.castSucc))

include center steps

/-- Transport from the distinguished middle module to every index in either direction. -/
theorem all (j : Fin (2*n+1)) : FactorsPI (y k) (X j) ∧ Module.Finite (Truncated k) (X j) := by
  let Good (j : Fin (2*n+1)) := FactorsPI (y k) (X j) ∧ Module.Finite (Truncated k) (X j)
  have edge (j : Fin (2*n)) : Good j.castSucc ↔ Good j.succ := by
    have h := FactorsPI.syzygy_iff (y := y k) (steps j)
    have hf := step_finite (steps j)
    exact ⟨fun a ↦ ⟨h.mpr a.1, hf.1⟩, fun a ↦ ⟨h.mp a.1, hf.2⟩⟩
  have reach (j : Fin (2*n+1)) : Good 0 ↔ Good j :=
    Fin.induction Iff.rfl (fun i ih ↦ ih.trans (edge i)) j
  obtain ⟨e⟩ := center
  obtain ⟨hs, hf⟩ := simple k
  have hc : Good ⟨n, by omega⟩ := ⟨hs.of_equiv e.toLinearEquiv.symm, Module.Finite.equiv e.toLinearEquiv.symm⟩
  exact (reach j).mp ((reach _).mpr hc)

/-- The selected product has the same factorization, also for an empty selection. -/
theorem selected (T : Finset (Fin (2*n+1))) :
    FactorsPI (y k) (ModuleCat.of (Truncated k) (∀ j : T, X j)) ∧
      Module.Finite (Truncated k) (∀ j : T, X j) := by
  let (j : T) : Module.Finite (Truncated k) (X j) := (all k X center steps j).2
  exact ⟨FactorsPI.pi (fun j : T ↦ (all k X center steps j).1), inferInstance⟩

/-- The generator in the actual upstream endomorphism ring. -/
theorem generator [Module.Injective (Truncated k) (Truncated k)] (T : Finset (Fin (2*n+1))) :
    FactorsPI (y k) (ModuleCat.of (Truncated k) (Truncated k × (∀ j : T, X j))) ∧
      Module.Finite (Truncated k) (Truncated k × (∀ j : T, X j)) := by
  obtain ⟨h, hf⟩ := selected k X center steps T
  exact ⟨(FactorsPI.regular (y k)).prod h, inferInstance⟩

end Family
end Trunc33

namespace Trunc33

open CategoryTheory CategoryTheory.Limits Trunc33Auslander OMA.S_mo_390275
open scoped ModuleCat.Algebra

universe u

theorem contradict_global_dimension (k : Type u) [Field k]
    [FiniteDimensional k (Truncated k)]
    (M : ModuleCat.{u} (Truncated k))
    (hr : Retract (ModuleCat.of (Truncated k) (Truncated k)) M)
    [Module.Finite (Truncated k) M]
    (l : Truncated k →ₗ[k] k) (e : Truncated k ≃ₗ[k] Module.Dual k (Truncated k))
    (hpair : ∀ a b, e a b = l (a * b))
    (P : ModuleCat.{u} (Truncated k)) [Projective P] [Injective P]
    (a : M ⟶ P) (b : P ⟶ M) (hy : ∀ z, b (a z) = (Ideal.Quotient.mk (cubeIdeal k) (MvPolynomial.X 1)) • z)
    (right_bound : leftGlobalDimension (End M) ≤ 3 →
      ∀ X : ModuleCat.{u} (End M)ᵐᵒᵖ, Module.Finite (End M)ᵐᵒᵖ X → projectiveDimension X ≤ 3)
    (hd : leftGlobalDimension (Module.End (Truncated k) M) = 3) : False := by
  have : IsNoetherianRing (Truncated k) := IsNoetherianRing.of_finite k _
  have hleft : leftGlobalDimension (End M) ≤ 3 :=
    (sup_pd_le_of_equiv (ModuleCat.endRingEquiv (M := M))).trans hd.le
  let x : Truncated k := Ideal.Quotient.mk (cubeIdeal k) (MvPolynomial.X 0)
  let y : Truncated k := Ideal.Quotient.mk (cubeIdeal k) (MvPolynomial.X 1)
  let J : Ideal (Truncated k) := Ideal.span {x}
  let Z := ModuleCat.of (Truncated k) (Truncated k ⧸ J)
  have : Module.Finite (Truncated k) Z := inferInstanceAs (Module.Finite (Truncated k) (Truncated k ⧸ J))
  obtain ⟨S, hZ, hS, _, h₁, h₂⟩ := exists_add_resolution_of_finite_bound M
    (separator_of_regular_retract hr) (cogeneratesFinite_of_frobenius hr l e hpair)
    (right_bound hleft) Z
  obtain ⟨hq, hx, hann, hy₂⟩ := Concrete.certificate_for_ideal k (cubeIdeal k) rfl
  exact no_resolution J.mkQ hq x y hx hann 1 hy₂ a b hy S hZ hS h₁ h₂

end Trunc33

namespace Trunc33

open CategoryTheory CategoryTheory.Limits OMA.S_mo_390275
open scoped ModuleCat.Algebra

universe u

theorem global_dimension_ne_three (k : Type u) [Field k] {n : ℕ}
    (T : Finset (Fin (2*n+1))) (X : Fin (2*n+1) → ModuleCat.{u} (Truncated k))
    (center : Nonempty (X ⟨n, by omega⟩ ≅ simpleModule k))
    (steps : ∀ j : Fin (2*n), IsSyzygyStep (X j.succ) (X j.castSucc)) :
    leftGlobalDimension (Module.End (Truncated k) (Truncated k × (∀ j : T, X j))) ≠ 3 := by
  intro hd
  let R := Truncated k
  let N := ∀ j : T, X j
  let M := ModuleCat.of R (R × N)
  have : FiniteDimensional k (Truncated k) := Frobenius.finiteDimensional k (cubeIdeal k) rfl
  let l := Frobenius.trace k (cubeIdeal k) rfl
  let e := Frobenius.dualEquiv k (cubeIdeal k) rfl
  have he (a b : R) : e a b = l (a*b) := Frobenius.dualEquiv_apply k _ rfl a b
  have : Module.Injective R R := regular_injective l e he
  obtain ⟨hm, hf⟩ := Family.generator k X center steps T
  have : Module.Finite R M := hf
  obtain ⟨P,hP,hI,f,g,hgf⟩ := hm
  let r : Retract (ModuleCat.of R R) M :=
    ⟨ModuleCat.ofHom (LinearMap.inl R R N), ModuleCat.ofHom (LinearMap.fst R R N), rfl⟩
  have : FiniteDimensional k (End M) := finite_end_cat M
  refine contradict_global_dimension k M r l e he P (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    hgf ?_ hd
  intro hleft Y hY
  exact Trunc33Opposite.finite_right_pd_le_of_left_globalDim k 3 hleft Y

end Trunc33

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390275.main) := by
  intro h
  obtain ⟨n, T, X, center, steps, hd⟩ := h (ULift ℚ)
  exact Trunc33.global_dimension_ne_three _ T X center steps hd
