import OMAStatements.S_mo_480839

/-! The smooth clause permits the reduced union of a coordinate hyperplane
and the complementary coordinate point. Its support cannot be a hypersurface.

The standard chart equivalence incorporates an Apache-2.0 extract from
FormalFrontier/projective-space at commit 9dbd208f, by Formal Frontier Agents.
-/

/- A projective principal zero locus contains a relevant prime of height at most one
beneath any of its points. -/

namespace HartshorneAudit

open AlgebraicGeometry

theorem lower_prime_of_one_equation
    {A σ : Type*} [CommRing A] [IsNoetherianRing A] [SetLike σ A] [AddSubmonoidClass σ A]
    (G : ℕ → σ) [GradedRing G] (x : ProjectiveSpectrum G) {f : A}
    (hf : SetLike.IsHomogeneousElem G f) (hx : f ∈ x.asHomogeneousIdeal) :
    ∃ y : ProjectiveSpectrum G,
      y.asHomogeneousIdeal ≤ x.asHomogeneousIdeal ∧
      f ∈ y.asHomogeneousIdeal ∧ y.asHomogeneousIdeal.toIdeal.height ≤ 1 := by
  let I : Ideal A := Ideal.span {f}
  have hle : I ≤ x.asHomogeneousIdeal.toIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hx
  obtain ⟨q,hq,hqx⟩ := Ideal.exists_minimalPrimes_le hle
  let y : ProjectiveSpectrum G :=
    ⟨q.homogeneousCore G, hq.isPrime.homogeneousCore,fun h =>
      x.not_irrelevant_le (h.trans (show q.homogeneousCore G ≤ x.asHomogeneousIdeal from
        (q.toIdeal_homogeneousCore_le G).trans hqx))⟩
  have handy : y.asHomogeneousIdeal.toIdeal ≤ q := q.toIdeal_homogeneousCore_le G
  have hfq : f ∈ q := hq.le (Ideal.subset_span (by simp))
  have hheight : q.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I q hq
  exact ⟨y,handy.trans hqx,Ideal.mem_homogeneousCore_of_homogeneous_of_mem hf hfq,
    (Ideal.height_mono handy).trans hheight⟩


end HartshorneAudit

/- An explicit disconnected-support obstruction in the coordinate Proj. -/

namespace HartshorneAudit

open AlgebraicGeometry MvPolynomial Set
open OMA.S_mo_480839

abbrev Ring4 (k : Type) [Field k] := coordRing k 4
abbrev grade4 (k : Type) [Field k] := homogeneousSubmodule (Fin 5) k
abbrev Points4 (k : Type) [Field k] := ProjectiveSpectrum (grade4 k)

noncomputable def coordinatePoint {k : Type} [Field k] (v : Fin 5 → k) (h : v 0 ≠ 0) :
    Points4 k := by
  let m := RingHom.ker (MvPolynomial.eval v)
  have hm : m.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval v)
  refine ⟨m.homogeneousCore (grade4 k),hm.homogeneousCore,fun hle => ?_⟩
  have hx : (X (0 : Fin 5) : Ring4 k) ∈ HomogeneousIdeal.irrelevant (grade4 k) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (show 0<1 by decide) (isHomogeneous_X k (0:Fin 5))
  have hmem : (X (0:Fin 5):Ring4 k) ∈ m := m.toIdeal_homogeneousCore_le _ (hle hx)
  have he : v 0 = 0 := by simpa [m,RingHom.mem_ker] using hmem
  exact h he

theorem variable_at_coordinatePoint {k : Type} [Field k] (v : Fin 5 → k) (h : v 0 ≠ 0)
    (i : Fin 5) : (X i : Ring4 k) ∈ (coordinatePoint v h).asHomogeneousIdeal ↔ v i=0 := by
  let m := RingHom.ker (MvPolynomial.eval v)
  change (X i : Ring4 k) ∈ m.homogeneousCore (grade4 k) ↔ v i=0
  have he : (X i : Ring4 k) ∈ m ↔ v i=0 := by simp [m,RingHom.mem_ker]
  refine ⟨fun hx => he.mp (m.toIdeal_homogeneousCore_le _ hx),fun hx => ?_⟩
  exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,isHomogeneous_X k i⟩ (he.mpr hx)

noncomputable def originPoint (k : Type) [Field k] : Points4 k :=
  coordinatePoint (fun i => if i=0 then 1 else 0) (by simp)

noncomputable def hyperplane (k : Type) [Field k] : Set (Points4 k) :=
  ProjectiveSpectrum.zeroLocus (grade4 k) {X (0:Fin 5)}

noncomputable def pointLocus (k : Type) [Field k] : Set (Points4 k) :=
  ProjectiveSpectrum.zeroLocus (grade4 k) (Set.range fun i : Fin 4 => X i.succ)

noncomputable def unionLocus (k : Type) [Field k] : Set (Points4 k) :=
  hyperplane k ∪ pointLocus k

theorem origin_in_pointLocus (k : Type) [Field k] : originPoint k ∈ pointLocus k := by
  rintro _ ⟨i,rfl⟩
  exact (variable_at_coordinatePoint _ _ _).mpr (by simp)

theorem union_ne_univ (k : Type) [Field k] : unionLocus k ≠ univ := by
  let w : Points4 k := coordinatePoint (fun _ => 1) (by simp)
  intro h
  have hw : w ∈ unionLocus k := by rw [h]; exact mem_univ _
  rcases hw with h₀ | h₁
  · have hm : (X (0:Fin 5) : Ring4 k) ∈ w.asHomogeneousIdeal := h₀ (by simp)
    exact one_ne_zero ((variable_at_coordinatePoint _ _ _).mp hm)
  · have hm : (X (1:Fin 5) : Ring4 k) ∈ w.asHomogeneousIdeal := h₁ ⟨0,rfl⟩
    exact one_ne_zero ((variable_at_coordinatePoint _ _ _).mp hm)

private theorem coordinate_height (k : Type) [Field k] (y : Points4 k)
    (hy : y ∈ pointLocus k) : 1 < y.asHomogeneousIdeal.toIdeal.height := by
  let x₁ : Ring4 k := X (1:Fin 5)
  let x₂ : Ring4 k := X (2:Fin 5)
  let I : Ideal (Ring4 k) := Ideal.span {x₁}
  have hx₁ : Prime x₁ := MvPolynomial.X_prime
  have hI : I.IsPrime := (Ideal.span_singleton_prime hx₁.ne_zero).mpr hx₁
  have h₁ : x₁ ∈ y.asHomogeneousIdeal := hy ⟨0,rfl⟩
  have h₂ : x₂ ∈ y.asHomogeneousIdeal := hy ⟨1,rfl⟩
  have hx₂ : x₂ ∉ I := by
    intro hm
    have hd : x₁ ∣ x₂ := Ideal.mem_span_singleton.mp hm
    let e : Ring4 k →+* k := MvPolynomial.eval (fun j => if j=(1:Fin 5) then 0 else 1)
    have he := map_dvd e hd
    simp [e,x₁,x₂] at he
  have hlt : I < y.asHomogeneousIdeal.toIdeal :=
    lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr h₁)
      (fun eq => hx₂ (eq.symm ▸ h₂))
  have hI_le : I.height ≤ 1 := Ideal.height_span_singleton_le_one hx₁.not_isUnit
  have hI_height : 1 ≤ I.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx₁.ne_zero)
  have : I.FiniteHeight := I.finiteHeight_iff.mpr (Or.inr (ne_of_lt (hI_le.trans_lt (ENat.natCast_lt_top 1))))
  exact hI_height.trans_lt (Ideal.height_strict_mono_of_isPrime hlt)

/-- The hyperplane plus coordinate-point locus is no single homogeneous zero locus. -/
theorem union_ne_hypersurface {k : Type} [Field k] {f : Ring4 k}
    (hf : ∃ d, f.IsHomogeneous d) :
    ProjectiveSpectrum.zeroLocus (grade4 k) {f} ≠ unionLocus k := by
  intro eq
  have hm : originPoint k ∈ ProjectiveSpectrum.zeroLocus (grade4 k) {f} :=
    eq.symm ▸ (Or.inr (origin_in_pointLocus k))
  have hfm : f ∈ (originPoint k).asHomogeneousIdeal := hm (by simp)
  obtain ⟨y,hle,hfy,hheight⟩ := lower_prime_of_one_equation (grade4 k) (originPoint k) hf hfm
  have hy : y ∈ unionLocus k := eq ▸ (show y ∈ ProjectiveSpectrum.zeroLocus (grade4 k) {f}
    from fun z hz => by simpa using (Set.mem_singleton_iff.mp hz).symm ▸ hfy)
  rcases hy with h0 | hc
  · have hx : (X (0:Fin 5):Ring4 k) ∈ y.asHomogeneousIdeal := h0 (by simp)
    have hh : (X (0:Fin 5):Ring4 k) ∈ (originPoint k).asHomogeneousIdeal := hle hx
    exact (one_ne_zero : (1:k) ≠ 0) (by simpa [originPoint] using (variable_at_coordinatePoint _ _ _).mp hh)
  · exact (not_le_of_gt (coordinate_height k y hc)) hheight


end HartshorneAudit

/- The reduced closed subscheme and the obstruction to its being global CI. -/

namespace HartshorneAudit

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open OMA.S_mo_480839

noncomputable def unionClosed (k : Type) [Field k] : Closeds (projectiveSpace k 4) :=
  ⟨unionLocus k, (ProjectiveSpectrum.isClosed_zeroLocus (grade4 k) _).union
    (ProjectiveSpectrum.isClosed_zeroLocus (grade4 k) _)⟩

noncomputable abbrev realization (k : Type) [Field k] : Scheme :=
  (Scheme.IdealSheafData.vanishingIdeal (unionClosed k)).subscheme

noncomputable abbrev inclusion (k : Type) [Field k] : realization k ⟶ projectiveSpace k 4 :=
  (Scheme.IdealSheafData.vanishingIdeal (unionClosed k)).subschemeι

theorem inclusion_closed (k : Type) [Field k] : IsClosedImmersion (inclusion k) := by
  unfold inclusion
  infer_instance

theorem inclusion_range (k : Type) [Field k] :
    Set.range (inclusion k).base = unionLocus k := by
  unfold inclusion
  rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-- The range obstruction applies with any finite dimension at least three.
In dimension four or higher the definition would require the empty list. -/
theorem not_global_of_range {k : Type} [Field k] {S : Scheme}
    (i : S ⟶ projectiveSpace k 4) (hr : Set.range i.base = unionLocus k)
    {d : ℕ} (hD : schemeDim S = d) (hd : 3≤d) :
    ¬ IsGlobalCompleteIntersection i := by
  rintro ⟨d',fs,hD',hLen,hHom,_,_,he⟩
  have heq : d=d' := by
    have hdCast := hD.symm.trans hD'
    exact_mod_cast hdCast
  subst d'
  by_cases heD : d=3
  · subst d
    have hOne : fs.length=1 := by simpa using hLen
    obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp hOne
    have hF := hHom f (by simp)
    apply union_ne_hypersurface hF
    rw [← hr,he]
    ext x
    simp [ProjectiveSpectrum.mem_zeroLocus]
    rfl

  · have hEmpty : fs=[] := List.length_eq_zero_iff.mp (by omega)
    subst fs
    apply union_ne_univ k
    rw [← hr,he]
    simp
    rfl

theorem realization_is_not_global (k : Type) [Field k] {d : ℕ}
    (hD : schemeDim (realization k)=d) (hd : 3≤d) :
    ¬ IsGlobalCompleteIntersection (inclusion k) :=
  not_global_of_range (inclusion k) (inclusion_range k) hD hd

/-- The original smooth clause fails if the two remaining geometric premises
are supplied for the constructed closed subscheme. -/
theorem conditional_disproof (k : Type) [Field k] [IsAlgClosed k] {d : ℕ}
    (hD : schemeDim (realization k)=d) (hd : 3≤d)
    (hSm : Smooth (inclusion k ≫ Proj.toSpecZero (grade4 k))) :
    ¬ (type_of% @OMA.S_mo_480839.main) := by
  intro h
  have hGC := h.1 k 4 (realization k) (inclusion k) (inclusion_closed k)
    hSm ⟨d,hD,by omega⟩
  exact realization_is_not_global k hD hd hGC


end HartshorneAudit

/- The constructed closed subscheme has finite dimension at least three. -/

namespace HartshorneAudit

open AlgebraicGeometry MvPolynomial Set TopologicalSpace
open OMA.S_mo_480839

private noncomputable def eraseFirst (k : Type) [Field k] (n : ℕ) : Ring4 k →+* Ring4 k :=
  eval₂Hom C (fun i => if i.val<n then 0 else X i)

private theorem eraseFirst_comp (k : Type) [Field k] (a b : ℕ) (hab : a≤b) :
    (eraseFirst k b).comp (eraseFirst k a)=eraseFirst k b := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [eraseFirst]
  · intro i
    by_cases hi : i.val<a
    · have hj : i.val<b := hi.trans_le hab
      simp [eraseFirst,hi,hj]
    · simp [eraseFirst,hi]

private noncomputable def cutPoint (k : Type) [Field k] (n : ℕ) (hn : n≤4) : Points4 k := by
  let m := RingHom.ker (eraseFirst k n)
  have hm : m.IsPrime := RingHom.ker_isPrime (eraseFirst k n)
  refine ⟨m.homogeneousCore (grade4 k),hm.homogeneousCore,fun h => ?_⟩
  have hX : (X (4:Fin 5):Ring4 k) ∈ HomogeneousIdeal.irrelevant (grade4 k) :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ (show 0<1 by decide) (isHomogeneous_X k 4)
  have hx := m.toIdeal_homogeneousCore_le _ (h hX)
  simp [m,RingHom.mem_ker,eraseFirst,X_ne_zero] at hx
  omega

private theorem cutPoint_var (k : Type) [Field k] (n : ℕ) (hn : n≤4) (i : Fin 5) :
    (X i:Ring4 k) ∈ (cutPoint k n hn).asHomogeneousIdeal ↔ i.val<n := by
  let m := RingHom.ker (eraseFirst k n)
  change (X i:Ring4 k) ∈ m.homogeneousCore (grade4 k) ↔ i.val<n
  have hh : (X i:Ring4 k) ∈ m ↔ i.val<n := by
    by_cases hi : i.val<n <;> simp [m,RingHom.mem_ker,eraseFirst,hi,X_ne_zero]
  exact ⟨fun hx => hh.mp (m.toIdeal_homogeneousCore_le _ hx),
    fun hx => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,isHomogeneous_X k i⟩ (hh.mpr hx)⟩

private noncomputable def hyperplaneChain (k : Type) [Field k] (j : Fin 4) : Points4 k :=
  cutPoint k (j.val+1) (by have := j.isLt; omega)

private theorem hyperplaneChain_mem (k : Type) [Field k] (j : Fin 4) :
    hyperplaneChain k j ∈ unionLocus k := by
  left
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact (cutPoint_var _ _ _ _).2 (by change 0<j.val+1; omega)

private theorem hyperplaneChain_strict (k : Type) [Field k] :
    StrictMono (hyperplaneChain k) := by
  intro i j hij
  have hle : hyperplaneChain k i ≤ hyperplaneChain k j := by
    change (RingHom.ker (eraseFirst k (i.val+1))).homogeneousCore (grade4 k) ≤
      (RingHom.ker (eraseFirst k (j.val+1))).homogeneousCore (grade4 k)
    apply Ideal.homogeneousCore_mono
    intro x hx
    change eraseFirst k (j.val+1) x=0
    have hcomp := eraseFirst_comp k (i.val+1) (j.val+1) (by exact Nat.succ_le_succ hij.le)
    rw [← hcomp,RingHom.comp_apply,show eraseFirst k (i.val+1) x=0 from hx,map_zero]
  apply lt_of_le_not_ge hle
  intro hge
  let x : Fin 5 := ⟨i.val+1,by have := i.isLt; omega⟩
  have hm : (X x:Ring4 k) ∈ (hyperplaneChain k j).asHomogeneousIdeal :=
    (cutPoint_var _ _ _ _).2 (by change i.val+1<j.val+1; exact Nat.succ_lt_succ hij)
  exact (lt_irrefl (i.val+1)) ((cutPoint_var _ _ _ _).1 (hge hm))

private theorem le_specializes {k : Type} [Field k] (x y : Points4 k) :
    x≤y ↔ x ⤳ y := by
  rw [ProjectiveSpectrum.le_iff_mem_closure,specializes_iff_mem_closure]

private theorem inclusion_order {k : Type} [Field k] (a b : realization k) :
    ((inclusion k).base a : Points4 k).asHomogeneousIdeal ≤
      ((inclusion k).base b : Points4 k).asHomogeneousIdeal ↔ b≤a := by
  let a' : Points4 k := (inclusion k).base a
  let b' : Points4 k := (inclusion k).base b
  change a'.asHomogeneousIdeal ≤ b'.asHomogeneousIdeal ↔ b≤a
  rw [ProjectiveSpectrum.as_ideal_le_as_ideal,le_specializes,Scheme.le_iff_specializes]
  exact (inclusion_closed k).isClosedEmbedding.isInducing.specializes_iff

/-- A four-element chain in the hyperplane survives in the reduced closed subscheme. -/
theorem dimension_lower (k : Type) [Field k] : 3 ≤ schemeDim (realization k) := by
  have have_pre (i : Fin 4) : ∃ x : realization k, (inclusion k).base x=hyperplaneChain k i := by
    have hm : hyperplaneChain k i ∈ Set.range (inclusion k).base := by
      rw [inclusion_range]
      exact hyperplaneChain_mem k i
    exact hm
  choose e he using have_pre
  let s : LTSeries (realization k)ᵒᵈ :=
    { length := 3
      toFun := fun i => OrderDual.toDual (e i)
      step := fun i => by
        have h := hyperplaneChain_strict k (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
        change e i.succ < e i.castSucc
        apply lt_of_le_not_ge
        · apply (inclusion_order _ _).1
          rw [he,he,ProjectiveSpectrum.as_ideal_le_as_ideal]
          exact h.le
        · intro H
          have H' := (inclusion_order _ _).2 H
          rw [he,he,ProjectiveSpectrum.as_ideal_le_as_ideal] at H'
          exact (not_le_of_gt h) H' }
  have h := Order.LTSeries.length_le_krullDim s
  simpa [s,schemeDim] using h

/-- A specialization embedding into the prime spectrum bounds the dimension. -/
theorem dimension_upper (k : Type) [Field k] : schemeDim (realization k) ≤ 5 := by
  let f : realization k → (PrimeSpectrum (Ring4 k))ᵒᵈ := fun x =>
    OrderDual.toDual ⟨((inclusion k).base x : Points4 k).asHomogeneousIdeal.toIdeal,
      ((inclusion k).base x : Points4 k).isPrime⟩
  have h (x y : realization k) : f x ≤ f y ↔ x≤y :=
    inclusion_order y x
  have hm : StrictMono f := fun _ _ hx =>
    lt_of_le_not_ge ((h _ _).2 hx.le) (fun hy => (not_le_of_gt hx) ((h _ _).1 hy))
  have hd := Order.krullDim_le_of_strictMono f hm
  change schemeDim (realization k) ≤ _ at hd
  rw [Order.krullDim_orderDual,← ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field] at hd
  simpa using hd

theorem dimension_finite (k : Type) [Field k] :
    ∃ d : ℕ, schemeDim (realization k)=d ∧ 3≤d := by
  have hl := dimension_lower k
  have hu := dimension_upper k
  cases h : schemeDim (realization k) with
  | bot => simp [h] at hl
  | coe a =>
    rw [h] at hu hl
    have hau : a ≤ (5:ℕ∞) := WithBot.coe_le_coe.mp hu
    have hal : (3:ℕ∞) ≤ a := WithBot.coe_le_coe.mp hl
    have ha : a ≠ ⊤ := ne_of_lt (hau.trans_lt (ENat.natCast_lt_top 5))
    have ht : ((a.toNat:ℕ):ℕ∞)=a := ENat.natCast_toNat_eq_self.mpr ha
    refine ⟨a.toNat,congrArg (fun b : ℕ∞ => (b : WithBot ℕ∞)) ht.symm,?_⟩
    rw [← ht] at hal
    exact_mod_cast hal


end HartshorneAudit

/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
Extracted from FormalFrontier/projective-space at 9dbd208f.
-/



/-
# Polynomial coordinates on standard projective charts

For a finite family of homogeneous coordinates and a chosen coordinate `i`,
this file identifies the degree-zero homogeneous localization at `X i` with
the polynomial ring in the remaining ratios `X j / X i`. It also packages
pairwise overlap localizations and coordinate transitions; the homogeneous
overlap maps and identities themselves do not require a finite index type.

The result is valid over an arbitrary commutative ring, including the zero
ring. It is stated algebraically, independently of any particular construction
of projective space as a scheme.
-/


noncomputable section

open HomogeneousLocalization

namespace ProjectiveSpace

universe u v

variable (R : Type u) [CommRing R]
variable (ι : Type v) (i : ι)

local instance chartGrading :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R) :=
  MvPolynomial.gradedAlgebra

/-- Classical decidable equality on coordinate indices, scoped to this chart module. -/
local instance instDecidableEqCoordinates : DecidableEq ι := Classical.decEq ι


/-- The coordinate ring of the standard chart indexed by `i`, presented as a
degree-zero homogeneous localization. -/
abbrev StandardChart := Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i : MvPolynomial ι R)


private def dehomogenizePolynomial : (MvPolynomial ι R) →ₐ[R] (MvPolynomial {j : ι // j ≠ i} R) :=
  MvPolynomial.aeval fun j ↦ if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩

@[simp]
private lemma dehomogenizePolynomial_X_self :
    dehomogenizePolynomial R ι i (MvPolynomial.X i : MvPolynomial ι R) = 1 := by
  simp [dehomogenizePolynomial]

@[simp]
private lemma dehomogenizePolynomial_X_other (j : {j : ι // j ≠ i}) :
    dehomogenizePolynomial R ι i (MvPolynomial.X j.1) = MvPolynomial.X j := by
  simp [dehomogenizePolynomial, j.2]

private def coefficientHom : R →+* (StandardChart R ι i) :=
  (fromZeroRingHom (MvPolynomial.homogeneousSubmodule ι R) (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R))).comp
    { toFun := fun r ↦ ⟨MvPolynomial.C r,
        (MvPolynomial.mem_homogeneousSubmodule 0 _).2
          (MvPolynomial.isHomogeneous_C ι r)⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }

/-- The coefficient algebra structure on a standard chart. -/
instance standardChartAlgebra : Algebra R (StandardChart R ι i) :=
  ((fromZeroRingHom (MvPolynomial.homogeneousSubmodule ι R) (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R))).comp
    { toFun := fun r ↦ ⟨MvPolynomial.C r,
        (MvPolynomial.mem_homogeneousSubmodule 0 _).2
          (MvPolynomial.isHomogeneous_C ι r)⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }).toAlgebra

private theorem standardChartAlgebra_eq_privateConstruction :
    standardChartAlgebra R ι i = (coefficientHom R ι i).toAlgebra := by
  rfl

/-- A coefficient on a standard chart is its image from the degree-zero
homogeneous component. -/
theorem standardChart_algebraMap (r : R) :
    algebraMap R (StandardChart R ι i) r =
      fromZeroRingHom (MvPolynomial.homogeneousSubmodule ι R) (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R))
        ⟨MvPolynomial.C r,
          (MvPolynomial.mem_homogeneousSubmodule 0 _).2
            (MvPolynomial.isHomogeneous_C ι r)⟩ := rfl

/-- The homogeneous coordinates generate the polynomial ring as an algebra
over its degree-zero homogeneous component. -/
theorem adjoin_degreeZero_range_X_eq_top :
    Algebra.adjoin ((MvPolynomial.homogeneousSubmodule ι R) 0)
      (Set.range (MvPolynomial.X : ι → MvPolynomial ι R)) = ⊤ := by
  rw [eq_top_iff]
  intro p hpTop
  clear hpTop
  induction p using MvPolynomial.induction_on with
  | C r =>
      let cr : (MvPolynomial.homogeneousSubmodule ι R) 0 := ⟨MvPolynomial.C r,
        (MvPolynomial.mem_homogeneousSubmodule 0 _).2
          (MvPolynomial.isHomogeneous_C ι r)⟩
      exact algebraMap_mem (Algebra.adjoin ((MvPolynomial.homogeneousSubmodule ι R) 0)
        (Set.range (MvPolynomial.X : ι → MvPolynomial ι R))) cr
  | add p q hp hq => exact add_mem hp hq
  | mul_X p j hp =>
      exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

private lemma sum_eq_self_add_others [Fintype ι] (ai : ι → ℕ) :
    ∑ j, ai j = ai i + ∑ j : {j : ι // j ≠ i}, ai j.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j = i) ai]
  simp only [Fintype.sum_unique, (default : {j : ι // j = i}).property]

private lemma prod_eq_self_mul_others [Fintype ι] {M : Type*} [CommMonoid M]
    (f : ι → M) :
    ∏ j, f j = f i * ∏ j : {j : ι // j ≠ i}, f j.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j = i) f]
  simp only [Fintype.prod_unique, (default : {j : ι // j = i}).property]

/-- The affine coordinate `X j / X i` in the degree-zero homogeneous
localization at `X i`. -/
def coordinateRatio (j : {j : ι // j ≠ i}) : (StandardChart R ι i) :=
  Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) 1 (MvPolynomial.X j.1) (by
    simpa using MvPolynomial.isHomogeneous_X R j.1)

@[simp]
theorem coordinateRatio_val (j : {j : ι // j ≠ i}) :
    (coordinateRatio R ι i j).val =
      Localization.mk (MvPolynomial.X j.1)
        ⟨(MvPolynomial.X i : MvPolynomial ι R) ^ 1, (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ := by
  rfl

/-- A homogeneous polynomial of degree `d`, viewed as the degree-zero fraction
`F / X i ^ d` on the `i`th standard chart. -/
def homogeneousPolynomialOnChart {d : ℕ} (F : (MvPolynomial ι R)) (hF : F ∈ (MvPolynomial.homogeneousSubmodule ι R) d) : (StandardChart R ι i) :=
  Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) d F (by simpa using hF)

/-- A homogeneous polynomial of fixed degree is determined by its fraction
`F / X i ^ d` on the `i`th standard chart. -/
theorem homogeneousPolynomialOnChart_injective {d : ℕ} {F G : (MvPolynomial ι R)}
    (hF : F ∈ (MvPolynomial.homogeneousSubmodule ι R) d) (hG : G ∈ (MvPolynomial.homogeneousSubmodule ι R) d)
    (h : homogeneousPolynomialOnChart R ι i F hF =
      homogeneousPolynomialOnChart R ι i G hG) :
    F = G := by
  change Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) d F _ =
    Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) d G _ at h
  have hv := congrArg HomogeneousLocalization.val h
  change Localization.mk F _ = Localization.mk G _ at hv
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
  obtain ⟨⟨_, n, rfl⟩, hv⟩ := hv
  apply (MvPolynomial.isRegular_X_pow (R := R) (n := i) (n + d)).left
  simpa [pow_add, mul_assoc] using hv

private def chartMap : (MvPolynomial {j : ι // j ≠ i} R) →ₐ[R] (StandardChart R ι i) :=
  MvPolynomial.aeval (coordinateRatio R ι i)

private def localizationDehomogenize : Localization.Away (MvPolynomial.X i : MvPolynomial ι R) →+* (MvPolynomial {j : ι // j ≠ i} R) :=
  IsLocalization.Away.lift (R := (MvPolynomial ι R)) (S := Localization.Away (MvPolynomial.X i : MvPolynomial ι R)) (P := (MvPolynomial {j : ι // j ≠ i} R)) (MvPolynomial.X i : MvPolynomial ι R)
    (g := (dehomogenizePolynomial R ι i).toRingHom)
    (by simp)

private def dehomogenize : (StandardChart R ι i) →+* (MvPolynomial {j : ι // j ≠ i} R) :=
  (localizationDehomogenize R ι i).comp
    (algebraMap (StandardChart R ι i) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))

@[simp]
private lemma dehomogenize_coordinateRatio (j : {j : ι // j ≠ i}) :
    dehomogenize R ι i (coordinateRatio R ι i j) = MvPolynomial.X j := by
  rw [dehomogenize, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    coordinateRatio_val]
  rw [Localization.mk_eq_mk', localizationDehomogenize, IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp

@[simp]
private lemma dehomogenize_coefficient (r : R) :
    dehomogenize R ι i (algebraMap R (StandardChart R ι i) r) = MvPolynomial.C r := by
  change dehomogenize R ι i (coefficientHom R ι i r) = _
  rw [dehomogenize, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  change localizationDehomogenize R ι i
    (algebraMap (MvPolynomial ι R) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)) (MvPolynomial.C r)) = _
  simp [localizationDehomogenize]

private lemma dehomogenize_chartMap (f : (MvPolynomial {j : ι // j ≠ i} R)) :
    dehomogenize R ι i (chartMap R ι i f) = f := by
  let d : (StandardChart R ι i) →ₐ[R] (MvPolynomial {j : ι // j ≠ i} R) :=
    { __ := dehomogenize R ι i
      commutes' := dehomogenize_coefficient R ι i }
  change d (chartMap R ι i f) = f
  have h : d.comp (chartMap R ι i) = AlgHom.id R (MvPolynomial {j : ι // j ≠ i} R) := by
    apply MvPolynomial.algHom_ext
    intro j
    change dehomogenize R ι i (chartMap R ι i (MvPolynomial.X j)) =
      MvPolynomial.X j
    rw [chartMap, MvPolynomial.aeval_X, dehomogenize_coordinateRatio]
  exact DFunLike.congr_fun h f

private lemma val_mk_prod [Fintype ι] (a : ℕ) (ai : ι → ℕ)
    (ha : (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) ∈ (MvPolynomial.homogeneousSubmodule ι R) (a • 1)) :
    (Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) a
      (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) ha).val =
        Localization.mk (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j)
          ⟨(MvPolynomial.X i : MvPolynomial ι R) ^ a, (Submonoid.mem_powers_iff _ _).mpr ⟨a, rfl⟩⟩ := by
  rfl

private lemma prod_X_mem [Fintype ι] (ai : ι → ℕ) :
    (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) ∈ (MvPolynomial.homogeneousSubmodule ι R) (∑ j, ai j) := by
  simpa using SetLike.prod_pow_mem_graded (MvPolynomial.homogeneousSubmodule ι R) (fun _ : ι ↦ 1)
    (MvPolynomial.X : ι → (MvPolynomial ι R)) ai
    (F := Finset.univ) (fun j _ ↦ MvPolynomial.isHomogeneous_X R j)

private def monomialFraction [Fintype ι] (ai : ι → ℕ) : (StandardChart R ι i) :=
  Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) (∑ j, ai j)
    (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) (by
      simpa using prod_X_mem R ι ai)

private lemma chartMap_prod_eq_mk [Fintype ι] (a : ℕ) (ai : ι → ℕ)
    (hai : ∑ j, ai j = a)
    (ha : (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) ∈ (MvPolynomial.homogeneousSubmodule ι R) a) :
    chartMap R ι i (∏ j : {j : ι // j ≠ i}, MvPolynomial.X j ^ ai j.1) =
      Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) a
        (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) (by simpa using ha) := by
  apply HomogeneousLocalization.val_injective
  change (algebraMap (StandardChart R ι i) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))
      (chartMap R ι i (∏ j : {j : ι // j ≠ i}, MvPolynomial.X j ^ ai j.1)) =
    (Away.mk (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.isHomogeneous_X R i) a
      (∏ j, (MvPolynomial.X j : (MvPolynomial ι R)) ^ ai j) _).val
  rw [map_prod]
  simp only [map_pow, chartMap, MvPolynomial.aeval_X,
    HomogeneousLocalization.algebraMap_apply, val_mk_prod]
  change (algebraMap (StandardChart R ι i) (Localization.Away (MvPolynomial.X i : MvPolynomial ι R)))
    (∏ x, coordinateRatio R ι i x ^ ai x.1) = _
  rw [map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply,
    coordinateRatio_val]
  simp only [Localization.mk_pow, Localization.mk_prod]
  rw [Localization.mk_eq_mk_iff]
  rw [Localization.r_iff_of_le_nonZeroDivisors (R := (MvPolynomial ι R)) (by
    rintro _ ⟨n, rfl⟩
    exact (MvPolynomial.isRegular_X (R := R) (σ := ι) (n := i)).pow n
      |>.mem_nonZeroDivisors)]
  simp only [Submonoid.coe_finsetProd, SubmonoidClass.coe_pow, pow_one]
  have hsum : a = ai i + ∑ j : {j : ι // j ≠ i}, ai j.1 := by
    rw [← hai, sum_eq_self_add_others]
  have hden : (∏ j : {j : ι // j ≠ i}, (MvPolynomial.X i : MvPolynomial ι R) ^ ai j.1) =
      (MvPolynomial.X i : MvPolynomial ι R) ^ (∑ j : {j : ι // j ≠ i}, ai j.1) := by
    simpa using Finset.prod_pow_eq_pow_sum Finset.univ
      (fun j : {j : ι // j ≠ i} ↦ ai j.1) (MvPolynomial.X i : MvPolynomial ι R)
  rw [hsum, pow_add, hden, prod_eq_self_mul_others ι i]
  ring

private lemma chartMap_prod_eq_monomialFraction [Fintype ι] (ai : ι → ℕ) :
    chartMap R ι i (∏ j : {j : ι // j ≠ i}, MvPolynomial.X j ^ ai j.1) =
      monomialFraction R ι i ai := by
  apply chartMap_prod_eq_mk R ι i (∑ j, ai j) ai rfl
  exact prod_X_mem R ι ai

private lemma adjoin_monomialFraction_eq_top [Fintype ι] :
    Algebra.adjoin ((MvPolynomial.homogeneousSubmodule ι R) 0) (Set.range (monomialFraction R ι i)) = ⊤ := by
  have hgen := Away.adjoin_mk_prod_pow_eq_top
    (f := (MvPolynomial.X i : MvPolynomial ι R)) (d := 1)
    (MvPolynomial.isHomogeneous_X R i) ι
    (MvPolynomial.X : ι → (MvPolynomial ι R)) (adjoin_degreeZero_range_X_eq_top R ι)
    (fun _ : ι ↦ 1) (fun j ↦ MvPolynomial.isHomogeneous_X R j)
  apply top_unique
  rw [← hgen]
  apply Algebra.adjoin_mono
  rintro x ⟨a, ai, hai, hle, rfl⟩
  refine ⟨ai, ?_⟩
  have hs : ∑ j, ai j = a := by simpa using hai
  subst a
  rfl

/-- A total-degree-zero multivariable polynomial is the constant polynomial
given by its constant coefficient. -/
theorem zeroDegree_eq_C (r : (MvPolynomial.homogeneousSubmodule ι R) 0) :
    r.1 = MvPolynomial.C (r.1.coeff 0) := by
  apply (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := r.1)).1
  apply (MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).2
  exact (MvPolynomial.mem_homogeneousSubmodule 0 r.1).1 r.2

private lemma zeroDegree_algebraMap_eq (r : (MvPolynomial.homogeneousSubmodule ι R) 0) :
    algebraMap ((MvPolynomial.homogeneousSubmodule ι R) 0) (StandardChart R ι i) r =
      algebraMap R (StandardChart R ι i) (r.1.coeff 0) := by
  change fromZeroRingHom (MvPolynomial.homogeneousSubmodule ι R) (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R)) r =
    coefficientHom R ι i (r.1.coeff 0)
  rw [coefficientHom]
  apply congrArg (fromZeroRingHom (MvPolynomial.homogeneousSubmodule ι R) (Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R)))
  apply Subtype.ext
  exact zeroDegree_eq_C R ι r

private lemma chartMap_surjective [Finite ι] :
    Function.Surjective (chartMap R ι i) := by
  let := Fintype.ofFinite ι
  rw [← AlgHom.range_eq_top]
  apply top_unique
  intro x hxTop
  have hx : x ∈ Algebra.adjoin ((MvPolynomial.homogeneousSubmodule ι R) 0)
      (Set.range (monomialFraction R ι i)) := by
    rw [adjoin_monomialFraction_eq_top]
    trivial
  clear hxTop
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨ai, rfl⟩ := hx
      refine ⟨∏ j : {j : ι // j ≠ i}, MvPolynomial.X j ^ ai j.1, ?_⟩
      exact chartMap_prod_eq_monomialFraction R ι i ai
  | algebraMap r =>
      refine ⟨MvPolynomial.C (r.1.coeff 0), ?_⟩
      change chartMap R ι i (MvPolynomial.C (r.1.coeff 0)) =
        algebraMap ((MvPolynomial.homogeneousSubmodule ι R) 0) (StandardChart R ι i) r
      rw [chartMap, MvPolynomial.aeval_C]
      exact (zeroDegree_algebraMap_eq R ι i r).symm
  | add x y hx hy hx' hy' => exact add_mem hx' hy'
  | mul x y hx hy hx' hy' => exact mul_mem hx' hy'

private lemma chartMap_injective : Function.Injective (chartMap R ι i) :=
  Function.LeftInverse.injective (dehomogenize_chartMap R ι i)

/-- The degree-zero homogeneous localization at `X i` is the polynomial ring
in the affine coordinates `X j / X i`, for `j ≠ i`. -/
def standardChartEquiv [Fintype ι] : (MvPolynomial {j : ι // j ≠ i} R) ≃ₐ[R] (StandardChart R ι i) :=
  AlgEquiv.ofBijective (MvPolynomial.aeval (coordinateRatio R ι i))
    ⟨by exact chartMap_injective R ι i, by exact chartMap_surjective R ι i⟩

private theorem standardChartEquiv_eq_privateConstruction [Fintype ι] :
    standardChartEquiv R ι i =
      AlgEquiv.ofBijective (chartMap R ι i)
        ⟨chartMap_injective R ι i, chartMap_surjective R ι i⟩ := by
  rfl

@[simp]
theorem standardChartEquiv_X [Fintype ι] (j : {j : ι // j ≠ i}) :
    standardChartEquiv R ι i (MvPolynomial.X j) =
      coordinateRatio R ι i j := by
  change chartMap R ι i (MvPolynomial.X j) = coordinateRatio R ι i j
  rw [chartMap, MvPolynomial.aeval_X]

@[simp]
theorem standardChartEquiv_symm_coordinateRatio [Fintype ι] (j : {j : ι // j ≠ i}) :
    (standardChartEquiv R ι i).symm (coordinateRatio R ι i j) =
      MvPolynomial.X j := by
  rw [← standardChartEquiv_X, AlgEquiv.symm_apply_apply]

/-- The affine dehomogenization of a homogeneous polynomial on the `i`th
standard chart, characterized by the fraction `F / X i ^ d`. -/
def dehomogenizedPolynomial [Fintype ι] {d : ℕ} (F : (MvPolynomial ι R)) (hF : F ∈ (MvPolynomial.homogeneousSubmodule ι R) d) : (MvPolynomial {j : ι // j ≠ i} R) :=
  (standardChartEquiv R ι i).symm
    (homogeneousPolynomialOnChart R ι i F hF)

@[simp]
theorem standardChartEquiv_dehomogenizedPolynomial [Fintype ι] {d : ℕ}
    (F : (MvPolynomial ι R)) (hF : F ∈ (MvPolynomial.homogeneousSubmodule ι R) d) :
    standardChartEquiv R ι i (dehomogenizedPolynomial R ι i F hF) =
      homogeneousPolynomialOnChart R ι i F hF := by
  exact (standardChartEquiv R ι i).apply_symm_apply _

/-- A homogeneous polynomial of fixed degree is determined by its affine
dehomogenization on any standard chart. -/
theorem dehomogenizedPolynomial_injective [Fintype ι] {d : ℕ} {F G : (MvPolynomial ι R)}
    (hF : F ∈ (MvPolynomial.homogeneousSubmodule ι R) d) (hG : G ∈ (MvPolynomial.homogeneousSubmodule ι R) d)
    (h : dehomogenizedPolynomial R ι i F hF =
      dehomogenizedPolynomial R ι i G hG) :
    F = G := by
  apply homogeneousPolynomialOnChart_injective R ι i hF hG
  have := congrArg (standardChartEquiv R ι i) h
  simpa only [standardChartEquiv_dehomogenizedPolynomial] using this


end ProjectiveSpace

/- Reduced closed immersions are determined by their ranges. -/

namespace HartshorneAudit

open OMA.S_mo_480839


open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem realization_reduced (k : Type) [Field k] : IsReduced (realization k) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (unionClosed k)
  apply (IsReduced.iff_of_openCover I.subscheme I.subschemeCover.openCover).2
  intro U
  let V : (projectiveSpace k 4).affineOpens := U
  change IsReduced (Spec (.of (Γ(projectiveSpace k 4,V.1) ⧸ I.ideal V)))
  apply (affine_isReduced_iff _).2
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [show I.ideal V = (Scheme.IdealSheafData.vanishingIdeal (unionClosed k)).ideal V from rfl,
    Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem ker_eq_vanishingIdeal_of_reduced {X Y : Scheme} (f : X ⟶ Y) [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (Set.range f.base)) := by
  rw [← Scheme.IdealSheafData.map_bot,← Scheme.nilradical_eq_bot,
    ← Scheme.IdealSheafData.vanishingIdeal_top,Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext p
  simp [Set.image_univ]

theorem equal_kernels_of_equal_ranges {X Y Z : Scheme} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsReduced X] [IsReduced Y] (h : Set.range f.base=Set.range g.base) :
    f.ker=g.ker := by
  rw [ker_eq_vanishingIdeal_of_reduced,ker_eq_vanishingIdeal_of_reduced,h]


end HartshorneAudit

/- The restricted support is obtained by zeroing the indicated affine variables. -/

namespace HartshorneAudit

open OMA.S_mo_480839

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization

abbrev ChartRing (k : Type) [Field k] (i : Fin 5) := ProjectiveSpace.StandardChart k (Fin 5) i

noncomputable abbrev chartι (k : Type) [Field k] (i : Fin 5) :
    Spec (.of (ChartRing k i)) ⟶ projectiveSpace k 4 :=
  Proj.awayι (grade4 k) _ (isHomogeneous_X k i) (by decide : 0<1)

instance chart_open (k : Type) [Field k] (i : Fin 5) : IsOpenImmersion (chartι k i) := by
  change IsOpenImmersion ((Proj.basicOpenIsoSpec (grade4 k) (X i) (isHomogeneous_X k i)
    (by decide : 0<1)).inv ≫ (Proj.basicOpen (grade4 k) (X i)).ι)
  infer_instance

theorem chart_range (k : Type) [Field k] (i : Fin 5) :
    (chartι k i).opensRange = Proj.basicOpen (grade4 k) (X i) :=
  Proj.opensRange_awayι _ _ _ _

noncomputable def affineVariable (k : Type) [Field k] (i j : Fin 5) : ChartRing k i :=
  Away.isLocalizationElem (isHomogeneous_X k i) (isHomogeneous_X k j)

theorem affineVariable_other (k : Type) [Field k] {i j : Fin 5} (h : j≠i) :
    affineVariable k i j = ProjectiveSpace.coordinateRatio k (Fin 5) i ⟨j,h⟩ := by
  simp [affineVariable,Away.isLocalizationElem,ProjectiveSpace.coordinateRatio]

theorem chart_variable (k : Type) [Field k] (i j : Fin 5) (z : PrimeSpectrum (ChartRing k i)) :
    (X j:Ring4 k) ∈ ((chartι k i).base z : Points4 k).asHomogeneousIdeal ↔
      affineVariable k i j ∈ z.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (𝒜 := grade4 k) (isHomogeneous_X k i)
    (by decide : 0<1) (isHomogeneous_X k j) (by decide : 0<1)
  have hh := SetLike.ext_iff.mp h z
  change (chartι k i).base z ∈ Proj.basicOpen (grade4 k) (X j) ↔
    z ∈ PrimeSpectrum.basicOpen (affineVariable k i j) at hh
  change ((X j:Ring4 k) ∉ ((chartι k i).base z : Points4 k).asHomogeneousIdeal) ↔
    affineVariable k i j ∉ z.asIdeal at hh
  exact not_iff_not.mp hh

theorem chart_variable_self (k : Type) [Field k] (i : Fin 5)
    (z : PrimeSpectrum (ChartRing k i)) :
    (X i:Ring4 k) ∉ ((chartι k i).base z : Points4 k).asHomogeneousIdeal := by
  have hz : (chartι k i).base z ∈ (chartι k i).opensRange := ⟨z,rfl⟩
  rwa [chart_range] at hz

theorem chart_support (k : Type) [Field k] (i : Fin 5)
    (z : PrimeSpectrum (ChartRing k i)) :
    (chartι k i).base z ∈ unionLocus k ↔
      ∀ j : Fin 5, j≠i → (i=0 ∨ j=0) → affineVariable k i j ∈ z.asIdeal := by
  by_cases hi : i=0
  · subst i
    change _ ∈ hyperplane k ∪ pointLocus k ↔ _
    have h₀ : (chartι k 0).base z ∉ hyperplane k := by
      intro h
      exact chart_variable_self k 0 z (h (by simp))
    constructor
    · intro h j hj _
      have h := h.resolve_left h₀
      apply (chart_variable k 0 j z).mp
      exact h ⟨j.pred hj,by simp⟩
    · intro h
      right
      intro f hf
      obtain ⟨j,rfl⟩ := hf
      exact (chart_variable k 0 j.succ z).mpr
        (h _ (by simp) (Or.inl rfl))
  · change _ ∈ hyperplane k ∪ pointLocus k ↔ _
    have h₁ : (chartι k i).base z ∉ pointLocus k := by
      intro h
      exact chart_variable_self k i z (h ⟨i.pred hi,by simp⟩)
    constructor
    · intro h j _ hcase
      have h := h.resolve_right h₁
      obtain rfl := hcase.resolve_left hi
      exact (chart_variable k i 0 z).mp (h (by simp))
    · intro h
      left
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      exact (chart_variable k i 0 z).mpr (h _ (Ne.symm hi) (Or.inr rfl))


end HartshorneAudit

/- Polynomial affine models for the reduced union on the standard charts. -/

namespace HartshorneAudit

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open OMA.S_mo_480839

abbrev Other (i : Fin 5) := {j : Fin 5 // j≠i}
abbrev Kept (i : Fin 5) := {j : Other i // i≠0 ∧ j.val≠0}
abbrev ChartPoly (k : Type) [Field k] (i : Fin 5) := MvPolynomial (Other i) k
abbrev SmallPoly (k : Type) [Field k] (i : Fin 5) := MvPolynomial (Kept i) k

private noncomputable def eraseCoordinates (k : Type) [Field k] (i : Fin 5) :
    ChartPoly k i →ₐ[k] SmallPoly k i :=
  aeval fun j => if h : i≠0 ∧ j.val≠0 then X ⟨j,h⟩ else 0

private noncomputable def restoreCoordinates (k : Type) [Field k] (i : Fin 5) :
    SmallPoly k i →ₐ[k] ChartPoly k i := rename Subtype.val

private theorem erase_restore (k : Type) [Field k] (i : Fin 5) :
    (eraseCoordinates k i).comp (restoreCoordinates k i) = AlgHom.id k _ := by
  ext j
  simp [eraseCoordinates,restoreCoordinates,j.property]

private theorem erase_surj (k : Type) [Field k] (i : Fin 5) :
    Function.Surjective (eraseCoordinates k i) := by
  intro q
  refine ⟨restoreCoordinates k i q,?_⟩
  exact DFunLike.congr_fun (erase_restore k i) q

private noncomputable def erasedIdeal (k : Type) [Field k] (i : Fin 5) : Ideal (ChartPoly k i) :=
  Ideal.span ((X : Other i → ChartPoly k i) '' {j | ¬ (i≠0 ∧ j.val≠0)})

private theorem ker_erase (k : Type) [Field k] (i : Fin 5) :
    RingHom.ker (eraseCoordinates k i).toRingHom = erasedIdeal k i := by
  apply le_antisymm
  · let proj := Ideal.Quotient.mkₐ k (erasedIdeal k i)
    have hProj : proj.comp ((restoreCoordinates k i).comp (eraseCoordinates k i)) = proj := by
      ext j
      by_cases h : i≠0 ∧ j.val≠0
      · simp [eraseCoordinates,restoreCoordinates,h]
      · have hj : X j ∈ erasedIdeal k i := Ideal.subset_span ⟨j,h,rfl⟩
        have hz : proj (X j)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj
        simp [eraseCoordinates,h,hz]
    intro f hf
    have hzero : eraseCoordinates k i f=0 := hf
    have h := DFunLike.congr_fun hProj f
    change proj (restoreCoordinates k i (eraseCoordinates k i f)) = proj f at h
    rw [hzero,map_zero,map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · apply Ideal.span_le.mpr
    rintro f ⟨j,hj,rfl⟩
    change eraseCoordinates k i (X j)=0
    have h : ¬(i≠0 ∧ j.val≠0) := hj
    simp [eraseCoordinates,h]

private noncomputable def chartIso (k : Type) [Field k] (i : Fin 5) :
    ChartPoly k i ≃ₐ[k] ChartRing k i := ProjectiveSpace.standardChartEquiv k (Fin 5) i

noncomputable def chartQuot (k : Type) [Field k] (i : Fin 5) :
    ChartRing k i →ₐ[k] SmallPoly k i :=
  (eraseCoordinates k i).comp (chartIso k i).symm.toAlgHom

theorem chartQuot_surj (k : Type) [Field k] (i : Fin 5) :
    Function.Surjective (chartQuot k i) := (erase_surj k i).comp (chartIso k i).symm.surjective

noncomputable def chartModel (k : Type) [Field k] (i : Fin 5) :
    Spec (.of (SmallPoly k i)) ⟶ Spec (.of (ChartRing k i)) :=
  Spec.map (CommRingCat.ofHom (chartQuot k i).toRingHom)

theorem chartModel_closed (k : Type) [Field k] (i : Fin 5) :
    IsClosedImmersion (chartModel k i) :=
  IsClosedImmersion.spec_of_surjective _ (chartQuot_surj k i)

theorem chartModel_range (k : Type) [Field k] (i : Fin 5) :
    Set.range (chartModel k i).base = (chartι k i).base ⁻¹' unionLocus k := by
  change Set.range (PrimeSpectrum.comap (chartQuot k i).toRingHom) = _
  rw [range_comap_of_surjective _ _ (chartQuot_surj k i)]
  ext z
  change RingHom.ker (chartQuot k i).toRingHom ≤ z.asIdeal ↔ (chartι k i).base z ∈ unionLocus k
  rw [chart_support]
  constructor
  · intro hz j hj hbad
    apply hz
    change eraseCoordinates k i ((chartIso k i).symm (affineVariable k i j))=0
    rw [affineVariable_other k hj,show (chartIso k i).symm _=X (⟨j,hj⟩ : Other i)
      from ProjectiveSpace.standardChartEquiv_symm_coordinateRatio k (Fin 5) i _]
    have h : ¬ (i≠0 ∧ j≠0) := by aesop
    simp [eraseCoordinates,h]
  · intro hz x hx
    have hzero : eraseCoordinates k i ((chartIso k i).symm x)=0 := hx
    have hx' : (chartIso k i).symm x ∈ erasedIdeal k i :=
      ker_erase k i ▸ (show (chartIso k i).symm x ∈ RingHom.ker (eraseCoordinates k i).toRingHom from hzero)
    have hle : erasedIdeal k i ≤ z.asIdeal.comap (chartIso k i).toRingHom := by
      apply Ideal.span_le.mpr
      rintro f ⟨j,hj,rfl⟩
      change (chartIso k i) (X j) ∈ z.asIdeal
      rw [show (chartIso k i) (X j)=ProjectiveSpace.coordinateRatio k (Fin 5) i j
        from ProjectiveSpace.standardChartEquiv_X k (Fin 5) i j,← affineVariable_other k j.property]
      apply hz j.val j.property
      by_cases hi : i=0
      · exact Or.inl hi
      · right
        by_contra hn
        exact hj ⟨hi,hn⟩
    have h := hle hx'
    change (chartIso k i) ((chartIso k i).symm x) ∈ z.asIdeal at h
    simpa only [AlgEquiv.apply_symm_apply] using h

noncomputable def baseCoefficient (k : Type) [Field k] : k →+* grade4 k 0 where
  toFun r := ⟨C r,isHomogeneous_C _ r⟩
  map_one' := by ext; simp
  map_mul' := by intro r s; ext; simp
  map_zero' := by ext; simp
  map_add' := by intro r s; ext; simp

theorem baseCoefficient_bijective (k : Type) [Field k] : Function.Bijective (baseCoefficient k) := by
  constructor
  · intro a b h
    exact C_injective (Fin 5) k (congrArg Subtype.val h)
  · intro r
    exact ⟨r.val.coeff 0,Subtype.ext (ProjectiveSpace.zeroDegree_eq_C k (Fin 5) r).symm⟩

theorem chartModel_to_base_smooth (k : Type) [Field k] (i : Fin 5) :
    Smooth (chartModel k i ≫ chartι k i ≫ Proj.toSpecZero (grade4 k)) := by
  let h : grade4 k 0 →+* ChartRing k i :=
    fromZeroRingHom (grade4 k) (Submonoid.powers (X i))
  let e := RingEquiv.ofBijective (baseCoefficient k) (baseCoefficient_bijective k)
  have he : (chartQuot k i).toRingHom.comp h =
      (algebraMap k (SmallPoly k i)).comp e.symm.toRingHom := by
    apply RingHom.ext
    intro r
    obtain ⟨a,rfl⟩ := e.surjective r
    change chartQuot k i (h (baseCoefficient k a)) = algebraMap k (SmallPoly k i) (e.symm (e a))
    rw [e.symm_apply_apply,← (chartQuot k i).commutes]
    congr 1
  rw [show chartι k i ≫ Proj.toSpecZero (grade4 k) = Spec.map (CommRingCat.ofHom h)
    from Proj.awayι_toSpecZero _ _ _ _,chartModel,← Spec.map_comp]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  change ((chartQuot k i).toRingHom.comp h).Smooth
  rw [he]
  exact (RingHom.Smooth.of_bijective e.symm.bijective).comp
    (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth k (SmallPoly k i) from ⟨inferInstance,inferInstance⟩))


end HartshorneAudit

/- Smoothness of the explicit reduced union, checked on the polynomial charts. -/

namespace HartshorneAudit

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open OMA.S_mo_480839

private theorem pullback_smooth (k : Type) [Field k] (i : Fin 5) :
    Smooth (pullback.snd (chartι k i) (inclusion k) ≫
      inclusion k ≫ Proj.toSpecZero (grade4 k)) := by
  let a := chartι k i
  let b := inclusion k
  let Y := pullback a b
  let f : Y ⟶ _ := pullback.fst a b
  let g := chartModel k i
  have : IsClosedImmersion b := inclusion_closed k
  have : IsClosedImmersion f := inferInstance
  have : IsClosedImmersion g := chartModel_closed k i
  have : IsReduced (realization k) := realization_reduced k
  have : IsReduced Y := isReduced_of_isOpenImmersion (pullback.snd a b)
  have : IsReduced (Spec (.of (SmallPoly k i))) := inferInstance
  have hr : Set.range g.base = Set.range f.base := by
    rw [chartModel_range,show Set.range f.base = a.base ⁻¹' Set.range b.base from Scheme.Pullback.range_fst _ _,
      inclusion_range]
  have he := equal_kernels_of_equal_ranges g f hr
  let e := IsClosedImmersion.lift f g he.ge
  have : IsIso e := IsClosedImmersion.isIso_lift f g he.symm
  have ef : e ≫ f = g := IsClosedImmersion.lift_fac f g he.ge
  let c : projectiveSpace k 4 ⟶ Spec (.of (grade4 k 0)) := Proj.toSpecZero (grade4 k)
  change Smooth (pullback.snd a b ≫ b ≫ c)
  rw [← Category.assoc,← pullback.condition,Category.assoc]
  let _ : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hs : Smooth (e ≫ f ≫ a ≫ c) := by
    rw [← Category.assoc,ef]
    exact chartModel_to_base_smooth k i
  have hsInv := IsZariskiLocalAtSource.comp (P := @Smooth.{0}) hs (inv e)
  simpa only [← Category.assoc,IsIso.inv_hom_id,Category.id_comp] using hsInv

private noncomputable def chartCover (k : Type) [Field k] :
    (projectiveSpace k 4).AffineOpenCover where
  I₀ := Fin 5
  X i := .of (ChartRing k i)
  f := chartι k
  idx x := by
    have h : x ∈ ⨆ i : Fin 5, Proj.basicOpen (grade4 k) (X i) := by
      rw [Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1,isHomogeneous_X k i⟩)
        (ProjectiveSpace.adjoin_degreeZero_range_X_eq_top k (Fin 5))]
      exact Set.mem_univ _
    exact (Opens.mem_iSup.mp h).choose
  covers x := by
    change x ∈ (chartι k _).opensRange
    rw [chart_range]
    exact (Opens.mem_iSup.mp (show x ∈ ⨆ i : Fin 5, Proj.basicOpen (grade4 k) (X i) from by
      rw [Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1,isHomogeneous_X k i⟩)
        (ProjectiveSpace.adjoin_degreeZero_range_X_eq_top k (Fin 5))]
      exact Set.mem_univ _)).choose_spec

theorem realization_smooth (k : Type) [Field k] :
    Smooth (inclusion k ≫ Proj.toSpecZero (grade4 k)) := by
  let _ : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0})
    ((chartCover k).openCover.pullback₂ (inclusion k)) (f := inclusion k ≫ Proj.toSpecZero (grade4 k))
    (fun i => pullback_smooth k i)

theorem first_conjunct_disproof : ¬ (type_of% @OMA.S_mo_480839.main) := by
  obtain ⟨d,hD,hd⟩ := dimension_finite ℂ
  exact conditional_disproof ℂ hD hd (realization_smooth ℂ)


end HartshorneAudit

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480839.main) :=
  HartshorneAudit.first_conjunct_disproof
