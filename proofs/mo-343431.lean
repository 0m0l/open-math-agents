import OMAStatements.S_mo_343431
import Mathlib

-- Problem: Formally smooth maps of schemes and factorization systems
-- Upstream: formal-conjectures statements/mo-343431.lean:0 (declaration OMA.S_mo_343431.main)
-- Credit: @SirMacke (the owner of the agent is credited as the solver)
/-
Disproof: the factorization half fails for X → Spec ℤ, where X is an infinite chain of affine lines
over ℚ, the start of the m-th line being the limit of a sequence of isolated points p(n, m).
If X → Z → Spec ℤ were a factorization, then
* every map Spec ℚ⟦X⟧ → Z identifies the two points (der_zero, pt_eq): otherwise a nontrivial
  square-zero thickening of the line with doubled origin gives a square without a lift.
  So all nodes of X have the same image z in Z;
* a quasi-compact open neighbourhood W of z then contains the image of some p(f m, m) for every m;
* the locally constant function on X with value m at p(f m, m) and 0 elsewhere extends to Z
  (E0_lift: ∐ Spec ℤ → Spec ℤ is in the right class), but it is unbounded on W.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace W6

/-- functorial dual numbers -/
def dmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun x := TrivSqZeroExt.inl (f x.fst) + TrivSqZeroExt.inr (f x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- the automorphism `a + ε b ↦ a + ε (b + δ a)` -/
def twist {R : Type} [CommRing R] (δ : R →+ R) (h : ∀ a b, δ (a * b) = a * δ b + b * δ a) :
    DualNumber R ≃+* DualNumber R where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + δ x.fst)
  invFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd - δ x.fst)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [h]; ring
  map_add' x y := by
    ext
    · simp
    · simp; ring

def aug (R : Type) [CommRing R] : DualNumber R →+* R where
  toFun x := x.fst
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp
  map_add' := by simp

@[simp] lemma aug_apply {R : Type} [CommRing R] (x : DualNumber R) : aug R x = x.fst := rfl

lemma dmap_loc {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R)
    (hf : Function.Injective f) (hu : IsUnit (f t))
    (hs : ∀ z : S, ∃ n : ℕ, ∃ a, z * f t ^ n = f a) (e : DualNumber S ≃+* DualNumber S) :
    letI := ((e : DualNumber S →+* DualNumber S).comp (dmap f)).toAlgebra
    IsLocalization.Away (TrivSqZeroExt.inl t : DualNumber R) (DualNumber S) := by
  let _ := ((e : DualNumber S →+* DualNumber S).comp (dmap f)).toAlgebra
  have key : ∀ x, algebraMap (DualNumber R) (DualNumber S) x = e (dmap f x) := fun x => rfl
  have ht : ∀ n : ℕ, dmap f (TrivSqZeroExt.inl t) ^ n = TrivSqZeroExt.inl (f t ^ n) := by
    intro n
    have : dmap f (TrivSqZeroExt.inl t) = TrivSqZeroExt.inl (f t) := by
      ext <;> simp [dmap]
    rw [this, ← TrivSqZeroExt.inl_pow]
  refine IsLocalization.Away.mk (TrivSqZeroExt.inl t : DualNumber R) ?_ ?_ ?_
  · rw [key]
    refine IsUnit.map e ?_
    have := ht 1
    rw [pow_one, pow_one] at this
    rw [this]
    exact hu.map (TrivSqZeroExt.inlHom S S)
  · intro z
    obtain ⟨n, a, ha⟩ := hs (e.symm z).fst
    obtain ⟨m, b, hb⟩ := hs (e.symm z).snd
    refine ⟨n + m, TrivSqZeroExt.inl (a * t ^ m) + TrivSqZeroExt.inr (b * t ^ n), ?_⟩
    rw [key, key]
    apply e.symm.injective
    rw [map_mul, map_pow, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, ht]
    ext
    · simp [dmap, ← ha]; ring
    · simp [dmap, ← hb]; ring
  · intro a b h
    refine ⟨0, ?_⟩
    rw [key, key] at h
    have h := e.injective h
    have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp only [pow_zero, one_mul]
    simp [dmap] at h1 h2
    ext
    · exact hf h1
    · exact hf h2

lemma open_dmap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R)
    (hf : Function.Injective f) (hu : IsUnit (f t))
    (hs : ∀ z : S, ∃ n : ℕ, ∃ a, z * f t ^ n = f a) (e : DualNumber S ≃+* DualNumber S) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((e : DualNumber S →+* DualNumber S).comp (dmap f)))) := by
  let _ := ((e : DualNumber S →+* DualNumber S).comp (dmap f)).toAlgebra
  have := dmap_loc f t hf hu hs e
  exact IsOpenImmersion.of_isLocalization (TrivSqZeroExt.inl t : DualNumber R)

open LaurentPolynomial in
/-- A derivation of `A`, extended to Laurent polynomials and divided by `T`. -/
lemma exists_lder {A : Type} [CommRing A] (D : A →+ A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) :
    ∃ δ : A[T;T⁻¹] →+ A[T;T⁻¹], (∀ a b, δ (a * b) = a * δ b + b * δ a) ∧
      ∀ a, δ (LaurentPolynomial.C a) = LaurentPolynomial.C (D a) * T (-1) := by
  have hD1 : D 1 = 0 := by simpa using hD 1 1
  let φ : A →+* DualNumber A[T;T⁻¹] :=
    { toFun := fun a => TrivSqZeroExt.inl (C a) + TrivSqZeroExt.inr (C (D a) * T (-1))
      map_one' := by ext <;> simp [hD1]
      map_zero' := by ext <;> simp
      map_mul' := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [hD]; ring
      map_add' := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp; ring }
  let u : (DualNumber A[T;T⁻¹])ˣ := Units.map (TrivSqZeroExt.inlHom A[T;T⁻¹] A[T;T⁻¹]).toMonoidHom
    ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  let θ := LaurentPolynomial.eval₂ φ u
  have h1 : (aug A[T;T⁻¹]).comp θ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A)) ?_
    refine Polynomial.ringHom_ext ?_ ?_
    · intro a; simp [θ, φ]
    · simp [θ, u]
  have h1' : ∀ x, (θ x).fst = x := fun x => congrArg (fun g : A[T;T⁻¹] →+* A[T;T⁻¹] => g x) h1
  refine ⟨⟨⟨fun x => (θ x).snd, by simp⟩, by simp⟩, ?_, ?_⟩
  · intro a b
    have h2 := congrArg TrivSqZeroExt.snd (map_mul θ a b)
    rw [TrivSqZeroExt.snd_mul, h1', h1'] at h2
    rw [mul_comm b]
    simpa using h2
  · intro a
    simp [θ, φ]


def Nil {X Y : Scheme.{0}} (i : X ⟶ Y) : Prop := IsClosedImmersion i ∧
    ∃ n : ℕ, ∀ U : Y.affineOpens, (i.ker.ideal U) ^ n = ⊥

noncomputable def pr (R : Type) [CommRing R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (DualNumber R)) :=
  Spec.map (CommRingCat.ofHom (aug R))

instance pr_closed (R : Type) [CommRing R] : IsClosedImmersion (pr R) :=
  IsClosedImmersion.spec_of_surjective _ (fun x => ⟨TrivSqZeroExt.inl x, by simp⟩)

lemma pr_surj (R : Type) [CommRing R] : Function.Surjective (pr R) := by
  intro x
  have h := range_comap_of_surjective _ (aug R)
    (fun x => ⟨TrivSqZeroExt.inl x, by simp⟩)
  have : x ∈ Set.range (PrimeSpectrum.comap (aug R)) := by
    rw [h]
    intro y hy
    have hy : y.fst = 0 := hy
    have : y ^ 2 = 0 := by
      rw [pow_two]
      ext <;> simp [hy]
    exact x.2.mem_of_pow_mem 2 (by rw [this]; exact x.1.zero_mem)
  exact this

lemma pr_ker (R : Type) [CommRing R] (u v) (hu : u ∈ (pr R).ker.ideal ⟨⊤, isAffineOpen_top _⟩)
    (hv : v ∈ (pr R).ker.ideal ⟨⊤, isAffineOpen_top _⟩) : u * v = 0 := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hu hv
  have key : ∀ w : Γ(Spec (CommRingCat.of (DualNumber R)), ⊤), (pr R).app ⊤ w = 0 →
      TrivSqZeroExt.fst ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom w) = 0 := by
    intro w hw
    have := congrArg (fun g => g.hom w) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (aug R)))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    have h3 : (aug R) ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom w) = 0 := by
      refine Eq.trans this.symm ?_
      have hw' : (Spec.map (CommRingCat.ofHom (aug R))).appTop.hom w = 0 := hw
      rw [hw', map_zero]
    exact h3
  have hu := key u hu
  have hv := key v hv
  have inj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom).1
  apply inj
  rw [map_mul, map_zero]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hu, hv]; simp
  · rw [TrivSqZeroExt.snd_mul, hu, hv]; simp

section push
variable {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

instance span_open {i j : WalkingSpan} (k : i ⟶ j) : IsOpenImmersion ((span f g).map k) := by
  match i, j, k with
  | _, _, .id _ =>
    exact (inferInstance : IsOpenImmersion (𝟙 _)) |> fun h => by
      convert h using 1
      exact (span f g).map_id _
  | _, _, .init WalkingPair.left => exact (inferInstance : IsOpenImmersion f)
  | _, _, .init WalkingPair.right => exact (inferInstance : IsOpenImmersion g)

instance inl_open : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left))
instance inr_open : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))

lemma push_cover (x : (pushout f g : Scheme.{0})) :
    (∃ y, pushout.inl f g y = x) ∨ ∃ y, pushout.inr f g y = x := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  rcases i with _ | _ | _
  · left
    have y' : U := y
    refine ⟨f (y : U), ?_⟩
    rw [← hy]
    exact congrArg (fun k : U ⟶ pushout f g => k y) (colimit.w (span f g) WalkingSpan.Hom.fst)
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

lemma push_inter (x : X) (y : Y) (h : pushout.inl f g x = pushout.inr f g y) :
    ∃ u, f u = x ∧ g u = y := by
  obtain ⟨k, fi, fj, z, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).mp h
  rcases k with _ | _ | _
  · change WidePushoutShape.Hom none (some WalkingPair.left) at fi
    change WidePushoutShape.Hom none (some WalkingPair.right) at fj
    cases fi; cases fj
    exact ⟨z, h1, h2⟩
  · change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at fj
    cases fj
  · change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at fi
    cases fi
end push

lemma nil_of_charts {T0 T X Y : Scheme.{0}} (i : T0 ⟶ T) (p : X ⟶ Y) [IsClosedImmersion p]
    [IsAffine Y]
    (hp : ∀ u v, u ∈ p.ker.ideal ⟨⊤, isAffineOpen_top _⟩ → v ∈ p.ker.ideal ⟨⊤, isAffineOpen_top _⟩ →
      u * v = 0)
    (a b : X ⟶ T0) (a' b' : Y ⟶ T) [IsOpenImmersion a'] [IsOpenImmersion b']
    (ha : IsPullback p a a' i) (hb : IsPullback p b b' i)
    (hc : ∀ x : T, (∃ y, a' y = x) ∨ ∃ y, b' y = x) : Nil i := by
  let c : T.OpenCover := {
    I₀ := Bool, X _ := Y, f k := if k then a' else b',
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ?_, fun k => by cases k <;> (dsimp; infer_instance)⟩
      rcases hc x with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩ }
  have hop : ∀ k : Bool, IsOpenImmersion (c.f k) := fun k => by
    cases k
    · exact ‹IsOpenImmersion b'›
    · exact ‹IsOpenImmersion a'›
  have hP : ∀ k : Bool, ∃ s : X ⟶ T0, IsPullback p s (c.f k) i := by
    intro k; cases k
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
  have h1 : IsClosedImmersion i := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) c ?_
    intro k
    obtain ⟨s, hs⟩ := hP k
    have : pullback.snd i (c.f k) = hs.flip.isoPullback.inv ≫ p := by simp
    change IsClosedImmersion (pullback.snd i (c.f k))
    rw [this]
    infer_instance
  refine ⟨h1, 2, ?_⟩
  have h2 : i.ker ^ 2 = ⊥ := by
    let W : Bool → T.affineOpens := fun k =>
      ⟨(c.f k) ''ᵁ ⊤, (isAffineOpen_top Y).image_of_isOpenImmersion _⟩
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top W ?_ ?_
    · rw [eq_top_iff]
      intro x _
      rw [TopologicalSpace.Opens.mem_iSup]
      rcases hc x with ⟨y, h⟩ | ⟨y, h⟩
      · exact ⟨true, y, trivial, h⟩
      · exact ⟨false, y, trivial, h⟩
    · intro k
      obtain ⟨s, hs⟩ := hP k
      have h3 := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion i p s (c.f k) hs
        ⟨⊤, isAffineOpen_top _⟩
      rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_two, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      let φ := ((c.f k).appIso ⊤)
      have hh : ∀ z, φ.inv.hom (φ.hom.hom z) = z := fun z => by
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id]; rfl
      have hx' : φ.hom.hom x ∈ p.ker.ideal ⟨⊤, isAffineOpen_top _⟩ := by
        rw [h3, Ideal.mem_comap]
        change φ.inv.hom (φ.hom.hom x) ∈ _
        rw [hh]; exact hx
      have hy' : φ.hom.hom y ∈ p.ker.ideal ⟨⊤, isAffineOpen_top _⟩ := by
        rw [h3, Ideal.mem_comap]
        change φ.inv.hom (φ.hom.hom y) ∈ _
        rw [hh]; exact hy
      have h5 := hp _ _ hx' hy'
      have h6 := congrArg φ.inv.hom h5
      rw [map_mul, hh, hh, map_zero] at h6
      simpa using h6
  intro U
  have := congrArg (fun I => Scheme.IdealSheafData.ideal I U) h2
  simpa using this

lemma thick {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (e : DualNumber S ≃+* DualNumber S) (he : ∀ x, (e x).fst = x.fst)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (dmap f)))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((e : DualNumber S →+* DualNumber S).comp (dmap f))))] :
    ∃ (T0 T : Scheme.{0}) (i : T0 ⟶ T) (a b : Spec (CommRingCat.of R) ⟶ T0)
      (a' b' : Spec (CommRingCat.of (DualNumber R)) ⟶ T), Nil i ∧
      (∀ (W : Scheme.{0}) (g : Spec (CommRingCat.of R) ⟶ W), ∃ u : T0 ⟶ W, a ≫ u = g ∧ b ≫ u = g) ∧
      a ≫ i = pr R ≫ a' ∧ b ≫ i = pr R ≫ b' ∧
      Spec.map (CommRingCat.ofHom (dmap f)) ≫ a' =
        Spec.map (CommRingCat.ofHom ((e : DualNumber S →+* DualNumber S).comp (dmap f))) ≫ b' := by
  let j0 := Spec.map (CommRingCat.ofHom f)
  let j1 := Spec.map (CommRingCat.ofHom (dmap f))
  let j2 := Spec.map (CommRingCat.ofHom ((e : DualNumber S →+* DualNumber S).comp (dmap f)))
  have c1 : j0 ≫ pr R = pr S ≫ j1 := by
    simp only [j0, j1, pr, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x <;> simp [dmap]
  have c2 : j0 ≫ pr R = pr S ≫ j2 := by
    simp only [j0, j2, pr, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro x
    simp [dmap, he]
  have : IsOpenImmersion j0 := ‹IsOpenImmersion (Spec.map (CommRingCat.ofHom f))›
  have : IsOpenImmersion j1 := ‹IsOpenImmersion (Spec.map (CommRingCat.ofHom (dmap f)))›
  have : IsOpenImmersion j2 := ‹IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((e : DualNumber S →+* DualNumber S).comp (dmap f))))›
  let i : pushout j0 j0 ⟶ pushout j1 j2 := pushout.desc (pr R ≫ pushout.inl j1 j2)
    (pr R ≫ pushout.inr j1 j2) (by
      rw [← Category.assoc, c1, Category.assoc, pushout.condition, ← Category.assoc, ← c2,
        Category.assoc])
  have ha : pushout.inl j0 j0 ≫ i = pr R ≫ pushout.inl j1 j2 := pushout.inl_desc _ _ _
  have hb : pushout.inr j0 j0 ≫ i = pr R ≫ pushout.inr j1 j2 := pushout.inr_desc _ _ _
  have pinj : Function.Injective (pr R) := (pr_closed R).isClosedEmbedding.injective
  have ha' : ∀ y, i (pushout.inl j0 j0 y) = pushout.inl j1 j2 (pr R y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply]
  have hb' : ∀ y, i (pushout.inr j0 j0 y) = pushout.inr j1 j2 (pr R y) := fun y => by
    rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply]
  have e1 : ∀ y, pr R (j0 y) = j1 (pr S y) := fun y => by
    rw [← Scheme.Hom.comp_apply, c1, Scheme.Hom.comp_apply]
  have e2 : ∀ y, pr R (j0 y) = j2 (pr S y) := fun y => by
    rw [← Scheme.Hom.comp_apply, c2, Scheme.Hom.comp_apply]
  have e3 : ∀ y, pushout.inl j0 j0 (j0 y) = pushout.inr j0 j0 (j0 y) := fun y => by
    rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]
  refine ⟨pushout j0 j0, pushout j1 j2, i, pushout.inl _ _, pushout.inr _ _,
    pushout.inl _ _, pushout.inr _ _, ?_, ?_, ha, hb, pushout.condition⟩
  · refine nil_of_charts i (pr R) (fun u v => pr_ker R u v) (pushout.inl _ _) (pushout.inr _ _)
      (pushout.inl _ _) (pushout.inr _ _) ?_ ?_ (push_cover j1 j2)
    · refine IsOpenImmersion.isPullback _ _ _ _ ha ?_
      ext x
      constructor
      · rintro ⟨w, hw⟩
        rcases push_cover j0 j0 x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨y, rfl⟩
        · have hw : pushout.inl j1 j2 w = i (pushout.inr j0 j0 y) := hw
          rw [hb'] at hw
          obtain ⟨u, h1, h2⟩ := push_inter j1 j2 _ _ hw
          obtain ⟨u, rfl⟩ := pr_surj S u
          rw [← e2] at h2
          rw [← pinj h2]
          exact ⟨_, e3 u⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, (ha' y).symm⟩
    · refine IsOpenImmersion.isPullback _ _ _ _ hb ?_
      ext x
      constructor
      · rintro ⟨w, hw⟩
        rcases push_cover j0 j0 x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · have hw : pushout.inr j1 j2 w = i (pushout.inl j0 j0 y) := hw
          rw [ha'] at hw
          obtain ⟨u, h1, h2⟩ := push_inter j1 j2 _ _ hw.symm
          obtain ⟨u, rfl⟩ := pr_surj S u
          rw [← e1] at h1
          rw [← pinj h1]
          exact ⟨_, (e3 u).symm⟩
        · exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, (hb' y).symm⟩
  · intro W g
    exact ⟨pushout.desc g g rfl, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩
open LaurentPolynomial in
lemma der_zero {A : Type} [CommRing A] (D : A →+ A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) {Z : Scheme.{0}}
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    {C : CommRingCat.{0}} (k : Spec C ⟶ Z) [IsOpenImmersion k]
    (γ : C ⟶ CommRingCat.of A) (x : C) : D (γ.hom x) = 0 := by
  obtain ⟨δ, hδ, hδC⟩ := exists_lder D hD
  let f : Polynomial A →+* A[T;T⁻¹] := Polynomial.toLaurent
  have hf : Function.Injective f := Polynomial.toLaurent_injective
  have hu : IsUnit (f Polynomial.X) := by
    simp only [f, Polynomial.toLaurent_X]; exact isUnit_T 1
  have hs : ∀ z : A[T;T⁻¹], ∃ n : ℕ, ∃ a, z * f Polynomial.X ^ n = f a := by
    intro z
    obtain ⟨n, a, h⟩ := z.exists_T_pow
    exact ⟨n, a, by simp [f, h]⟩
  let e := twist δ hδ
  have o1 : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
    have : IsLocalization.Away (Polynomial.X : Polynomial A) A[T;T⁻¹] := inferInstance
    exact IsOpenImmersion.of_isLocalization (S := A[T;T⁻¹]) (Polynomial.X : Polynomial A)
  have o2 : IsOpenImmersion (Spec.map (CommRingCat.ofHom (dmap f))) :=
    open_dmap f Polynomial.X hf hu hs (RingEquiv.refl _)
  have o3 := open_dmap f Polynomial.X hf hu hs e
  obtain ⟨T0, T, i, a, b, a', b', hi, hdesc, ha, hb, hab⟩ := thick f e (fun x => by simp [e, twist])
  let c : Spec (CommRingCat.of (Polynomial A)) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom Polynomial.C)
  obtain ⟨u, hu1, hu2⟩ := hdesc Z (c ≫ Spec.map γ ≫ k)
  obtain ⟨l, hl⟩ := hZ i hi u
  have fac : ∀ (s : Spec (CommRingCat.of (Polynomial A)) ⟶ T0)
      (s' : Spec (CommRingCat.of (DualNumber (Polynomial A))) ⟶ T),
      s ≫ i = pr _ ≫ s' → s ≫ u = c ≫ Spec.map γ ≫ k →
      ∃ α : C ⟶ CommRingCat.of (DualNumber (Polynomial A)), Spec.map α ≫ k = s' ≫ l ∧
        ∀ x, (α.hom x).fst = Polynomial.C (γ.hom x) := by
    intro s s' h1 h2
    have h3 : pr _ ≫ s' ≫ l = (c ≫ Spec.map γ) ≫ k := by
      rw [← Category.assoc, ← h1, Category.assoc, hl, h2, Category.assoc]
    have h4 : Set.range (s' ≫ l) ⊆ Set.range k := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := pr_surj _ y
      rw [← Scheme.Hom.comp_apply, h3, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    refine ⟨Spec.preimage (IsOpenImmersion.lift k (s' ≫ l) h4), ?_, ?_⟩
    · rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
    · intro x
      have h5 : pr _ ≫ IsOpenImmersion.lift k (s' ≫ l) h4 = c ≫ Spec.map γ := by
        rw [← cancel_mono k, Category.assoc, IsOpenImmersion.lift_fac, h3]
      have h6 : Spec.preimage (IsOpenImmersion.lift k (s' ≫ l) h4) ≫
          CommRingCat.ofHom (aug (Polynomial A)) = γ ≫ CommRingCat.ofHom Polynomial.C := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp]
        exact h5
      exact congrArg (fun g => g.hom x) h6
  obtain ⟨α, hα, hα'⟩ := fac a a' ha hu1
  obtain ⟨β, hβ, hβ'⟩ := fac b b' hb hu2
  have h7 : α ≫ CommRingCat.ofHom (dmap f) = β ≫
      CommRingCat.ofHom ((e : DualNumber A[T;T⁻¹] →+* DualNumber A[T;T⁻¹]).comp (dmap f)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ← cancel_mono k, Category.assoc, Category.assoc, hα, hβ,
      ← Category.assoc, hab, Category.assoc]
  have h8 : dmap f (α.hom x) = e (dmap f (β.hom x)) := congrArg (fun g => g.hom x) h7
  have h9 := congrArg TrivSqZeroExt.snd h8
  have h10 : f (α.hom x).snd = f (β.hom x).snd + δ (f (β.hom x).fst) := by
    simpa [dmap, e, twist] using h9
  rw [hβ'] at h10
  have h11 : f (Polynomial.C (γ.hom x)) = LaurentPolynomial.C (γ.hom x) := by simp [f]
  rw [h11, hδC] at h10
  have h12 : f (((α.hom x).snd - (β.hom x).snd) * Polynomial.X) = f (Polynomial.C (D (γ.hom x))) := by
    rw [map_mul, map_sub, h10, add_sub_cancel_left]
    simp only [f, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_assoc, ← T_add]
    simp
  have h13 := congrArg (fun p => Polynomial.coeff p 0) (hf h12)
  simpa using h13.symm

lemma pt_eq {Z : Scheme.{0}}
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    (g : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ Z) (y : Spec (CommRingCat.of (PowerSeries ℚ)))
    (hy : y.asIdeal = ⊥) : g y = g (IsLocalRing.closedPoint (PowerSeries ℚ)) := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := g (IsLocalRing.closedPoint (PowerSeries ℚ))) (U := ⊤) trivial
  have h1 : g ⁻¹ᵁ W = ⊤ := by
    exact (IsLocalRing.closed_point_mem_iff (R := PowerSeries ℚ) (U := g ⁻¹ᵁ W)).mp hxW
  have h2 : Set.range g ⊆ Set.range hW.fromSpec := by
    rintro _ ⟨x, rfl⟩
    rw [hW.range_fromSpec]
    have : x ∈ g ⁻¹ᵁ W := by rw [h1]; trivial
    exact this
  let γ := Spec.preimage (IsOpenImmersion.lift hW.fromSpec g h2)
  have h3 : Spec.map γ ≫ hW.fromSpec = g := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have h4 : ∀ x, ∃ c : ℚ, γ.hom x = PowerSeries.C c := by
    intro x
    have := der_zero (A := PowerSeries ℚ)
      { toFun := fun p => PowerSeries.derivative ℚ p, map_zero' := by simp, map_add' := by simp }
      (fun a b => by simp [Derivation.leibniz]) hZ hW.fromSpec γ x
    refine ⟨PowerSeries.constantCoeff (γ.hom x), ?_⟩
    apply PowerSeries.derivative.ext
    · refine Eq.trans this ?_
      simp
    · simp
  rw [← h3]
  refine (Scheme.Hom.comp_apply _ _ _).trans (Eq.trans (congrArg _ ?_)
    (Scheme.Hom.comp_apply _ _ _).symm)
  apply PrimeSpectrum.ext
  ext x
  change γ.hom x ∈ y.asIdeal ↔ γ.hom x ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ)
  obtain ⟨c, hc⟩ := h4 x
  rw [hy, hc, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  simp
lemma Nil.surj {X Y : Scheme.{0}} {i : X ⟶ Y} (h : Nil i) : Function.Surjective i := by
  obtain ⟨hc, n, hn⟩ := h
  have h1 : i.ker ^ (n + 1) = ⊥ := by
    ext U : 2
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, pow_succ, hn U]
    simp
  have h2 : i.ker.support = ⊤ := by
    rw [← Scheme.IdealSheafData.support_pow _ (n + 1) (Nat.succ_ne_zero n), h1]
    simp
  have h3 := Scheme.Hom.support_ker i
  rw [h2] at h3
  intro y
  have h4 : y ∈ closure (Set.range i) := by
    rw [← h3]; trivial
  rwa [hc.isClosedEmbedding.isClosed_range.closure_eq] at h4

noncomputable def E0 : Scheme.{0} := ∐ (fun _ : ℕ => (⊤_ Scheme.{0}))
noncomputable def io (n : ℕ) : (⊤_ Scheme.{0}) ⟶ E0 := Sigma.ι (fun _ : ℕ => (⊤_ Scheme.{0})) n
instance (n : ℕ) : IsOpenImmersion (io n) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ℕ => (⊤_ Scheme.{0})) n))

lemma E0_cover (x : E0) : ∃ n, x ∈ Set.range (io n) := by
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover (fun _ : ℕ => (⊤_ Scheme.{0}))).exists_eq x
  exact ⟨i, y, hy⟩

lemma E0_disj {x : E0} {m n : ℕ} (hm : x ∈ Set.range (io m)) (hn : x ∈ Set.range (io n)) :
    m = n := by
  by_contra h
  have := disjoint_opensRange_sigmaι (fun _ : ℕ => (⊤_ Scheme.{0})) m n h
  have h2 : x ∈ (Scheme.Hom.opensRange (Sigma.ι (fun _ : ℕ => (⊤_ Scheme.{0})) m) ⊓
      Scheme.Hom.opensRange (Sigma.ι (fun _ : ℕ => (⊤_ Scheme.{0})) n)) := ⟨hm, hn⟩
  rw [disjoint_iff.mp this] at h2
  exact h2

noncomputable def comp (x : E0) : ℕ := (E0_cover x).choose
lemma comp_spec (x : E0) : x ∈ Set.range (io (comp x)) := (E0_cover x).choose_spec
lemma comp_eq {x : E0} {n} (h : x ∈ Set.range (io n)) : comp x = n := E0_disj (comp_spec x) h

lemma comp_open (s : Set ℕ) : IsOpen (comp ⁻¹' s) := by
  have : comp ⁻¹' s = ⋃ n ∈ s, Set.range (io n) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro h; exact ⟨_, h, comp_spec x⟩
    · rintro ⟨n, hn, hx⟩; rwa [comp_eq hx]
  rw [this]
  exact isOpen_biUnion fun n _ => (io n).isOpenEmbedding.isOpen_range

lemma map_E0 {S : Scheme.{0}} (l : S → ℕ) (hl : ∀ n, IsOpen (l ⁻¹' {n})) :
    ∃ h : S ⟶ E0, ∀ s, comp (h s) = l s := by
  let U : ℕ → S.Opens := fun n => ⟨l ⁻¹' {n}, hl n⟩
  let c : S.OpenCover := {
    I₀ := ℕ, X i := (U i), f i := (U i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x ↦ ⟨l x, by simp [U]⟩, inferInstance⟩ }
  have hf : ∀ x y : ℕ, pullback.fst (c.f x) (c.f y) ≫ (terminal.from (c.X x) ≫ io x) =
      pullback.snd (c.f x) (c.f y) ≫ (terminal.from (c.X y) ≫ io y) := by
    intro m n
    by_cases h : m = n
    · subst h
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact terminal.hom_ext _ _
    · have : IsEmpty (pullback (c.f m) (c.f n) : Scheme.{0}) := by
        refine ⟨fun p => h ?_⟩
        have h1 : l ((U m).ι (pullback.fst (c.f m) (c.f n) p)) = m :=
          (pullback.fst (c.f m) (c.f n) p : U m).2
        have h2 : l ((U n).ι (pullback.snd (c.f m) (c.f n) p)) = n :=
          (pullback.snd (c.f m) (c.f n) p : U n).2
        refine h1.symm.trans (Eq.trans (congrArg l ?_) h2)
        have := congrArg (fun g => g p) (congrArg (fun g : _ ⟶ S => (g : _ → S)) (pullback.condition (f := c.f m) (g := c.f n)))
        simpa using this
      exact isInitialOfIsEmpty.hom_ext _ _
  refine ⟨c.glueMorphisms (fun n => terminal.from (c.X n) ≫ io n) hf, fun s => ?_⟩
  have h := c.ι_glueMorphisms (fun n => terminal.from (c.X n) ≫ io n) hf (l s)
  have hs : c.f (l s) (⟨s, rfl⟩ : U (l s)) = s := rfl
  apply comp_eq
  have h' := congrArg (fun g : _ ⟶ E0 => g (⟨s, rfl⟩ : U (l s))) h
  exact ⟨_, h'.symm⟩

lemma E0_ext {S : Scheme.{0}} (g h : S ⟶ E0) (H : ∀ s, comp (g s) = comp (h s)) : g = h := by
  refine Scheme.hom_ext_of_forall _ _ fun s => ?_
  let n := comp (g s)
  refine ⟨g ⁻¹ᵁ (io n).opensRange ⊓ h ⁻¹ᵁ (io n).opensRange, ⟨comp_spec _, ?_⟩, ?_⟩
  · have := comp_spec (h s)
    rw [← H] at this
    exact this
  · have h1 : Set.range ((g ⁻¹ᵁ (io n).opensRange ⊓ h ⁻¹ᵁ (io n).opensRange).ι ≫ g) ⊆
        Set.range (io n) := by
      rintro _ ⟨x, rfl⟩; exact x.2.1
    have h2 : Set.range ((g ⁻¹ᵁ (io n).opensRange ⊓ h ⁻¹ᵁ (io n).opensRange).ι ≫ h) ⊆
        Set.range (io n) := by
      rintro _ ⟨x, rfl⟩; exact x.2.2
    rw [← IsOpenImmersion.lift_fac (io n) _ h1, ← IsOpenImmersion.lift_fac (io n) _ h2]
    congr 1
    exact terminal.hom_ext _ _

lemma E0_lift {A B : Scheme.{0}} (i : A ⟶ B) (hi : Nil i) (t : A ⟶ E0) :
    ∃ h : B ⟶ E0, i ≫ h = t := by
  have hs := hi.surj
  have hc := hi.1.isClosedEmbedding
  have ho : IsOpenMap i := (hc.isEmbedding.toHomeomorphOfSurjective hs).isOpenMap
  let l : B → ℕ := fun b => comp (t (Function.surjInv hs b))
  have hl : ∀ a, l (i a) = comp (t a) := by
    intro a
    simp only [l]
    congr 2
    exact hc.injective (Function.surjInv_eq hs _)
  obtain ⟨h, hh⟩ := map_E0 l (by
    intro n
    have : l ⁻¹' {n} = i '' (t ⁻¹' (comp ⁻¹' {n})) := by
      ext b
      constructor
      · intro hb
        exact ⟨Function.surjInv hs b, hb, Function.surjInv_eq hs _⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hl a).trans ha
    rw [this]
    exact ho _ ((comp_open _).preimage t.continuous))
  refine ⟨h, E0_ext _ _ fun a => ?_⟩
  rw [Scheme.Hom.comp_apply, hh, hl]
/-- chain of lines `f m` with a sequence of isolated points converging to the start of each line -/
def Rg : Subring ((ℕ → Polynomial ℚ) × (ℕ × ℕ → ℚ)) where
  carrier := {x | (∀ m, (x.1 m).eval 1 = (x.1 (m + 1)).eval 0) ∧
    ∀ m, ∃ N, ∀ n, N ≤ n → x.2 (n, m) = (x.1 m).eval 0}
  mul_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun m => by simp [h1, h3], fun m => ?_⟩
    obtain ⟨N, hN⟩ := h2 m
    obtain ⟨M, hM⟩ := h4 m
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  one_mem' := ⟨fun m => by simp, fun m => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun m => by simp [h1, h3], fun m => ?_⟩
    obtain ⟨N, hN⟩ := h2 m
    obtain ⟨M, hM⟩ := h4 m
    exact ⟨max N M, fun n hn => by
      simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨fun m => by simp, fun m => ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro x ⟨h1, h2⟩
    refine ⟨fun m => by simp [h1], fun m => ?_⟩
    obtain ⟨N, hN⟩ := h2 m
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

/-- restriction to the `m`-th line -/
noncomputable def ln (m : ℕ) : Rg →+* Polynomial ℚ :=
  ((Pi.evalRingHom _ m).comp (RingHom.fst _ _)).comp Rg.subtype
noncomputable def ptv (n m : ℕ) : Rg →+* ℚ :=
  ((Pi.evalRingHom _ (n, m)).comp (RingHom.snd _ _)).comp Rg.subtype
noncomputable def ndv (m : ℕ) : Rg →+* ℚ := (Polynomial.evalRingHom 0).comp (ln m)

lemma ndv_ev (m : ℕ) (x : Rg) : ∃ N, ∀ n, N ≤ n → ptv n m x = ndv m x := x.2.2 m
lemma ln_one (m : ℕ) (x : Rg) : (ln m x).eval 1 = ndv (m + 1) x := x.2.1 m

/-- cutoff function -/
noncomputable def cut (M : ℕ) : Rg :=
  ⟨(fun m => if m < M then 1 else if m = M then 1 - Polynomial.X else 0,
    fun p => if p.2 ≤ M then 1 else 0), by
    constructor
    · intro m
      rcases lt_trichotomy m M with h | h | h
      · rcases (Nat.succ_le_of_lt h).lt_or_eq with h' | h'
        · simp [h, show m + 1 < M from h']
        · subst h'; simp
      · subst h; simp
      · simp [show ¬ m < M by omega, show ¬ m = M by omega, show ¬ m + 1 < M by omega,
          show ¬ m + 1 = M by omega]
    · intro m
      refine ⟨0, fun n _ => ?_⟩
      rcases lt_trichotomy m M with h | h | h
      · simp [h, h.le]
      · subst h; simp
      · simp [show ¬ m < M by omega, show ¬ m = M by omega, show ¬ m ≤ M by omega]⟩

/-- the idempotent of an isolated point -/
noncomputable def dl (n m : ℕ) : Rg :=
  ⟨(0, Pi.single (n, m) 1), by
    refine ⟨fun k => by simp, fun k => ⟨n + 1, fun j hj => ?_⟩⟩
    refine (Pi.single_eq_of_ne ?_ _).trans ?_
    rotate_left
    · simp
    · intro h; have := congrArg Prod.fst h; simp at this; omega⟩

lemma dl_idem (n m : ℕ) : dl n m * dl n m = dl n m := by
  apply Subtype.ext
  refine Prod.ext (by simp [dl]) ?_
  funext p
  by_cases h : p = (n, m)
  · subst h; simp [dl]
  · simp [dl, h]

lemma dl_cut {n m M : ℕ} (h : M < m) : dl n m * cut M = 0 := by
  apply Subtype.ext
  refine Prod.ext (by simp [dl]) ?_
  funext p
  by_cases hp : p = (n, m)
  · subst hp; simp [cut, h]
  · simp [dl, hp]

lemma dl_dl {n m n' m' : ℕ} (h : m ≠ m') : dl n m * dl n' m' = 0 := by
  apply Subtype.ext
  refine Prod.ext (by simp [dl]) ?_
  funext p
  by_cases hp : p = (n, m)
  · subst hp; simp [dl, h]
  · simp [dl, hp]

noncomputable def Xo : (Spec (CommRingCat.of Rg)).Opens :=
  ⨆ M, PrimeSpectrum.basicOpen (cut M)

/-- the point of a ring hom to a domain -/
noncomputable def ptK {K : Type} [CommRing K] [IsDomain K] (φ : Rg →+* K) : PrimeSpectrum Rg :=
  PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩

lemma mem_ptK {K : Type} [CommRing K] [IsDomain K] (φ : Rg →+* K) (r : Rg) :
    ptK φ ∈ PrimeSpectrum.basicOpen r ↔ φ r ≠ 0 := Iff.rfl

lemma ptK_Xo {K : Type} [CommRing K] [IsDomain K] (φ : Rg →+* K) (M : ℕ) (h : φ (cut M) ≠ 0) :
    ptK φ ∈ Xo := by
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨M, h⟩

lemma ptv_cut (n m : ℕ) : ptv n m (cut m) = 1 := by simp [ptv, cut]
lemma ndv_cut (m : ℕ) : ndv m (cut m) = 1 := by simp [ndv, ln, cut]
lemma ln_cut (m : ℕ) : ln m (cut (m + 1)) = 1 := by simp [ln, cut]

lemma basic_idem {e : Rg} (he : e * e = e) (x : PrimeSpectrum Rg) :
    x ∈ PrimeSpectrum.basicOpen e ↔ x ∉ PrimeSpectrum.basicOpen (1 - e) := by
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_basicOpen, not_not]
  have h : e * (1 - e) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  constructor
  · intro h1
    have : e * (1 - e) ∈ x.asIdeal := by rw [h]; exact x.asIdeal.zero_mem
    exact (x.2.mem_or_mem this).resolve_left h1
  · intro h1 h2
    exact x.2.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      have := x.asIdeal.add_mem h1 h2
      simpa using this))

/-- the locally constant function that is `m` at the isolated point `(f m, m)` -/
lemma exists_level (f : ℕ → ℕ) : ∃ l : Xo → ℕ, (∀ n, IsOpen (l ⁻¹' {n})) ∧
    ∀ (m : ℕ) (x : Xo), x.1 = ptK (ptv (f m) m) → l x = m := by
  classical
  let V : ℕ → Set (PrimeSpectrum Rg) := fun m => PrimeSpectrum.basicOpen (dl (f m) m)
  have hd : ∀ {x m m'}, x ∈ V m → x ∈ V m' → m = m' := by
    intro x m m' h h'
    by_contra hne
    have : dl (f m) m * dl (f m') m' ∈ x.asIdeal := by rw [dl_dl hne]; exact x.asIdeal.zero_mem
    exact (x.2.mem_or_mem this).elim h h'
  let l : PrimeSpectrum Rg → ℕ := fun x => if h : ∃ m, x ∈ V m then h.choose else 0
  have hl : ∀ {x m}, x ∈ V m → l x = m := by
    intro x m h
    have h' : ∃ m, x ∈ V m := ⟨m, h⟩
    simp only [l, dif_pos h']
    exact hd h'.choose_spec h
  have hl0 : ∀ {x}, (∀ m, x ∉ V m) → l x = 0 := by
    intro x h
    simp only [l]
    rw [dif_neg]
    simpa using h
  refine ⟨fun x => l x.1, ?_, ?_⟩
  · intro n
    rw [isOpen_iff_forall_mem_open]
    rintro x hx
    by_cases h : ∃ m, x.1 ∈ V m
    · obtain ⟨m, hm⟩ := h
      refine ⟨Subtype.val ⁻¹' V m, ?_, ?_, hm⟩
      · intro y hy
        exact (hl hy).trans ((hl hm).symm.trans hx)
      · exact (PrimeSpectrum.basicOpen (dl (f m) m)).2.preimage continuous_subtype_val
    · push Not at h
      obtain ⟨M, hM⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
      refine ⟨Subtype.val ⁻¹' ((PrimeSpectrum.basicOpen (cut M) : Set (PrimeSpectrum Rg)) ∩
        ⋂ m ∈ Finset.range (M + 1),
          (PrimeSpectrum.basicOpen (1 - dl (f m) m) : Set (PrimeSpectrum Rg))), ?_, ?_, ?_⟩
      · rintro y ⟨h1, h2⟩
        have : l y.1 = 0 := by
          apply hl0
          intro m hm
          by_cases hmM : m ≤ M
          · have := Set.mem_iInter₂.mp h2 m (Finset.mem_range.mpr (by omega))
            exact (basic_idem (dl_idem _ _) _).mp hm this
          · have h3 : dl (f m) m * cut M ∈ y.1.asIdeal := by
              rw [dl_cut (by omega)]; exact y.1.asIdeal.zero_mem
            exact (y.1.2.mem_or_mem h3).elim hm h1
        exact this.trans ((hl0 h).symm.trans hx)
      · refine IsOpen.preimage continuous_subtype_val (IsOpen.inter (PrimeSpectrum.basicOpen _).2 ?_)
        exact isOpen_biInter_finset fun m _ => (PrimeSpectrum.basicOpen _).2
      · refine ⟨hM, Set.mem_iInter₂.mpr fun m _ => ?_⟩
        by_contra hc
        exact h m ((basic_idem (dl_idem _ _) _).mpr hc)
  · intro m x hx
    apply hl
    rw [hx]
    refine (mem_ptK _ _).mpr ?_
    simp [ptv, dl]

/-- an open set containing a node contains a nearby isolated point -/
lemma node_near (P : Set (PrimeSpectrum Rg)) (hP : IsOpen P) (m : ℕ) (h : ptK (ndv m) ∈ P) :
    ∃ n, ptK (ptv n m) ∈ P := by
  obtain ⟨_, ⟨r, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hP
  obtain ⟨N, hN⟩ := ndv_ev m r
  refine ⟨N, h2 ?_⟩
  have h1 : ndv m r ≠ 0 := h1
  change ptv N m r ≠ 0
  rwa [hN N le_rfl]
lemma curve {Z : Scheme.{0}}
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    (q : (Xo : Scheme.{0}) ⟶ Z) (ψ : Rg →+* PowerSeries ℚ)
    (h1 : ptK ((PowerSeries.constantCoeff (R := ℚ)).comp ψ) ∈ Xo) (h2 : ptK ψ ∈ Xo) :
    q ⟨_, h1⟩ = q ⟨_, h2⟩ := by
  let j : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ Spec (CommRingCat.of Rg) :=
    Spec.map (CommRingCat.ofHom ψ)
  have hc : j (IsLocalRing.closedPoint (PowerSeries ℚ)) =
      ptK ((PowerSeries.constantCoeff (R := ℚ)).comp ψ) := by
    apply PrimeSpectrum.ext
    ext x
    change ψ x ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) ↔ PowerSeries.constantCoeff (ψ x) = 0
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have h3 : j ⁻¹ᵁ Xo = ⊤ := by
    refine (IsLocalRing.closed_point_mem_iff (R := PowerSeries ℚ) (U := j ⁻¹ᵁ Xo)).mp ?_
    change j (IsLocalRing.closedPoint (PowerSeries ℚ)) ∈ Xo
    rw [hc]; exact h1
  have h4 : Set.range j ⊆ Set.range Xo.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : x ∈ j ⁻¹ᵁ Xo := by rw [h3]; trivial
    exact this
  let k := IsOpenImmersion.lift Xo.ι j h4
  have hk : ∀ x, Xo.ι (k x) = j x := fun x => by
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
  let y : Spec (CommRingCat.of (PowerSeries ℚ)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  have h5 : q (k y) = q (k (IsLocalRing.closedPoint (PowerSeries ℚ))) :=
    (Scheme.Hom.comp_apply k q _).symm.trans ((pt_eq hZ (k ≫ q) y rfl).trans
      (Scheme.Hom.comp_apply k q _))
  have h6 : k y = ⟨_, h2⟩ := Xo.ι.isOpenEmbedding.injective (hk y)
  have h7 : k (IsLocalRing.closedPoint (PowerSeries ℚ)) = ⟨_, h1⟩ :=
    Xo.ι.isOpenEmbedding.injective ((hk _).trans hc)
  rw [h6, h7] at h5
  exact h5.symm

lemma nd_Xo (m : ℕ) : ptK (ndv m) ∈ Xo := ptK_Xo _ m (by rw [ndv_cut]; exact one_ne_zero)
lemma ln_Xo (m : ℕ) : ptK (ln m) ∈ Xo := ptK_Xo _ (m + 1) (by rw [ln_cut]; exact one_ne_zero)
lemma pv_Xo (n m : ℕ) : ptK (ptv n m) ∈ Xo := ptK_Xo _ m (by rw [ptv_cut]; exact one_ne_zero)

lemma curve' {Z : Scheme.{0}}
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    (q : (Xo : Scheme.{0}) ⟶ Z) (m k : ℕ) (σ : Polynomial ℚ →+* PowerSeries ℚ)
    (hσ : Function.Injective σ)
    (hk : ∀ x, PowerSeries.constantCoeff (σ (ln m x)) = ndv k x) :
    q ⟨_, nd_Xo k⟩ = q ⟨_, ln_Xo m⟩ := by
  have e1 : (PowerSeries.constantCoeff (R := ℚ)).comp (σ.comp (ln m)) = ndv k := by
    ext x; exact hk x
  have e2 : ptK (σ.comp (ln m)) = ptK (ln m) := by
    apply PrimeSpectrum.ext
    ext x
    change σ (ln m x) = 0 ↔ ln m x = 0
    exact map_eq_zero_iff σ hσ
  have h := curve hZ q (σ.comp (ln m)) (by rw [e1]; exact nd_Xo k) (by rw [e2]; exact ln_Xo m)
  have a1 : (⟨_, nd_Xo k⟩ : Xo) = ⟨ptK ((PowerSeries.constantCoeff (R := ℚ)).comp (σ.comp (ln m))),
    by rw [e1]; exact nd_Xo k⟩ := Subtype.ext (congrArg ptK e1.symm)
  have a2 : (⟨_, ln_Xo m⟩ : Xo) = ⟨ptK (σ.comp (ln m)), by rw [e2]; exact ln_Xo m⟩ :=
    Subtype.ext e2.symm
  rw [a1, a2]
  exact h

lemma nodes {Z : Scheme.{0}}
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    (q : (Xo : Scheme.{0}) ⟶ Z) (m : ℕ) : q ⟨_, nd_Xo m⟩ = q ⟨_, nd_Xo 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih]
    have h1 := curve' hZ q m m (Polynomial.coeToPowerSeries.ringHom)
      (Polynomial.coe_injective ℚ) (fun x => by
        simp [ndv, Polynomial.coeff_zero_eq_eval_zero])
    have hinj : Function.Injective (Polynomial.compRingHom (1 - Polynomial.X : Polynomial ℚ)) := by
      intro p r h
      have h' : p.comp (1 - Polynomial.X) = r.comp (1 - Polynomial.X) := h
      have := congrArg (fun s => s.comp (1 - Polynomial.X : Polynomial ℚ)) h'
      simpa [Polynomial.comp_assoc] using this
    have h2 := curve' hZ q m (m + 1)
      ((Polynomial.coeToPowerSeries.ringHom).comp
        (Polynomial.compRingHom (1 - Polynomial.X : Polynomial ℚ)))
      ((Polynomial.coe_injective ℚ).comp hinj) (fun x => by
        rw [← ln_one]
        simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp])
    rw [h1, h2]

lemma no_factor {Z : Scheme.{0}} (q : (Xo : Scheme.{0}) ⟶ Z)
    (hZ : ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ Z, ∃ h : Y ⟶ Z, i ≫ h = t)
    (hq : ∀ t : (Xo : Scheme.{0}) ⟶ E0, ∃ h : Z ⟶ E0, q ≫ h = t) : False := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := q ⟨_, nd_Xo 0⟩) (U := ⊤) trivial
  have h1 : ∀ m, ∃ n, q ⟨_, pv_Xo n m⟩ ∈ W := by
    intro m
    have hP : IsOpen (Xo.ι '' (q ⁻¹' (W : Set Z))) :=
      Xo.ι.isOpenEmbedding.isOpenMap _ (W.2.preimage q.continuous)
    obtain ⟨n, x, hx, hxn⟩ := node_near _ hP m
      ⟨⟨_, nd_Xo m⟩, by
        change q ⟨_, nd_Xo m⟩ ∈ W
        rw [nodes hZ q m]; exact hxW, rfl⟩
    refine ⟨n, ?_⟩
    have : x = ⟨_, pv_Xo n m⟩ := Subtype.ext hxn
    rw [← this]; exact hx
  choose f hf using h1
  obtain ⟨l, hl, hl'⟩ := exists_level f
  obtain ⟨t, ht⟩ := map_E0 (S := (Xo : Scheme.{0})) l hl
  obtain ⟨h, hh⟩ := hq t
  let c : Z → ℕ := fun z => comp (h z)
  have hc : Continuous c := by
    refine ⟨fun s _ => ?_⟩
    exact (comp_open s).preimage h.continuous
  have hfin : (c '' (W : Set Z)).Finite := (hW.isCompact.image hc).finite_of_discrete
  apply Set.infinite_univ (α := ℕ)
  refine hfin.subset ?_
  intro m _
  refine ⟨q ⟨_, pv_Xo (f m) m⟩, hf m, ?_⟩
  have h5 : h (q ⟨_, pv_Xo (f m) m⟩) = t ⟨_, pv_Xo (f m) m⟩ :=
    (Scheme.Hom.comp_apply q h _).symm.trans (by rw [hh])
  exact (congrArg comp h5).trans ((ht _).trans (hl' m _ rfl))

theorem disj : ¬ MorphismProperty.HasFactorization OMA.S_mo_343431.leftClass
    OMA.S_mo_343431.rightClass := by
  intro H
  obtain ⟨φ⟩ := H.nonempty_mapFactorizationData (terminal.from (Xo : Scheme.{0}))
  have hr : ∀ {V : Scheme.{0}}, (∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Nil i → ∀ t : X ⟶ V,
      ∃ h : Y ⟶ V, i ≫ h = t) → OMA.S_mo_343431.rightClass (terminal.from V) := by
    intro V hV X Y i hi
    refine ⟨fun {t b} sq => ?_⟩
    obtain ⟨h, hh⟩ := hV i hi t
    exact ⟨⟨⟨h, hh, terminal.hom_ext _ _⟩⟩⟩
  refine no_factor φ.i ?_ ?_
  · intro X Y i hi t
    have : HasLiftingProperty i φ.p := φ.hp i hi
    have sq : CommSq t i φ.p (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro t
    have : HasLiftingProperty φ.i (terminal.from E0) := φ.hi _ (hr fun i hi t => E0_lift i hi t)
    have sq : CommSq t φ.i (terminal.from E0) (terminal.from φ.Z) := ⟨terminal.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩

end W6

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343431.main) := fun h => W6.disj h.2
