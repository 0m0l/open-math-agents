import OMAStatements.S_mo_501788

/-!
# Separate geometric existence and binary gluing for disjoint curve contractions

Credit: @ryouiki

The first step asks for individually contractible disjoint curves on a single
complex projective variety. The second is a finite gluing assertion for two
proper birational morphisms with disjoint exceptional loci. Its hypotheses
involve neither rational curves nor infinite families.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_501788

namespace OMA.R_mo_501788_R1

universe u

/-- A single projective normal complex variety with infinitely many pairwise
disjoint smooth rational curves, each individually contractible to a point. -/
def H1 : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ))
    (C : ℕ → Scheme.{0}) (j : (i : ℕ) → C i ⟶ X),
    normalIntegralVariety X ∧ IsProper π ∧ projectiveOver π ∧
    (∀ i l, i ≠ l → Disjoint (Set.range (j i)) (Set.range (j l))) ∧
    ∀ i, AlgebraicGeometry.IsIntegral (C i) ∧ Smooth (j i ≫ π) ∧
      IsClosedImmersion (j i) ∧ Scheme.BirationalOver (j i ≫ π) (affineLineMap ℂ) ∧
      ∃ (Z : Scheme.{0}) (ζ : Z ⟶ Spec (CommRingCat.of ℂ)) (q : X ⟶ Z),
        normalIntegralVariety Z ∧ IsProper ζ ∧ q ≫ ζ = π ∧ IsProper q ∧
        birationalMorphism q ∧ exceptionalLocus q = Set.range (j i) ∧
        ∃ y : Z, IsClosed ({y} : Set Z) ∧ ∀ z : C i, q (j i z) = y

/-- For two proper birational contractions with disjoint exceptional supports,
the finite gluing is a normal proper scheme pushout. The exceptional loci are
read off from the two maps, and a closed subscheme of the new support still
embeds in the first target. -/
def H2 : Prop :=
  ∀ (X Y Z : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ))
    (υ : Y ⟶ Spec (CommRingCat.of ℂ)) (ζ : Z ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Y) (q : X ⟶ Z),
    normalIntegralVariety X → normalIntegralVariety Y → normalIntegralVariety Z →
    IsProper π → IsProper υ → IsProper ζ → p ≫ υ = π → q ≫ ζ = π →
    IsProper p → IsProper q → birationalMorphism p → birationalMorphism q →
    Disjoint (exceptionalLocus p) (exceptionalLocus q) →
    ∃ (W : Scheme.{0}) (ω : W ⟶ Spec (CommRingCat.of ℂ)) (a : Y ⟶ W) (b : Z ⟶ W),
      IsPushout p q a b ∧ a ≫ ω = υ ∧ normalIntegralVariety W ∧ IsProper ω ∧
      IsProper a ∧ IsProper b ∧ birationalMorphism a ∧
      exceptionalLocus (p ≫ a) = exceptionalLocus p ∪ exceptionalLocus q ∧
      p ⁻¹' exceptionalLocus a = exceptionalLocus q ∧
      ∀ (C : Scheme.{0}) (j : C ⟶ X), IsClosedImmersion j →
        Set.range j ⊆ exceptionalLocus q → IsClosedImmersion (j ≫ p)

theorem birationalMorphism_id (X : Scheme.{u}) : birationalMorphism (𝟙 X) := by
  exact ⟨Scheme.PartialIso.refl X, by simp [Scheme.PartialIso.refl]⟩

theorem exceptionalLocus_eq_empty_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIso f] : exceptionalLocus f = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  exact h ⟨⊤, trivial, (isPullback_morphismRestrict f ⊤).isIso_fst_of_isIso⟩

theorem birationalMorphism_comp {X Y Z : Scheme} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : birationalMorphism f) (hg : birationalMorphism g) :
    birationalMorphism (f ≫ g) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  have he' : e.IsOver (f ≫ g) g := by
    simpa only [Scheme.PartialIso.IsOver, Category.assoc] using
      congrArg (fun t : e.source.toScheme ⟶ Y => t ≫ g) he.symm
  have hd' : d.IsOver g (𝟙 Z) := by
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hd.symm
  refine ⟨e.trans d, ?_⟩
  simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using Eq.symm (he'.trans hd')

theorem properBirational_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] (hb : birationalMorphism f) : Function.Surjective f := by
  obtain ⟨e, he⟩ := hb
  have : IsDominant f := by
    constructor
    apply e.dense_target.mono
    rw [← e.target.range_ι]
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := e.iso.hom.surjective v
    exact ⟨e.source.ι w, congrArg (fun g : e.source.toScheme ⟶ Y => g w) he⟩
  exact f.surjective

/-- A commutative contraction square transports an embedded rational curve to
the exceptional locus of its other leg. -/
theorem transport_rational_curve {X Y Z W C : Scheme.{0}}
    {π : X ⟶ Spec (CommRingCat.of ℂ)} {υ : Y ⟶ Spec (CommRingCat.of ℂ)}
    {g : X ⟶ Y} {j : C ⟶ X} {q : X ⟶ Z} {a : Y ⟶ W} {b : Z ⟶ W}
    (hC : AlgebraicGeometry.IsIntegral C) (hj : IsClosedImmersion (j ≫ g))
    (hBir : Scheme.BirationalOver (j ≫ π) (affineLineMap ℂ))
    (hπ : g ≫ υ = π) (hsq : g ≫ a = q ≫ b) (hb : IsProper b)
    (y : Z) (hy : IsClosed ({y} : Set Z)) (hc : ∀ z : C, q (j z) = y)
    (hExc : exceptionalLocus a = g '' Set.range j) :
    contractsFinitelyManyRationalCurves υ a := by
  let _ : IsProper b := hb
  refine ⟨1, fun _ => C, fun _ => j ≫ g, ?_, ?_⟩
  · intro _
    refine ⟨hC, hj, ?_, b y, ?_, ?_⟩
    · simpa only [Category.assoc, hπ] using hBir
    · simpa only [Set.image_singleton] using b.isClosedMap _ hy
    · intro z
      change a (g (j z)) = b y
      have h := congrArg (fun f : X ⟶ W => f (j z)) hsq
      change a (g (j z)) = b (q (j z)) at h
      simpa only [hc] using h
  · rw [hExc, Set.iUnion_const]
    exact (Set.range_comp (g := (g : X → Y)) (f := (j : C → X))).symm



theorem main : H1 → H2 → type_of% @OMA.S_mo_501788.main := by
  rintro ⟨X, π, C, j, normalX, properX, proj, pair, individual⟩ glue stabilization
  classical
  let covered (n : ℕ) : Set X := {x | ∃ i < n, x ∈ Set.range (j i)}
  have zeroCover : covered 0 = ∅ := by ext x; simp [covered]
  have nextCover (n : ℕ) : covered (n+1) = covered n ∪ Set.range (j n) := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i, h, hx⟩
      · exact Or.inr hx
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
      · exact ⟨n, Nat.lt_succ_self _, hx⟩
  have disjointNext (n : ℕ) : Disjoint (covered n) (Set.range (j n)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨i, hi, hx⟩ hn
    exact Set.disjoint_left.mp (pair i n hi.ne) hx hn
  let State (n : ℕ) :=
    {t : Σ Y : Scheme.{0}, (Y ⟶ Spec (CommRingCat.of ℂ)) × (X ⟶ Y) //
      normalIntegralVariety t.1 ∧ IsProper t.2.1 ∧ t.2.2 ≫ t.2.1 = π ∧
      IsProper t.2.2 ∧ birationalMorphism t.2.2 ∧ exceptionalLocus t.2.2 = covered n}
  let initial : State 0 :=
    ⟨⟨X, π, 𝟙 X⟩, normalX, properX, Category.id_comp _, inferInstance,
      birationalMorphism_id X, (exceptionalLocus_eq_empty_of_isIso (𝟙 X)).trans zeroCover.symm⟩
  have extend (n : ℕ) (s : State n) :
      ∃ (t : State (n+1)) (a : s.val.1 ⟶ t.val.1),
        s.val.2.2 ≫ a = t.val.2.2 ∧ a ≫ t.val.2.1 = s.val.2.1 ∧
        IsProper a ∧ birationalMorphism a ∧ contractsFinitelyManyRationalCurves s.val.2.1 a ∧
        s.val.2.2 ⁻¹' exceptionalLocus a = Set.range (j n) := by
    rcases s with ⟨⟨Y, υ, p⟩, normalY, properY, pbase, pp, pb, pe⟩
    obtain ⟨ic, _, cj, rational, Z, ζ, q, normalZ, properZ, qbase, qp, qb, qe,
      y, closedY, constant⟩ := individual n
    obtain ⟨W, ω, a, b, sq, abase, normalW, properW, ap, bp, ab,
      compositeExc, pullExc, closedEmb⟩ :=
      glue X Y Z π υ ζ p q normalX normalY normalZ properX properY properZ pbase qbase
        pp qp pb qb (by simpa only [pe, qe] using disjointNext n)
    let _ : IsProper p := pp
    let _ : IsProper a := ap
    have cexc : exceptionalLocus (p ≫ a) = covered (n+1) := by
      simpa only [pe, qe, nextCover] using compositeExc
    let t : State (n+1) :=
      ⟨⟨W, ω, p ≫ a⟩, normalW, properW, by simpa only [Category.assoc, abase] using pbase,
        inferInstance, birationalMorphism_comp pb ab, cexc⟩
    refine ⟨t, a, rfl, abase, ap, ab, ?_, pullExc.trans qe⟩
    have imageExc : exceptionalLocus a = p '' exceptionalLocus q := by
      rw [← pullExc]
      exact (Set.image_preimage_eq _ (properBirational_surjective p pb)).symm
    exact transport_rational_curve ic
      (closedEmb _ _ cj (by rw [qe])) rational pbase sq.w bp y closedY constant
      (imageExc.trans (congrArg (fun d : Set X => p '' d) qe))
  choose advance step good using extend
  let chain : (n : ℕ) → State n := Nat.rec initial advance
  let Y (n : ℕ) := (chain n).val.1
  let υ (n : ℕ) : Y n ⟶ Spec (CommRingCat.of ℂ) := (chain n).val.2.1
  let arrows (n : ℕ) : Y n ⟶ Y (n+1) := step n (chain n)
  have composite (n : ℕ) : fromStart Y arrows n = (chain n).val.2.2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (fun h => h ≫ arrows n) ih).trans (good n (chain n)).1
  have loci (n : ℕ) :
      (fromStart Y arrows n) ⁻¹' exceptionalLocus (arrows n) = Set.range (j n) := by
    rw [composite]
    exact (good n (chain n)).2.2.2.2.2
  obtain ⟨N, late⟩ := stabilization Y υ arrows
    (fun i => ⟨(chain i).property.1, (chain i).property.2.1⟩) proj
    (fun i => ⟨(good i (chain i)).2.1, (good i (chain i)).2.2.1,
      (good i (chain i)).2.2.2.1, (good i (chain i)).2.2.2.2.1⟩)
    (fun i l h => by simpa only [loci] using pair i l h)
  let _ : IsIso (arrows N) := late N le_rfl
  have empty : Set.range (j N) = ∅ := by
    rw [← loci N, exceptionalLocus_eq_empty_of_isIso (arrows N), Set.preimage_empty]
  obtain ⟨z⟩ := (individual N).1.nonempty
  exact Set.notMem_empty (j N z) (empty ▸ Set.mem_range_self z)

end OMA.R_mo_501788_R1
