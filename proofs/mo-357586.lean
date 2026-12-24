import OMAStatements.S_mo_357586
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_357586

namespace OMA_mo_357586_proof

/-! ### Part 1: `FPPres` is a small skeleton of finitely presented commutative rings -/

noncomputable def mkQ (p : FPPres) : MvPolynomial (Fin p.n) ℤ →+* p.ring :=
  Ideal.Quotient.mk (Ideal.span (Set.range p.rels))

noncomputable def gen (p : FPPres) (i : Fin p.n) : p.ring :=
  mkQ p (MvPolynomial.X i)

lemma mkQ_C (p : FPPres) (z : ℤ) : mkQ p (MvPolynomial.C z) = (z : p.ring) := by
  change Ideal.Quotient.mk _ (MvPolynomial.C z) = (z : p.ring)
  rw [show MvPolynomial.C z = (z : MvPolynomial (Fin p.n) ℤ) from (eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin p.n) ℤ) z).symm]
  exact map_intCast (Ideal.Quotient.mk (Ideal.span (Set.range p.rels))) z

noncomputable def homOfTuple (p : FPPres) {R : CommRingCat.{0}} (x : Fin p.n → R)
    (hx : ∀ j : Fin p.m, MvPolynomial.eval₂Hom (Int.castRingHom R) x (p.rels j) = 0) :
    p.ring ⟶ R :=
  CommRingCat.ofHom <|
    Ideal.Quotient.lift (Ideal.span (Set.range p.rels))
      (MvPolynomial.eval₂Hom (Int.castRingHom R) x)
      (by
        intro a ha
        refine Submodule.span_induction ?_ (map_zero _)
          (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
          (fun r u _ hu => by rw [smul_eq_mul, map_mul, hu, mul_zero]) ha
        rintro _ ⟨j, rfl⟩
        exact hx j)

lemma homOfTuple_gen (p : FPPres) {R : CommRingCat.{0}} (x : Fin p.n → R)
    (hx : ∀ j : Fin p.m, MvPolynomial.eval₂Hom (Int.castRingHom R) x (p.rels j) = 0)
    (i : Fin p.n) : (homOfTuple p x hx).hom (gen p i) = x i := by
  change (Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (Int.castRingHom R) x) _)
    (Ideal.Quotient.mk _ (MvPolynomial.X i)) = x i
  rw [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

lemma hom_ext_gen (p : FPPres) {R : CommRingCat.{0}} {f g : p.ring ⟶ R}
    (h : ∀ i : Fin p.n, f.hom (gen p i) = g.hom (gen p i)) : f = g := by
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z; exact (map_intCast f.hom z).trans (map_intCast g.hom z).symm
  · intro i; exact h i

lemma eval₂_hom_comp_mkQ (p : FPPres) {R : CommRingCat.{0}} (f : p.ring ⟶ R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => f.hom (gen p i)) =
      f.hom.comp (mkQ p) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, mkQ_C]
    exact (map_intCast f.hom z).symm
  · intro i
    rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]; rfl

lemma eval₂_rels_of_hom (p : FPPres) {R : CommRingCat.{0}} (f : p.ring ⟶ R) (j : Fin p.m) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun i => f.hom (gen p i)) (p.rels j) = 0 := by
  rw [eval₂_hom_comp_mkQ p f, RingHom.comp_apply]
  have hzero : mkQ p (p.rels j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [hzero, map_zero]

noncomputable def homEquivTuple (p : FPPres) (R : CommRingCat.{0}) :
    (p.ring ⟶ R) ≃
      {x : Fin p.n → R // ∀ j : Fin p.m, MvPolynomial.eval₂Hom (Int.castRingHom R) x (p.rels j) = 0} where
  toFun f := ⟨fun i => f.hom (gen p i), eval₂_rels_of_hom p f⟩
  invFun x := homOfTuple p x.1 x.2
  left_inv _ := hom_ext_gen p (fun i => homOfTuple_gen p _ _ i)
  right_inv x := Subtype.ext (funext (homOfTuple_gen p x.1 x.2))

lemma toCommRing_full : FPPres.toCommRing.Full := ⟨fun f => ⟨f, rfl⟩⟩

lemma toCommRing_faithful : FPPres.toCommRing.Faithful := ⟨fun h => h⟩

lemma essImage_iff (R : CommRingCat.{0}) :
    Algebra.FinitePresentation ℤ R ↔ ∃ p : FPPres, Nonempty (p.ring ≅ R) := by
  constructor
  · intro hR
    obtain ⟨n, I, eR, s, hs⟩ := (Algebra.FinitePresentation.iff (R := ℤ) (A := R)).mp hR
    let e := s.equivFin.symm
    let p : FPPres := ⟨n, s.card, fun i => (e i).1⟩
    have hspan : Ideal.span (Set.range p.rels) = I := by
      have hrange : Set.range p.rels = (s : Set (MvPolynomial (Fin n) ℤ)) := by
        ext q; constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hq; exact ⟨e.symm ⟨q, hq⟩, by simp [p]⟩
      rw [hrange]
      exact hs
    let qEquiv : p.ring ≃+* R := (Ideal.quotEquivOfEq hspan).trans eR.toRingEquiv
    exact ⟨p, ⟨qEquiv.toCommRingCatIso⟩⟩
  · rintro ⟨p, ⟨e⟩⟩
    have hfg : (Ideal.span (Set.range p.rels)).FG := ⟨(Set.finite_range p.rels).toFinset, by simp⟩
    have : Algebra.FinitePresentation ℤ p.ring := Algebra.FinitePresentation.quotient hfg
    let ea : p.ring ≃ₐ[ℤ] R := AlgEquiv.ofRingEquiv (f := e.commRingCatIsoToRingEquiv) (fun z => by
      simp [map_intCast])
    exact Algebra.FinitePresentation.equiv ea

/-! ### Part 2: Finite colimits in `FPPres` and filteredness of `CostructuredArrow` -/

abbrev initPres : FPPres := ⟨0, 0, Fin.elim0⟩

noncomputable def initTo (R : CommRingCat.{0}) : initPres.ring ⟶ R :=
  homOfTuple initPres Fin.elim0 (fun j => j.elim0)

abbrev poly1Pres : FPPres := ⟨1, 0, Fin.elim0⟩

def fin1_0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩

noncomputable def eval1 {R : CommRingCat.{0}} (a : R) : poly1Pres.ring ⟶ R :=
  homOfTuple poly1Pres (fun _ => a) (fun j => j.elim0)

lemma eval1_gen {R : CommRingCat.{0}} (a : R) : (eval1 a).hom (gen poly1Pres fin1_0) = a :=
  homOfTuple_gen poly1Pres (fun _ => a) (fun j => j.elim0) fin1_0

abbrev poly2Pres : FPPres := ⟨2, 0, Fin.elim0⟩

def fin2_0 : Fin 2 := ⟨0, by decide⟩
def fin2_1 : Fin 2 := ⟨1, by decide⟩

noncomputable def eval2 {R : CommRingCat.{0}} (a b : R) : poly2Pres.ring ⟶ R :=
  homOfTuple poly2Pres (fun i => if i = fin2_0 then a else b) (fun j => j.elim0)

lemma eval2_gen0 {R : CommRingCat.{0}} (a b : R) : (eval2 a b).hom (gen poly2Pres fin2_0) = a := by
  have := homOfTuple_gen poly2Pres (fun i => if i = fin2_0 then a else b) (fun j => j.elim0) fin2_0
  simpa [eval2] using this

lemma eval2_gen1 {R : CommRingCat.{0}} (a b : R) : (eval2 a b).hom (gen poly2Pres fin2_1) = b := by
  have := homOfTuple_gen poly2Pres (fun i => if i = fin2_0 then a else b) (fun j => j.elim0) fin2_1
  have hne : fin2_1 ≠ fin2_0 := by decide
  simpa [eval2, hne] using this

noncomputable abbrev coprodPres (p q : FPPres) : FPPres where
  n := p.n + q.n
  m := p.m + q.m
  rels := Fin.append
    (fun i => MvPolynomial.rename (Fin.castAdd q.n) (p.rels i))
    (fun j => MvPolynomial.rename (Fin.natAdd p.n) (q.rels j))

noncomputable def coprodInl (p q : FPPres) : p.ring ⟶ (coprodPres p q).ring :=
  homOfTuple p (fun i => gen (coprodPres p q) (Fin.castAdd q.n i)) (fun i => by
    let rn : MvPolynomial (Fin p.n) ℤ →+* MvPolynomial (Fin (p.n + q.n)) ℤ :=
      (MvPolynomial.rename (Fin.castAdd q.n)).toRingHom
    have hcomp : MvPolynomial.eval₂Hom (Int.castRingHom (coprodPres p q).ring)
        (fun k => gen (coprodPres p q) (Fin.castAdd q.n k)) =
        (mkQ (coprodPres p q)).comp rn := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        change (Int.castRingHom (coprodPres p q).ring) z =
          mkQ (coprodPres p q) (MvPolynomial.rename (Fin.castAdd q.n) (MvPolynomial.C z))
        rw [MvPolynomial.rename_C, mkQ_C]; rfl
      · intro k
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        change mkQ (coprodPres p q) (MvPolynomial.X (Fin.castAdd q.n k)) =
          mkQ (coprodPres p q) (MvPolynomial.rename (Fin.castAdd q.n) (MvPolynomial.X k))
        rw [MvPolynomial.rename_X]
    rw [hcomp, RingHom.comp_apply]
    have hr : rn (p.rels i) = (coprodPres p q).rels (Fin.castAdd q.m i) := by
      dsimp [coprodPres, rn]; rw [Fin.append_left]
    rw [hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.castAdd q.m i, rfl⟩))

noncomputable def coprodInr (p q : FPPres) : q.ring ⟶ (coprodPres p q).ring :=
  homOfTuple q (fun j => gen (coprodPres p q) (Fin.natAdd p.n j)) (fun j => by
    let rn : MvPolynomial (Fin q.n) ℤ →+* MvPolynomial (Fin (p.n + q.n)) ℤ :=
      (MvPolynomial.rename (Fin.natAdd p.n)).toRingHom
    have hcomp : MvPolynomial.eval₂Hom (Int.castRingHom (coprodPres p q).ring)
        (fun k => gen (coprodPres p q) (Fin.natAdd p.n k)) =
        (mkQ (coprodPres p q)).comp rn := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        change (Int.castRingHom (coprodPres p q).ring) z =
          mkQ (coprodPres p q) (MvPolynomial.rename (Fin.natAdd p.n) (MvPolynomial.C z))
        rw [MvPolynomial.rename_C, mkQ_C]; rfl
      · intro k
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        change mkQ (coprodPres p q) (MvPolynomial.X (Fin.natAdd p.n k)) =
          mkQ (coprodPres p q) (MvPolynomial.rename (Fin.natAdd p.n) (MvPolynomial.X k))
        rw [MvPolynomial.rename_X]
    rw [hcomp, RingHom.comp_apply]
    have hr : rn (q.rels j) = (coprodPres p q).rels (Fin.natAdd p.m j) := by
      dsimp [coprodPres, rn]; rw [Fin.append_right]
    rw [hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.natAdd p.m j, rfl⟩))

noncomputable def coprodDesc {p q : FPPres} {R : CommRingCat.{0}}
    (f : p.ring ⟶ R) (g : q.ring ⟶ R) : (coprodPres p q).ring ⟶ R :=
  homOfTuple (coprodPres p q)
    (Fin.append (fun i => f.hom (gen p i)) (fun j => g.hom (gen q j)))
    (fun k => by
      refine Fin.addCases ?_ ?_ k
      · intro i
        change MvPolynomial.eval₂Hom (Int.castRingHom R)
          (Fin.append (fun i => f.hom (gen p i)) (fun j => g.hom (gen q j)))
          (Fin.append (fun i => MvPolynomial.rename (Fin.castAdd q.n) (p.rels i))
            (fun j => MvPolynomial.rename (Fin.natAdd p.n) (q.rels j)) (Fin.castAdd q.m i)) = 0
        rw [Fin.append_left, MvPolynomial.eval₂Hom_rename]
        have hcomp : (Fin.append (fun i => f.hom (gen p i)) (fun j => g.hom (gen q j))) ∘
            Fin.castAdd q.n = fun a => f.hom (gen p a) := by
          funext a; exact Fin.append_left _ _ a
        rw [hcomp]; exact eval₂_rels_of_hom p f i
      · intro j
        change MvPolynomial.eval₂Hom (Int.castRingHom R)
          (Fin.append (fun i => f.hom (gen p i)) (fun j => g.hom (gen q j)))
          (Fin.append (fun i => MvPolynomial.rename (Fin.castAdd q.n) (p.rels i))
            (fun j => MvPolynomial.rename (Fin.natAdd p.n) (q.rels j)) (Fin.natAdd p.m j)) = 0
        rw [Fin.append_right, MvPolynomial.eval₂Hom_rename]
        have hcomp : (Fin.append (fun i => f.hom (gen p i)) (fun j => g.hom (gen q j))) ∘
            Fin.natAdd p.n = fun a => g.hom (gen q a) := by
          funext a; exact Fin.append_right _ _ a
        rw [hcomp]; exact eval₂_rels_of_hom q g j)

lemma coprodInl_desc {p q : FPPres} {R : CommRingCat.{0}} (f : p.ring ⟶ R) (g : q.ring ⟶ R) :
    coprodInl p q ≫ coprodDesc f g = f :=
  hom_ext_gen p (fun i => by
    change (coprodDesc f g).hom ((coprodInl p q).hom (gen p i)) = f.hom (gen p i)
    rw [coprodInl, homOfTuple_gen, coprodDesc, homOfTuple_gen, Fin.append_left])

lemma coprodInr_desc {p q : FPPres} {R : CommRingCat.{0}} (f : p.ring ⟶ R) (g : q.ring ⟶ R) :
    coprodInr p q ≫ coprodDesc f g = g :=
  hom_ext_gen q (fun j => by
    change (coprodDesc f g).hom ((coprodInr p q).hom (gen q j)) = g.hom (gen q j)
    rw [coprodInr, homOfTuple_gen, coprodDesc, homOfTuple_gen, Fin.append_right])

noncomputable def liftGen {p q : FPPres} (f : p.ring ⟶ q.ring) (i : Fin p.n) :
    MvPolynomial (Fin q.n) ℤ :=
  (Ideal.Quotient.mk_surjective (f.hom (gen p i))).choose

lemma mkQ_liftGen {p q : FPPres} (f : p.ring ⟶ q.ring) (i : Fin p.n) :
    mkQ q (liftGen f i) = f.hom (gen p i) :=
  (Ideal.Quotient.mk_surjective (f.hom (gen p i))).choose_spec

noncomputable abbrev coeqPres {p q : FPPres} (f g : p.ring ⟶ q.ring) : FPPres where
  n := q.n
  m := q.m + p.n
  rels := Fin.append q.rels (fun i => liftGen f i - liftGen g i)

noncomputable def coeqPi {p q : FPPres} (f g : p.ring ⟶ q.ring) : q.ring ⟶ (coeqPres f g).ring :=
  homOfTuple q (fun k => gen (coeqPres f g) k) (fun j => by
    have hcomp : MvPolynomial.eval₂Hom (Int.castRingHom (coeqPres f g).ring)
        (fun k => gen (coeqPres f g) k) = mkQ (coeqPres f g) := by
      apply MvPolynomial.ringHom_ext
      · intro z; rw [MvPolynomial.eval₂Hom_C, mkQ_C]; rfl
      · intro k; rw [MvPolynomial.eval₂Hom_X']; rfl
    rw [hcomp]
    have hr : q.rels j = (coeqPres f g).rels (Fin.castAdd p.n j) := by
      dsimp [coeqPres]; rw [Fin.append_left]
    rw [hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.castAdd p.n j, rfl⟩))

lemma coeq_condition {p q : FPPres} (f g : p.ring ⟶ q.ring) :
    f ≫ coeqPi f g = g ≫ coeqPi f g :=
  hom_ext_gen p (fun i => by
    have hcomp : (coeqPi f g).hom.comp (mkQ q) = mkQ (coeqPres f g) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [RingHom.comp_apply, mkQ_C, mkQ_C]
        exact map_intCast (coeqPi f g).hom z
      · intro k
        rw [RingHom.comp_apply]
        change (coeqPi f g).hom (gen q k) = gen (coeqPres f g) k
        rw [coeqPi, homOfTuple_gen]
    have hsub : (coeqPi f g).hom (f.hom (gen p i)) - (coeqPi f g).hom (g.hom (gen p i)) = 0 := by
      rw [← mkQ_liftGen f i, ← mkQ_liftGen g i, ← map_sub]
      change ((coeqPi f g).hom.comp (mkQ q)) (liftGen f i - liftGen g i) = 0
      rw [hcomp]
      have hr : liftGen f i - liftGen g i = (coeqPres f g).rels (Fin.natAdd q.m i) := by
        dsimp [coeqPres]; rw [Fin.append_right]
      rw [hr]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.natAdd q.m i, rfl⟩)
    exact sub_eq_zero.mp hsub)

noncomputable def coeqDesc {p q : FPPres} {f g : p.ring ⟶ q.ring} {R : CommRingCat.{0}}
    (h : q.ring ⟶ R) (hh : f ≫ h = g ≫ h) : (coeqPres f g).ring ⟶ R :=
  homOfTuple (coeqPres f g) (fun k => h.hom (gen q k)) (fun m => by
    rw [eval₂_hom_comp_mkQ q h, RingHom.comp_apply]
    refine Fin.addCases ?_ ?_ m
    · intro j
      have hr : (coeqPres f g).rels (Fin.castAdd p.n j) = q.rels j := by
        dsimp [coeqPres]; rw [Fin.append_left]
      rw [hr, show mkQ q (q.rels j) = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩), map_zero]
    · intro i
      have hr : (coeqPres f g).rels (Fin.natAdd q.m i) = liftGen f i - liftGen g i := by
        dsimp [coeqPres]; rw [Fin.append_right]
      rw [hr, map_sub, mkQ_liftGen, mkQ_liftGen, map_sub]
      exact sub_eq_zero.mpr (congrArg (fun u => u.hom (gen p i)) hh))

lemma coeqPi_desc {p q : FPPres} {f g : p.ring ⟶ q.ring} {R : CommRingCat.{0}}
    (h : q.ring ⟶ R) (hh : f ≫ h = g ≫ h) : coeqPi f g ≫ coeqDesc h hh = h :=
  hom_ext_gen q (fun k => by
    change (coeqDesc h hh).hom ((coeqPi f g).hom (gen q k)) = h.hom (gen q k)
    rw [coeqPi, homOfTuple_gen, coeqDesc, homOfTuple_gen])

noncomputable abbrev mkC {R : CommRingCat.{0}} (p : FPPres) (φ : p.ring ⟶ R) :
    CostructuredArrow FPPres.toCommRing R :=
  CostructuredArrow.mk (S := FPPres.toCommRing) (Y := p) φ

lemma costruct_w {R : CommRingCat.{0}} {x y : CostructuredArrow FPPres.toCommRing R} (m : x ⟶ y) :
    FPPres.toCommRing.map m.left ≫ y.hom = x.hom := by
  have hw := m.w
  exact hw.trans (Category.comp_id x.hom)

noncomputable instance instIsFilteredCostructured (R : CommRingCat.{0}) :
    IsFiltered (CostructuredArrow FPPres.toCommRing R) :=
  { nonempty := ⟨mkC initPres (initTo R)⟩
    cocone_objs := fun a b =>
      ⟨mkC (coprodPres a.left b.left) (coprodDesc a.hom b.hom),
       CostructuredArrow.homMk (coprodInl a.left b.left) (coprodInl_desc a.hom b.hom),
       CostructuredArrow.homMk (coprodInr a.left b.left) (coprodInr_desc a.hom b.hom),
       trivial⟩
    cocone_maps := fun {a b} f g =>
      let fl : a.left.ring ⟶ b.left.ring := f.left
      let gl : a.left.ring ⟶ b.left.ring := g.left
      have heq : fl ≫ b.hom = gl ≫ b.hom := (costruct_w f).trans (costruct_w g).symm
      ⟨mkC (coeqPres fl gl) (coeqDesc b.hom heq),
       CostructuredArrow.homMk (coeqPi fl gl) (coeqPi_desc b.hom heq),
       by apply CostructuredArrow.ext; exact coeq_condition fl gl⟩ }

/-! ### Part 3: Presheaf extension `evalPSh A ⊣ pushPSh A` and `mkGeom C J` -/

noncomputable abbrev cProj (R : CommRingCat.{0}) :
    CostructuredArrow FPPres.toCommRing R ⥤ FPPres :=
  CostructuredArrow.proj FPPres.toCommRing R

noncomputable abbrev stalkObj (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) : Type 0 :=
  colimit (cProj R ⋙ G)

noncomputable def stalkι (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0)
    (x : CostructuredArrow FPPres.toCommRing R) : G.obj x.left ⟶ stalkObj R G :=
  colimit.ι (cProj R ⋙ G) x

noncomputable def stalkDesc (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) {T : Type 0}
    (f : ∀ x : CostructuredArrow FPPres.toCommRing R, G.obj x.left ⟶ T)
    (hf : ∀ {x y : CostructuredArrow FPPres.toCommRing R} (m : x ⟶ y),
      G.map m.left ≫ f y = f x) : stalkObj R G ⟶ T :=
  colimit.desc (cProj R ⋙ G)
    { pt := T
      ι := { app := f, naturality := fun _ _ m => (hf m).trans (Category.comp_id _).symm } }

lemma stalkι_desc (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) {T : Type 0}
    (f : ∀ x, G.obj x.left ⟶ T) (hf) (x) :
    stalkι R G x ≫ stalkDesc R G f hf = f x :=
  colimit.ι_desc _ x

lemma stalk_hom_ext (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) {T : Type 0}
    {u v : stalkObj R G ⟶ T} (h : ∀ x, stalkι R G x ≫ u = stalkι R G x ≫ v) : u = v :=
  colimit.hom_ext h

lemma stalkι_w (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0)
    {x y : CostructuredArrow FPPres.toCommRing R} (m : x ⟶ y) :
    G.map m.left ≫ stalkι R G y = stalkι R G x :=
  colimit.w (cProj R ⋙ G) m

noncomputable def stalkMapRing {R S : CommRingCat.{0}} (φ : R ⟶ S) (G : FPPres ⥤ Type 0) :
    stalkObj R G ⟶ stalkObj S G :=
  stalkDesc R G (fun x => stalkι S G (mkC x.left (x.hom ≫ φ)))
    (fun {x y} m => by
      have hw : FPPres.toCommRing.map m.left ≫ (y.hom ≫ φ) = x.hom ≫ φ := by
        rw [← Category.assoc, costruct_w m]
      let m' : mkC x.left (x.hom ≫ φ) ⟶ mkC y.left (y.hom ≫ φ) :=
        CostructuredArrow.homMk m.left hw
      exact stalkι_w S G m')

lemma stalkι_mapRing {R S : CommRingCat.{0}} (φ : R ⟶ S) (G : FPPres ⥤ Type 0)
    (x : CostructuredArrow FPPres.toCommRing R) :
    stalkι R G x ≫ stalkMapRing φ G = stalkι S G (mkC x.left (x.hom ≫ φ)) :=
  stalkι_desc _ _ _ _ x

lemma stalkMapRing_id (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) :
    stalkMapRing (𝟙 R) G = 𝟙 (stalkObj R G) := by
  apply stalk_hom_ext; intro x
  rw [stalkι_mapRing, Category.comp_id]
  let hm : mkC x.left (x.hom ≫ 𝟙 R) ⟶ x :=
    CostructuredArrow.homMk (𝟙 x.left) (by
      change FPPres.toCommRing.map (𝟙 x.left) ≫ x.hom = x.hom ≫ 𝟙 R
      simp [FPPres.toCommRing])
  have hw := stalkι_w R G hm
  have hid : G.map hm.left = 𝟙 (G.obj x.left) := G.map_id x.left
  rw [hid] at hw
  exact (Category.id_comp _).symm.trans hw |>.symm

lemma stalkMapRing_comp {R S T : CommRingCat.{0}} (φ : R ⟶ S) (ψ : S ⟶ T) (G : FPPres ⥤ Type 0) :
    stalkMapRing (φ ≫ ψ) G = stalkMapRing φ G ≫ stalkMapRing ψ G := by
  apply stalk_hom_ext; intro x
  rw [stalkι_mapRing, ← Category.assoc, stalkι_mapRing, stalkι_mapRing]
  let hm : mkC x.left ((x.hom ≫ φ) ≫ ψ) ⟶ mkC x.left (x.hom ≫ φ ≫ ψ) :=
    CostructuredArrow.homMk (𝟙 x.left) (by
      change FPPres.toCommRing.map (𝟙 x.left) ≫ (x.hom ≫ φ ≫ ψ) = (x.hom ≫ φ) ≫ ψ
      simp [FPPres.toCommRing, Category.assoc])
  have hw := stalkι_w T G hm
  have hid : G.map hm.left = 𝟙 (G.obj x.left) := G.map_id x.left
  rw [hid] at hw
  exact (Category.id_comp _).symm.trans hw

noncomputable def stalkMapNat (R : CommRingCat.{0}) {G₁ G₂ : FPPres ⥤ Type 0} (α : G₁ ⟶ G₂) :
    stalkObj R G₁ ⟶ stalkObj R G₂ :=
  stalkDesc R G₁ (fun x => α.app x.left ≫ stalkι R G₂ x)
    (fun {x y} m => by rw [← Category.assoc, α.naturality m.left, Category.assoc, stalkι_w])

lemma stalkι_mapNat (R : CommRingCat.{0}) {G₁ G₂ : FPPres ⥤ Type 0} (α : G₁ ⟶ G₂)
    (x : CostructuredArrow FPPres.toCommRing R) :
    stalkι R G₁ x ≫ stalkMapNat R α = α.app x.left ≫ stalkι R G₂ x :=
  stalkι_desc _ _ _ _ x

lemma stalkMapNat_id (R : CommRingCat.{0}) (G : FPPres ⥤ Type 0) :
    stalkMapNat R (𝟙 G) = 𝟙 (stalkObj R G) := by
  apply stalk_hom_ext; intro x; rw [stalkι_mapNat, NatTrans.id_app, Category.id_comp, Category.comp_id]

lemma stalkMapNat_comp (R : CommRingCat.{0}) {G₁ G₂ G₃ : FPPres ⥤ Type 0}
    (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃) :
    stalkMapNat R (α ≫ β) = stalkMapNat R α ≫ stalkMapNat R β := by
  apply stalk_hom_ext; intro x
  rw [stalkι_mapNat, ← Category.assoc, stalkι_mapNat, Category.assoc, stalkι_mapNat,
    NatTrans.comp_app, Category.assoc]

lemma stalkMapRing_nat {R S : CommRingCat.{0}} (φ : R ⟶ S) {G₁ G₂ : FPPres ⥤ Type 0}
    (α : G₁ ⟶ G₂) :
    stalkMapRing φ G₁ ≫ stalkMapNat S α = stalkMapNat R α ≫ stalkMapRing φ G₂ := by
  apply stalk_hom_ext; intro x
  rw [← Category.assoc, stalkι_mapRing, stalkι_mapNat, ← Category.assoc, stalkι_mapNat,
    Category.assoc, stalkι_mapRing]; rfl

noncomputable def evalPSh {C : Type 0} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{0}) :
    (FPPres ⥤ Type 0) ⥤ (Cᵒᵖ ⥤ Type 0) where
  obj G :=
    { obj := fun c => stalkObj (A.obj c) G
      map := fun h => stalkMapRing (A.map h) G
      map_id := fun c => by rw [A.map_id, stalkMapRing_id]
      map_comp := fun h₁ h₂ => by rw [A.map_comp, stalkMapRing_comp] }
  map α :=
    { app := fun c => stalkMapNat (A.obj c) α
      naturality := fun _ _ h => stalkMapRing_nat (A.map h) α }
  map_id G := by apply NatTrans.ext; funext c; exact stalkMapNat_id (A.obj c) G
  map_comp α β := by apply NatTrans.ext; funext c; exact stalkMapNat_comp (A.obj c) α β

noncomputable def evalPShEvalIso {C : Type 0} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{0}) (c : Cᵒᵖ) :
    evalPSh A ⋙ (evaluation Cᵒᵖ (Type 0)).obj c ≅
      (Functor.whiskeringLeft _ _ (Type 0)).obj (cProj (A.obj c)) ⋙ colim :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {G₁ G₂} α => by
    apply stalk_hom_ext; intro x
    change stalkι (A.obj c) G₁ x ≫ stalkMapNat (A.obj c) α ≫ 𝟙 _ =
      stalkι (A.obj c) G₁ x ≫ 𝟙 _ ≫ colimMap ((cProj (A.obj c)).whiskerLeft α)
    rw [Category.comp_id, Category.id_comp, stalkι_mapNat]
    exact (ι_colimMap ((cProj (A.obj c)).whiskerLeft α) x).symm)

theorem preservesFiniteLimitsEvalPSh {C : Type 0} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{0}) : PreservesFiniteLimits (evalPSh A) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
  intro J' _ _
  apply preservesLimitsOfShape_of_evaluation (evalPSh A) J'
  intro c
  have : PreservesFiniteLimits (colim : (CostructuredArrow FPPres.toCommRing (A.obj c) ⥤ Type 0) ⥤ Type 0) :=
    filtered_colim_preservesFiniteLimits_of_types
  have : PreservesLimitsOfShape J'
      ((Functor.whiskeringLeft _ _ (Type 0)).obj (cProj (A.obj c)) ⋙ colim) := inferInstance
  exact preservesLimitsOfShape_of_natIso (evalPShEvalIso A c).symm

noncomputable def homPSh {C : Type 0} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{0}) (p : FPPres) : Cᵒᵖ ⥤ Type 0 where
  obj c := p.ring ⟶ A.obj c
  map h := TypeCat.ofHom fun φ => φ ≫ A.map h
  map_id c := by
    apply ConcreteCategory.hom_ext; intro φ
    exact (congrArg (φ ≫ ·) (A.map_id c)).trans (Category.comp_id φ)
  map_comp h₁ h₂ := by
    apply ConcreteCategory.hom_ext; intro φ
    exact (congrArg (φ ≫ ·) (A.map_comp h₁ h₂)).trans (Category.assoc φ (A.map h₁) (A.map h₂)).symm

noncomputable def homPShMap {C : Type 0} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{0}) {p q : FPPres} (f : p.ring ⟶ q.ring) :
    homPSh A q ⟶ homPSh A p where
  app c := TypeCat.ofHom fun φ => f ≫ φ
  naturality _ _ h := by
    apply ConcreteCategory.hom_ext; intro φ
    exact (Category.assoc f φ (A.map h)).symm

noncomputable def pushPSh {C : Type 0} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{0}) :
    (Cᵒᵖ ⥤ Type 0) ⥤ (FPPres ⥤ Type 0) where
  obj X :=
    { obj := fun p => homPSh A p ⟶ X
      map := fun f => TypeCat.ofHom fun α => homPShMap A f ≫ α
      map_id := fun p => by
        apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro φ
        exact congrArg (fun u => α.app c u) (Category.id_comp φ)
      map_comp := fun {p q r} f g => by
        apply ConcreteCategory.hom_ext; intro α
        apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro φ
        change α.app c ((FPPres.toCommRing.map f ≫ FPPres.toCommRing.map g) ≫ φ) =
          α.app c (FPPres.toCommRing.map f ≫ FPPres.toCommRing.map g ≫ φ)
        exact congrArg (fun u => α.app c u) (Category.assoc _ _ φ) }
  map η :=
    { app := fun _ => TypeCat.ofHom fun α => α ≫ η
      naturality := fun _ _ f => by
        apply ConcreteCategory.hom_ext; intro α
        exact (Category.assoc (homPShMap A f) α η).symm }
  map_id _ := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro α
    exact Category.comp_id α
  map_comp η θ := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro α
    exact Category.assoc α η θ

noncomputable def evalPShAdj {C : Type 0} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{0}) :
    evalPSh A ⊣ pushPSh A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G X =>
        { toFun := fun α =>
            { app := fun p => TypeCat.ofHom fun g =>
                { app := fun c => TypeCat.ofHom fun φ =>
                    (stalkι (A.obj c) G (mkC p φ) ≫ α.app c) g
                  naturality := fun c₁ c₂ h => by
                    apply ConcreteCategory.hom_ext; intro φ
                    have hι : (stalkι (A.obj c₁) G (mkC p φ) ≫
                        stalkMapRing (A.map h) G) g =
                        stalkι (A.obj c₂) G (mkC p (φ ≫ A.map h)) g :=
                      congrArg (fun u => u g) (stalkι_mapRing (A.map h) G (mkC p φ))
                    have hn := congrArg (fun u => u g)
                      (congrArg (stalkι (A.obj c₁) G (mkC p φ) ≫ ·) (α.naturality h))
                    change (stalkι (A.obj c₁) G (mkC p φ) ≫ stalkMapRing (A.map h) G ≫ α.app c₂) g =
                      (stalkι (A.obj c₁) G (mkC p φ) ≫ α.app c₁ ≫ X.map h) g at hn
                    have hL : (stalkι (A.obj c₂) G (mkC p (φ ≫ A.map h)) ≫ α.app c₂) g =
                        (stalkι (A.obj c₁) G (mkC p φ) ≫ stalkMapRing (A.map h) G ≫ α.app c₂) g := by
                      have h1 : stalkι (A.obj c₂) G (mkC p (φ ≫ A.map h)) ≫ α.app c₂ =
                          stalkι (A.obj c₁) G (mkC p φ) ≫ stalkMapRing (A.map h) G ≫ α.app c₂ :=
                        (congrArg (· ≫ α.app c₂) (stalkι_mapRing (A.map h) G (mkC p φ))).symm.trans
                          (Category.assoc _ _ _)
                      exact congrArg (fun u => u g) h1
                    exact hL.trans hn }
              naturality := fun p q f => by
                apply ConcreteCategory.hom_ext; intro g
                apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro φ
                let m : mkC p ((f : p.ring ⟶ q.ring) ≫ φ) ⟶ mkC q φ :=
                  CostructuredArrow.homMk f rfl
                have hw := congrArg (fun u => u g) (stalkι_w (A.obj c) G m)
                exact congrArg (α.app c) hw }
          invFun := fun β =>
            { app := fun c => stalkDesc (A.obj c) G
                (fun x => TypeCat.ofHom fun g => ((β.app x.left g).app c) x.hom)
                (fun {x y} m => by
                  apply ConcreteCategory.hom_ext; intro g
                  have hn : ((β.app y.left (G.map m.left g)).app c) y.hom =
                      ((β.app x.left g).app c) (FPPres.toCommRing.map m.left ≫ y.hom) :=
                    congrArg (fun t => t.app c y.hom) (congrArg (fun u => u g) (β.naturality m.left))
                  exact hn.trans (congrArg ((β.app x.left g).app c) (costruct_w m)))
              naturality := fun c₁ c₂ h => by
                apply stalk_hom_ext; intro x
                change stalkι (A.obj c₁) G x ≫ stalkMapRing (A.map h) G ≫ _ =
                  stalkι (A.obj c₁) G x ≫ _ ≫ X.map h
                rw [← Category.assoc, stalkι_mapRing, stalkι_desc, ← Category.assoc, stalkι_desc]
                apply ConcreteCategory.hom_ext; intro g
                exact congrArg (fun u => u x.hom) ((β.app x.left g).naturality h) }
          left_inv := fun α => by
            apply NatTrans.ext; funext c; apply stalk_hom_ext; intro x
            rw [stalkι_desc]; rfl
          right_inv := fun β => by
            apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro g
            apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro φ
            have hdesc := stalkι_desc (A.obj c) G
              (fun x => TypeCat.ofHom fun g' => ((β.app x.left g').app c) x.hom)
              (fun {x y} m => by
                apply ConcreteCategory.hom_ext; intro g'
                have hn := congrArg (fun t => t.app c y.hom)
                  (congrArg (fun u => u g') (β.naturality m.left))
                exact hn.trans (congrArg ((β.app x.left g').app c) (costruct_w m)))
              (mkC p φ)
            exact congrArg (fun u => u g) hdesc }
      homEquiv_naturality_left_symm := fun {X' X'' Y} f g => by
        apply NatTrans.ext; funext c; apply stalk_hom_ext; intro x
        have hL := stalkι_desc (A.obj c) X'
          (fun x => TypeCat.ofHom fun g' => (((f ≫ g).app x.left g').app c) x.hom)
          (fun {x y} m => by
            apply ConcreteCategory.hom_ext; intro g'
            have hn := congrArg (fun t => t.app c y.hom) (congrArg (fun u => u g') ((f ≫ g).naturality m.left))
            exact hn.trans (congrArg (((f ≫ g).app x.left g').app c) (costruct_w m))) x
        have hR := stalkι_desc (A.obj c) X''
          (fun x => TypeCat.ofHom fun g' => ((g.app x.left g').app c) x.hom)
          (fun {x y} m => by
            apply ConcreteCategory.hom_ext; intro g'
            have hn := congrArg (fun t => t.app c y.hom) (congrArg (fun u => u g') (g.naturality m.left))
            exact hn.trans (congrArg ((g.app x.left g').app c) (costruct_w m))) x
        have hmap := stalkι_mapNat (A.obj c) f x
        refine hL.trans ?_
        have h1 : (stalkι (A.obj c) X' x ≫ stalkMapNat (A.obj c) f) ≫
            stalkDesc (A.obj c) X'' (fun x => TypeCat.ofHom fun g' => ((g.app x.left g').app c) x.hom)
              (fun {x y} m => by
                apply ConcreteCategory.hom_ext; intro g'
                have hn := congrArg (fun t => t.app c y.hom) (congrArg (fun u => u g') (g.naturality m.left))
                exact hn.trans (congrArg ((g.app x.left g').app c) (costruct_w m))) =
            f.app x.left ≫ TypeCat.ofHom fun g' => ((g.app x.left g').app c) x.hom := by
          rw [hmap, Category.assoc, hR]
        exact h1.symm.trans (Category.assoc _ _ _)
      homEquiv_naturality_right := fun f g => by
        apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro h
        apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro φ; rfl }

noncomputable def evalPShMap {C : Type 0} [SmallCategory C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{0}} (ψ : A ⟶ B) : evalPSh A ⟶ evalPSh B where
  app G :=
    { app := fun c => stalkMapRing (ψ.app c) G
      naturality := fun _ _ h => by
        change stalkMapRing (A.map h) G ≫ stalkMapRing (ψ.app _) G =
          stalkMapRing (ψ.app _) G ≫ stalkMapRing (B.map h) G
        rw [← stalkMapRing_comp, ← stalkMapRing_comp, ψ.naturality h] }
  naturality _ _ α := by
    apply NatTrans.ext; funext c; exact (stalkMapRing_nat (ψ.app c) α).symm

noncomputable def mkGeom (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    Sheaf J CommRingCat.{0} ⥤ GeomMorph C J where
  obj A :=
    letI : PreservesFiniteLimits (evalPSh A.obj) := preservesFiniteLimitsEvalPSh A.obj
    letI : PreservesFiniteLimits (presheafToSheaf J (Type 0)) := inferInstance
    { pullback := evalPSh A.obj ⋙ presheafToSheaf J (Type 0)
      pushforward := sheafToPresheaf J (Type 0) ⋙ pushPSh A.obj
      adj := (evalPShAdj A.obj).comp (sheafificationAdjunction J (Type 0))
      preservesFiniteLimits :=
        ⟨fun J' _ _ =>
          letI : PreservesLimitsOfShape J' (evalPSh A.obj) :=
            (preservesFiniteLimitsEvalPSh A.obj).preservesFiniteLimits J'
          inferInstance⟩ }
  map ψ := Functor.whiskerRight (evalPShMap ψ.hom) (presheafToSheaf J (Type 0))
  map_id A := by
    apply NatTrans.ext; funext G
    have h1 : (evalPShMap (𝟙 A.obj)).app G = 𝟙 _ := by
      apply NatTrans.ext; funext c; exact stalkMapRing_id (A.obj.obj c) G
    change (presheafToSheaf J (Type 0)).map ((evalPShMap (𝟙 A.obj)).app G) = 𝟙 _
    rw [h1]; exact (presheafToSheaf J (Type 0)).map_id _
  map_comp ψ θ := by
    apply NatTrans.ext; funext G
    have h1 : (evalPShMap (ψ.hom ≫ θ.hom)).app G =
        (evalPShMap ψ.hom).app G ≫ (evalPShMap θ.hom).app G := by
      apply NatTrans.ext; funext c; exact stalkMapRing_comp (ψ.hom.app c) (θ.hom.app c) G
    change (presheafToSheaf J (Type 0)).map ((evalPShMap (ψ.hom ≫ θ.hom)).app G) = _
    rw [h1]; exact (presheafToSheaf J (Type 0)).map_comp _ _

/-! ### Part 4: Essential surjectivity of `evalU C J` -/

noncomputable def stalkEvalMap (R : CommRingCat.{0}) :
    stalkObj R univRingFunctor ⟶ (R : Type 0) :=
  stalkDesc R univRingFunctor (fun x => TypeCat.ofHom fun r => x.hom.hom r)
    (fun {x y} m => by
      apply ConcreteCategory.hom_ext; intro r
      exact congrArg (fun u => u.hom r) (costruct_w m))

lemma stalkι_evalMap (R : CommRingCat.{0}) (x : CostructuredArrow FPPres.toCommRing R)
    (r : univRingFunctor.obj x.left) :
    stalkEvalMap R (stalkι R univRingFunctor x r) = x.hom.hom (show x.left.ring from r) := by
  have h := stalkι_desc R univRingFunctor (fun x => TypeCat.ofHom fun r => x.hom.hom r)
    (fun {x y} m => by
      apply ConcreteCategory.hom_ext; intro r'
      exact congrArg (fun u => u.hom r') (costruct_w m)) x
  exact congrArg (fun u => u r) h

noncomputable def stalkEvalInv (R : CommRingCat.{0}) :
    (R : Type 0) ⟶ stalkObj R univRingFunctor :=
  TypeCat.ofHom fun a => stalkι R univRingFunctor (mkC poly1Pres (eval1 a)) (gen poly1Pres fin1_0)

lemma stalkEval_hom_inv (R : CommRingCat.{0}) :
    stalkEvalMap R ≫ stalkEvalInv R = 𝟙 (stalkObj R univRingFunctor) := by
  apply stalk_hom_ext; intro x
  apply ConcreteCategory.hom_ext; intro r'
  let r : x.left.ring := r'
  have h1 : (stalkι R univRingFunctor x ≫ stalkEvalMap R ≫ stalkEvalInv R) r' =
      stalkι R univRingFunctor (mkC poly1Pres (eval1 (x.hom.hom r))) (gen poly1Pres fin1_0) := by
    change stalkEvalInv R (stalkEvalMap R (stalkι R univRingFunctor x r')) = _
    rw [stalkι_evalMap]; rfl
  let m : mkC poly1Pres (eval1 (x.hom.hom r)) ⟶ x :=
    CostructuredArrow.homMk (eval1 r) (hom_ext_gen poly1Pres (fun i => by
      have hi : i = fin1_0 := Subsingleton.elim _ _; subst hi
      change x.hom.hom ((eval1 r).hom (gen poly1Pres fin1_0)) = (eval1 (x.hom.hom r)).hom (gen poly1Pres fin1_0)
      rw [eval1_gen (R := x.left.ring) r, eval1_gen (R := R) (x.hom.hom r)]))
  have hw := congrArg (fun u => u (gen poly1Pres fin1_0)) (stalkι_w R univRingFunctor m)
  have hw' : stalkι R univRingFunctor x r' =
      stalkι R univRingFunctor (mkC poly1Pres (eval1 (x.hom.hom r))) (gen poly1Pres fin1_0) := by
    have hL : (univRingFunctor.map m.left ≫ stalkι R univRingFunctor x) (gen poly1Pres fin1_0) =
        stalkι R univRingFunctor x ((eval1 r).hom (gen poly1Pres fin1_0)) := rfl
    rw [eval1_gen (R := x.left.ring) r] at hL
    exact hL.symm.trans hw
  exact h1.trans hw'.symm

lemma stalkEval_inv_hom (R : CommRingCat.{0}) :
    stalkEvalInv R ≫ stalkEvalMap R = 𝟙 (R : Type 0) := by
  apply ConcreteCategory.hom_ext; intro a
  change stalkEvalMap R (stalkι R univRingFunctor (mkC poly1Pres (eval1 a)) (gen poly1Pres fin1_0)) = a
  exact (stalkι_evalMap R (mkC poly1Pres (eval1 a)) (gen poly1Pres fin1_0)).trans (eval1_gen a)

lemma stalkEvalMap_nat {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    stalkMapRing φ univRingFunctor ≫ stalkEvalMap S =
      stalkEvalMap R ≫ (forget CommRingCat.{0}).map φ := by
  apply stalk_hom_ext; intro x
  rw [← Category.assoc, stalkι_mapRing]
  apply ConcreteCategory.hom_ext; intro r
  change stalkEvalMap S (stalkι S univRingFunctor (mkC x.left (x.hom ≫ φ)) r) =
    φ.hom (stalkEvalMap R (stalkι R univRingFunctor x r))
  rw [stalkι_evalMap, stalkι_evalMap]; rfl

noncomputable def stalkEvalIso (R : CommRingCat.{0}) :
    stalkObj R univRingFunctor ≅ (R : Type 0) :=
  ⟨stalkEvalMap R, stalkEvalInv R, stalkEval_hom_inv R, stalkEval_inv_hom R⟩

lemma stalkEvalMap_isRingHom {R : CommRingCat.{0}}
    (hF : PreservesFiniteLimits ((Functor.whiskeringLeft _ _ (Type 0)).obj (cProj R) ⋙ colim)) :
    ∀ (x y : stalkObj R univRingFunctor),
      stalkEvalMap R (@Zero.zero _ (mapUnivRingInst _ hF).toZero) = (0 : R) ∧
      stalkEvalMap R (@One.one _ (mapUnivRingInst _ hF).toOne) = (1 : R) ∧
      stalkEvalMap R (@Add.add _ (mapUnivRingInst _ hF).toAdd x y) = stalkEvalMap R x + stalkEvalMap R y ∧
      stalkEvalMap R (@Mul.mul _ (mapUnivRingInst _ hF).toMul x y) = stalkEvalMap R x * stalkEvalMap R y := by
  intro x y
  let F : (FPPres ⥤ Type 0) ⥤ Type 0 := (Functor.whiskeringLeft _ _ (Type 0)).obj (cProj R) ⋙ colim
  letI : PreservesFiniteLimits F := hF
  have hpair_eq : ∀ {u v : F.obj (univRingFunctor ⨯ univRingFunctor)},
      F.map uFst u = F.map uFst v → F.map uSnd u = F.map uSnd v → u = v := fun {u v} h1 h2 => by
    let hP := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
    have hm : (TypeCat.ofHom fun (_ : PUnit.{1}) => u) = (TypeCat.ofHom fun _ => v) :=
      hP.hom_ext fun j => by
        rcases j with ⟨j⟩; cases j
        · ext _; exact h1
        · ext _; exact h2
    exact congrArg (fun m => m PUnit.unit) hm
  have hfst : ∀ a b, F.map uFst (pairElem F hF a b) = a := fun a b =>
    congrArg (fun m => m PUnit.unit)
      ((isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)).fac (pairCone F a b) ⟨WalkingPair.left⟩)
  have hsnd : ∀ a b, F.map uSnd (pairElem F hF a b) = b := fun a b =>
    congrArg (fun m => m PUnit.unit)
      ((isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)).fac (pairCone F a b) ⟨WalkingPair.right⟩)
  let tInit : (⊤_ (FPPres ⥤ Type 0)).obj initPres :=
    termElem ((evaluation FPPres (Type 0)).obj initPres) inferInstance
  have hterm_eq : termElem F hF = stalkι R (⊤_ (FPPres ⥤ Type 0)) (mkC initPres (initTo R)) tInit := by
    let hc := isLimitOfPreserves F terminalIsTerminal
    have hsec : IsTerminal (F.obj (⊤_ (FPPres ⥤ Type 0))) :=
      IsTerminal.ofUniqueHom
        (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
        (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
    exact ((Types.isTerminalEquivUnique _ hsec).uniq _).trans
      ((Types.isTerminalEquivUnique _ hsec).uniq _).symm
  let a : R := stalkEvalMap R x
  let b : R := stalkEvalMap R y
  have hx : x = stalkEvalInv R a := (congrArg (fun u => u x) (stalkEval_hom_inv R)).symm
  have hy : y = stalkEvalInv R b := (congrArg (fun u => u y) (stalkEval_hom_inv R)).symm
  let z2 : CostructuredArrow FPPres.toCommRing R := mkC poly2Pres (eval2 a b)
  let g0 : poly2Pres.ring := gen poly2Pres fin2_0
  let g1 : poly2Pres.ring := gen poly2Pres fin2_1
  let evP2 : (FPPres ⥤ Type 0) ⥤ Type 0 := (evaluation FPPres (Type 0)).obj poly2Pres
  let pElem : (univRingFunctor ⨯ univRingFunctor).obj poly2Pres :=
    pairElem evP2 inferInstance g0 g1
  have hp_fst : uFst.app poly2Pres pElem = g0 :=
    congrArg (fun m => m PUnit.unit)
      ((isLimitOfPreserves evP2 (prodIsProd univRingFunctor univRingFunctor)).fac (pairCone evP2 g0 g1) ⟨WalkingPair.left⟩)
  have hp_snd : uSnd.app poly2Pres pElem = g1 :=
    congrArg (fun m => m PUnit.unit)
      ((isLimitOfPreserves evP2 (prodIsProd univRingFunctor univRingFunctor)).fac (pairCone evP2 g0 g1) ⟨WalkingPair.right⟩)
  let m0 : mkC poly1Pres (eval1 a) ⟶ z2 :=
    CostructuredArrow.homMk (eval1 g0) (hom_ext_gen poly1Pres (fun i => by
      have hi : i = fin1_0 := Subsingleton.elim _ _; subst hi
      change (eval2 a b).hom ((eval1 g0).hom (gen poly1Pres fin1_0)) = (eval1 a).hom (gen poly1Pres fin1_0)
      rw [eval1_gen, eval2_gen0, eval1_gen]))
  let m1 : mkC poly1Pres (eval1 b) ⟶ z2 :=
    CostructuredArrow.homMk (eval1 g1) (hom_ext_gen poly1Pres (fun i => by
      have hi : i = fin1_0 := Subsingleton.elim _ _; subst hi
      change (eval2 a b).hom ((eval1 g1).hom (gen poly1Pres fin1_0)) = (eval1 b).hom (gen poly1Pres fin1_0)
      rw [eval1_gen, eval2_gen1, eval1_gen]))
  have hpair_z2 : pairElem F hF x y = stalkι R (univRingFunctor ⨯ univRingFunctor) z2 pElem := by
    apply hpair_eq
    · rw [hfst, hx]
      have hnat : F.map uFst (stalkι R (univRingFunctor ⨯ univRingFunctor) z2 pElem) =
          stalkι R univRingFunctor z2 (uFst.app poly2Pres pElem) :=
        congrArg (fun u => u pElem) (ι_colimMap ((cProj R).whiskerLeft uFst) z2)
      rw [hp_fst] at hnat
      have hw := congrArg (fun u => u (gen poly1Pres fin1_0)) (stalkι_w R univRingFunctor m0)
      have hL : (univRingFunctor.map m0.left ≫ stalkι R univRingFunctor z2) (gen poly1Pres fin1_0) =
          stalkι R univRingFunctor z2 g0 := by
        change stalkι R univRingFunctor z2 ((eval1 g0).hom (gen poly1Pres fin1_0)) = _
        rw [eval1_gen]
      exact (hw.symm.trans hL).trans hnat.symm
    · rw [hsnd, hy]
      have hnat : F.map uSnd (stalkι R (univRingFunctor ⨯ univRingFunctor) z2 pElem) =
          stalkι R univRingFunctor z2 (uSnd.app poly2Pres pElem) :=
        congrArg (fun u => u pElem) (ι_colimMap ((cProj R).whiskerLeft uSnd) z2)
      rw [hp_snd] at hnat
      have hw := congrArg (fun u => u (gen poly1Pres fin1_0)) (stalkι_w R univRingFunctor m1)
      have hL : (univRingFunctor.map m1.left ≫ stalkι R univRingFunctor z2) (gen poly1Pres fin1_0) =
          stalkι R univRingFunctor z2 g1 := by
        change stalkι R univRingFunctor z2 ((eval1 g1).hom (gen poly1Pres fin1_0)) = _
        rw [eval1_gen]
      exact (hw.symm.trans hL).trans hnat.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change stalkEvalMap R (F.map zeroNat (termElem F hF)) = 0
    rw [hterm_eq]
    have hnat := congrArg (fun u => u tInit) (ι_colimMap ((cProj R).whiskerLeft zeroNat) (mkC initPres (initTo R)))
    refine (congrArg (stalkEvalMap R) hnat).trans ?_
    exact (stalkι_evalMap R (mkC initPres (initTo R)) (zeroNat.app initPres tInit)).trans (map_zero (initTo R).hom)
  · change stalkEvalMap R (F.map oneNat (termElem F hF)) = 1
    rw [hterm_eq]
    have hnat := congrArg (fun u => u tInit) (ι_colimMap ((cProj R).whiskerLeft oneNat) (mkC initPres (initTo R)))
    refine (congrArg (stalkEvalMap R) hnat).trans ?_
    exact (stalkι_evalMap R (mkC initPres (initTo R)) (oneNat.app initPres tInit)).trans (map_one (initTo R).hom)
  · change stalkEvalMap R (F.map addNat (pairElem F hF x y)) = a + b
    rw [hpair_z2]
    have hnat := congrArg (fun u => u pElem) (ι_colimMap ((cProj R).whiskerLeft addNat) z2)
    refine (congrArg (stalkEvalMap R) hnat).trans ?_
    refine (stalkι_evalMap R z2 (addNat.app poly2Pres pElem)).trans ?_
    change (eval2 a b).hom (@Add.add poly2Pres.ring _ (uFst.app poly2Pres pElem) (uSnd.app poly2Pres pElem)) = a + b
    rw [hp_fst, hp_snd]
    exact (map_add (eval2 a b).hom g0 g1).trans (by rw [eval2_gen0, eval2_gen1])
  · change stalkEvalMap R (F.map mulNat (pairElem F hF x y)) = a * b
    rw [hpair_z2]
    have hnat := congrArg (fun u => u pElem) (ι_colimMap ((cProj R).whiskerLeft mulNat) z2)
    refine (congrArg (stalkEvalMap R) hnat).trans ?_
    refine (stalkι_evalMap R z2 (mulNat.app poly2Pres pElem)).trans ?_
    change (eval2 a b).hom (@Mul.mul poly2Pres.ring _ (uFst.app poly2Pres pElem) (uSnd.app poly2Pres pElem)) = a * b
    rw [hp_fst, hp_snd]
    exact (map_mul (eval2 a b).hom g0 g1).trans (by rw [eval2_gen0, eval2_gen1])

noncomputable def mapUnivRingNatIso {F G : (FPPres ⥤ Type 0) ⥤ Type 0}
    (hF : PreservesFiniteLimits F) (hG : PreservesFiniteLimits G) (e : F ≅ G) :
    mapUnivRing F hF ≅ mapUnivRing G hG where
  hom := mapUnivRingHom hF hG e.hom
  inv := mapUnivRingHom hG hF e.inv
  hom_inv_id := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact congrArg (fun u => u x) (congrArg (fun η => η.app univRingFunctor) e.hom_inv_id)
  inv_hom_id := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact congrArg (fun u => u x) (congrArg (fun η => η.app univRingFunctor) e.inv_hom_id)

lemma isIso_sheafify_unit_of_isSheaf {C : Type 0} [SmallCategory C] (J : GrothendieckTopology C)
    {P : Cᵒᵖ ⥤ Type 0} (hP : Presheaf.IsSheaf J P) :
    IsIso ((sheafificationAdjunction J (Type 0)).unit.app P) := by
  let S : Sheaf J (Type 0) := ⟨P, hP⟩
  have hcomp := (sheafificationAdjunction J (Type 0)).right_triangle_components S
  have : IsIso ((sheafificationAdjunction J (Type 0)).counit.app S) := inferInstance
  have : IsIso ((sheafToPresheaf J (Type 0)).map
      ((sheafificationAdjunction J (Type 0)).counit.app S)) := inferInstance
  haveI : IsIso ((sheafificationAdjunction J (Type 0)).unit.app P ≫
      (sheafToPresheaf J (Type 0)).map ((sheafificationAdjunction J (Type 0)).counit.app S)) := by
    change IsIso ((sheafificationAdjunction J (Type 0)).unit.app ((sheafToPresheaf J (Type 0)).obj S) ≫
      (sheafToPresheaf J (Type 0)).map ((sheafificationAdjunction J (Type 0)).counit.app S))
    rw [hcomp]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right ((sheafificationAdjunction J (Type 0)).unit.app P)
    ((sheafToPresheaf J (Type 0)).map ((sheafificationAdjunction J (Type 0)).counit.app S))

lemma evalU_essSurj (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    (evalU C J).EssSurj where
  mem_essImage A := by
    let f := (mkGeom C J).obj A
    have hA_type : Presheaf.IsSheaf J (A.obj ⋙ forget CommRingCat.{0}) :=
      (Presheaf.isSheaf_iff_isSheaf_forget J A.obj (forget CommRingCat.{0})).mp A.property
    let stalkNatIso : (evalPSh A.obj).obj univRingFunctor ≅ A.obj ⋙ forget CommRingCat.{0} :=
      NatIso.ofComponents (fun c => stalkEvalIso (A.obj.obj c))
        (fun h => stalkEvalMap_nat (A.obj.map h))
    have hPSh_sheaf : Presheaf.IsSheaf J ((evalPSh A.obj).obj univRingFunctor) :=
      (Presheaf.isSheaf_of_iso_iff stalkNatIso).mpr hA_type
    let η := (sheafificationAdjunction J (Type 0)).unit.app ((evalPSh A.obj).obj univRingFunctor)
    haveI : IsIso η := isIso_sheafify_unit_of_isSheaf J hPSh_sheaf
    let hev1 (c : Cᵒᵖ) : PreservesFiniteLimits
        (f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c) :=
      ⟨fun J' _ _ =>
        letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
        inferInstance⟩
    let hev2 (c : Cᵒᵖ) : PreservesFiniteLimits
        (evalPSh A.obj ⋙ (evaluation Cᵒᵖ (Type 0)).obj c) := by
      letI : PreservesFiniteLimits (evalPSh A.obj) := preservesFiniteLimitsEvalPSh A.obj
      exact ⟨fun J' _ _ => inferInstance⟩
    let hev3 (c : Cᵒᵖ) : PreservesFiniteLimits
        ((Functor.whiskeringLeft _ _ (Type 0)).obj (cProj (A.obj.obj c)) ⋙ colim) := by
      haveI : PreservesFiniteLimits
          (colim : (CostructuredArrow FPPres.toCommRing (A.obj.obj c) ⥤ Type 0) ⥤ Type 0) :=
        filtered_colim_preservesFiniteLimits_of_types
      exact ⟨fun J' _ _ => inferInstance⟩
    let ηNat (c : Cᵒᵖ) :=
      Functor.whiskerRight
        (Functor.whiskerLeft (evalPSh A.obj) (sheafificationAdjunction J (Type 0)).unit)
        ((evaluation Cᵒᵖ (Type 0)).obj c)
    let φ12 (c : Cᵒᵖ) : mapUnivRing _ (hev2 c) ⟶ mapUnivRing _ (hev1 c) :=
      mapUnivRingHom (hev2 c) (hev1 c) (ηNat c)
    let i12 (c : Cᵒᵖ) : mapUnivRing _ (hev2 c) ≅ mapUnivRing _ (hev1 c) := by
      haveI : IsIso (η.app c) := inferInstance
      letI : CommRing (stalkObj (A.obj.obj c) univRingFunctor) := mapUnivRingInst _ (hev2 c)
      letI : CommRing (((presheafToSheaf J (Type 0)).obj ((evalPSh A.obj).obj univRingFunctor)).obj.obj c) :=
        mapUnivRingInst _ (hev1 c)
      let rh : stalkObj (A.obj.obj c) univRingFunctor →+*
          (((presheafToSheaf J (Type 0)).obj ((evalPSh A.obj).obj univRingFunctor)).obj.obj c) := (φ12 c).hom
      have hbij : Function.Bijective rh := (isIso_iff_bijective (η.app c)).mp inferInstance
      exact (RingEquiv.ofBijective rh hbij).toCommRingCatIso
    let i23 (c : Cᵒᵖ) : mapUnivRing _ (hev2 c) ≅ mapUnivRing _ (hev3 c) :=
      mapUnivRingNatIso (hev2 c) (hev3 c) (evalPShEvalIso A.obj c)
    let i3A (c : Cᵒᵖ) : mapUnivRing _ (hev3 c) ≅ A.obj.obj c := by
      letI : CommRing (stalkObj (A.obj.obj c) univRingFunctor) := mapUnivRingInst _ (hev3 c)
      let rh : stalkObj (A.obj.obj c) univRingFunctor →+* A.obj.obj c :=
        { toFun := stalkEvalMap (A.obj.obj c)
          map_one' := (stalkEvalMap_isRingHom (hev3 c) 0 0).2.1
          map_mul' := fun x y => (stalkEvalMap_isRingHom (hev3 c) x y).2.2.2
          map_zero' := (stalkEvalMap_isRingHom (hev3 c) 0 0).1
          map_add' := fun x y => (stalkEvalMap_isRingHom (hev3 c) x y).2.2.1 }
      have hbij : Function.Bijective rh :=
        (isIso_iff_bijective (stalkEvalMap (A.obj.obj c))).mp
          ⟨⟨stalkEvalInv (A.obj.obj c), stalkEval_hom_inv _, stalkEval_inv_hom _⟩⟩
      exact (RingEquiv.ofBijective rh hbij).toCommRingCatIso
    let isoC (c : Cᵒᵖ) : ((evalU C J).obj f).obj.obj c ≅ A.obj.obj c :=
      (i12 c).symm ≪≫ i23 c ≪≫ i3A c
    have hi12_hom : ∀ c x, (i12 c).hom.hom x = η.app c x := fun _ _ => rfl
    have hi23_inv : ∀ c x, (i23 c).inv.hom x = x := fun _ _ => rfl
    have hi3A_inv : ∀ c a, (i3A c).inv.hom a = stalkEvalInv (A.obj.obj c) a := fun c a => by
      have h1 : stalkEvalMap (A.obj.obj c) ((i3A c).inv.hom a) = a :=
        congrArg (fun u => u.hom a) (i3A c).inv_hom_id
      have h2 : stalkEvalMap (A.obj.obj c) (stalkEvalInv (A.obj.obj c) a) = a :=
        congrArg (fun u => u a) (stalkEval_inv_hom (A.obj.obj c))
      have hinj : Function.Injective (stalkEvalMap (A.obj.obj c)) :=
        ((isIso_iff_bijective (stalkEvalMap (A.obj.obj c))).mp
          ⟨⟨stalkEvalInv (A.obj.obj c), stalkEval_hom_inv _, stalkEval_inv_hom _⟩⟩).1
      exact hinj (h1.trans h2.symm)
    have hnat_inv : ∀ {c₁ c₂ : Cᵒᵖ} (h : c₁ ⟶ c₂),
        A.obj.map h ≫ (isoC c₂).inv = (isoC c₁).inv ≫ ((evalU C J).obj f).obj.map h := by
      intro c₁ c₂ h
      apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      have hL : (A.obj.map h ≫ (isoC c₂).inv).hom a =
          η.app c₂ (stalkEvalInv (A.obj.obj c₂) ((A.obj.map h).hom a)) := by
        change (i12 c₂).hom.hom ((i23 c₂).inv.hom ((i3A c₂).inv.hom ((A.obj.map h).hom a))) = _
        rw [hi3A_inv]
        exact (congrArg (i12 c₂).hom.hom (hi23_inv c₂ _)).trans (hi12_hom c₂ _)
      have hR : ((isoC c₁).inv ≫ ((evalU C J).obj f).obj.map h).hom a =
          (f.pullback.obj univRingFunctor).obj.map h (η.app c₁ (stalkEvalInv (A.obj.obj c₁) a)) := by
        change (f.pullback.obj univRingFunctor).obj.map h ((i12 c₁).hom.hom ((i23 c₁).inv.hom ((i3A c₁).inv.hom a))) = _
        rw [hi3A_inv]
        exact congrArg ((f.pullback.obj univRingFunctor).obj.map h)
          ((congrArg (i12 c₁).hom.hom (hi23_inv c₁ _)).trans (hi12_hom c₁ _))
      rw [hL, hR]
      have hη := congrArg (fun u => u (stalkEvalInv (A.obj.obj c₁) a)) (η.naturality h)
      have hs : stalkMapRing (A.obj.map h) univRingFunctor (stalkEvalInv (A.obj.obj c₁) a) =
          stalkEvalInv (A.obj.obj c₂) ((A.obj.map h).hom a) := by
        have h1 := congrArg (fun u => u (stalkEvalInv (A.obj.obj c₁) a)) (stalkEvalMap_nat (A.obj.map h))
        have h2 := congrArg (fun u => u a) (stalkEval_inv_hom (A.obj.obj c₁))
        have h3 := congrArg (stalkEvalInv (A.obj.obj c₂)) (h1.trans (congrArg (A.obj.map h).hom h2))
        have h4 := congrArg (fun u => u (stalkMapRing (A.obj.map h) univRingFunctor (stalkEvalInv (A.obj.obj c₁) a)))
          (stalkEval_hom_inv (A.obj.obj c₂))
        exact h4.symm.trans h3
      rw [← hs]; exact hη
    let natIso : ((evalU C J).obj f).obj ≅ A.obj :=
      NatIso.ofComponents isoC (fun {c₁ c₂} h => by
        rw [← Iso.inv_comp_eq, ← Category.assoc, ← hnat_inv h, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact ⟨f, ⟨⟨ObjectProperty.homMk natIso.hom, ObjectProperty.homMk natIso.inv,
      ObjectProperty.hom_ext _ natIso.hom_inv_id, ObjectProperty.hom_ext _ natIso.inv_hom_id⟩⟩⟩

/-! ### Part 5: `evalU C J` is full and faithful -/

noncomputable def prodU (n : ℕ) : FPPres ⥤ Type 0 :=
  ∏ᶜ fun (_ : Fin n) => univRingFunctor

noncomputable def prodUπ (n : ℕ) (i : Fin n) : prodU n ⟶ univRingFunctor :=
  Pi.π (fun (_ : Fin n) => univRingFunctor) i

noncomputable def evalPolyNat (n : ℕ) (q : MvPolynomial (Fin n) ℤ) :
    prodU n ⟶ univRingFunctor where
  app p := TypeCat.ofHom fun x =>
    MvPolynomial.eval₂Hom (Int.castRingHom p.ring) (fun i => (prodUπ n i).app p x) q
  naturality p₁ p₂ f := by
    apply ConcreteCategory.hom_ext; intro x
    have hcomp : f.hom.comp (MvPolynomial.eval₂Hom (Int.castRingHom p₁.ring) (fun i => (prodUπ n i).app p₁ x)) =
        MvPolynomial.eval₂Hom (Int.castRingHom p₂.ring) (fun i => (prodUπ n i).app p₂ ((prodU n).map f x)) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        change f.hom (MvPolynomial.eval₂ (Int.castRingHom p₁.ring) _ (MvPolynomial.C z)) =
          MvPolynomial.eval₂ (Int.castRingHom p₂.ring) _ (MvPolynomial.C z)
        erw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
        exact map_intCast f.hom z
      · intro i
        change f.hom (MvPolynomial.eval₂ (Int.castRingHom p₁.ring) _ (MvPolynomial.X i)) =
          MvPolynomial.eval₂ (Int.castRingHom p₂.ring) _ (MvPolynomial.X i)
        erw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
        exact (congrArg (fun u => u x) ((prodUπ n i).naturality f)).symm
    exact (congrArg (fun h => h q) hcomp).symm

lemma map_evalPolyNat {F : (FPPres ⥤ Type 0) ⥤ Type 0} (hF : PreservesFiniteLimits F)
    (n : ℕ) (q : MvPolynomial (Fin n) ℤ) (z : F.obj (prodU n)) :
    letI : CommRing (F.obj univRingFunctor) := mapUnivRingInst F hF
    F.map (evalPolyNat n q) z =
      MvPolynomial.eval₂Hom (Int.castRingHom (F.obj univRingFunctor))
        (fun i => F.map (prodUπ n i) z) q := by
  letI : PreservesFiniteLimits F := hF
  letI : CommRing (F.obj univRingFunctor) := mapUnivRingInst F hF
  have hterm : ∀ {X : FPPres ⥤ Type 0} (x : F.obj X), F.map (terminal.from X) x = termElem F hF :=
    fun {X} x => by
      let hc := isLimitOfPreserves F terminalIsTerminal
      have hsec : IsTerminal (F.obj (⊤_ (FPPres ⥤ Type 0))) :=
        IsTerminal.ofUniqueHom
          (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
          (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
      exact ((Types.isTerminalEquivUnique _ hsec).uniq _).trans
        ((Types.isTerminalEquivUnique _ hsec).uniq _).symm
  have hpair_eq : ∀ {x y : F.obj (univRingFunctor ⨯ univRingFunctor)},
      F.map uFst x = F.map uFst y → F.map uSnd x = F.map uSnd y → x = y := fun {x y} h1 h2 => by
    let hP := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
    have hm : (TypeCat.ofHom fun (_ : PUnit.{1}) => x) = (TypeCat.ofHom fun _ => y) :=
      hP.hom_ext fun j => by
        rcases j with ⟨j⟩; cases j
        · ext _; exact h1
        · ext _; exact h2
    exact congrArg (fun m => m PUnit.unit) hm
  have hlift : ∀ (u v : prodU n ⟶ univRingFunctor),
      F.map (prod.lift u v) z = pairElem F hF (F.map u z) (F.map v z) := fun u v => by
    let hP := isLimitOfPreserves F (prodIsProd univRingFunctor univRingFunctor)
    apply hpair_eq
    · have hf := congrArg (fun m => m PUnit.unit) (hP.fac (pairCone F (F.map u z) (F.map v z)) ⟨WalkingPair.left⟩)
      rw [← types_comp_apply (F.map _), ← F.map_comp]
      exact (congrArg (fun m => F.map m z) (prod.lift_fst u v)).trans hf.symm
    · have hs := congrArg (fun m => m PUnit.unit) (hP.fac (pairCone F (F.map u z) (F.map v z)) ⟨WalkingPair.right⟩)
      rw [← types_comp_apply (F.map _), ← F.map_comp]
      exact (congrArg (fun m => F.map m z) (prod.lift_snd u v)).trans hs.symm
  have hadd : ∀ (q₁ q₂ : MvPolynomial (Fin n) ℤ),
      evalPolyNat n (q₁ + q₂) = prod.lift (evalPolyNat n q₁) (evalPolyNat n q₂) ≫ addNat := fun q₁ q₂ => by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    let pLift := prod.lift (evalPolyNat n q₁) (evalPolyNat n q₂)
    change MvPolynomial.eval₂Hom _ _ (q₁ + q₂) =
      @Add.add p.ring _ (uFst.app p (pLift.app p x)) (uSnd.app p (pLift.app p x))
    rw [map_add]
    have h1 : uFst.app p (pLift.app p x) = (evalPolyNat n q₁).app p x :=
      congrArg (fun t => t x) (NatTrans.congr_app (prod.lift_fst (evalPolyNat n q₁) (evalPolyNat n q₂)) p)
    have h2 : uSnd.app p (pLift.app p x) = (evalPolyNat n q₂).app p x :=
      congrArg (fun t => t x) (NatTrans.congr_app (prod.lift_snd (evalPolyNat n q₁) (evalPolyNat n q₂)) p)
    rw [h1, h2]; rfl
  have hmul : ∀ (q₁ q₂ : MvPolynomial (Fin n) ℤ),
      evalPolyNat n (q₁ * q₂) = prod.lift (evalPolyNat n q₁) (evalPolyNat n q₂) ≫ mulNat := fun q₁ q₂ => by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    let pLift := prod.lift (evalPolyNat n q₁) (evalPolyNat n q₂)
    change MvPolynomial.eval₂Hom _ _ (q₁ * q₂) =
      @Mul.mul p.ring _ (uFst.app p (pLift.app p x)) (uSnd.app p (pLift.app p x))
    rw [map_mul]
    have h1 : uFst.app p (pLift.app p x) = (evalPolyNat n q₁).app p x :=
      congrArg (fun t => t x) (NatTrans.congr_app (prod.lift_fst (evalPolyNat n q₁) (evalPolyNat n q₂)) p)
    have h2 : uSnd.app p (pLift.app p x) = (evalPolyNat n q₂).app p x :=
      congrArg (fun t => t x) (NatTrans.congr_app (prod.lift_snd (evalPolyNat n q₁) (evalPolyNat n q₂)) p)
    rw [h1, h2]; rfl
  have hneg : ∀ (q₁ : MvPolynomial (Fin n) ℤ),
      evalPolyNat n (-q₁) = evalPolyNat n q₁ ≫ negNat := fun q₁ => by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    exact map_neg (MvPolynomial.eval₂Hom (Int.castRingHom p.ring) (fun i => (prodUπ n i).app p x)) q₁
  have hzero : evalPolyNat n 0 = terminal.from (prodU n) ≫ zeroNat := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    exact map_zero (MvPolynomial.eval₂Hom (Int.castRingHom p.ring) (fun i => (prodUπ n i).app p x))
  have hone : evalPolyNat n 1 = terminal.from (prodU n) ≫ oneNat := by
    apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
    exact map_one (MvPolynomial.eval₂Hom (Int.castRingHom p.ring) (fun i => (prodUπ n i).app p x))
  have hC_nat : ∀ (k : ℕ), F.map (evalPolyNat n (MvPolynomial.C (k : ℤ))) z = (k : F.obj univRingFunctor) := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, MvPolynomial.C_0, hzero, F.map_comp, types_comp_apply, hterm]; rfl
    | succ k ih =>
      rw [Nat.cast_succ, map_add, hadd, F.map_comp, types_comp_apply, hlift, ih,
        MvPolynomial.C_1, hone, F.map_comp, types_comp_apply, hterm]; rfl
  refine MvPolynomial.induction_on (motive := fun q =>
      F.map (evalPolyNat n q) z =
        MvPolynomial.eval₂Hom (Int.castRingHom (F.obj univRingFunctor))
          (fun i => F.map (prodUπ n i) z) q) q ?_ ?_ ?_
  · intro a
    rw [MvPolynomial.eval₂Hom_C]
    cases a with
    | ofNat k => exact hC_nat k
    | negSucc k =>
      rw [Int.negSucc_eq, map_neg, hneg, F.map_comp, types_comp_apply]
      have hk := hC_nat (k + 1)
      have heq : (MvPolynomial.C (k + 1 : ℤ) : MvPolynomial (Fin n) ℤ) = MvPolynomial.C ((k + 1 : ℕ) : ℤ) := by
        push_cast; rfl
      rw [heq, hk]
      change -(((k + 1 : ℕ) : F.obj univRingFunctor)) = -((k : F.obj univRingFunctor) + 1)
      push_cast; rfl
  · intro q₁ q₂ ih₁ ih₂
    rw [map_add, hadd, F.map_comp, types_comp_apply, hlift, ih₁, ih₂]; rfl
  · intro q₁ i ih
    rw [map_mul, MvPolynomial.eval₂Hom_X', hmul, F.map_comp, types_comp_apply, hlift, ih]
    have hX : evalPolyNat n (MvPolynomial.X i) = prodUπ n i := by
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
      exact MvPolynomial.eval₂Hom_X' (Int.castRingHom p.ring) _ i
    rw [hX]; rfl

noncomputable def evGen (p : FPPres) (i : Fin p.n) :
    coyoneda.obj (op p) ⟶ univRingFunctor where
  app _ := TypeCat.ofHom fun φ => (φ : p.ring ⟶ _).hom (gen p i)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro _; rfl

noncomputable def evTuple (p : FPPres) : coyoneda.obj (op p) ⟶ prodU p.n :=
  Pi.lift (evGen p)

noncomputable def relNat (p : FPPres) : prodU p.n ⟶ prodU p.m :=
  Pi.lift (fun j => evalPolyNat p.n (p.rels j))

noncomputable def zeroRelNat (p : FPPres) : prodU p.n ⟶ prodU p.m :=
  Pi.lift (fun _ => terminal.from (prodU p.n) ≫ zeroNat)

lemma evTuple_condition (p : FPPres) : evTuple p ≫ relNat p = evTuple p ≫ zeroRelNat p := by
  apply limit.hom_ext; rintro ⟨j⟩
  change (evTuple p ≫ relNat p) ≫ prodUπ p.m j = (evTuple p ≫ zeroRelNat p) ≫ prodUπ p.m j
  rw [Category.assoc, Category.assoc]
  have hL : relNat p ≫ prodUπ p.m j = evalPolyNat p.n (p.rels j) := limit.lift_π _ (Discrete.mk j)
  have hR : zeroRelNat p ≫ prodUπ p.m j = terminal.from (prodU p.n) ≫ zeroNat := limit.lift_π _ (Discrete.mk j)
  rw [hL, hR]
  apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro φ
  have hgen : ∀ i, (prodUπ p.n i).app q ((evTuple p).app q φ) = (φ : p.ring ⟶ q.ring).hom (gen p i) :=
    fun i => congrArg (fun (t : (coyoneda.obj (op p)).obj q ⟶ univRingFunctor.obj q) => t φ)
      (NatTrans.congr_app (show evTuple p ≫ prodUπ p.n i = evGen p i from limit.lift_π _ (Discrete.mk i)) q)
  change MvPolynomial.eval₂Hom (Int.castRingHom q.ring) (fun i => (prodUπ p.n i).app q ((evTuple p).app q φ))
    (p.rels j) = (0 : q.ring)
  simp_rw [hgen]
  exact eval₂_rels_of_hom p φ j

/-- `evTuple p` exhibits `coyoneda.obj (op p)` as the equalizer of `relNat p` and `zeroRelNat p`. -/
noncomputable def evTupleIsLimit (p : FPPres) :
    IsLimit (Fork.ofι (evTuple p) (evTuple_condition p)) :=
  let hrel_s (s : Fork (relNat p) (zeroRelNat p)) (q : FPPres) (y : s.pt.obj q) (j : Fin p.m) :
      MvPolynomial.eval₂Hom (Int.castRingHom q.ring) (fun i => (prodUπ p.n i).app q (s.ι.app q y)) (p.rels j) = 0 := by
    have hc := congrArg (fun t => t y) (NatTrans.congr_app (s.condition =≫ prodUπ p.m j) q)
    change ((s.ι ≫ relNat p ≫ prodUπ p.m j).app q y) =
      ((s.ι ≫ zeroRelNat p ≫ prodUπ p.m j).app q y) at hc
    have hL : relNat p ≫ prodUπ p.m j = evalPolyNat p.n (p.rels j) := limit.lift_π _ (Discrete.mk j)
    have hR : zeroRelNat p ≫ prodUπ p.m j = terminal.from (prodU p.n) ≫ zeroNat := limit.lift_π _ (Discrete.mk j)
    rw [hL, hR] at hc
    exact hc
  Fork.IsLimit.mk _
    (fun s =>
      { app := fun q => TypeCat.ofHom fun y =>
          homOfTuple p (fun i => (prodUπ p.n i).app q (s.ι.app q y)) (hrel_s s q y)
        naturality := fun q₁ q₂ f => by
          apply ConcreteCategory.hom_ext; intro y
          apply hom_ext_gen p; intro i
          change (homOfTuple p (fun k => (prodUπ p.n k).app q₂ (s.ι.app q₂ (s.pt.map f y))) (hrel_s s q₂ _)).hom (gen p i) =
            f.hom ((homOfTuple p (fun k => (prodUπ p.n k).app q₁ (s.ι.app q₁ y)) (hrel_s s q₁ y)).hom (gen p i))
          erw [homOfTuple_gen, homOfTuple_gen]
          exact congrArg (fun u => u y) ((s.ι ≫ prodUπ p.n i).naturality f) })
    (fun s => by
      apply limit.hom_ext; rintro ⟨i⟩
      change (_ ≫ evTuple p) ≫ prodUπ p.n i = s.ι ≫ prodUπ p.n i
      rw [Category.assoc]
      have hi : evTuple p ≫ prodUπ p.n i = evGen p i := limit.lift_π _ (Discrete.mk i)
      rw [hi]
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro y
      change (homOfTuple p (fun k => (prodUπ p.n k).app q (s.ι.app q y)) (hrel_s s q y)).hom (gen p i) =
        (s.ι ≫ prodUπ p.n i).app q y
      exact homOfTuple_gen p (fun k => (prodUπ p.n k).app q (s.ι.app q y)) (hrel_s s q y) i)
    (fun s m hm => by
      apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro y
      apply hom_ext_gen p; intro i
      have hmi := congrArg (fun t => t y) (NatTrans.congr_app (hm =≫ prodUπ p.n i) q)
      change (m ≫ (evTuple p ≫ prodUπ p.n i)).app q y = (s.ι ≫ prodUπ p.n i).app q y at hmi
      have hi : evTuple p ≫ prodUπ p.n i = evGen p i := limit.lift_π _ (Discrete.mk i)
      rw [hi] at hmi
      exact hmi.trans (homOfTuple_gen p _ (hrel_s s q y) i).symm)

noncomputable def homSheaf {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (A : Sheaf J CommRingCat.{0}) (p : FPPres) : Sheaf J (Type 0) :=
  ⟨homPSh A.obj p, by
    rw [isSheaf_iff_isSheaf_of_type]
    intro c S hS x hx
    have hAsh := (Presheaf.isSheaf_iff_isSheaf_forget J A.obj (forget CommRingCat.{0})).mp A.property
    rw [isSheaf_iff_isSheaf_of_type] at hAsh
    have huniq : ∀ i : Fin p.n, ∃! t : A.obj.obj (op c),
        ∀ {d : C} (f : d ⟶ c) (hf : S.arrows f), (A.obj.map f.op).hom t = (x f hf).hom (gen p i) :=
      fun i => hAsh S hS (fun {d} f hf => (x f hf).hom (gen p i))
        (fun {d₁ d₂ d₃} g₁ g₂ {f₁ f₂} hf₁ hf₂ w => by
          have hcomp := hx g₁ g₂ hf₁ hf₂ w
          exact congrArg (fun u => u.hom (gen p i)) hcomp)
    let tup : Fin p.n → A.obj.obj (op c) := fun i => (huniq i).choose
    have htup_spec : ∀ i {d : C} (f : d ⟶ c) (hf : S.arrows f),
        (A.obj.map f.op).hom (tup i) = (x f hf).hom (gen p i) := fun i => (huniq i).choose_spec.1
    have hrel : ∀ j : Fin p.m,
        MvPolynomial.eval₂Hom (Int.castRingHom (A.obj.obj (op c))) tup (p.rels j) = 0 := fun j => by
      have h0 := hAsh S hS (fun {_} _ _ => (0 : A.obj.obj _))
        (fun {_ _ _} g₁ g₂ {_ _} _ _ _ => (map_zero (A.obj.map g₁.op).hom).trans (map_zero (A.obj.map g₂.op).hom).symm)
      have h1 : ∀ {d : C} (f : d ⟶ c) (hf : S.arrows f),
          (A.obj.map f.op).hom (MvPolynomial.eval₂Hom (Int.castRingHom (A.obj.obj (op c))) tup (p.rels j)) = 0 := by
        intro d f hf
        have hcomp : (A.obj.map f.op).hom.comp (MvPolynomial.eval₂Hom (Int.castRingHom (A.obj.obj (op c))) tup) =
            MvPolynomial.eval₂Hom (Int.castRingHom (A.obj.obj (op d))) (fun i => (x f hf).hom (gen p i)) := by
          apply MvPolynomial.ringHom_ext
          · intro z; rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]; exact map_intCast _ z
          · intro i; rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']; exact htup_spec i f hf
        exact (congrArg (fun h => h (p.rels j)) hcomp).trans (eval₂_rels_of_hom p (x f hf) j)
      have h2 : ∀ {d : C} (f : d ⟶ c) (hf : S.arrows f), (A.obj.map f.op).hom (0 : A.obj.obj (op c)) = 0 :=
        fun _ _ => map_zero _
      exact (h0.choose_spec.2 _ (fun {_} f hf => h1 f hf)).trans (h0.choose_spec.2 0 (fun {_} f hf => h2 f hf)).symm
    refine ⟨homOfTuple p tup hrel, fun {d} f hf => hom_ext_gen p (fun i => by
      change (A.obj.map f.op).hom ((homOfTuple p tup hrel).hom (gen p i)) = (x f hf).hom (gen p i)
      rw [homOfTuple_gen]; exact htup_spec i f hf), fun φ hφ => hom_ext_gen p (fun i => by
      rw [homOfTuple_gen]
      exact (huniq i).choose_spec.2 (φ.hom (gen p i)) (fun {d} f hf =>
        congrArg (fun u => u.hom (gen p i)) (hφ f hf)))⟩⟩

noncomputable def homSheafMap {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    {A B : Sheaf J CommRingCat.{0}} (ψ : A ⟶ B) (p : FPPres) :
    homSheaf A p ⟶ homSheaf B p :=
  ObjectProperty.homMk
    { app := fun c => TypeCat.ofHom fun φ => φ ≫ ψ.hom.app c
      naturality := fun c₁ c₂ h => by
        apply ConcreteCategory.hom_ext; intro φ
        change (φ ≫ A.obj.map h) ≫ ψ.hom.app c₂ = (φ ≫ ψ.hom.app c₁) ≫ B.obj.map h
        exact (Category.assoc φ (A.obj.map h) (ψ.hom.app c₂)).trans
          ((congrArg (φ ≫ ·) (ψ.hom.naturality h)).trans
            (Category.assoc φ (ψ.hom.app c₁) (B.obj.map h)).symm) }

noncomputable def homSheafNat {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (A : Sheaf J CommRingCat.{0}) {p q : FPPres} (g : p.ring ⟶ q.ring) :
    homSheaf A q ⟶ homSheaf A p :=
  ObjectProperty.homMk (homPShMap A.obj g)

noncomputable def coyonedaRepToFun {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) (p : FPPres) (c : Cᵒᵖ)
    (z : (f.pullback.obj (coyoneda.obj (op p))).obj.obj c) :
    (p.ring ⟶ ((evalU C J).obj f).obj.obj c) :=
  let ev (c' : Cᵒᵖ) : (FPPres ⥤ Type 0) ⥤ Type 0 :=
    f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c'
  have hev : PreservesFiniteLimits (ev c) :=
    ⟨fun J' _ _ =>
      letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
      inferInstance⟩
  letI : CommRing ((ev c).obj univRingFunctor) := mapUnivRingInst (ev c) hev
  homOfTuple p (fun i => (ev c).map (evGen p i) z) (fun j => by
    have h1 : (ev c).map (evTuple p ≫ relNat p ≫ prodUπ p.m j) z =
        (ev c).map (evTuple p ≫ zeroRelNat p ≫ prodUπ p.m j) z := by
      have := congrArg (· ≫ prodUπ p.m j) (evTuple_condition p)
      simp only [Category.assoc] at this
      exact congrArg (fun m => (ev c).map m z) this
    have hL : relNat p ≫ prodUπ p.m j = evalPolyNat p.n (p.rels j) := limit.lift_π _ (Discrete.mk j)
    have hR : zeroRelNat p ≫ prodUπ p.m j = terminal.from (prodU p.n) ≫ zeroNat := limit.lift_π _ (Discrete.mk j)
    rw [hL, hR] at h1
    have hpoly := map_evalPolyNat hev p.n (p.rels j) ((ev c).map (evTuple p) z)
    have hgen : ∀ i, (ev c).map (prodUπ p.n i) ((ev c).map (evTuple p) z) = (ev c).map (evGen p i) z := fun i => by
      rw [← types_comp_apply ((ev c).map _), ← (ev c).map_comp]
      exact congrArg (fun m => (ev c).map m z) (limit.lift_π _ (Discrete.mk i))
    have hz0 : (ev c).map (evTuple p ≫ terminal.from (prodU p.n) ≫ zeroNat) z = (0 : (ev c).obj univRingFunctor) := by
      have ht : evTuple p ≫ terminal.from (prodU p.n) = terminal.from _ := Subsingleton.elim _ _
      rw [← Category.assoc, ht, (ev c).map_comp, types_comp_apply]
      letI : PreservesFiniteLimits (ev c) := hev
      let hc := isLimitOfPreserves (ev c) terminalIsTerminal
      have hsec : IsTerminal ((ev c).obj (⊤_ (FPPres ⥤ Type 0))) :=
        IsTerminal.ofUniqueHom
          (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
          (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
      have heq := ((Types.isTerminalEquivUnique _ hsec).uniq ((ev c).map (terminal.from _) z)).trans
        ((Types.isTerminalEquivUnique _ hsec).uniq (termElem (ev c) hev)).symm
      exact congrArg ((ev c).map zeroNat) heq
    rw [(ev c).map_comp, types_comp_apply, hpoly] at h1
    simp_rw [hgen] at h1
    exact h1.trans hz0)

noncomputable def coyonedaRepHom {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) (p : FPPres) :
    f.pullback.obj (coyoneda.obj (op p)) ⟶ homSheaf ((evalU C J).obj f) p :=
  ObjectProperty.homMk
    { app := fun c => TypeCat.ofHom (coyonedaRepToFun f p c)
      naturality := fun c₁ c₂ h => by
        apply ConcreteCategory.hom_ext; intro z
        apply hom_ext_gen p; intro i
        change (coyonedaRepToFun f p c₂ ((f.pullback.obj (coyoneda.obj (op p))).obj.map h z)).hom (gen p i) =
          (((evalU C J).obj f).obj.map h).hom ((coyonedaRepToFun f p c₁ z).hom (gen p i))
        dsimp [coyonedaRepToFun]
        erw [homOfTuple_gen, homOfTuple_gen]
        exact congrArg (fun u => u z) ((f.pullback.map (evGen p i)).hom.naturality h) }

lemma coyonedaRepHom_bijective {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) (p : FPPres) (c : Cᵒᵖ) :
    Function.Bijective (coyonedaRepToFun f p c) := by
  let ev : (FPPres ⥤ Type 0) ⥤ Type 0 :=
    f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c
  have hev : PreservesFiniteLimits ev :=
    ⟨fun J' _ _ =>
      letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
      inferInstance⟩
  letI : PreservesFiniteLimits ev := hev
  letI : CommRing (ev.obj univRingFunctor) := mapUnivRingInst ev hev
  let hLim := isLimitOfPreserves ev (evTupleIsLimit p)
  constructor
  · intro z₁ z₂ hz
    have hcoord : ∀ i, ev.map (evGen p i) z₁ = ev.map (evGen p i) z₂ := fun i => by
      have hi := congrArg (fun u => u.hom (gen p i)) hz
      dsimp [coyonedaRepToFun] at hi
      erw [homOfTuple_gen, homOfTuple_gen] at hi
      exact hi
    have hev_eq : ev.map (evTuple p) z₁ = ev.map (evTuple p) z₂ := by
      let hPi := isLimitOfPreserves ev (limit.isLimit (Discrete.functor fun (_ : Fin p.n) => univRingFunctor))
      have hm : (TypeCat.ofHom fun (_ : PUnit.{1}) => ev.map (evTuple p) z₁) =
          (TypeCat.ofHom fun _ => ev.map (evTuple p) z₂) :=
        hPi.hom_ext fun j => by
          rcases j with ⟨i⟩
          apply ConcreteCategory.hom_ext; intro _
          have h1 : ev.map (prodUπ p.n i) (ev.map (evTuple p) z₁) = ev.map (evGen p i) z₁ := by
            rw [← types_comp_apply (ev.map _), ← ev.map_comp]
            exact congrArg (fun m => ev.map m z₁) (limit.lift_π _ (Discrete.mk i))
          have h2 : ev.map (prodUπ p.n i) (ev.map (evTuple p) z₂) = ev.map (evGen p i) z₂ := by
            rw [← types_comp_apply (ev.map _), ← ev.map_comp]
            exact congrArg (fun m => ev.map m z₂) (limit.lift_π _ (Discrete.mk i))
          exact h1.trans ((hcoord i).trans h2.symm)
      exact congrArg (fun m => m PUnit.unit) hm
    have hEqFork : (TypeCat.ofHom fun (_ : PUnit.{1}) => z₁) = (TypeCat.ofHom fun _ => z₂) :=
      hLim.hom_ext fun j => by
        cases j
        · apply ConcreteCategory.hom_ext; intro _; exact hev_eq
        · apply ConcreteCategory.hom_ext; intro _
          change ev.map (evTuple p ≫ relNat p) z₁ = ev.map (evTuple p ≫ relNat p) z₂
          rw [ev.map_comp]
          exact congrArg (ev.map (relNat p)) hev_eq
    exact congrArg (fun m => m PUnit.unit) hEqFork
  · intro φ
    let hPi := isLimitOfPreserves ev (limit.isLimit (Discrete.functor fun (_ : Fin p.n) => univRingFunctor))
    let cPi : Cone (Discrete.functor (fun (_ : Fin p.n) => univRingFunctor) ⋙ ev) :=
      { pt := PUnit.{1}
        π :=
          { app := fun j => TypeCat.ofHom fun _ => φ.hom (gen p j.as)
            naturality := fun j₁ j₂ h => by
              rcases j₁ with ⟨j₁⟩; rcases j₂ with ⟨j₂⟩
              have hj : j₁ = j₂ := Discrete.eq_of_hom h; subst hj
              have h1 : h = 𝟙 _ := Subsingleton.elim _ _; subst h1
              apply ConcreteCategory.hom_ext; intro _; simp } }
    let t : ev.obj (prodU p.n) := hPi.lift cPi PUnit.unit
    have ht_proj : ∀ i, ev.map (prodUπ p.n i) t = φ.hom (gen p i) := fun i =>
      congrArg (fun m => m PUnit.unit) (hPi.fac cPi (Discrete.mk i))
    have ht_cond : (TypeCat.ofHom fun (_ : PUnit.{1}) => t) ≫ ev.map (relNat p) =
        (TypeCat.ofHom fun _ => t) ≫ ev.map (zeroRelNat p) := by
      let hPim := isLimitOfPreserves ev (limit.isLimit (Discrete.functor fun (_ : Fin p.m) => univRingFunctor))
      refine hPim.hom_ext fun j => by
        rcases j with ⟨j⟩
        apply ConcreteCategory.hom_ext; intro _
        have hL : ev.map (relNat p ≫ prodUπ p.m j) t = 0 := by
          have hl : relNat p ≫ prodUπ p.m j = evalPolyNat p.n (p.rels j) := limit.lift_π _ (Discrete.mk j)
          rw [hl, map_evalPolyNat hev p.n (p.rels j) t]
          simp_rw [ht_proj]
          exact eval₂_rels_of_hom p φ j
        have hR : ev.map (zeroRelNat p ≫ prodUπ p.m j) t = 0 := by
          have hr : zeroRelNat p ≫ prodUπ p.m j = terminal.from (prodU p.n) ≫ zeroNat := limit.lift_π _ (Discrete.mk j)
          rw [hr, ev.map_comp, types_comp_apply]
          let hc := isLimitOfPreserves ev terminalIsTerminal
          have hsec : IsTerminal (ev.obj (⊤_ (FPPres ⥤ Type 0))) :=
            IsTerminal.ofUniqueHom
              (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
              (fun Y m => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ m (by rintro ⟨⟨⟩⟩))
          have heq := ((Types.isTerminalEquivUnique _ hsec).uniq (ev.map (terminal.from _) t)).trans
            ((Types.isTerminalEquivUnique _ hsec).uniq (termElem ev hev)).symm
          exact congrArg (ev.map zeroNat) heq
        have h1 : ev.map (prodUπ p.m j) (ev.map (relNat p) t) = ev.map (relNat p ≫ prodUπ p.m j) t := by
          rw [← types_comp_apply (ev.map _), ← ev.map_comp]
        have h2 : ev.map (prodUπ p.m j) (ev.map (zeroRelNat p) t) = ev.map (zeroRelNat p ≫ prodUπ p.m j) t := by
          rw [← types_comp_apply (ev.map _), ← ev.map_comp]
        exact h1.trans (hL.trans (hR.symm.trans h2.symm))
    let cFork : Cone (parallelPair (relNat p) (zeroRelNat p) ⋙ ev) :=
      { pt := PUnit.{1}
        π :=
          { app := fun j => match j with
              | WalkingParallelPair.zero => TypeCat.ofHom fun _ => t
              | WalkingParallelPair.one => TypeCat.ofHom fun _ => ev.map (relNat p) t
            naturality := fun j₁ j₂ (h : WalkingParallelPairHom j₁ j₂) => by
              cases h with
              | id => cases j₁ <;> (apply ConcreteCategory.hom_ext; intro _; simp)
              | left => apply ConcreteCategory.hom_ext; intro _; rfl
              | right => exact (Category.id_comp _).trans (ht_cond.trans (Category.id_comp _).symm) } }
    let z : ev.obj (coyoneda.obj (op p)) := hLim.lift cFork PUnit.unit
    have hz_eq : ev.map (evTuple p) z = t :=
      congrArg (fun m => m PUnit.unit) (hLim.fac cFork WalkingParallelPair.zero)
    refine ⟨z, hom_ext_gen p (fun i => ?_)⟩
    have hgen0 : (coyonedaRepToFun f p c z).hom (gen p i) = ev.map (evGen p i) z := by
      dsimp [coyonedaRepToFun]
      apply homOfTuple_gen
    refine hgen0.trans ?_
    have h1 : ev.map (evGen p i) z = ev.map (prodUπ p.n i) (ev.map (evTuple p) z) := by
      rw [← types_comp_apply (ev.map _), ← ev.map_comp]
      exact (congrArg (fun m => ev.map m z) (limit.lift_π _ (Discrete.mk i))).symm
    rw [h1, hz_eq, ht_proj]

/-- For any `f : GeomMorph C J` and `p : FPPres`, `f.pullback.obj (coyoneda.obj (op p)) ≅ homSheaf (evalU f) p`. -/
noncomputable def coyonedaRepIso {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) (p : FPPres) :
    f.pullback.obj (coyoneda.obj (op p)) ≅ homSheaf ((evalU C J).obj f) p :=
  haveI : ∀ c, IsIso ((coyonedaRepHom f p).hom.app c) :=
    fun c => (isIso_iff_bijective ((coyonedaRepHom f p).hom.app c)).mpr (coyonedaRepHom_bijective f p c)
  haveI : IsIso ((sheafToPresheaf J (Type 0)).map (coyonedaRepHom f p)) :=
    NatIso.isIso_of_isIso_app (coyonedaRepHom f p).hom
  haveI : IsIso (coyonedaRepHom f p) :=
    isIso_of_reflects_iso (coyonedaRepHom f p) (sheafToPresheaf J (Type 0))
  asIso (coyonedaRepHom f p)

lemma coyonedaRepIso_hom_gen {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) (p : FPPres) (c : Cᵒᵖ)
    (z : (f.pullback.obj (coyoneda.obj (op p))).obj.obj c) (i : Fin p.n) :
    ((coyonedaRepIso f p).hom.hom.app c z).hom (gen p i) =
      (f.pullback.map (evGen p i)).hom.app c z := by
  change (coyonedaRepToFun f p c z).hom (gen p i) = _
  dsimp [coyonedaRepToFun]
  apply homOfTuple_gen

lemma coyonedaRepIso_nat {C : Type 0} [SmallCategory C] {J : GrothendieckTopology C}
    (f : GeomMorph C J) {p q : FPPres} (g : p.ring ⟶ q.ring) :
    f.pullback.map (coyoneda.map (Quiver.Hom.op g)) ≫ (coyonedaRepIso f p).hom =
      (coyonedaRepIso f q).hom ≫ homSheafNat ((evalU C J).obj f) g := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro z
  apply hom_ext_gen p; intro i
  change ((coyonedaRepIso f p).hom.hom.app c ((f.pullback.map (coyoneda.map (Quiver.Hom.op g))).hom.app c z)).hom (gen p i) =
    (((coyonedaRepIso f q).hom.hom.app c z)).hom (g.hom (gen p i))
  rw [coyonedaRepIso_hom_gen]
  change (f.pullback.map (coyoneda.map (Quiver.Hom.op g)) ≫ f.pullback.map (evGen p i)).hom.app c z =
    (((coyonedaRepIso f q).hom.hom.app c z)).hom (g.hom (gen p i))
  rw [← f.pullback.map_comp]
  have hpoly : MvPolynomial.eval₂Hom (Int.castRingHom q.ring) (gen q) (liftGen g i) = g.hom (gen p i) := by
    have hc : MvPolynomial.eval₂Hom (Int.castRingHom q.ring) (gen q) = mkQ q := by
      apply MvPolynomial.ringHom_ext
      · intro z'; rw [MvPolynomial.eval₂Hom_C, mkQ_C]; rfl
      · intro k; rw [MvPolynomial.eval₂Hom_X']; rfl
    rw [hc, mkQ_liftGen]
  let gF : p ⟶ q := g
  have heq_map : coyoneda.map (Quiver.Hom.op gF) ≫ evGen p i =
      evTuple q ≫ evalPolyNat q.n (liftGen g i) := by
    apply NatTrans.ext; funext r; apply ConcreteCategory.hom_ext; intro φ
    have hgen : ∀ k, (prodUπ q.n k).app r ((evTuple q).app r φ) = (φ : q.ring ⟶ r.ring).hom (gen q k) :=
      fun k => congrArg (fun (t : (coyoneda.obj (op q)).obj r ⟶ univRingFunctor.obj r) => t φ)
        (NatTrans.congr_app (show evTuple q ≫ prodUπ q.n k = evGen q k from limit.lift_π _ (Discrete.mk k)) r)
    change (φ : q.ring ⟶ r.ring).hom (g.hom (gen p i)) =
      MvPolynomial.eval₂Hom (Int.castRingHom r.ring) (fun k => (prodUπ q.n k).app r ((evTuple q).app r φ))
        (liftGen g i)
    simp_rw [hgen]
    rw [eval₂_hom_comp_mkQ q φ, RingHom.comp_apply, mkQ_liftGen]
  rw [heq_map, f.pullback.map_comp]
  let ev (c' : Cᵒᵖ) : (FPPres ⥤ Type 0) ⥤ Type 0 :=
    f.pullback ⋙ sheafToPresheaf J (Type 0) ⋙ (evaluation Cᵒᵖ (Type 0)).obj c'
  have hev : PreservesFiniteLimits (ev c) :=
    ⟨fun J' _ _ =>
      letI : PreservesLimitsOfShape J' f.pullback := f.preservesFiniteLimits.preservesFiniteLimits J'
      inferInstance⟩
  have h1 := map_evalPolyNat hev q.n (liftGen g i) ((ev c).map (evTuple q) z)
  have hgen_c : ∀ k, (ev c).map (prodUπ q.n k) ((ev c).map (evTuple q) z) =
      ((coyonedaRepIso f q).hom.hom.app c z).hom (gen q k) := fun k => by
    rw [coyonedaRepIso_hom_gen, ← types_comp_apply ((ev c).map _), ← (ev c).map_comp]
    exact congrArg (fun m => (ev c).map m z) (limit.lift_π _ (Discrete.mk k))
  change (ev c).map (evalPolyNat q.n (liftGen g i)) ((ev c).map (evTuple q) z) = _
  rw [h1]; simp_rw [hgen_c]
  change MvPolynomial.eval₂Hom (Int.castRingHom (((evalU C J).obj f).obj.obj c))
      (fun k => ((coyonedaRepIso f q).hom.hom.app c z).hom (gen q k)) (liftGen g i) = _
  rw [eval₂_hom_comp_mkQ q ((coyonedaRepIso f q).hom.hom.app c z), RingHom.comp_apply, mkQ_liftGen]

lemma evalU_faithful (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    (evalU C J).Faithful where
  map_injective {f g} α β hαβ := by
    have hU : α.app univRingFunctor = β.app univRingFunctor := by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro x
      have hc := congrArg (fun m => m.hom.app c) hαβ
      exact congrArg (fun u => u.hom x) hc
    have hrep : ∀ p : FPPres, α.app (coyoneda.obj (op p)) = β.app (coyoneda.obj (op p)) := fun p => by
      have hcomp : α.app (coyoneda.obj (op p)) ≫ (coyonedaRepIso g p).hom =
          β.app (coyoneda.obj (op p)) ≫ (coyonedaRepIso g p).hom := by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c; apply ConcreteCategory.hom_ext; intro z
        apply hom_ext_gen p; intro i
        change ((coyonedaRepIso g p).hom.hom.app c ((α.app _).hom.app c z)).hom (gen p i) =
          ((coyonedaRepIso g p).hom.hom.app c ((β.app _).hom.app c z)).hom (gen p i)
        rw [coyonedaRepIso_hom_gen, coyonedaRepIso_hom_gen]
        have h1 : (g.pullback.map (evGen p i)).hom.app c ((α.app (coyoneda.obj (op p))).hom.app c z) =
            (α.app univRingFunctor).hom.app c ((f.pullback.map (evGen p i)).hom.app c z) :=
          (congrArg (fun u => u.hom.app c z) (α.naturality (evGen p i))).symm
        have h2 : (g.pullback.map (evGen p i)).hom.app c ((β.app (coyoneda.obj (op p))).hom.app c z) =
            (β.app univRingFunctor).hom.app c ((f.pullback.map (evGen p i)).hom.app c z) :=
          (congrArg (fun u => u.hom.app c z) (β.naturality (evGen p i))).symm
        rw [h1, h2, hU]
      exact (cancel_mono (coyonedaRepIso g p).hom).mp hcomp
    apply NatTrans.ext; funext G
    have hY : ∀ {Y : Sheaf J (Type 0)} (u v : f.pullback.obj G ⟶ Y),
        (∀ p (x : G.obj p),
          f.pullback.map (coyonedaEquiv.symm x : coyoneda.obj (op p) ⟶ G) ≫ u =
          f.pullback.map (coyonedaEquiv.symm x : coyoneda.obj (op p) ⟶ G) ≫ v) → u = v := by
      intro Y u v h
      apply (f.adj.homEquiv G Y).injective
      apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro x
      have hx := congrArg (f.adj.homEquiv (coyoneda.obj (op p)) Y) (h p x)
      rw [f.adj.homEquiv_naturality_left, f.adj.homEquiv_naturality_left] at hx
      have h1 : (coyonedaEquiv.symm x : coyoneda.obj (op p) ⟶ G).app p (𝟙 p) = x := by
        exact congrArg (fun u => u) (by simp [coyonedaEquiv])
      have h2 := congrArg (fun t => t.app p (𝟙 p)) hx
      change (f.adj.homEquiv G Y u).app p ((coyonedaEquiv.symm x).app p (𝟙 p)) =
        (f.adj.homEquiv G Y v).app p ((coyonedaEquiv.symm x).app p (𝟙 p)) at h2
      rwa [h1] at h2
    apply hY; intro p x
    have h1 := α.naturality (coyonedaEquiv.symm x : coyoneda.obj (op p) ⟶ G)
    have h2 := β.naturality (coyonedaEquiv.symm x : coyoneda.obj (op p) ⟶ G)
    rw [h1, h2, hrep p]

lemma evalU_full (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    (evalU C J).Full where
  map_surjective {f g} ψ := by
    let A := (evalU C J).obj f
    let B := (evalU C J).obj g
    let pushEquiv (h : GeomMorph C J) (X : Sheaf J (Type 0)) (p : FPPres) :
        ((h.pushforward.obj X).obj p) ≃ (homSheaf ((evalU C J).obj h) p ⟶ X) :=
      coyonedaEquiv.symm.trans ((h.adj.homEquiv (coyoneda.obj (op p)) X).symm.trans
        { toFun := fun t => (coyonedaRepIso h p).inv ≫ t
          invFun := fun t => (coyonedaRepIso h p).hom ≫ t
          left_inv := fun t => by simp
          right_inv := fun t => by simp })
    let pushψ : g.pushforward ⟶ f.pushforward :=
      { app := fun X =>
          { app := fun p => TypeCat.ofHom fun t =>
              (pushEquiv f X p).symm (homSheafMap ψ p ≫ pushEquiv g X p t)
            naturality := fun p q r => by
              apply ConcreteCategory.hom_ext; intro t
              apply (pushEquiv f X q).injective
              change (pushEquiv f X q) ((pushEquiv f X q).symm (homSheafMap ψ q ≫ pushEquiv g X q ((g.pushforward.obj X).map r t))) =
                (pushEquiv f X q) ((f.pushforward.obj X).map r ((pushEquiv f X p).symm (homSheafMap ψ p ≫ pushEquiv g X p t)))
              rw [Equiv.apply_symm_apply]
              have hnat_eq (h : GeomMorph C J) (s : (h.pushforward.obj X).obj p) :
                  pushEquiv h X q ((h.pushforward.obj X).map r s) =
                    homSheafNat ((evalU C J).obj h) r ≫ pushEquiv h X p s := by
                dsimp [pushEquiv]
                have h1 : coyonedaEquiv.symm ((h.pushforward.obj X).map r s) =
                    coyoneda.map (Quiver.Hom.op r) ≫ coyonedaEquiv.symm s := by
                  apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro u
                  exact (congrArg (fun m => m s) ((h.pushforward.obj X).map_comp r u)).symm
                have hrep_inv : (coyonedaRepIso h q).inv ≫ h.pullback.map (coyoneda.map (Quiver.Hom.op r)) =
                    homSheafNat ((evalU C J).obj h) r ≫ (coyonedaRepIso h p).inv := by
                  rw [Iso.inv_comp_eq, ← Category.assoc, ← coyonedaRepIso_nat h r, Category.assoc,
                    Iso.hom_inv_id, Category.comp_id]
                rw [h1, h.adj.homEquiv_naturality_left_symm, ← Category.assoc, hrep_inv, Category.assoc]
              rw [hnat_eq g t, ← Category.assoc]
              have hcomm : homSheafMap ψ q ≫ homSheafNat B r = homSheafNat A r ≫ homSheafMap ψ p := by
                apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c
                apply ConcreteCategory.hom_ext; intro φ
                exact (Category.assoc (obj := CommRingCat.{0}) (show p.ring ⟶ q.ring from r) φ (ψ.hom.app c)).symm
              rw [hcomm, Category.assoc]
              exact (congrArg (homSheafNat A r ≫ ·)
                  ((pushEquiv f X p).apply_symm_apply (homSheafMap ψ p ≫ pushEquiv g X p t)).symm).trans
                (hnat_eq f ((pushEquiv f X p).symm (homSheafMap ψ p ≫ pushEquiv g X p t))).symm }
        naturality := fun X Y η => by
          apply NatTrans.ext; funext p; apply ConcreteCategory.hom_ext; intro t
          apply (pushEquiv f Y p).injective
          change (pushEquiv f Y p) ((pushEquiv f Y p).symm (homSheafMap ψ p ≫ pushEquiv g Y p ((g.pushforward.map η).app p t))) =
            (pushEquiv f Y p) ((f.pushforward.map η).app p ((pushEquiv f X p).symm (homSheafMap ψ p ≫ pushEquiv g X p t)))
          rw [Equiv.apply_symm_apply]
          have hnat_η (h : GeomMorph C J) (s : (h.pushforward.obj X).obj p) :
              pushEquiv h Y p ((h.pushforward.map η).app p s) = pushEquiv h X p s ≫ η := by
            dsimp [pushEquiv]
            have h1 : coyonedaEquiv.symm ((h.pushforward.map η).app p s) =
                coyonedaEquiv.symm s ≫ h.pushforward.map η := by
              apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro u
              exact (congrArg (fun m => m s) ((h.pushforward.map η).naturality u)).symm
            rw [h1, h.adj.homEquiv_naturality_right_symm, Category.assoc]
          rw [hnat_η g t, ← Category.assoc]
          exact (congrArg (· ≫ η)
              ((pushEquiv f X p).apply_symm_apply (homSheafMap ψ p ≫ pushEquiv g X p t)).symm).trans
            (hnat_η f ((pushEquiv f X p).symm (homSheafMap ψ p ≫ pushEquiv g X p t))).symm }
    let α : f.pullback ⟶ g.pullback := (conjugateEquiv g.adj f.adj).symm pushψ
    refine ⟨α, ?_⟩
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext c; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    -- Evaluate α on poly1Pres using the isomorphism coyoneda.obj (op poly1Pres) ≅ univRingFunctor
    let uIso : coyoneda.obj (op poly1Pres) ≅ univRingFunctor :=
      NatIso.ofComponents
        (fun q =>
          { hom := TypeCat.ofHom fun φ => (φ : poly1Pres.ring ⟶ q.ring).hom (gen poly1Pres fin1_0)
            inv := TypeCat.ofHom fun r => eval1 r
            hom_inv_id := by
              apply ConcreteCategory.hom_ext; intro φ
              exact hom_ext_gen poly1Pres (fun i => by
                have hi : i = fin1_0 := Subsingleton.elim _ _; subst hi; exact eval1_gen _)
            inv_hom_id := by
              apply ConcreteCategory.hom_ext; intro r; exact eval1_gen r })
        (fun _ => by apply ConcreteCategory.hom_ext; intro _; rfl)
    have hα_rep : α.app (coyoneda.obj (op poly1Pres)) =
        (coyonedaRepIso f poly1Pres).hom ≫ homSheafMap ψ poly1Pres ≫ (coyonedaRepIso g poly1Pres).inv := by
      have hX : ∀ (X : Sheaf J (Type 0)) (t : g.pullback.obj (coyoneda.obj (op poly1Pres)) ⟶ X),
          α.app (coyoneda.obj (op poly1Pres)) ≫ t =
          (coyonedaRepIso f poly1Pres).hom ≫ homSheafMap ψ poly1Pres ≫ (coyonedaRepIso g poly1Pres).inv ≫ t := by
        intro X t
        have hcounit : f.pullback.map (pushψ.app X) ≫ f.adj.counit.app X =
            α.app (g.pushforward.obj X) ≫ g.adj.counit.app X :=
          conjugateEquiv_counit_symm g.adj f.adj pushψ X
        have ht_eq : t = g.pullback.map (g.adj.homEquiv (coyoneda.obj (op poly1Pres)) X t) ≫ g.adj.counit.app X := by
          rw [Adjunction.homEquiv_unit, g.pullback.map_comp, Category.assoc]
          have hnat_c : g.pullback.map (g.pushforward.map t) ≫ g.adj.counit.app X =
              g.adj.counit.app (g.pullback.obj (coyoneda.obj (op poly1Pres))) ≫ t :=
            g.adj.counit.naturality t
          rw [hnat_c, ← Category.assoc, g.adj.left_triangle_components, Category.id_comp]
        have hL : α.app (coyoneda.obj (op poly1Pres)) ≫ t =
            (f.adj.homEquiv (coyoneda.obj (op poly1Pres)) X).symm (g.adj.homEquiv _ X t ≫ pushψ.app X) := by
          rw [ht_eq, ← Category.assoc, ← α.naturality, Category.assoc, ← hcounit,
            ← Category.assoc, ← f.pullback.map_comp]
          apply (f.adj.homEquiv (coyoneda.obj (op poly1Pres)) X).injective
          rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, f.pushforward.map_comp, ← Category.assoc]
          have hu : f.adj.unit.app (coyoneda.obj (op poly1Pres)) ≫
              f.pushforward.map (f.pullback.map (g.adj.homEquiv (coyoneda.obj (op poly1Pres)) X t ≫ pushψ.app X)) =
              (g.adj.homEquiv (coyoneda.obj (op poly1Pres)) X t ≫ pushψ.app X) ≫
              f.adj.unit.app (f.pushforward.obj X) :=
            (f.adj.unit.naturality (g.adj.homEquiv (coyoneda.obj (op poly1Pres)) X t ≫ pushψ.app X)).symm
          rw [hu, Category.assoc, f.adj.right_triangle_components, Category.comp_id, ← ht_eq]
        apply (f.adj.homEquiv (coyoneda.obj (op poly1Pres)) X).injective
        rw [hL, Equiv.apply_symm_apply]
        apply coyonedaEquiv.injective
        change (pushψ.app X).app poly1Pres (coyonedaEquiv (g.adj.homEquiv (coyoneda.obj (op poly1Pres)) X t)) =
          coyonedaEquiv (f.adj.homEquiv (coyoneda.obj (op poly1Pres)) X
            ((coyonedaRepIso f poly1Pres).hom ≫ homSheafMap ψ poly1Pres ≫ (coyonedaRepIso g poly1Pres).inv ≫ t))
        change (pushEquiv f X poly1Pres).symm (homSheafMap ψ poly1Pres ≫
          pushEquiv g X poly1Pres (coyonedaEquiv (g.adj.homEquiv _ X t))) = _
        have hg_eq : pushEquiv g X poly1Pres (coyonedaEquiv (g.adj.homEquiv _ X t)) =
            (coyonedaRepIso g poly1Pres).inv ≫ t := by
          dsimp [pushEquiv]; simp
        rw [hg_eq]; dsimp [pushEquiv]
      exact hX (g.pullback.obj (coyoneda.obj (op poly1Pres))) (𝟙 _) |> fun h => by
        rw [Category.comp_id, Category.comp_id] at h; exact h
    have hα_U : α.app univRingFunctor =
        f.pullback.map uIso.inv ≫ α.app (coyoneda.obj (op poly1Pres)) ≫ g.pullback.map uIso.hom := by
      have hn := f.pullback.map uIso.inv ≫= α.naturality uIso.hom
      rw [← Category.assoc, ← f.pullback.map_comp, uIso.inv_hom_id, f.pullback.map_id, Category.id_comp] at hn
      exact hn
    have hgen_iso (h : GeomMorph C J) :
        h.pullback.map uIso.hom = (coyonedaRepIso h poly1Pres).hom ≫
          ObjectProperty.homMk
            { app := fun d => TypeCat.ofHom fun φ => φ.hom (gen poly1Pres fin1_0)
              naturality := fun _ _ _ => by apply ConcreteCategory.hom_ext; intro _; rfl } := by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
      have h1 : uIso.hom = evGen poly1Pres fin1_0 := by
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro φ; rfl
      rw [h1]
      exact (coyonedaRepIso_hom_gen h poly1Pres d z fin1_0).symm
    have hfin := congrArg (fun m => m.hom.app c a) hα_U
    rw [hα_rep, hgen_iso g] at hfin
    have hinv : (f.pullback.map uIso.inv ≫ (coyonedaRepIso f poly1Pres).hom).hom.app c a = eval1 a := by
      apply hom_ext_gen poly1Pres; intro i
      have hi : i = fin1_0 := Subsingleton.elim _ _; subst hi
      rw [eval1_gen]
      change ((coyonedaRepIso f poly1Pres).hom.hom.app c ((f.pullback.map uIso.inv).hom.app c a)).hom (gen poly1Pres fin1_0) = a
      rw [coyonedaRepIso_hom_gen]
      have h1 : uIso.inv ≫ evGen poly1Pres fin1_0 = 𝟙 univRingFunctor := by
        apply NatTrans.ext; funext q; apply ConcreteCategory.hom_ext; intro r; exact eval1_gen r
      change (f.pullback.map uIso.inv ≫ f.pullback.map (evGen poly1Pres fin1_0)).hom.app c a = a
      rw [← f.pullback.map_comp, h1, f.pullback.map_id]; rfl
    change (α.app univRingFunctor).hom.app c a = (ψ.hom.app c).hom a
    rw [hfin]
    change (((coyonedaRepIso g poly1Pres).hom.hom.app c
      (((coyonedaRepIso g poly1Pres).inv.hom.app c
        ((homSheafMap ψ poly1Pres).hom.app c
          ((f.pullback.map uIso.inv ≫ (coyonedaRepIso f poly1Pres).hom).hom.app c a))))).hom (gen poly1Pres fin1_0)) = _
    have hci : ((coyonedaRepIso g poly1Pres).hom.hom.app c
        ((coyonedaRepIso g poly1Pres).inv.hom.app c
          (eval1 a ≫ ψ.hom.app c))) = eval1 a ≫ ψ.hom.app c :=
      congrArg (fun m => m.hom.app c (eval1 a ≫ ψ.hom.app c)) (coyonedaRepIso g poly1Pres).inv_hom_id
    rw [hinv]
    change ((coyonedaRepIso g poly1Pres).hom.hom.app c
        ((coyonedaRepIso g poly1Pres).inv.hom.app c
          (eval1 a ≫ ψ.hom.app c))).hom (gen poly1Pres fin1_0) = _
    rw [hci]
    change (ψ.hom.app c).hom ((eval1 a).hom (gen poly1Pres fin1_0)) = (ψ.hom.app c).hom a
    rw [eval1_gen]

lemma evalU_isEquivalence (C : Type 0) [SmallCategory C] (J : GrothendieckTopology C) :
    (evalU C J).IsEquivalence :=
  { full := evalU_full C J
    faithful := evalU_faithful C J
    essSurj := evalU_essSurj C J }

end OMA_mo_357586_proof

theorem OMA.solution : type_of% @OMA.S_mo_357586.main :=
  ⟨OMA_mo_357586_proof.toCommRing_full,
   OMA_mo_357586_proof.toCommRing_faithful,
   OMA_mo_357586_proof.essImage_iff,
   fun C _ J => OMA_mo_357586_proof.evalU_isEquivalence C J⟩
