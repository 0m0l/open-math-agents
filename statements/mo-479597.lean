import Mathlib

/-!
# Lifting maps on the spectral sequence of a double complex to the derived category

Joseph Sullivan, https://mathoverflow.net/questions/479597

For every page of the column spectral sequence of a double cochain complex, the
next differential between the cohomologies of two adjacent page complexes is
induced in every degree by a single morphism in the derived category.

The title and the paragraph beginning with the case `r = 0` specify a double
complex and the column spectral sequence. We use integer bidegrees in an
arbitrary abelian category, with the vertical differential raising the second
index and the horizontal differential raising the first. The total differential
on a column strip is horizontal plus `(-1)^p` times vertical on column `p`.
In accordance with the displayed `d₁ : E₁^{p,q} → E₁^{p+1,q}`, the first
conjunct uses the map on degree `q` cohomology of the horizontal column map.

For pages `r ≥ 1`, the spectral object is the cohomology of the finite strips
of columns `[a,b)`, with connecting maps from the short exact sequence for
splitting a strip at an intermediate column. These strips are the subquotients
of the decreasing column filtration, so each page uses finite sums even when
the double complex has no boundedness condition. The four filtration endpoints
at `(p,q)`, in decreasing order, are `p+r, p+1, p, p-r+1`.

The displayed bidegree `(r,1-r)` makes the page complexes the strands
`x + n(r,1-r)`. The next differential raises total degree by one. We start
the target strand at `x + (1,-1)`, of the same total degree as `x`, and
apply the signed cochain shift `[1]` used in the short exact sequence example.
Thus degree `n` of the shifted target has bidegree
`x + (1,-1) + (n+1)(r,1-r) = x + (r+1,-r) + n(r,1-r)`, with the
negative of the target strand differential. The Mathlib localization instance
chooses a model for the derived category.

Not stated here: the comment asks whether general exact couples are intended.
It gives no extension of the scope set by the title.

The numerical controls used the field with three elements and starting columns
`-1` and `0`. A two-term row gave the horizontal map on page one, and a
four-term staircase gave the signed zigzag map on page two and zero groups on
page three. We checked these by enumerating finite-strip cycles and boundaries.
We also checked that the signed total differential squares to zero on a
commuting square. For the target shift, we enumerated pairs of multipliers
over the dual numbers over the field with three elements. For the complex
with differential multiplication by epsilon, the pair of cohomology scalars
`(1,-1)` occurs for a chain map to the complex with negated differential and
only equal scalars occur for endomorphisms of the original complex.
-/

namespace OMA.S_mo_479597

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian
open CategoryTheory.Preadditive
open CategoryTheory.Category

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]

abbrev DoubleComplex (A : Type u) [Category.{v} A] [Abelian A] :=
  CochainComplex (CochainComplex A ℤ) ℤ

local instance : HasFiniteBiproducts A := Abelian.hasFiniteBiproducts

variable (B : DoubleComplex A)

abbrev columns (a b : ℤ) := ↥(Finset.Ico a b)

abbrev stripTerms (a b n : ℤ) (p : columns a b) : A :=
  (B.X p.val).X (n - p.val)

noncomputable abbrev stripObj (a b n : ℤ) : A := ⨁ stripTerms B a b n

noncomputable def stripIn (a b p q n : ℤ) (h : p + q = n) :
    (B.X p).X q ⟶ stripObj B a b n :=
  if hp : p ∈ Finset.Ico a b then
    eqToHom (congrArg (B.X p).X (show q = n - p by omega)) ≫
      biproduct.ι (stripTerms B a b n) ⟨p, hp⟩
  else 0

noncomputable def stripHomExt (a b n : ℤ) {X : A} {f g : stripObj B a b n ⟶ X}
    (h : ∀ p q (hn : p + q = n), p ∈ Finset.Ico a b →
      stripIn B a b p q n hn ≫ f = stripIn B a b p q n hn ≫ g) : f = g := by
  apply biproduct.hom_ext'
  intro ⟨p, hp⟩
  simpa [stripIn, hp] using h p (n - p) (by omega) hp

noncomputable def stripD (a b n m : ℤ) : stripObj B a b n ⟶ stripObj B a b m :=
  if hn : n + 1 = m then
    biproduct.desc fun p : columns a b =>
      (B.d p.val (p.val + 1)).f (n - p.val) ≫
        stripIn B a b (p.val + 1) (n - p.val) m (by omega) +
      p.val.negOnePow • ((B.X p.val).d (n - p.val) (n - p.val + 1) ≫
        stripIn B a b p.val (n - p.val + 1) m (by omega))
  else 0

noncomputable def stripInD (a b p q n m : ℤ) (h : p + q = n) (hn : n + 1 = m)
    (hp : p ∈ Finset.Ico a b) :
    stripIn B a b p q n h ≫ stripD B a b n m =
      (B.d p (p + 1)).f q ≫ stripIn B a b (p + 1) q m (by omega) +
      p.negOnePow • ((B.X p).d q (q + 1) ≫
        stripIn B a b p (q + 1) m (by omega)) := by
  have hq : q = n - p := by omega
  subst q
  simp [stripIn, hp, stripD, hn]

noncomputable def strip (a b : ℤ) : CochainComplex A ℤ where
  X := stripObj B a b
  d := stripD B a b
  shape i j hij := dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    apply stripHomExt
    intro p q hpq hp
    rw [← Category.assoc, stripInD B a b p q i j hpq hij hp]
    simp only [add_comp, Linear.units_smul_comp, Category.assoc]
    rw [stripInD B a b p (q + 1) j k (by omega) hjk hp]
    by_cases hs : p + 1 ∈ Finset.Ico a b
    · rw [stripInD B a b (p + 1) q j k (by omega) hjk hs]
      simp only [comp_add, Linear.comp_units_smul, ← Category.assoc,
        HomologicalComplex₂.d_f_comp_d_f, HomologicalComplex.d_comp_d, zero_comp,
        zero_add, add_zero, smul_zero]
      rw [HomologicalComplex₂.d_comm B p (p + 1) q (q + 1), Int.negOnePow_succ,
        Units.neg_smul, neg_add_cancel, comp_zero]
    · simp [stripIn, hs, Linear.comp_units_smul, ← Category.assoc,
        HomologicalComplex.d_comp_d]

noncomputable def stripDiag (a b c d n : ℤ) : stripObj B a b n ⟶ stripObj B c d n :=
  biproduct.desc fun p : columns a b => stripIn B c d p.val (n - p.val) n (by omega)

noncomputable def stripInDiag (a b c d p q n : ℤ) (hn : p + q = n) :
    stripIn B a b p q n hn ≫ stripDiag B a b c d n =
      if p ∈ Finset.Ico a b then stripIn B c d p q n hn else 0 := by
  have hq : q = n - p := by omega
  subst q
  by_cases hp : p ∈ Finset.Ico a b <;> simp [stripIn, stripDiag, hp]

noncomputable def stripMap {a b c d : ℤ} (ha : c ≤ a) (hb : d ≤ b) :
    strip B a b ⟶ strip B c d where
  f := stripDiag B a b c d
  comm' i j hij := by
    change i + 1 = j at hij
    change stripDiag B a b c d i ≫ stripD B c d i j =
      stripD B a b i j ≫ stripDiag B a b c d j
    apply stripHomExt
    intro p q hpq hp
    rw [← Category.assoc, stripInDiag, if_pos hp, ← Category.assoc,
      stripInD B a b p q i j hpq hij hp]
    simp only [add_comp, Linear.units_smul_comp, Category.assoc, stripInDiag, if_pos hp]
    have hp' := Finset.mem_Ico.mp hp
    by_cases ht : p ∈ Finset.Ico c d
    · rw [stripInD B c d p q i j hpq hij ht]
      by_cases hs : p + 1 ∈ Finset.Ico a b
      · simp [hs]
      · have hz : p + 1 ∉ Finset.Ico c d := by
          simp only [Finset.mem_Ico] at hs ⊢
          omega
        simp [hs, stripIn, hz]
    · have hq : p + 1 ∉ Finset.Ico c d := by
        simp only [Finset.mem_Ico] at ht ⊢
        omega
      by_cases hs : p + 1 ∈ Finset.Ico a b <;> simp [stripIn, ht, hq, hs]

noncomputable def stripMapTrans {a b c d e f : ℤ}
    (ha : c ≤ a) (hb : d ≤ b) (hc : e ≤ c) (hd : f ≤ d) :
    stripMap B ha hb ≫ stripMap B hc hd = stripMap B (hc.trans ha) (hd.trans hb) := by
  ext n
  change stripDiag B a b c d n ≫ stripDiag B c d e f n = stripDiag B a b e f n
  apply stripHomExt
  intro p q hpq hp
  simp only [← Category.assoc, stripInDiag, if_pos hp]
  by_cases h : p ∈ Finset.Ico c d
  · simp [h]
  · have hp' := Finset.mem_Ico.mp hp
    have hz : p ∉ Finset.Ico e f := by
      simp only [Finset.mem_Ico] at h ⊢
      omega
    simp [h, stripIn, hz]

noncomputable def stripMapId (a b : ℤ) : stripMap B (a := a) (b := b) le_rfl le_rfl = 𝟙 _ := by
  ext n
  change stripDiag B a b a b n = 𝟙 _
  apply stripHomExt
  intro p q hpq hp
  simp [stripInDiag, hp]

noncomputable abbrev stripSequence {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (stripMap B hab le_rfl) (stripMap B le_rfl hbc) (by
    ext n
    change stripDiag B b c a c n ≫ stripDiag B a c a b n = 0
    apply stripHomExt
    intro p q hpq hp
    have hp' := Finset.mem_Ico.mp hp
    have hmid : p ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨hab.trans hp'.1, hp'.2⟩
    have hout : p ∉ Finset.Ico a b := fun h => (not_lt_of_ge hp'.1) (Finset.mem_Ico.mp h).2
    simp only [← Category.assoc, stripInDiag, if_pos hp, if_pos hmid, comp_zero]
    exact dif_neg hout)

noncomputable def stripSequenceExact {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (stripSequence B hab hbc).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  let S := (stripSequence B hab hbc).map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
  change S.ShortExact
  refine ShortComplex.Splitting.shortExact
    { r := stripDiag B a c b c n
      s := stripDiag B a b a c n
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · change stripDiag B b c a c n ≫ stripDiag B a c b c n = 𝟙 _
    apply stripHomExt
    intro p q hpq hp
    have hp' := Finset.mem_Ico.mp hp
    have hm : p ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨hab.trans hp'.1, hp'.2⟩
    simp [← Category.assoc, stripInDiag, hp, hm]
  · change stripDiag B a b a c n ≫ stripDiag B a c a b n = 𝟙 _
    apply stripHomExt
    intro p q hpq hp
    have hp' := Finset.mem_Ico.mp hp
    have hm : p ∈ Finset.Ico a c := Finset.mem_Ico.mpr ⟨hp'.1, hp'.2.trans_le hbc⟩
    simp [← Category.assoc, stripInDiag, hp, hm]
  · change stripDiag B a c b c n ≫ stripDiag B b c a c n +
      stripDiag B a c a b n ≫ stripDiag B a b a c n = 𝟙 _
    apply stripHomExt
    intro p q hpq hp
    have hp' := Finset.mem_Ico.mp hp
    by_cases h : p < b
    · have hl : p ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hp'.1, h⟩
      have hr : p ∉ Finset.Ico b c := fun hm => (not_le_of_gt h) (Finset.mem_Ico.mp hm).1
      simp [comp_add, ← Category.assoc, stripInDiag, hp, hl, hr]
    · have hl : p ∉ Finset.Ico a b := fun hm => h (Finset.mem_Ico.mp hm).2
      have hr : p ∈ Finset.Ico b c := Finset.mem_Ico.mpr ⟨le_of_not_gt h, hp'.2⟩
      simp [comp_add, ← Category.assoc, stripInDiag, hp, hl, hr]

abbrev FiltrationIndex := ℤᵒᵈ

noncomputable def stripFunctor : ComposableArrows FiltrationIndex 1 ⥤ CochainComplex A ℤ where
  obj D := strip B (D.obj' 1) (D.obj' 0)
  map φ := stripMap B (leOfHom (φ.app 1)) (leOfHom (φ.app 0))
  map_id D := stripMapId B (D.obj' 1) (D.obj' 0)
  map_comp _ _ := (stripMapTrans B _ _ _ _).symm

noncomputable abbrev stripTriple (D : ComposableArrows FiltrationIndex 2) :
    ShortComplex (CochainComplex A ℤ) :=
  stripSequence B (leOfHom (D.map' 1 2)) (leOfHom (D.map' 0 1))

noncomputable def stripTripleExact (D : ComposableArrows FiltrationIndex 2) :
    (stripTriple B D).ShortExact :=
  stripSequenceExact B _ _

noncomputable def stripTripleMap {D E : ComposableArrows FiltrationIndex 2} (φ : D ⟶ E) :
    stripTriple B D ⟶ stripTriple B E where
  τ₁ := stripMap B (leOfHom (φ.app 1)) (leOfHom (φ.app 0))
  τ₂ := stripMap B (leOfHom (φ.app 2)) (leOfHom (φ.app 0))
  τ₃ := stripMap B (leOfHom (φ.app 2)) (leOfHom (φ.app 1))
  comm₁₂ := by
    change stripMap B (leOfHom (φ.app 1)) (leOfHom (φ.app 0)) ≫
        stripMap B (leOfHom (E.map' 1 2)) le_rfl =
      stripMap B (leOfHom (D.map' 1 2)) le_rfl ≫
        stripMap B (leOfHom (φ.app 2)) (leOfHom (φ.app 0))
    erw [stripMapTrans, stripMapTrans]
  comm₂₃ := by
    change stripMap B (leOfHom (φ.app 2)) (leOfHom (φ.app 0)) ≫
        stripMap B le_rfl (leOfHom (E.map' 0 1)) =
      stripMap B le_rfl (leOfHom (D.map' 0 1)) ≫
        stripMap B (leOfHom (φ.app 2)) (leOfHom (φ.app 1))
    erw [stripMapTrans, stripMapTrans]

noncomputable def columnSpectralObject : SpectralObject A FiltrationIndex where
  H n := stripFunctor B ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n
  δ' n m h :=
    { app D := (stripTripleExact B D).δ n m h
      naturality D E φ :=
        (HomologicalComplex.HomologySequence.δ_naturality (stripTripleMap B φ)
          (stripTripleExact B D) (stripTripleExact B E) n m h).symm }
  exact₁' n m h D := ((stripTripleExact B D).homology_exact₁ n m h).exact_toComposableArrows
  exact₂' n D := ((stripTripleExact B D).homology_exact₂ n).exact_toComposableArrows
  exact₃' n m h D := ((stripTripleExact B D).homology_exact₃ n m h).exact_toComposableArrows

abbrev pageShape (r : ℤ) := ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)

def columnPageData : SpectralObject.SpectralSequenceDataCore FiltrationIndex pageShape 1 where
  deg x := x.1 + x.2
  i₀ r x _ := OrderDual.toDual (x.1 + r)
  i₁ x := OrderDual.toDual (x.1 + 1)
  i₂ x := OrderDual.toDual x.1
  i₃ r x _ := OrderDual.toDual (x.1 - r + 1)
  le₀₁ r x hr := by change x.1 + 1 ≤ x.1 + r; omega
  le₁₂ x := by change x.1 ≤ x.1 + 1; omega
  le₂₃ r x hr := by change x.1 - r + 1 ≤ x.1; omega
  hc := by rintro r x _ rfl _; simp; omega
  hc₀₂ := by rintro r x _ rfl _; rfl
  hc₁₃ := by rintro r x _ rfl _; simp
  antitone_i₀ r r' x hr hrr' := by change x.1 + r ≤ x.1 + r'; omega
  monotone_i₃ r r' x hr hrr' := by change x.1 - r' + 1 ≤ x.1 - r + 1; omega
  i₀_prev := by
    rintro r r' x _ rfl hrr' _
    subst r'
    change x.1 + (r + 1) = (x.1 + r) + 1
    omega
  i₃_next := by
    rintro r r' x _ rfl hrr' _
    subst r'
    change x.1 + r - (r + 1) + 1 = x.1
    omega

instance : (columnSpectralObject B).HasSpectralSequence columnPageData where
  isZero_H_obj_mk₁_i₀_le _ _ x h _ _ _ _ := (h (x + (_, _)) rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ x h _ _ _ _ :=
    (h (x - (r, 1 - r)) (by change x - (r, 1 - r) + (r, 1 - r) = x; abel)).elim

noncomputable def columnSpectralSequence : CohomologicalSpectralSequence A 1 :=
  (columnSpectralObject B).spectralSequence columnPageData

def strandPoint (r : ℤ) (x : ℤ × ℤ) (n : ℤ) : ℤ × ℤ :=
  (x.1 + n * r, x.2 + n * (1 - r))

def strandStep (r : ℤ) (x : ℤ × ℤ) (n : ℤ) :
    (pageShape r).Rel (strandPoint r x n) (strandPoint r x (n + 1)) := by
  change strandPoint r x n + (r, 1 - r) = strandPoint r x (n + 1)
  ext <;> simp [strandPoint] <;> ring

def strandInjective (r : ℤ) (x : ℤ × ℤ) : Function.Injective (strandPoint r x) := by
  intro n m h
  have hh := congrArg (fun y : ℤ × ℤ => y.1 + y.2) h
  change x.1 + n * r + (x.2 + n * (1 - r)) =
    x.1 + m * r + (x.2 + m * (1 - r)) at hh
  linear_combination hh

def strandEmbedding (r : ℤ) (x : ℤ × ℤ) :
    (ComplexShape.up ℤ).Embedding (pageShape r) :=
  ComplexShape.Embedding.mk' _ _ (strandPoint r x) (strandInjective r x) fun n m => by
    constructor
    · intro h
      change n + 1 = m at h
      subst m
      exact strandStep r x n
    · intro h
      exact strandInjective r x ((strandStep r x n).symm.trans h)

instance (r : ℤ) (x : ℤ × ℤ) : (strandEmbedding r x).IsRelIff where
  rel' n _ h := strandInjective r x ((strandStep r x n).symm.trans h)

noncomputable def strandComparison {r : ℤ} (hr : 1 ≤ r) (x : ℤ × ℤ) (n : ℤ) :
    (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).homology n ≅
      ((columnSpectralSequence B).page (r + 1) (by omega)).X (strandPoint r x n) :=
  ((columnSpectralSequence B).page r hr).restrictionHomologyIso (strandEmbedding r x)
    (n - 1) n (n + 1) (ComplexShape.prev_eq' _ (by change n - 1 + 1 = n; omega))
    (ComplexShape.next_eq' _ rfl) rfl rfl rfl
    (ComplexShape.prev_eq' _ (by
      change (pageShape r).Rel (strandPoint r x (n - 1)) (strandPoint r x n)
      simpa only [sub_add_cancel] using strandStep r x (n - 1)))
    (ComplexShape.next_eq' _ (strandStep r x n)) ≪≫
  (columnSpectralSequence B).iso r (r + 1) (strandPoint r x n)

variable [HasDerivedCategory.{max u v} A]

def lifts (K L : CochainComplex A ℤ) (f : ∀ n : ℤ, K.homology n ⟶ L.homology n) : Prop :=
  ∃ g : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L, ∀ n : ℤ,
    (DerivedCategory.homologyFunctor A n).map g ≫
        (DerivedCategory.homologyFunctorFactors A n).hom.app L =
      (DerivedCategory.homologyFunctorFactors A n).hom.app K ≫ f n

noncomputable abbrev targetStrand {r : ℤ} (hr : 1 ≤ r) (x : ℤ × ℤ) :=
  ((columnSpectralSequence B).page r hr).restriction (strandEmbedding r (x + (1, -1)))

noncomputable def nextPageMaps {r : ℤ} (hr : 1 ≤ r) (x : ℤ × ℤ) (n : ℤ) :
    (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).homology n ⟶
    ((targetStrand B hr x)⟦(1 : ℤ)⟧).homology n :=
  (strandComparison B hr x n).hom ≫
    ((columnSpectralSequence B).page (r + 1) (by omega)).d
      (strandPoint r x n) (strandPoint r (x + (1, -1)) (n + 1)) ≫
    (strandComparison B hr (x + (1, -1)) (n + 1)).inv ≫
    ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
      (1 : ℤ) n (n + 1) (add_comm 1 n)).inv.app (targetStrand B hr x)

theorem main : ∀ (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{max u v} A] (B : DoubleComplex A),
    (∀ p : ℤ, lifts (B.X p) (B.X (p + 1))
      (fun n => HomologicalComplex.homologyMap (B.d p (p + 1)) n)) ∧
    ∀ (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ), lifts
      (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x))
      ((targetStrand B hr x)⟦(1 : ℤ)⟧)
      (nextPageMaps B hr x) := by
  sorry

end OMA.S_mo_479597
