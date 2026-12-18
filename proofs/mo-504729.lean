import OMAStatements.S_mo_504729

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped Polynomial
noncomputable section
namespace Counterexample504729

universe u

/- Jason Starr described the gluing in a comment on MathOverflow 504729.
Each full chart is the union of a horizontal line and a vertical line,
attached at horizontal coordinate zero and vertical coordinate a. -/

private abbrev K := ULift.{u} ℚ
private abbrev R := K.{u}[X]

private def chartRing (a : K.{u}) : Subring (R.{u} × R.{u}) where
  carrier := {p | p.1.eval 0 = p.2.eval a}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change x.1.eval 0 = x.2.eval a at hx
    change y.1.eval 0 = y.2.eval a at hy
    simp [eval_add, hx, hy]
  mul_mem' {x y} hx hy := by
    change x.1.eval 0 = x.2.eval a at hx
    change y.1.eval 0 = y.2.eval a at hy
    simp [eval_mul, hx, hy]
  neg_mem' {x} hx := by
    change x.1.eval 0 = x.2.eval a at hx
    simp [eval_neg, hx]

private def hor (a : K.{u}) : chartRing a →+* R.{u} :=
  (RingHom.fst R.{u} R.{u}).comp (chartRing a).subtype

private def ver (a : K.{u}) : chartRing a →+* R.{u} :=
  (RingHom.snd R.{u} R.{u}).comp (chartRing a).subtype

private def base (a : K.{u}) : R.{u} →+* chartRing a :=
  ((RingHom.id R.{u}).prod (Polynomial.C.comp (evalRingHom 0))).codRestrict (chartRing a) (by
    intro r
    change r.eval 0 = (Polynomial.C (r.eval 0)).eval a
    simp)

private def vert (a : K.{u}) : R.{u} →+* chartRing a :=
  ((Polynomial.C.comp (evalRingHom a)).prod (RingHom.id R.{u})).codRestrict (chartRing a) (by
    intro r
    change (Polynomial.C (r.eval a)).eval 0 = r.eval a
    simp)

@[simp] private lemma hor_base (a : K.{u}) (r : R.{u}) : hor a (base a r) = r := rfl
@[simp] private lemma ver_vert (a : K.{u}) (r : R.{u}) : ver a (vert a r) = r := rfl
@[simp] private lemma ver_base (a : K.{u}) (r : R.{u}) : ver a (base a r) = Polynomial.C (r.eval 0) := rfl
@[simp] private lemma hor_vert (a : K.{u}) (r : R.{u}) : hor a (vert a r) = Polynomial.C (r.eval a) := rfl

private lemma ring_ext {a : K.{u}} {p q : chartRing a}
    (h₁ : hor a p = hor a q) (h₂ : ver a p = ver a q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

private lemma chart_ft (a : K.{u}) : (base a).FiniteType := by
  let E := eval₂RingHom (base a) (vert a X)
  have hE1 : (hor a).comp E = evalRingHom (Polynomial.C a) := by
    apply Polynomial.ringHom_ext <;> simp [E]
  have hE2 : (ver a).comp E = Polynomial.mapRingHom (evalRingHom 0) := by
    apply Polynomial.ringHom_ext <;> simp [E]
  have hE : Function.Surjective E := by
    intro p
    refine ⟨(ver a p).map (Polynomial.C : K.{u} →+* R.{u}) +
      Polynomial.C (hor a p - Polynomial.C ((ver a p).eval a)), ring_ext ?_ ?_⟩
    · change ((hor a).comp E) _ = _
      rw [hE1]
      simp [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    · change ((ver a).comp E) _ = _
      rw [hE2]
      have h : (hor a p).eval 0 = (ver a p).eval a := p.2
      simp [Polynomial.map_map, h, show (evalRingHom (0 : K.{u})).comp Polynomial.C =
        RingHom.id K.{u} from by ext r; simp]
  have hcomp : E.comp Polynomial.C = base a := by
    apply RingHom.ext
    intro r
    simp [E]
  rw [← hcomp]
  have hpoly : RingHom.FiniteType (A := R.{u}) (B := R.{u}[X]) Polynomial.C := by
    rw [← Polynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact (RingHom.FiniteType.of_surjective E hE).comp hpoly

private abbrev cmap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  CommRingCat.ofHom f
private abbrev smap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (cmap f)

private abbrev Line : Scheme.{u} := Spec (.of R.{u})
private abbrev FullChart (a : K.{u}) : Scheme.{u} := Spec (.of (chartRing a))
private abbrev Point : Scheme.{u} := Spec (.of K.{u})
private abbrev proj (a : K.{u}) : FullChart a ⟶ Line.{u} := smap (base a)
private abbrev hInc (a : K.{u}) : Line.{u} ⟶ FullChart a := smap (hor a)
private abbrev vInc (a : K.{u}) : Line.{u} ⟶ FullChart a := smap (ver a)
private abbrev origin : Point.{u} ⟶ Line.{u} := smap (evalRingHom (0 : K.{u}))
private abbrev constMap : Line.{u} ⟶ Point.{u} := smap (Polynomial.C : K.{u} →+* R.{u})

private lemma zero_ver_mul (a : K.{u}) (p : chartRing a) (hp : ver a p = 0) :
    ∃ r : R.{u}, p = base a X * base a r := by
  have he : (hor a p).eval 0 = (ver a p).eval a := p.2
  have hdiv : X ∣ hor a p := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, he, hp, eval_zero]
  obtain ⟨r, hr⟩ := hdiv
  exact ⟨r, ring_ext (by simpa only [map_mul, hor_base] using hr) (by simp [hp])⟩

/- The fibre over zero in a full chart is its vertical line. -/

private lemma special_chart_pb (a : K.{u}) : IsPullback (vInc a) constMap.{u} (proj a) origin.{u} := by
  apply isPullback_SpecMap_of_isPushout
  have comm : cmap (base a) ≫ cmap (ver a) = cmap (evalRingHom (0 : K.{u})) ≫ cmap Polynomial.C := rfl
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm (fun s => cmap (s.inl.hom.comp (vert a))) ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change s.inl.hom (vert a (ver a p)) = s.inl.hom p
    have hX : s.inl.hom (base a X) = 0 := by
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (X : R.{u})
      simpa using h
    have hker : ver a (p - vert a (ver a p)) = 0 := by simp
    obtain ⟨r, hr⟩ := zero_ver_mul a _ hker
    have h := congrArg s.inl.hom hr
    exact (sub_eq_zero.mp (by simpa [hX] using h)).symm
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (Polynomial.C c : R.{u})
    change s.inl.hom (vert a (Polynomial.C c)) = s.inr.hom c
    change s.inl.hom (base a (Polynomial.C c)) = s.inr.hom ((evalRingHom 0) (Polynomial.C c)) at h
    have he : vert a (Polynomial.C c) = base a (Polynomial.C c) := ring_ext (by simp) (by simp)
    simpa [← he] using h
  · intro s m h₁ h₂
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) (vert a p)

private lemma range_spec_surj {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) (p : PrimeSpectrum A) :
    p ∈ Set.range (smap φ) ↔ RingHom.ker φ ≤ p.asIdeal := by
  change p ∈ Set.range (PrimeSpectrum.comap φ) ↔ _
  rw [range_comap_of_surjective B φ hφ, PrimeSpectrum.mem_zeroLocus]
  rfl

private lemma in_range_of_annihilate {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) {e : A}
    (he : ∀ q, φ q = 0 → e * q = 0) {p : PrimeSpectrum A}
    (hp : e ∉ p.asIdeal) : p ∈ Set.range (smap φ) := by
  rw [range_spec_surj φ hφ]
  intro q hq
  exact (p.isPrime.mem_or_mem (he q hq ▸ p.asIdeal.zero_mem)).resolve_left hp

private instance closed_h (a : K.{u}) : IsClosedImmersion (hInc a) :=
  IsClosedImmersion.spec_of_surjective _ (fun r => ⟨base a r, rfl⟩)
private instance closed_v (a : K.{u}) : IsClosedImmersion (vInc a) :=
  IsClosedImmersion.spec_of_surjective _ (fun r => ⟨vert a r, rfl⟩)

private lemma open_part {A B : Scheme.{u}} (i : A ⟶ B) [IsClosedImmersion i]
    [AlgebraicGeometry.IsReduced B] (U : B.Opens) (hU : (U : Set B) ⊆ Set.range i) :
    IsOpenImmersion ((i ⁻¹ᵁ U).ι ≫ i) := by
  have : AlgebraicGeometry.IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : Surjective (i ∣_ U) := ⟨fun x => by
    obtain ⟨y, hy⟩ := hU x.2
    refine ⟨⟨y, ?_⟩, ?_⟩
    · change i y ∈ U
      rw [hy]
      exact x.2
    · apply U.ι.isOpenEmbedding.injective
      have hh := congrArg (fun g : (i ⁻¹ᵁ U).toScheme ⟶ B => g ⟨y, by
        change i y ∈ U
        rw [hy]
        exact x.2⟩) (morphismRestrict_ι i U)
      exact hh.trans hy⟩
  have := isIso_of_isClosedImmersion_of_surjective (i ∣_ U)
  rw [← morphismRestrict_ι]
  infer_instance

/- Keep the attachment in each chart and remove the other chart's attachment
from its vertical line. The overlap is the disjoint union of the horizontal
line away from zero and the vertical line away from both attachments. -/

private def attach : Bool → K.{u}
  | false => 0
  | true => 1

private abbrev cut (i : Bool) : R.{u} := X - Polynomial.C (1 - attach.{u} i)
private abbrev z : R.{u} := X * (X - 1)

private abbrev chartOpen (i : Bool) : (FullChart (attach.{u} i)).Opens :=
  PrimeSpectrum.basicOpen (vert (attach.{u} i) (cut.{u} i))
private abbrev chart (i : Bool) : Scheme.{u} := (chartOpen.{u} i).toScheme
private abbrev vOpen (i : Bool) : (Line.{u}).Opens := vInc (attach.{u} i) ⁻¹ᵁ chartOpen.{u} i
private abbrev commonV : (Line.{u}).Opens := PrimeSpectrum.basicOpen z
private abbrev commonH : (Line.{u}).Opens := PrimeSpectrum.basicOpen X

private lemma z_vanishes (i : Bool) : (z.{u}).eval (attach.{u} i) = 0 := by
  cases i <;> norm_num [z, attach]

private lemma cut_eval_ne (i : Bool) : (cut.{u} i).eval (attach.{u} i) ≠ 0 := by
  cases i <;> norm_num [attach]

@[simp] private lemma cut_false : cut.{u} false = X - 1 := by norm_num [cut, attach]
@[simp] private lemma cut_true : cut.{u} true = X := by norm_num [cut, attach]

private lemma mem_vOpen (x : Line.{u}) (i : Bool) : x ∈ vOpen.{u} i ↔ cut.{u} i ∉ x.asIdeal := Iff.rfl

private lemma cut_cover (x : Line.{u}) : ∃ i, x ∈ vOpen.{u} i := by
  by_cases hx : (X : R.{u}) ∈ x.asIdeal
  · refine ⟨false, ?_⟩
    rw [mem_vOpen, cut_false]
    intro h
    have := x.asIdeal.sub_mem hx h
    apply x.isPrime.ne_top
    simpa [Ideal.eq_top_iff_one] using this
  · refine ⟨true, ?_⟩
    rw [mem_vOpen, cut_true]
    exact hx

private lemma commonV_iff (x : Line.{u}) : x ∈ commonV.{u} ↔ x ∈ vOpen.{u} false ∧ x ∈ vOpen.{u} true := by
  change z ∉ x.asIdeal ↔ cut.{u} false ∉ x.asIdeal ∧ cut.{u} true ∉ x.asIdeal
  rw [cut_false, cut_true, Ideal.IsPrime.mul_mem_iff_mem_or_mem x.isPrime, not_or, and_comm]

private lemma commonV_le (i : Bool) : commonV.{u} ≤ vOpen.{u} i := by
  intro x hx
  cases i
  · exact ((commonV_iff x).mp hx).1
  · exact ((commonV_iff x).mp hx).2

private lemma h_mem_chart (i : Bool) (x : Line.{u}) : hInc (attach.{u} i) x ∈ chartOpen.{u} i := by
  change Polynomial.C ((cut.{u} i).eval (attach.{u} i)) ∉ x.asIdeal
  exact fun h => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    ((isUnit_iff_ne_zero.mpr (cut_eval_ne i)).map Polynomial.C))

private abbrev toBase (i : Bool) : chart.{u} i ⟶ Line.{u} := (chartOpen.{u} i).ι ≫ proj (attach.{u} i)
private def hBranch (i : Bool) : Line.{u} ⟶ chart.{u} i :=
  IsOpenImmersion.lift (chartOpen.{u} i).ι (hInc (attach.{u} i)) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, h_mem_chart i x⟩, rfl⟩)

private def vBranch (i : Bool) : (vOpen.{u} i).toScheme ⟶ chart.{u} i :=
  vInc (attach.{u} i) ∣_ chartOpen.{u} i

private lemma hBranch_fac (i : Bool) : hBranch.{u} i ≫ (chartOpen.{u} i).ι = hInc (attach.{u} i) :=
  IsOpenImmersion.lift_fac _ _ _

private lemma hBranch_base (i : Bool) : hBranch.{u} i ≫ toBase.{u} i = 𝟙 Line.{u} := by
  rw [toBase, ← Category.assoc, hBranch_fac, ← Spec.map_comp]
  exact Spec.map_id _

private lemma vBranch_fac (i : Bool) :
    vBranch.{u} i ≫ (chartOpen.{u} i).ι = (vOpen.{u} i).ι ≫ vInc (attach.{u} i) :=
  morphismRestrict_ι _ _

private lemma vBranch_pb (i : Bool) :
    IsPullback (vBranch.{u} i) ((vOpen.{u} i).ι ≫ constMap.{u}) (toBase.{u} i) origin.{u} := by
  have h := isPullback_morphismRestrict (vInc (attach.{u} i)) (chartOpen.{u} i)
  exact h.paste_vert (special_chart_pb (attach.{u} i))

private lemma base_on_h (i : Bool) (x : Line.{u}) : toBase.{u} i (hBranch.{u} i x) = x := by
  exact congrArg (fun f : Line.{u} ⟶ Line.{u} => f x) (hBranch_base i)
private lemma base_on_v (i : Bool) (x : (vOpen.{u} i).toScheme) :
    toBase.{u} i (vBranch.{u} i x) = origin.{u} (constMap.{u} ((vOpen.{u} i).ι x)) := by
  exact congrArg (fun f : (vOpen.{u} i).toScheme ⟶ Line.{u} => f x) (vBranch_pb i).w

private abbrev oPt : Point.{u} := IsLocalRing.closedPoint K.{u}
private abbrev zeroPt : Line.{u} := origin.{u} oPt.{u}

private lemma x_mem_zero : (X : R.{u}) ∈ (zeroPt.{u}).asIdeal := by
  change (evalRingHom (0 : K.{u})) X ∈ (oPt.{u}).asIdeal
  simp

private lemma eq_zero_iff (x : Line.{u}) : x = zeroPt.{u} ↔ (X : R.{u}) ∈ x.asIdeal := by
  constructor
  · rintro rfl
    exact x_mem_zero
  · intro hx
    have hr : x ∈ Set.range origin.{u} := (range_spec_surj (evalRingHom (0 : K.{u}))
      (fun c => ⟨Polynomial.C c, eval_C⟩) x).2 (by
      intro p hp
      have hh : X ∣ p := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero p).trans hp)
      obtain ⟨q, rfl⟩ := hh
      exact x.asIdeal.mul_mem_right _ hx)
    obtain ⟨p, rfl⟩ := hr
    congr 1
    exact Subsingleton.elim _ _

private lemma base_on_v_zero (i : Bool) (x : (vOpen.{u} i).toScheme) :
    toBase.{u} i (vBranch.{u} i x) = zeroPt.{u} := by
  rw [base_on_v]
  congr 1
  exact Subsingleton.elim _ _

private lemma hor_point (i : Bool) (x : chart.{u} i) (hx : toBase.{u} i x ≠ zeroPt.{u}) :
    ∃ y : Line.{u}, hBranch.{u} i y = x := by
  let a := attach.{u} i
  let p := (chartOpen.{u} i).ι x
  have hp : base a X ∉ p.asIdeal := by
    exact fun h => hx ((eq_zero_iff _).2 h)
  have hr := in_range_of_annihilate (hor a) (fun r => ⟨base a r, rfl⟩)
    (e := base a X) (fun q hq => ring_ext (by simp [hq]) (by simp)) hp
  obtain ⟨y, hy⟩ := hr
  refine ⟨y, (chartOpen.{u} i).ι.isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun f : Line.{u} ⟶ FullChart a => f y) (hBranch_fac i)).trans hy

private abbrev hOverlap (i : Bool) : (commonH.{u}).toScheme ⟶ chart.{u} i :=
  (commonH.{u}).ι ≫ hBranch.{u} i
private abbrev vOverlap (i : Bool) : (commonV.{u}).toScheme ⟶ chart.{u} i :=
  (Line.{u}).homOfLE (commonV_le.{u} i) ≫ vBranch.{u} i

private instance chartRing_reduced (a : K.{u}) : _root_.IsReduced (chartRing a) :=
  isReduced_of_injective (chartRing a).subtype Subtype.val_injective

private instance hOverlap_open (i : Bool) : IsOpenImmersion (hOverlap.{u} i) := by
  let a := attach.{u} i
  let W : (FullChart a).Opens := PrimeSpectrum.basicOpen (base a X)
  have hh : (W : Set (FullChart a)) ⊆ Set.range (hInc a) := fun p hp =>
    in_range_of_annihilate (hor a) (fun r => ⟨base a r, rfl⟩)
      (fun q hq => ring_ext (by simp [hq]) (by simp)) hp
  have H : IsOpenImmersion ((commonH.{u}).ι ≫ hInc a) := open_part (hInc a) W hh
  have : IsOpenImmersion (hOverlap.{u} i ≫ (chartOpen.{u} i).ι) := by
    simpa only [hOverlap, Category.assoc, hBranch_fac] using H
  exact IsOpenImmersion.of_comp _ (chartOpen.{u} i).ι

private instance vOverlap_open (i : Bool) : IsOpenImmersion (vOverlap.{u} i) := by
  let a := attach.{u} i
  let W : (FullChart a).Opens := PrimeSpectrum.basicOpen (vert a z)
  have hz : z.eval a = 0 := z_vanishes i
  have hh : (W : Set (FullChart a)) ⊆ Set.range (vInc a) := fun p hp =>
    in_range_of_annihilate (ver a) (fun r => ⟨vert a r, rfl⟩)
      (fun q hq => ring_ext (by rw [map_mul, hor_vert, hz, map_zero, zero_mul, map_zero]) (by simp [hq])) hp
  have H : IsOpenImmersion ((commonV.{u}).ι ≫ vInc a) := open_part (vInc a) W hh
  have : IsOpenImmersion (vOverlap.{u} i ≫ (chartOpen.{u} i).ι) := by
    change IsOpenImmersion (((Line.{u}).homOfLE (commonV_le.{u} i) ≫ vBranch.{u} i) ≫ (chartOpen.{u} i).ι)
    rw [Category.assoc, vBranch_fac, ← Category.assoc, Scheme.homOfLE_ι]
    exact H
  exact IsOpenImmersion.of_comp _ (chartOpen.{u} i).ι

private abbrev overlap : Scheme.{u} := (commonH.{u}).toScheme ⨿ (commonV.{u}).toScheme
private abbrev overlapMap (i : Bool) : overlap.{u} ⟶ chart.{u} i := coprod.desc (hOverlap.{u} i) (vOverlap.{u} i)

private lemma overlapH_base (i : Bool) (x : (commonH.{u}).toScheme) :
    toBase.{u} i (hOverlap.{u} i x) ≠ zeroPt.{u} := by
  change toBase.{u} i (hBranch.{u} i ((commonH.{u}).ι x)) ≠ zeroPt.{u}
  rw [base_on_h, ne_eq, eq_zero_iff]
  exact x.2

private lemma overlapV_base (i : Bool) (x : (commonV.{u}).toScheme) :
    toBase.{u} i (vOverlap.{u} i x) = zeroPt.{u} :=
  base_on_v_zero i _

private lemma stalk_iso_of_open_composite {A B C : Scheme.{u}} (ι : A ⟶ B) (g : B ⟶ C)
    [IsOpenImmersion ι] [IsOpenImmersion (ι ≫ g)] (x : A) :
    IsIso (g.stalkMap (ι x)) := by
  have hc : IsIso (g.stalkMap (ι x) ≫ ι.stalkMap x) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact inferInstanceAs (IsIso ((ι ≫ g).stalkMap x))
  exact IsIso.of_isIso_comp_right (g.stalkMap (ι x)) (ι.stalkMap x)

private instance overlapMap_open (i : Bool) : IsOpenImmersion (overlapMap.{u} i) := by
  let e := coprodMk (commonH.{u}).toScheme (commonV.{u}).toScheme
  have he : (overlapMap.{u} i : overlap.{u} → chart.{u} i) ∘ e =
      Sum.elim (hOverlap.{u} i : (commonH.{u}).toScheme → chart.{u} i) (vOverlap.{u} i : (commonV.{u}).toScheme → chart.{u} i) := by
    funext x
    cases x with
    | inl x =>
      change overlapMap.{u} i (coprodMk _ _ (.inl x)) = _
      rw [coprodMk_inl]
      exact congrArg (fun g : (commonH.{u}).toScheme ⟶ chart.{u} i => g x) (coprod.inl_desc _ _)
    | inr x =>
      change overlapMap.{u} i (coprodMk _ _ (.inr x)) = _
      rw [coprodMk_inr]
      exact congrArg (fun g : (commonV.{u}).toScheme ⟶ chart.{u} i => g x) (coprod.inr_desc _ _)
  have hinj : Function.Injective
      (Sum.elim (hOverlap.{u} i : (commonH.{u}).toScheme → chart.{u} i) (vOverlap.{u} i : (commonV.{u}).toScheme → chart.{u} i)) := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl ((hOverlap.{u} i).isOpenEmbedding.injective h)
      | inr y => exact (overlapH_base i x ((congrArg (toBase.{u} i) h).trans (overlapV_base i y))).elim
    | inr x =>
      cases y with
      | inl y => exact (overlapH_base i y ((congrArg (toBase.{u} i) h).symm.trans (overlapV_base i x))).elim
      | inr y => exact congrArg Sum.inr ((vOverlap.{u} i).isOpenEmbedding.injective h)
  have hstalk (x : overlap.{u}) : IsIso ((overlapMap.{u} i).stalkMap x) := by
    obtain ⟨x | x, rfl⟩ := e.surjective x
    · change IsIso ((overlapMap.{u} i).stalkMap (coprodMk _ _ (.inl x)))
      rw [coprodMk_inl]
      let ι : (commonH.{u}).toScheme ⟶ overlap.{u} := coprod.inl
      have : IsOpenImmersion ι := inferInstanceAs (IsOpenImmersion
        (coprod.inl : (commonH.{u}).toScheme ⟶ overlap.{u}))
      have : IsOpenImmersion (ι ≫ overlapMap.{u} i) := by
        rw [show ι ≫ overlapMap.{u} i = hOverlap.{u} i from coprod.inl_desc _ _]
        infer_instance
      exact stalk_iso_of_open_composite ι (overlapMap.{u} i) x
    · change IsIso ((overlapMap.{u} i).stalkMap (coprodMk _ _ (.inr x)))
      rw [coprodMk_inr]
      let ι : (commonV.{u}).toScheme ⟶ overlap.{u} := coprod.inr
      have : IsOpenImmersion ι := inferInstanceAs (IsOpenImmersion
        (coprod.inr : (commonV.{u}).toScheme ⟶ overlap.{u}))
      have : IsOpenImmersion (ι ≫ overlapMap.{u} i) := by
        rw [show ι ≫ overlapMap.{u} i = vOverlap.{u} i from coprod.inr_desc _ _]
        infer_instance
      exact stalk_iso_of_open_composite ι (overlapMap.{u} i) x
  apply IsOpenImmersion.of_isIso_stalkMap
  have h := (hOverlap.{u} i).isOpenEmbedding.sumElim (vOverlap.{u} i).isOpenEmbedding hinj
  rw [← he] at h
  simpa [Function.comp_assoc] using h.comp e.symm.isOpenEmbedding

private abbrev diagram := WidePushoutShape.wideSpan overlap.{u} chart.{u} overlapMap.{u}

private instance diagram_open {i j : WidePushoutShape Bool}
    (f : WidePushoutShape.Hom i j) : IsOpenImmersion ((diagram.{u}).map f) := by
  cases f with
  | id k => change IsOpenImmersion (𝟙 _); infer_instance
  | init b => exact overlapMap_open b

private abbrev Total : Scheme.{u} := widePushout overlap.{u} chart.{u} overlapMap.{u}
private abbrev inc (i : Bool) : chart.{u} i ⟶ Total.{u} := WidePushout.ι overlapMap.{u} i

private instance inc_open (i : Bool) : IsOpenImmersion (inc.{u} i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι diagram.{u} (some i)))

private lemma glue (i j : Bool) : overlapMap.{u} i ≫ inc.{u} i = overlapMap.{u} j ≫ inc.{u} j :=
  (WidePushout.arrow_ι overlapMap.{u} i).trans (WidePushout.arrow_ι overlapMap.{u} j).symm

private lemma cross {i j : Bool} (hij : i ≠ j) (x : chart.{u} i) (y : chart.{u} j)
    (hxy : inc.{u} i x = inc.{u} j y) : ∃ s : overlap.{u}, overlapMap.{u} i s = x ∧ overlapMap.{u} j s = y := by
  obtain ⟨k, f, g, s, hs, ht⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff diagram.{u} (i := some i) (j := some j)).mp hxy
  cases k
  · have hf : f = WidePushoutShape.Hom.init i := Subsingleton.elim _ _
    have hg : g = WidePushoutShape.Hom.init j := Subsingleton.elim _ _
    subst f
    subst g
    exact ⟨s, hs, ht⟩
  · rename_i v
    have hf : v = i := by
      cases (show WidePushoutShape.Hom (some v) (some i) from f)
      rfl
    have hg : v = j := by
      cases (show WidePushoutShape.Hom (some v) (some j) from g)
      rfl
    exact (hij (hf.symm.trans hg)).elim

private lemma chart_cover (x : Total.{u}) : ∃ i y, inc.{u} i y = x := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective diagram.{u} x
  cases i with
  | some i => exact ⟨i, y, hy⟩
  | none =>
    refine ⟨false, overlapMap.{u} false y, ?_⟩
    exact (congrArg (fun f : overlap.{u} ⟶ Total.{u} => f y) (WidePushout.arrow_ι overlapMap.{u} false)).trans hy

private def totalCover : (Total.{u}).OpenCover :=
  Scheme.Cover.mkOfCovers Bool chart.{u} inc.{u} chart_cover inc_open

private abbrev overlapBase : overlap.{u} ⟶ Line.{u} :=
  coprod.desc (commonH.{u}).ι ((commonV.{u}).ι ≫ constMap.{u} ≫ origin.{u})

private lemma overlap_base (i : Bool) : overlapMap.{u} i ≫ toBase.{u} i = overlapBase.{u} := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc, coprod.inl_desc]
    rw [hOverlap, Category.assoc, hBranch_base, Category.comp_id]
  · simp only [overlapMap, overlapBase, coprod.inr_desc, coprod.inr_desc_assoc,
      vOverlap, Category.assoc, (vBranch_pb i).w, Scheme.homOfLE_ι_assoc]

private abbrev toLine : Total.{u} ⟶ Line.{u} := WidePushout.desc overlapBase.{u} toBase.{u} overlap_base

private lemma inc_f (i : Bool) : inc.{u} i ≫ toLine.{u} = toBase.{u} i :=
  WidePushout.ι_desc overlapMap.{u} overlapBase.{u} toBase.{u} overlap_base i

private lemma chart_affine (i : Bool) : IsAffine (chart.{u} i) := by
  exact IsAffine.of_isIso (basicOpenIsoSpecAway (R := .of (chartRing (attach.{u} i))) (vert (attach.{u} i) (cut.{u} i))).hom

private lemma source_compact : CompactSpace Total.{u} := by
  have : Finite (totalCover.{u}).I₀ := inferInstanceAs (Finite Bool)
  have (i : (totalCover.{u}).I₀) : CompactSpace ((totalCover.{u}).X i) := by
    have := chart_affine i
    exact inferInstanceAs (CompactSpace (chart.{u} i))
  exact (totalCover.{u}).compactSpace

private lemma ft : LocallyOfFiniteType toLine.{u} := by
  have (i : (totalCover.{u}).I₀) : IsAffine ((totalCover.{u}).X i) := chart_affine i
  refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType) totalCover.{u} (fun i => ?_)
  change RingHom.FiniteType ((inc.{u} (show Bool from i) ≫ toLine.{u}).appTop.hom)
  rw [inc_f]
  have hp : LocallyOfFiniteType (proj (attach.{u} i)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := cmap (base (attach.{u} i)))).2
      (chart_ft (attach.{u} i))
  have h : LocallyOfFiniteType (toBase.{u} i) := inferInstanceAs
    (LocallyOfFiniteType ((chartOpen.{u} i).ι ≫ proj (attach.{u} i)))
  let j : Bool := i
  have : IsAffine (chart.{u} j) := chart_affine j
  exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (toBase.{u} j) h

private lemma hGlue (i j : Bool) : hOverlap.{u} i ≫ inc.{u} i = hOverlap.{u} j ≫ inc.{u} j := by
  simpa only [coprod.inl_desc_assoc] using
    congrArg (fun g : overlap.{u} ⟶ Total.{u} => coprod.inl ≫ g) (glue i j)

private lemma vGlue (i j : Bool) : vOverlap.{u} i ≫ inc.{u} i = vOverlap.{u} j ≫ inc.{u} j := by
  simpa only [coprod.inr_desc_assoc] using
    congrArg (fun g : overlap.{u} ⟶ Total.{u} => coprod.inr ≫ g) (glue i j)

private lemma overlap_apply_h (i : Bool) (x : (commonH.{u}).toScheme) :
    overlapMap.{u} i (coprodMk _ _ (.inl x)) = hOverlap.{u} i x := by
  rw [coprodMk_inl]
  exact congrArg (fun g : (commonH.{u}).toScheme ⟶ chart.{u} i => g x) (coprod.inl_desc _ _)

private lemma overlap_apply_v (i : Bool) (x : (commonV.{u}).toScheme) :
    overlapMap.{u} i (coprodMk _ _ (.inr x)) = vOverlap.{u} i x := by
  rw [coprodMk_inr]
  exact congrArg (fun g : (commonV.{u}).toScheme ⟶ chart.{u} i => g x) (coprod.inr_desc _ _)

/- The vertical pieces glue along their ordinary intersection in the
vertical line. The pullback square over zero is checked on the two charts. -/

private def vCover : (Line.{u}).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun i => (vOpen.{u} i).toScheme) (fun i => (vOpen.{u} i).ι) (by
    intro x
    obtain ⟨i, hi⟩ := cut_cover x
    exact ⟨i, ⟨x, hi⟩, rfl⟩) (fun i => inferInstance)

private lemma vIntersection :
    IsPullback ((Line.{u}).homOfLE (commonV_le.{u} false)) ((Line.{u}).homOfLE (commonV_le.{u} true))
      (vOpen.{u} false).ι (vOpen.{u} true).ι := by
  apply IsOpenImmersion.isPullback
  · exact (Scheme.homOfLE_ι Line.{u} (commonV_le.{u} true)).trans
      (Scheme.homOfLE_ι Line.{u} (commonV_le.{u} false)).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.opensRange_homOfLE]
    ext x
    change (x.1 ∈ vOpen.{u} false) ↔ x.1 ∈ commonV.{u}
    rw [commonV_iff]
    exact and_iff_left x.2 |>.symm

private lemma vCompatibility (i j : Bool) :
    pullback.fst (vOpen.{u} i).ι (vOpen.{u} j).ι ≫ vBranch.{u} i ≫ inc.{u} i =
      pullback.snd (vOpen.{u} i).ι (vOpen.{u} j).ι ≫ vBranch.{u} j ≫ inc.{u} j := by
  have equalCase (k : Bool) : pullback.fst (vOpen.{u} k).ι (vOpen.{u} k).ι =
      pullback.snd (vOpen.{u} k).ι (vOpen.{u} k).ι :=
    (cancel_mono (vOpen.{u} k).ι).1 pullback.condition
  cases i <;> cases j
  · rw [equalCase false]
  · rw [← cancel_epi vIntersection.isoPullback.hom, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc, ← Category.assoc, ← Category.assoc]
    exact vGlue false true
  · rw [← cancel_epi vIntersection.flip.isoPullback.hom, IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc, ← Category.assoc, ← Category.assoc]
    exact vGlue true false
  · rw [equalCase true]

private def vHom : Line.{u} ⟶ Total.{u} :=
  (vCover.{u}).glueMorphisms (fun i => vBranch.{u} i ≫ inc.{u} i) vCompatibility

private lemma vHom_fac (i : Bool) : (vOpen.{u} i).ι ≫ vHom.{u} = vBranch.{u} i ≫ inc.{u} i :=
  (vCover.{u}).ι_glueMorphisms _ _ i

private lemma vHom_apply (i : Bool) (x : (vOpen.{u} i).toScheme) :
    vHom.{u} ((vOpen.{u} i).ι x) = inc.{u} i (vBranch.{u} i x) :=
  congrArg (fun g : (vOpen.{u} i).toScheme ⟶ Total.{u} => g x) (vHom_fac i)

private instance vBranch_closed (i : Bool) : IsClosedImmersion (vBranch.{u} i) :=
  inferInstanceAs (IsClosedImmersion (vInc (attach.{u} i) ∣_ chartOpen.{u} i))

private lemma vHom_preimage (i : Bool) : vHom.{u} ⁻¹ᵁ (inc.{u} i).opensRange = vOpen.{u} i := by
  ext x
  change vHom.{u} x ∈ Set.range (inc.{u} i) ↔ x ∈ vOpen.{u} i
  constructor
  · rintro ⟨y, hy⟩
    by_contra hx
    obtain ⟨j, hj⟩ := cut_cover x
    have hji : j ≠ i := fun h => hx (h ▸ hj)
    let xj : (vOpen.{u} j).toScheme := ⟨x, hj⟩
    have hxy : inc.{u} j (vBranch.{u} j xj) = inc.{u} i y := (vHom_apply j xj).symm.trans hy.symm
    obtain ⟨s, hs, _⟩ := cross hji _ _ hxy
    obtain ⟨s | s, rfl⟩ := (coprodMk (commonH.{u}).toScheme (commonV.{u}).toScheme).surjective s
    · rw [overlap_apply_h] at hs
      exact overlapH_base j s ((congrArg (toBase.{u} j) hs).trans (base_on_v_zero j xj))
    · rw [overlap_apply_v] at hs
      have he : (Line.{u}).homOfLE (commonV_le.{u} j) s = xj := (vBranch.{u} j).isEmbedding.injective hs
      have hsx : (commonV.{u}).ι s = x := by
        exact (Scheme.homOfLE_apply (commonV_le.{u} j) s).symm.trans (congrArg (vOpen.{u} j).ι he)
      exact hx (commonV_le.{u} i (hsx ▸ s.2))
  · intro hx
    exact ⟨vBranch.{u} i ⟨x, hx⟩, (vHom_apply i ⟨x, hx⟩).symm⟩

private lemma vHom_pb : IsPullback vHom.{u} constMap.{u} toLine.{u} origin.{u} := by
  refine Scheme.isPullback_of_openCover vHom.{u} constMap.{u} toLine.{u} origin.{u} totalCover.{u} (fun k => ?_)
  let i : Bool := k
  have htop : IsPullback (vBranch.{u} i) (vOpen.{u} i).ι (inc.{u} i) vHom.{u} :=
    IsOpenImmersion.isPullback _ _ _ _ (vHom_fac i)
      (by rw [Scheme.Opens.opensRange_ι]; exact vHom_preimage i)
  let e := htop.flip.isoPullback
  change IsPullback (pullback.snd vHom.{u} (inc.{u} i)) (pullback.fst vHom.{u} (inc.{u} i) ≫ constMap.{u}) (inc.{u} i ≫ toLine.{u}) origin.{u}
  rw [inc_f]
  exact (vBranch_pb i).of_iso e (.refl _) (.refl _) (.refl _)
    (by simpa only [Iso.refl_hom, Category.comp_id, e] using htop.flip.isoPullback_hom_snd.symm)
    (by simpa [e, Category.assoc] using congrArg (fun g => g ≫ constMap.{u}) htop.flip.isoPullback_hom_fst.symm)
    (by simp) (by simp)

private lemma origin_factor :
    ∃ g : Point.{u} ⟶ Spec ((Line.{u}).residueField zeroPt.{u}), IsIso g ∧
      g ≫ (Line.{u}).fromSpecResidueField zeroPt.{u} = origin.{u} := by
  let g := Spec.map ((Line.{u}).descResidueField (Scheme.stalkClosedPointTo origin.{u}))
  have hg : g ≫ (Line.{u}).fromSpecResidueField zeroPt.{u} = origin.{u} :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K.{u} Line.{u} origin.{u}
  have hc : IsClosedImmersion origin.{u} := IsClosedImmersion.spec_of_surjective _
    (fun c => ⟨Polynomial.C c, eval_C⟩)
  have : IsClosedImmersion (g ≫ (Line.{u}).fromSpecResidueField zeroPt.{u}) := by rw [hg]; exact hc
  have : IsClosedImmersion g := IsClosedImmersion.of_comp g ((Line.{u}).fromSpecResidueField zeroPt.{u})
  have : Surjective g := ⟨fun x => ⟨oPt.{u}, Subsingleton.elim _ _⟩⟩
  exact ⟨g, isIso_of_isClosedImmersion_of_surjective g, hg⟩

private lemma special_fiber : IsAffine ((toLine.{u}).fiber zeroPt.{u}) ∧ IrreducibleSpace ((toLine.{u}).fiber zeroPt.{u}) := by
  obtain ⟨g, hg, he⟩ := origin_factor
  have hb : IsPullback origin.{u} g (𝟙 Line.{u}) ((Line.{u}).fromSpecResidueField zeroPt.{u}) :=
    IsPullback.of_vert_isIso ⟨by simpa using he.symm⟩
  have pb : IsPullback vHom.{u} (constMap.{u} ≫ g) toLine.{u} ((Line.{u}).fromSpecResidueField zeroPt.{u}) := by
    simpa only [Category.comp_id] using vHom_pb.paste_vert hb
  let e : Line.{u} ≅ (toLine.{u}).fiber zeroPt.{u} := pb.isoPullback
  exact ⟨IsAffine.of_isIso e.inv, (Scheme.homeoOfIso e).irreducibleSpace_iff.mp inferInstance⟩

private lemma f_on_chart (i : Bool) (x : chart.{u} i) : toLine.{u} (inc.{u} i x) = toBase.{u} i x :=
  congrArg (fun g : chart.{u} i ⟶ Line.{u} => g x) (inc_f i)

/- Away from zero the only points are on the shared horizontal branch.
A scheme with exactly one point is affine by its affine open cover. -/

private lemma generic_point (y : Line.{u}) (hy : y ≠ zeroPt.{u}) :
    ∀ x : Total.{u}, toLine.{u} x = y ↔ x = inc.{u} false (hBranch.{u} false y) := by
  intro x
  constructor
  · intro hx
    obtain ⟨i, w, rfl⟩ := chart_cover x
    rw [f_on_chart] at hx
    obtain ⟨s, rfl⟩ := hor_point i w (hx ▸ hy)
    rw [base_on_h] at hx
    subst s
    let v : (commonH.{u}).toScheme := ⟨y, fun h => hy ((eq_zero_iff y).2 h)⟩
    exact congrArg (fun g : (commonH.{u}).toScheme ⟶ Total.{u} => g v) (hGlue i false)
  · rintro rfl
    rw [f_on_chart, base_on_h]

private lemma generic_fiber (y : Line.{u}) (hy : y ≠ zeroPt.{u}) :
    IsAffine ((toLine.{u}).fiber y) ∧ IrreducibleSpace ((toLine.{u}).fiber y) := by
  let q : {x : Total.{u} // toLine.{u} x ∈ ({y} : Set Line.{u})} :=
    ⟨inc.{u} false (hBranch.{u} false y), (generic_point y hy _).2 rfl⟩
  let p := ((toLine.{u}).fiberHomeo y).symm q
  have all_eq (a : (toLine.{u}).fiber y) : a = p := by
    apply ((toLine.{u}).fiberHomeo y).injective
    exact Subtype.ext ((generic_point y hy _).1 (((toLine.{u}).fiberHomeo y a).2)) |>.trans
      (((toLine.{u}).fiberHomeo y).apply_symm_apply q).symm
  constructor
  · let U := ((toLine.{u}).fiber y).affineCover
    let i := U.idx p
    have hi : (U.f i).opensRange = ⊤ := by
      apply top_unique
      intro a _
      obtain ⟨b, hb⟩ := U.covers p
      exact ⟨b, hb.trans (all_eq a).symm⟩
    have := isIso_of_isOpenImmersion_of_opensRange_eq_top (U.f i) hi
    exact IsAffine.of_isIso (asIso (U.f i)).inv
  · apply (irreducibleSpace_def _).2
    change IsIrreducible (Set.univ : Set ((toLine.{u}).fiber y))
    rw [show (Set.univ : Set ((toLine.{u}).fiber y)) = {p} by ext a; simp [all_eq a]]
    exact isIrreducible_singleton

private lemma exclude_vertical (i : Bool) (x : Line.{u}) (y : (commonV.{u}).toScheme) :
    vOverlap.{u} i y ≠ hBranch.{u} i x := by
  let a := attach.{u} i
  have hz : z.eval a = 0 := z_vanishes i
  let c := vert a z
  have hm : c ∈ (hInc a x).asIdeal := by
    change Polynomial.C (z.eval a) ∈ x.asIdeal
    simp [hz]
  intro h
  have hh : vInc a ((commonV.{u}).ι y) = hInc a x := by
    have H := congrArg (fun f : chart.{u} i => (chartOpen.{u} i).ι f) h
    have hv : vOverlap.{u} i ≫ (chartOpen.{u} i).ι = (commonV.{u}).ι ≫ vInc a := by
      rw [vOverlap, Category.assoc, vBranch_fac, ← Category.assoc, Scheme.homOfLE_ι]
    have hval (f g : (commonV.{u}).toScheme ⟶ FullChart a) (h : f = g) : f y = g y :=
      congrArg (fun m => m y) h
    exact (hval _ _ hv).symm.trans (H.trans
      (congrArg (fun f : Line.{u} ⟶ FullChart a => f x) (hBranch_fac i)))
  rw [← hh] at hm
  exact y.2 hm

/- The horizontal sections agree on a dense open of the reduced base.
Their points above zero are distinct in the glued scheme. -/

private lemma nonSeparated : ¬ (Total.{u}).IsSeparated := by
  intro h
  have : IsDominant (commonH.{u}).ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    apply (commonH.{u}).2.dense
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, Polynomial.X_ne_zero⟩
  have he : hBranch.{u} false ≫ inc.{u} false = hBranch.{u} true ≫ inc.{u} true :=
    ext_of_isDominant (commonH.{u}).ι (by simpa only [hOverlap, Category.assoc] using hGlue false true)
  have he' : inc.{u} false (hBranch.{u} false zeroPt.{u}) = inc.{u} true (hBranch.{u} true zeroPt.{u}) :=
    congrArg (fun g : Line.{u} ⟶ Total.{u} => g zeroPt.{u}) he
  obtain ⟨s, hs, _⟩ := cross (by decide : false ≠ true) _ _ he'
  obtain ⟨s | s, rfl⟩ := (coprodMk (commonH.{u}).toScheme (commonV.{u}).toScheme).surjective s
  · rw [overlap_apply_h] at hs
    exact overlapH_base false s ((congrArg (toBase.{u} false) hs).trans (base_on_h false zeroPt.{u}))
  · rw [overlap_apply_v] at hs
    exact exclude_vertical false zeroPt.{u} s hs

private lemma counterexample : ∃ (A B : Scheme.{u}) (g : A ⟶ B),
    IsNoetherian A ∧ IsNoetherian B ∧ IsAffine B ∧ LocallyOfFiniteType g ∧
      QuasiCompact g ∧ (∀ y : B, IsAffine (g.fiber y) ∧ IrreducibleSpace (g.fiber y)) ∧
      ¬ A.IsSeparated := by
  have hft := ft
  have : IsLocallyNoetherian Total.{u} := LocallyOfFiniteType.isLocallyNoetherian toLine.{u}
  have : CompactSpace Total.{u} := source_compact
  have hn : IsNoetherian Total.{u} := ⟨⟩
  refine ⟨Total.{u}, Line.{u}, toLine.{u}, hn, ?_, ?_, hft, ?_, ?_, nonSeparated⟩
  · exact inferInstanceAs (IsNoetherian (Spec (.of R.{u})))
  · exact inferInstanceAs (IsAffine (Spec (.of R.{u})))
  · exact inferInstance
  · intro y
    by_cases he : y = zeroPt.{u}
    · subst y
      exact special_fiber
    · exact generic_fiber y he

end Counterexample504729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504729.main) := by
  intro h
  obtain ⟨X, S, f, hX, hS, hA, hft, hqc, hfib, hn⟩ := Counterexample504729.counterexample
  exact hn (h X S f hX hS hA hft hqc hfib)
