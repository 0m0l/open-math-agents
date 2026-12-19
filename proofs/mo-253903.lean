import OMAStatements.S_mo_253903

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
open scoped AlgebraicGeometry
namespace OMA.Counter253903
noncomputable section

abbrev Core := PowerSeries ℚ
abbrev u : Core := PowerSeries.X
def cut (n : ℕ) : Ideal Core := Ideal.span {u ^ (n+1)}
abbrev Coeff (n : ℕ) := Core ⧸ cut n
abbrev Side (n : ℕ) := PowerSeries (Coeff n)
def truncR (n : ℕ) : Core →+* Coeff n := Ideal.Quotient.mk (cut n)
def constSide (n : ℕ) : Core →+* Side n := PowerSeries.C.comp (truncR n)

def baseRing : Subring (Core × ((n : ℕ) → Side n)) where
  carrier := { b | (∀ n, PowerSeries.constantCoeff (b.2 n) = truncR n b.1) ∧
    ∃ k : ℕ, ∀ n ≥ k, b.2 n = constSide n b.1 }
  zero_mem' := ⟨fun n => by simp, 0, fun n _ => by simp⟩
  one_mem' := ⟨fun n => by simp, 0, fun n _ => by simp⟩
  add_mem' := by
    rintro a b ⟨ha, i, hi⟩ ⟨hb, j, hj⟩
    exact ⟨fun n => by simp [ha, hb], max i j, fun n hn => by
      change a.2 n + b.2 n = constSide n (a.1 + b.1)
      rw [hi n (le_max_left _ _ |>.trans hn), hj n (le_max_right _ _ |>.trans hn), map_add]⟩
  mul_mem' := by
    rintro a b ⟨ha, i, hi⟩ ⟨hb, j, hj⟩
    exact ⟨fun n => by simp [ha, hb], max i j, fun n hn => by
      change a.2 n * b.2 n = constSide n (a.1 * b.1)
      rw [hi n (le_max_left _ _ |>.trans hn), hj n (le_max_right _ _ |>.trans hn), map_mul]⟩
  neg_mem' := by
    rintro a ⟨ha, i, hi⟩
    exact ⟨fun n => by simp [ha], i, fun n hn => by
      change -(a.2 n) = constSide n (-a.1)
      rw [hi n hn, map_neg]⟩

abbrev R := ↥baseRing
def pi0 : R →+* Core := (RingHom.fst _ _).comp baseRing.subtype
def pin (n : ℕ) : R →+* Side n := (Pi.evalRingHom _ n).comp ((RingHom.snd _ _).comp baseRing.subtype)
def diag (z : Core) : R := ⟨(z, fun n => constSide n z), fun n => by simp [constSide], 0, fun _ _ => rfl⟩
abbrev a : R := diag u

lemma pin_const (b : R) (n : ℕ) : PowerSeries.constantCoeff (pin n b) = truncR n (pi0 b) := b.2.1 n

def branch (n : ℕ) : R := ⟨(0, fun i => if i = n then PowerSeries.X else 0), by
  constructor
  · intro i
    change PowerSeries.constantCoeff (if i = n then PowerSeries.X else 0) = truncR i 0
    split_ifs <;> simp
  · refine ⟨n+1, fun i hi => ?_⟩
    simp [show i ≠ n by omega]⟩

lemma branch_at (n : ℕ) : pin n (branch n) = PowerSeries.X := by
  change (if n = n then _ else _) = _
  simp

lemma branch_of_ne {n i : ℕ} (hi : i ≠ n) : pin i (branch n) = 0 := by
  change (if i = n then _ else _) = _
  simp [hi]

lemma baseRing_ext (b c : R) (h0 : pi0 b = pi0 c) (hn : ∀ n, pin n b = pin n c) : b = c :=
  Subtype.ext (Prod.ext h0 (funext hn))

lemma pin_x_pow (n : ℕ) : (pin n a) ^ (n+1) = 0 := by
  change constSide n u ^ (n+1) = 0
  rw [← map_pow]
  change PowerSeries.C (truncR n (u ^ (n+1))) = 0
  rw [show truncR n (u ^ (n+1)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]

lemma base_torsion (b : R) (h : pi0 b = 0) : ∃ k : ℕ, a^k * b = 0 := by
  obtain ⟨k, hk⟩ := b.2.2
  refine ⟨k, baseRing_ext _ _ ?_ (fun n => ?_)⟩
  · simp only [map_mul, map_pow, h, mul_zero, map_zero]
  · rw [map_mul, map_pow, map_zero]
    by_cases hh : k ≤ n
    · have he : pin n b = constSide n (pi0 b) := hk n hh
      rw [he, h, map_zero, mul_zero]
    · have hz : (pin n a) ^ k = 0 := by
        obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k by omega)
        rw [hl, pow_add, pin_x_pow, zero_mul]
      rw [hz, zero_mul]

lemma branch_torsion (n : ℕ) (b : R) (h : pin n b = 0) : branch n * b = 0 := by
  refine baseRing_ext _ _ ?_ (fun i => ?_)
  · simp only [map_mul, show pi0 (branch n) = 0 from rfl, zero_mul, map_zero]
  · rw [map_mul, map_zero]
    by_cases hi : i = n
    · subst i; rw [h, mul_zero]
    · rw [branch_of_ne hi, zero_mul]

lemma pi0_surj : Function.Surjective pi0 := fun b => ⟨diag b, rfl⟩

lemma pin_surj (n : ℕ) : Function.Surjective (pin n) := by
  intro b
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (PowerSeries.constantCoeff b : Coeff n)
  refine ⟨⟨(c, fun i => if h : i = n then h.symm ▸ b else constSide i c), ?_, n+1, ?_⟩, ?_⟩
  · intro i
    change PowerSeries.constantCoeff (if h : i = n then h.symm ▸ b else constSide i c) = truncR i c
    split_ifs with h
    · subst i; exact hc.symm
    · simp [constSide]
  · intro i hi
    change (if h : i = n then h.symm ▸ b else constSide i c) = constSide i c
    simp [show i ≠ n by omega]
  · change (if h : n = n then h.symm ▸ b else constSide n c) = b
    simp

lemma unit_of_pi0 (b : R) (h : IsUnit (pi0 b)) : IsUnit b := by
  classical
  have H (n : ℕ) : IsUnit (pin n b) := PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    rw [pin_const]; exact h.map _
  obtain ⟨k, hk⟩ := b.2.2
  obtain ⟨v, hv⟩ := h
  choose w hw using H
  let c : R := ⟨((↑(v⁻¹) : Core), fun n => ↑((w n)⁻¹)), by
    constructor
    · intro n
      change PowerSeries.constantCoeff (↑((w n)⁻¹)) = truncR n (↑(v⁻¹))
      have he : Units.map (PowerSeries.constantCoeff (R := Coeff n)).toMonoidHom (w n) =
          Units.map (truncR n).toMonoidHom v := by
        apply Units.ext
        change PowerSeries.constantCoeff (↑(w n)) = truncR n (↑v)
        rw [hw, hv, pin_const]
      exact congrArg Units.val (congrArg Inv.inv he)
    · refine ⟨k, fun n hn => ?_⟩
      change ↑((w n)⁻¹) = constSide n (↑(v⁻¹))
      have he : w n = Units.map (constSide n).toMonoidHom v := by
        apply Units.ext
        change (↑(w n) : Side n) = constSide n (↑v)
        rw [hw, hv]
        exact hk n hn
      exact congrArg Units.val (congrArg Inv.inv he)⟩
  have e : b * c = 1 := by
    apply baseRing_ext
    · rw [map_mul, map_one, ← hv]
      exact v.mul_inv
    · intro n
      rw [map_mul, map_one, ← hw n]
      exact (w n).mul_inv
  exact ⟨⟨b,c,e,(mul_comm _ _).trans e⟩,rfl⟩

lemma two_unit : IsUnit (2 : R) := by
  apply unit_of_pi0
  rw [map_ofNat, PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
  norm_num

abbrev RR := CommRingCat.of R
abbrev A := Spec RR

def closedPoint : A := PrimeSpectrum.comap (PowerSeries.constantCoeff.comp pi0) ⟨⊥, Ideal.isPrime_bot⟩

lemma basisPick {T : Type} [TopologicalSpace T] {B : Set (Opens T)}
    (h : Opens.IsBasis B) (V : Opens T) {x : T} (hx : x ∈ V) : ∃ U ∈ B, x ∈ U ∧ U ≤ V := by
  obtain ⟨_,⟨U,hU,rfl⟩,hm,hle⟩ := h.exists_subset_of_mem_open hx V.isOpen
  exact ⟨U,hU,hm,hle⟩

lemma force_top (V : A.Opens) (hx : closedPoint ∈ V) : V = ⊤ := by
  obtain ⟨_,⟨b,rfl⟩,hm,hle⟩ := basisPick PrimeSpectrum.isBasis_basic_opens V hx
  have hu : PowerSeries.constantCoeff (pi0 b) ≠ 0 := hm
  have hb := unit_of_pi0 b (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu))
  apply top_le_iff.mp
  intro p _
  apply hle
  intro hmem
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hb)

lemma image_top {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] :
    f ''ᵁ (⊤ : X.Opens) = f.opensRange := by
  ext x; simp [Scheme.Hom.opensRange]

abbrev locHom {S T : Type} [CommRing S] [CommRing T] (p : S →+* T) (b : S) :=
  (algebraMap T (Localization.Away (p b))).comp p

lemma loc_spec_comp {S T : Type} [CommRing S] [CommRing T] (p : S →+* T) (b : S) :
    Spec.map (CommRingCat.ofHom (locHom p b)) =
      Spec.map (CommRingCat.ofHom (IsLocalization.Away.map (Localization.Away b) (Localization.Away (p b)) p b)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away b))) := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  simp [IsLocalization.Away.map]

lemma loc_spec_range {S T : Type} [CommRing S] [CommRing T] (p : S →+* T) (b : S)
    (hs : Function.Surjective p) (hi : ∀ r, p r = 0 → ∃ k : ℕ, b^k*r=0) :
    ∃ _inst : IsOpenImmersion (Spec.map (CommRingCat.ofHom (locHom p b))),
      (Spec.map (CommRingCat.ofHom (locHom p b))).opensRange = PrimeSpectrum.basicOpen b := by
  let P := Localization.Away b
  let Q := Localization.Away (p b)
  let m := CommRingCat.ofHom (IsLocalization.Away.map P Q p b)
  have hm : IsIso m := by
    apply (ConcreteCategory.isIso_iff_bijective m).mpr
    refine ⟨(IsLocalization.Away.map_injective_iff (Q := Q) p b).mpr hi,
      (IsLocalization.Away.map_surjective_iff P Q p b).mpr ?_⟩
    intro z
    obtain ⟨c,hc⟩ := hs z
    exact ⟨c,0,by simpa using hc⟩
  rw [loc_spec_comp]
  refine ⟨inferInstanceAs (IsOpenImmersion (Spec.map m ≫ Spec.map (CommRingCat.ofHom (algebraMap S P)))), ?_⟩
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_of_isIso, image_top]
  exact SetLike.coe_injective (PrimeSpectrum.localization_away_comap_range P b)

abbrev T (i : Option ℕ) : CommRingCat := match i with
  | none => CommRingCat.of (Localization.Away u)
  | some n => CommRingCat.of (Localization.Away (pin n (branch n)))

abbrev factor (i : Option ℕ) : R := i.elim a branch

def rightMap (i : Option ℕ) : RR ⟶ T i := match i with
  | none => CommRingCat.ofHom (locHom pi0 a)
  | some n => CommRingCat.ofHom (locHom (pin n) (branch n))

lemma rightOpenRange (i : Option ℕ) : ∃ _inst : IsOpenImmersion (Spec.map (rightMap i)),
      (Spec.map (rightMap i)).opensRange = PrimeSpectrum.basicOpen (factor i) := by
  cases i with
  | none => exact loc_spec_range pi0 a pi0_surj base_torsion
  | some n => exact loc_spec_range (pin n) (branch n) (pin_surj n) (fun b h => ⟨1, by simpa using branch_torsion n b h⟩)

instance rightOpen (i : Option ℕ) : IsOpenImmersion (Spec.map (rightMap i)) := (rightOpenRange i).choose
lemma rightRange (i : Option ℕ) : (Spec.map (rightMap i)).opensRange = PrimeSpectrum.basicOpen (factor i) := (rightOpenRange i).choose_spec

abbrev negU : Core →+* Core := PowerSeries.evalNegHom
lemma neg_sq : negU.comp negU = RingHom.id Core := by
  ext1 f
  change (PowerSeries.rescale (-1)) ((PowerSeries.rescale (-1)) f) = f
  rw [PowerSeries.rescale_rescale]
  simp

abbrev CLoc := Localization.Away u
abbrev coreMap : Core →+* CLoc := algebraMap Core CLoc

def twist : CLoc →+* CLoc := IsLocalization.Away.lift u (g := coreMap.comp negU) (by
  change IsUnit (coreMap (negU u))
  rw [PowerSeries.evalNegHom_X, map_neg]
  exact (IsLocalization.Away.algebraMap_isUnit u (S := CLoc)).neg)

lemma twist_app (b : Core) : twist (coreMap b) = coreMap (negU b) := IsLocalization.Away.lift_eq _ _ _

lemma twist_sq : twist.comp twist = RingHom.id CLoc := by
  apply IsLocalization.ringHom_ext (Submonoid.powers u)
  ext1 b
  change twist (twist (coreMap b)) = coreMap b
  rw [twist_app, twist_app]
  exact congrArg coreMap (DFunLike.congr_fun neg_sq b)

instance twistIso : IsIso (CommRingCat.ofHom twist) := by
  refine ⟨⟨CommRingCat.ofHom twist, ?_, ?_⟩⟩ <;> exact CommRingCat.hom_ext twist_sq

def leftMap : (i : Option ℕ) → RR ⟶ T i
  | none => rightMap none ≫ CommRingCat.ofHom twist
  | some n => rightMap (some n)

instance leftOpen (i : Option ℕ) : IsOpenImmersion (Spec.map (leftMap i)) := by
  cases i with
  | none => rw [leftMap, Spec.map_comp]; infer_instance
  | some n => exact rightOpen (some n)

lemma eqRanges {A X : Scheme} (f g : A ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    f.opensRange = g.opensRange := SetLike.coe_injective (congrArg (fun s : A ⟶ X => Set.range s) h)

lemma leftRange (i : Option ℕ) : (Spec.map (leftMap i)).opensRange = PrimeSpectrum.basicOpen (factor i) := by
  cases i with
  | none =>
    rw [eqRanges _ _ (show Spec.map (leftMap none) = Spec.map (CommRingCat.ofHom twist) ≫ Spec.map (rightMap none) from Spec.map_comp _ _),
      Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_of_isIso, image_top, rightRange]
  | some n => exact rightRange (some n)

lemma factor_disjoint : Pairwise (fun i j => Disjoint (PrimeSpectrum.basicOpen (factor i)) (PrimeSpectrum.basicOpen (factor j))) := by
  intro i j hij
  rw [disjoint_iff, ← PrimeSpectrum.basicOpen_mul, PrimeSpectrum.basicOpen_eq_bot_iff]
  have hmix (n : ℕ) : IsNilpotent (a * branch n) := by
    obtain ⟨k,hk⟩ := base_torsion (branch n) rfl
    refine ⟨k+1, ?_⟩
    calc
      _ = (a^k * branch n) * (a * branch n^k) := by rw [mul_pow, pow_succ a, pow_succ (branch n)]; ac_rfl
      _ = 0 := by rw [hk, zero_mul]
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some n => exact hmix n
  | some n =>
    cases j with
    | none => simpa only [factor, Option.elim, mul_comm] using hmix n
    | some m =>
      refine ⟨1, ?_⟩
      rw [pow_one]
      exact branch_torsion n _ (branch_of_ne (fun h => hij (congrArg some h)))

lemma right_neg : leftMap none a = rightMap none (-a) := by
  change twist (coreMap u) = coreMap (-u)
  rw [twist_app, PowerSeries.evalNegHom_X]

lemma side_nonzero (n : ℕ) : (rightMap (some n) a)^n ≠ 0 := by
  intro h
  change ((algebraMap (Side n) (Localization.Away (pin n (branch n)))) (pin n a))^n = 0 at h
  rw [← map_pow, ← map_zero (algebraMap (Side n) (Localization.Away (pin n (branch n))))] at h
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq (pin n (branch n)) h
  rw [branch_at] at hk
  have h1 : (pin n a)^n = 0 := PowerSeries.X_pow_mul_injective hk
  have h2 := congrArg (PowerSeries.constantCoeff (R := Coeff n)) h1
  rw [map_pow, pin_const, ← map_pow, map_zero] at h2
  have hdiv : u ^ (n+1) ∣ u^n := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_self n)
  simp at h0

abbrev shape (I : Type) : MultispanShape := ⟨I, Bool, fun _ => false, fun _ => true⟩

instance walkingThin (I : Type) : Quiver.IsThin (WalkingMultispan (shape I)) := by
  intro i j
  constructor
  intro f g
  change WalkingMultispan.Hom _ _ at f g
  cases f <;> cases g <;> rfl

section
variable {I : Type} {A₁ B₁ : Scheme.{0}} {W : I → Scheme.{0}}
variable (l : ∀ i, W i ⟶ A₁) (r : ∀ i, W i ⟶ B₁)
variable [∀ i, IsOpenImmersion (l i)] [∀ i, IsOpenImmersion (r i)]

abbrev glueIndex : MultispanIndex (shape I) Scheme := ⟨W, fun b => if b then B₁ else A₁, l, r⟩
abbrev glueDiagram := (glueIndex l r).multispan

instance glueMapOpen {a b} (m : a ⟶ b) : IsOpenImmersion ((glueDiagram l r).map m) := by
  change WalkingMultispan.Hom _ _ at m
  cases m with
  | id => exact inferInstanceAs (IsOpenImmersion (𝟙 _))
  | fst i => exact inferInstanceAs (IsOpenImmersion (l i))
  | snd i => exact inferInstanceAs (IsOpenImmersion (r i))

lemma range_eq_idx {X : Scheme} (f : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (h : Pairwise (fun i j => Disjoint (f i).opensRange (f j).opensRange))
    {i j} {x : W i} {y : W j} (e : f i x = f j y) : i = j := by
  by_contra hn
  have hd := (disjoint_iff_inf_le.mp (h hn)) (show f i x ∈ (f i).opensRange ⊓ (f j).opensRange from
    ⟨⟨x,rfl⟩,⟨y,e.symm⟩⟩)
  exact hd

lemma glueDirected
    (hl : Pairwise (fun i j => Disjoint (l i).opensRange (l j).opensRange))
    (hr : Pairwise (fun i j => Disjoint (r i).opensRange (r j).opensRange)) :
    ((glueDiagram l r) ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj xi xj h
  change WalkingMultispan.Hom _ _ at fi fj
  cases fi with
  | id => exact ⟨_, fj, 𝟙 _, xj, h.symm, rfl⟩
  | fst a =>
    cases fj with
    | id => exact ⟨_, 𝟙 _, WalkingMultispan.Hom.fst a, xi, rfl, h⟩
    | fst b =>
      have hab : a = b := range_eq_idx l hl h
      subst b
      have hh : xi = xj := (l a).isOpenEmbedding.injective h
      exact ⟨_, 𝟙 _, 𝟙 _, xi, rfl, hh⟩
  | snd a =>
    cases fj with
    | id => exact ⟨_, 𝟙 _, WalkingMultispan.Hom.snd a, xi, rfl, h⟩
    | snd b =>
      have hab : a = b := range_eq_idx r hr h
      subst b
      have hh : xi = xj := (r a).isOpenEmbedding.injective h
      exact ⟨_, 𝟙 _, 𝟙 _, xi, rfl, hh⟩

lemma glue_exists
    (hl : Pairwise (fun i j => Disjoint (l i).opensRange (l j).opensRange))
    (hr : Pairwise (fun i j => Disjoint (r i).opensRange (r j).opensRange)) :
    ∃ (X : Scheme) (f : A₁ ⟶ X) (g : B₁ ⟶ X), IsOpenImmersion f ∧ IsOpenImmersion g ∧
      ∀ i, l i ≫ f = r i ≫ g := by
  have := glueDirected l r hl hr
  let D := glueDiagram l r
  refine ⟨colimit D, colimit.ι D (.right false), colimit.ι D (.right true), ?_, ?_, ?_⟩
  · change IsOpenImmersion (colimit.ι D (.right false)); infer_instance
  · change IsOpenImmersion (colimit.ι D (.right true)); infer_instance
  · intro i
    exact (colimit.w D (WalkingMultispan.Hom.fst i)).trans (colimit.w D (WalkingMultispan.Hom.snd i)).symm
end

abbrev unitMod (X : Scheme) : X.Modules := SheafOfModules.unit X.ringCatSheaf
abbrev rs {X : Scheme} {U V : X.Opens} (h : U ≤ V) := X.presheaf.map (homOfLE h).op
abbrev ms {X : Scheme} (M : X.Modules) {U V : X.Opens} (h : U ≤ V) := M.presheaf.map (homOfLE h).op

lemma unitQ (X : Scheme.{0}) : (unitMod X).IsQuasicoherent := by
  let e : SheafOfModules.free (R := X.ringCatSheaf) (PUnit.{1}) ≅ unitMod X := by
    change (∐ fun _ : PUnit.{1} => unitMod X) ≅ unitMod X
    let c := Cofan.mk (unitMod X) (fun _ : PUnit.{1} => 𝟙 (unitMod X))
    let hc : IsColimit c := Cofan.IsColimit.mk _ (fun s => s.inj PUnit.unit)
      (by intro s i; cases i; simp [c]) (by intro s m hm; simpa [c] using hm PUnit.unit)
    exact (colimit.isColimit _).coconePointUniqueUpToIso hc
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e inferInstance

lemma ms_comp {X : Scheme} (M : X.Modules) {U V W : X.Opens} (h : U ≤ V) (k : V ≤ W)
    (s : Γ(M,W)) : ms M h (ms M k s) = ms M (h.trans k) s :=
  ConcreteCategory.congr_hom ((M.presheaf.map_comp (homOfLE k).op (homOfLE h).op).symm) s

lemma ms_app {X : Scheme} {M N : X.Modules} (α : M ⟶ N) {U V : X.Opens} (h : U ≤ V) (s : Γ(M,V)) :
   ms N h (α.app V s) = α.app U (ms M h s) :=
  ConcreteCategory.congr_hom (α.mapPresheaf.naturality (homOfLE h).op).symm s

lemma lift_smaller {X : Scheme} {N : X.Modules} {U K : X.Opens} (h : K ≤ U)
    (α : unitMod X ⟶ N) (t : Γ(N, ⊤)) (s : Γ(X,U))
    (ht : ms N le_top t = α.app U s) : ms N le_top t = α.app K (rs h s) := by
  calc
    ms N le_top t = ms N h (ms N le_top t) := (ms_comp ..).symm
    _ = ms N h (α.app U s) := congrArg (fun y : Γ(N,U) => ms N h y) ht
    _ = _ := ms_app α h (show Γ(unitMod X,U) from s)

lemma mono_on_sub {X : Scheme.{0}} {M N : X.Modules} (α : M ⟶ N) {U V : X.Opens} (h : V ≤ U)
    [Mono ((Scheme.Modules.restrictFunctor U.ι).map α)] : Function.Injective (α.app V) := by
  let W : U.toScheme.Opens := U.ι ⁻¹ᵁ V
  have hW : U.ι ''ᵁ W = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x,h hx⟩,hx,rfl⟩
  let β := (Scheme.Modules.restrictFunctor U.ι).map α
  let F := Scheme.Modules.toPresheaf U.toScheme
  let G : TopCat.Presheaf Ab U.toScheme ⥤ Ab := (evaluation _ _).obj (op W)
  have hmono₁ : Mono (F.map β) := preserves_mono_of_preservesLimit (Scheme.Modules.toPresheaf U.toScheme) β
  have hmono : Mono (G.map (F.map β)) := preserves_mono_of_preservesLimit ((evaluation _ _).obj (op W)) (F.map β)
  have hinj : Function.Injective (α.app (U.ι ''ᵁ W)) := (AddCommGrpCat.mono_iff_injective _).mp hmono
  rwa [hW] at hinj

lemma restrict_eq_zero {R : CommRingCat} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (x : R) (t : Γ(N, ⊤))
    (h : N.presheaf.map (PrimeSpectrum.basicOpen x).leTop.op t = 0) :
    ∃ k : ℕ, ((Scheme.ΓSpecIso R).inv x)^k • t = 0 := by
  have hi : IsLocalizing (modulesSpecToSheaf.obj N) := (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  have hil := hi x
  let F := (modulesSpecToSheaf.obj N).obj
  have ht : (F.map (PrimeSpectrum.basicOpen x).leTop.op).hom t = 0 := h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers x) _).mp ht
  exact ⟨k, by rw [← map_pow]; exact hk⟩

def toRange {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] : Γ(Y, f.opensRange) ⟶ Γ(X, ⊤) :=
  f.appLE _ ⊤ (fun x _ => ⟨x, rfl⟩)

lemma appTopAsLE {X Y : Scheme} (f : X ⟶ Y) : f.appTop = f.appLE ⊤ ⊤ (by simp) := f.app_eq_appLE

lemma toRange_appIso {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] :
    toRange f = rs (image_top f).le ≫ (f.appIso ⊤).hom := by
  rw [f.appIso_hom']
  exact (f.map_appLE _ _).symm

instance toRangeIso {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] : IsIso (toRange f) := by
  rw [toRange_appIso]
  have h : IsIso (homOfLE (image_top f).le).op := by
    have he : (homOfLE (image_top f).le) = eqToHom (image_top f) := Subsingleton.elim _ _
    rw [he]; infer_instance
  infer_instance

lemma rng_le {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g] :
    (f ≫ g).opensRange ≤ g.opensRange := by
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,rfl⟩

lemma appLE_congr' {A X : Scheme} {f g : A ⟶ X} (h : f = g) (V : X.Opens)
    (hf : (⊤ : A.Opens) ≤ f ⁻¹ᵁ V) (hg : (⊤ : A.Opens) ≤ g ⁻¹ᵁ V) :
    f.appLE V ⊤ hf = g.appLE V ⊤ hg := by subst g; rfl

lemma toRangeComp {A B X : Scheme} (f : A ⟶ B) (g : B ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
    (m : A ⟶ X) [IsOpenImmersion m] (hm : m = f ≫ g)
    (h : m.opensRange ≤ g.opensRange) : rs h ≫ toRange m = toRange g ≫ f.appTop := by
  rw [appTopAsLE]
  calc
    _ = m.appLE g.opensRange ⊤ (fun x _ => h ⟨x,rfl⟩) := m.map_appLE _ _
    _ = (f ≫ g).appLE g.opensRange ⊤ (fun x _ => ⟨f x,rfl⟩) := appLE_congr' hm _ _ _
    _ = _ := (f.appLE_comp_appLE g _ _ _ _ _).symm

abbrev chartValue {R : CommRingCat} {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (x : R) : Γ(X,f.opensRange) :=
  inv (toRange f) ((Scheme.ΓSpecIso R).inv x)

lemma chartTo {R : CommRingCat} {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (x : R) :
    toRange f (chartValue f x) = (Scheme.ΓSpecIso R).inv x := by
  rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]

lemma pull_chart {R S : CommRingCat} {X : Scheme} (f : Spec R ⟶ X) [IsOpenImmersion f] (p : R ⟶ S) (x : R) :
    (Spec.map p).appTop (toRange f (chartValue f x)) = (Scheme.ΓSpecIso S).inv (p x) := by
  rw [chartTo, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

lemma restrictRing {A B W X : Scheme} (f : A ⟶ X) (g : B ⟶ X) (l : W ⟶ A) (r : W ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion l] [IsOpenImmersion r] (h : l ≫ f = r ≫ g)
    (hA : (r ≫ g).opensRange ≤ f.opensRange)
    (s : Γ(X, f.opensRange)) (t : Γ(X, g.opensRange))
    (he : l.appTop (toRange f s) = r.appTop (toRange g t)) :
    rs hA s = rs (rng_le r g) t := by
  apply (ConcreteCategory.bijective_of_isIso (toRange (r ≫ g))).1
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, toRangeComp l f _ h.symm hA,
    toRangeComp r g _ rfl _, CommRingCat.comp_apply, CommRingCat.comp_apply]
  exact he

lemma affineKillAux {R : CommRingCat} {X : Scheme} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (N : X.Modules) [N.IsQuasicoherent] (x : R)
    (t : Γ(N,g ''ᵁ (⊤ : (Spec R).Opens))) (z : Γ(X,g ''ᵁ (⊤ : (Spec R).Opens)))
    (hz : (g.appIso ⊤).hom z = (Scheme.ΓSpecIso R).inv x)
    (ht : ms N (g.image_mono (show PrimeSpectrum.basicOpen x ≤ ⊤ from le_top)) t = 0) :
    ∃ k : ℕ, z^k • t = 0 := by
  have hres : (N.restrict g).presheaf.map (PrimeSpectrum.basicOpen x).leTop.op t = 0 := ht
  obtain ⟨k, hk⟩ := restrict_eq_zero (N.restrict g) x t hres
  refine ⟨k, ?_⟩
  rw [← hz, ← map_pow] at hk
  change (g.appIso ⊤).inv ((g.appIso ⊤).hom (z ^ k)) • t = 0 at hk
  have e : (g.appIso ⊤).inv ((g.appIso ⊤).hom (z ^ k)) = z ^ k := by
    rw [← CommRingCat.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rwa [e] at hk

lemma affineKillAux' {R : CommRingCat} {X : Scheme} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (N : X.Modules) [N.IsQuasicoherent] (x : R)
    (V K : X.Opens) (hV : g ''ᵁ (⊤ : (Spec R).Opens) = V)
    (hK : g ''ᵁ PrimeSpectrum.basicOpen x = K)
    (hKV : K ≤ V) (t : Γ(N,V)) (z : Γ(X,V))
    (hz : (g.appIso ⊤).hom (rs hV.le z) = (Scheme.ΓSpecIso R).inv x)
    (ht : ms N hKV t = 0) : ∃ k : ℕ, z^k • t = 0 := by
  subst V
  subst K
  apply affineKillAux g N x t z _ ht
  let O := g ''ᵁ (⊤ : (Spec R).Opens)
  have eqId : homOfLE (le_refl O) = 𝟙 O := Subsingleton.elim _ _
  have ee : rs (le_refl O) = 𝟙 (Γ(X,O)) := by
    change X.presheaf.map (homOfLE (le_refl O)).op = 𝟙 (X.presheaf.obj (op O))
    rw [eqId, op_id]
    exact X.presheaf.map_id _
  have hh : rs (le_refl O) z = z := by rw [ee, ConcreteCategory.id_apply]
  exact (congrArg (fun v : Γ(X,O) => (g.appIso ⊤).hom v) hh).symm.trans hz

lemma affineKill {R : CommRingCat} {X : Scheme} (g : Spec R ⟶ X) [IsOpenImmersion g]
    (N : X.Modules) [N.IsQuasicoherent] (x : R) {K : X.Opens}
    (hK : g ''ᵁ PrimeSpectrum.basicOpen x = K)
    (hKV : K ≤ g.opensRange) (t : Γ(N,g.opensRange))
    (ht : ms N hKV t = 0) : ∃ k : ℕ, (chartValue g x)^k • t = 0 := by
  refine affineKillAux' g N x _ _ (image_top g) hK hKV t _ ?_ ht
  rw [← CommRingCat.comp_apply, ← toRange_appIso, chartTo]

lemma kill_rest {X : Scheme} {N : X.Modules} {V K : X.Opens} (hv : K ≤ V)
    (α : unitMod X ⟶ N) (t : Γ(N,⊤)) (q : Γ(X,V)) (s : Γ(X,K))
    (ht : ms N le_top t = α.app K s) :
    ms N hv (ms N le_top t - α.app V q) = α.app K (s - rs hv q) := by
  rw [map_sub, ms_comp, ms_app α hv (show Γ(unitMod X,V) from q), ht]
  exact (map_sub (ConcreteCategory.hom (α.app K)) (show Γ(unitMod X,K) from s) (rs hv q)).symm

lemma get_ring_zero {X : Scheme.{0}} {N : X.Modules} {U V K : X.Opens} (hu : K ≤ U) (hv : K ≤ V)
    (α : unitMod X ⟶ N) [Mono ((Scheme.Modules.restrictFunctor U.ι).map α)]
    (t : Γ(N,⊤)) (z q : Γ(X,V)) (k : ℕ)
    (ht : ms N le_top t = α.app K (rs hv z))
    (hk : z^k • (ms N le_top t - α.app V q) = 0) :
    (rs hv z)^k * (rs hv z - rs hv q) = 0 := by
  have e := kill_rest hv α t q (rs hv z) ht
  have hkill := congrArg (fun w : Γ(N,V) => ms N hv w) hk
  rw [Scheme.Modules.map_smul, e, map_zero, map_pow] at hkill
  apply mono_on_sub α hu
  calc
    α.app K ((rs hv z)^k * (rs hv z - rs hv q)) = (rs hv z)^k • α.app K (rs hv z - rs hv q) :=
      Scheme.Modules.Hom.app_smul α _ (show Γ(unitMod X,K) from rs hv z - rs hv q)
    _ = 0 := hkill
    _ = α.app K 0 := (map_zero _).symm

end
end OMA.Counter253903

open OMA.Counter253903

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253903.main) := by
  classical
  intro h
  let l (i : Option ℕ) := Spec.map (leftMap i)
  let r (i : Option ℕ) := Spec.map (rightMap i)
  have hl' : Pairwise (fun i j => Disjoint (l i).opensRange (l j).opensRange) := by
    intro i j hij
    change Disjoint (Spec.map (leftMap i)).opensRange (Spec.map (leftMap j)).opensRange
    rw [leftRange, leftRange]
    exact factor_disjoint hij
  have hr' : Pairwise (fun i j => Disjoint (r i).opensRange (r j).opensRange) := by
    intro i j hij
    change Disjoint (Spec.map (rightMap i)).opensRange (Spec.map (rightMap j)).opensRange
    rw [rightRange, rightRange]
    exact factor_disjoint hij
  obtain ⟨X,f,g,hf,hg,hgl⟩ := glue_exists l r hl' hr'
  obtain ⟨B,hB,hl⟩ := h X
  obtain ⟨U,hU,hp,hle⟩ := basisPick hB f.opensRange (x := f closedPoint) ⟨closedPoint,rfl⟩
  have he : f ⁻¹ᵁ U = ⊤ := force_top _ hp
  have hUeq : U = f.opensRange := by
    apply le_antisymm hle
    rintro _ ⟨y,rfl⟩
    change y ∈ f ⁻¹ᵁ U
    rw [he]
    trivial
  subst U
  let s := chartValue f a
  obtain ⟨N,α,hN,hα,t,ht₀⟩ := hl (unitMod X) (unitQ X) f.opensRange hU s
  have ht : ms N le_top t = α.app f.opensRange s := ht₀
  let V := g.opensRange
  let z := chartValue g a
  let q := chartValue g (-a)
  let w : Γ(N,V) := ms N le_top t - α.app V q
  let K (i : Option ℕ) := (r i ≫ g).opensRange
  have hA (i : Option ℕ) : K i ≤ f.opensRange := by
    change (r i ≫ g).opensRange ≤ f.opensRange
    rw [← eqRanges _ _ (hgl i)]
    exact rng_le (l i) f
  have hG (i : Option ℕ) : K i ≤ V := rng_le (r i) g
  have hrel (i : Option ℕ) (b c : R) (e : leftMap i b = rightMap i c) :
      rs (hA i) (chartValue f b) = rs (hG i) (chartValue g c) := by
    refine restrictRing f g (l i) (r i) (hgl i) (hA i) _ _ ?_
    change (Spec.map (leftMap i)).appTop (toRange f (chartValue f b)) =
      (Spec.map (rightMap i)).appTop (toRange g (chartValue g c))
    rw [pull_chart, pull_chart, e]
  have hzero : ms N (hG none) w = 0 := by
    have H := kill_rest (hG none) α t q (rs (hA none) s) (lift_smaller (hA none) α t s ht)
    refine H.trans ?_
    have H' : rs (hA none) s = rs (hG none) q := hrel none a (-a) right_neg
    rw [H', sub_self]
    exact map_zero (ConcreteCategory.hom (α.app (K none)))
  have hImage : g ''ᵁ PrimeSpectrum.basicOpen a = K none := by
    change _ = (Spec.map (rightMap none) ≫ g).opensRange
    rw [Scheme.Hom.opensRange_comp, rightRange]
    rfl
  obtain ⟨k,hk⟩ := affineKill g N a hImage (hG none) w hzero
  let i : Option ℕ := some (k+1)
  have ht' : ms N le_top t = α.app (K i) (rs (hG i) z) := by
    have H := lift_smaller (hA i) α t s ht
    have H' : rs (hA i) s = rs (hG i) z := hrel i a a rfl
    rwa [H'] at H
  have hz := get_ring_zero (hA i) (hG i) α t z q k ht' hk
  let test := toRange (r i ≫ g) ≫ (Scheme.ΓSpecIso (T i)).hom
  have test_app (b : R) : test (rs (hG i) (chartValue g b)) = rightMap i b := by
    dsimp only [test]
    rw [← CommRingCat.comp_apply, ← Category.assoc, toRangeComp (r i) g _ rfl (hG i),
      Category.assoc, CommRingCat.comp_apply, CommRingCat.comp_apply]
    change (Scheme.ΓSpecIso (T i)).hom ((Spec.map (rightMap i)).appTop (toRange g (chartValue g b))) = _
    rw [pull_chart, ← CommRingCat.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hb := congrArg (fun y : Γ(X,K i) => test y) hz
  change test ((rs (hG i) z)^k * (rs (hG i) z - rs (hG i) q)) = test 0 at hb
  dsimp only [z,q] at hb
  simp only [map_mul, map_sub, map_pow, map_zero, test_app, map_neg, sub_neg_eq_add] at hb
  let d := rightMap i a
  have hd : (2 : T i) * d^(k+1) = 0 := by
    calc
      _ = d^k * (d+d) := by rw [pow_succ]; ring
      _ = 0 := hb
  have hu : IsUnit (2 : T i) := by simpa only [map_ofNat] using (two_unit.map (rightMap i).hom)
  exact side_nonzero (k+1) (hu.mul_left_cancel (hd.trans (mul_zero _).symm))
