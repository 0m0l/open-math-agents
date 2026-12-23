import OMAStatements.S_mo_176409

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_176409
open CategoryTheory.PresheafOfGroups (OneCocycle)
open scoped AlgebraicGeometry

noncomputable section
namespace OMA.P_mo_176409

lemma frames_ext {Y : Scheme.{0}} {n : ℕ} {a : Atlas Y n} {V : Y.Opens}
    {s t : Frames a V} (h : @s.coord = @t.coord) : s = t := by
  cases s with
  | mk s _ _ =>
    cases t with
    | mk t _ _ =>
      change s = t at h
      subst t
      rfl

section Action
variable {Y : Scheme.{0}} {n : ℕ} {a : Atlas Y n} {V V' : Y.Opens}

lemma change_one (s : Frames a V) : s.change 1 = s := by
  apply frames_ext
  funext i T f u
  change s.coord i f u * (gl Y n).map f.op 1 = _
  rw [map_one, mul_one]

lemma change_mul (s : Frames a V) (g h : (gl Y n).obj (op V)) :
    (s.change g).change h = s.change (g * h) := by
  apply frames_ext
  funext i T f u
  change s.coord i f u * (gl Y n).map f.op g * (gl Y n).map f.op h =
    s.coord i f u * (gl Y n).map f.op (g * h)
  rw [map_mul, mul_assoc]

lemma restrict_change (s : Frames a V) (g : (gl Y n).obj (op V)) (f : V' ⟶ V) :
    (s.change g).restrict f = (s.restrict f).change ((gl Y n).map f.op g) := by
  apply frames_ext
  funext i T k u
  change s.coord i (k ≫ f) u * (gl Y n).map (f.op ≫ k.op) g =
    s.coord i (k ≫ f) u * (gl Y n).map k.op ((gl Y n).map f.op g)
  rw [(gl Y n).map_comp f.op k.op]
  rfl
end Action

/-- Require a covering sieve to contain an open containing the marked open whenever applicable. -/
def markedTopology {T : Type*} [TopologicalSpace T] (W : Opens T) :
    GrothendieckTopology (Opens T) where
  sieves U := {S | S ∈ Opens.grothendieckTopology T U ∧
    (W ≤ U → ∃ (V : Opens T) (f : V ⟶ U), S f ∧ W ≤ V)}
  top_mem' U := ⟨(Opens.grothendieckTopology T).top_mem U,
    fun h => ⟨U, 𝟙 U, trivial, h⟩⟩
  pullback_stable' := by
    intro _ _ S f hS
    change _ ∧ _ at hS ⊢
    refine ⟨(Opens.grothendieckTopology T).pullback_stable f hS.1, ?_⟩
    intro hW
    obtain ⟨V, g, hg, hWV⟩ := hS.2 (hW.trans f.le)
    exact ⟨_, homOfLE inf_le_right, by
      exact S.downward_closed hg (homOfLE inf_le_left), le_inf hWV hW⟩
  transitive' := by
    intro _ S hS R hR
    change _ ∧ _ at hS ⊢
    refine ⟨(Opens.grothendieckTopology T).transitive hS.1 R
      (fun {_} {_} hf => (show _ ∧ _ from hR hf).1), ?_⟩
    intro hW
    obtain ⟨V, f, hf, hWV⟩ := hS.2 hW
    obtain ⟨U, g, hg, hWU⟩ := (show _ ∧ _ from hR hf).2 hWV
    exact ⟨U, g ≫ f, hg, hWU⟩

abbrev A := Scheme.Spec.obj (op (CommRingCat.of ℤ))
abbrev R := Localization.Away (2 : ℤ)
abbrev B := Scheme.Spec.obj (op (CommRingCat.of R))
abbrev j : B ⟶ A := Spec.map (CommRingCat.ofHom (algebraMap ℤ R))

abbrev diagram : WidePushoutShape (Fin 3) ⥤ Scheme :=
  WidePushoutShape.wideSpan B (fun _ => A) (fun _ => j)

instance diagram_open {i k : WidePushoutShape (Fin 3)} (f : i ⟶ k) :
    IsOpenImmersion (diagram.map f) := by
  cases f with
  | id i =>
    exact inferInstanceAs (IsOpenImmersion (𝟙 (diagram.obj i)))
  | init i => exact inferInstanceAs (IsOpenImmersion j)

abbrev X : Scheme := colimit diagram
abbrev chart (i : Fin 3) : A ⟶ X := colimit.ι diagram (some i)
abbrev overlap : B ⟶ X := colimit.ι diagram none
instance chart_open (i : Fin 3) : IsOpenImmersion (chart i) := by
  change IsOpenImmersion (colimit.ι diagram (some i))
  infer_instance

instance overlap_open : IsOpenImmersion overlap := by
  change IsOpenImmersion (colimit.ι diagram none)
  infer_instance

abbrev U (i : Fin 3) : X.Opens := (chart i).opensRange
abbrev D : X.Opens := overlap.opensRange

lemma overlap_chart (i : Fin 3) : j ≫ chart i = overlap :=
  colimit.w diagram (WidePushoutShape.Hom.init i)

lemma overlap_le (i : Fin 3) : D ≤ U i := by
  rintro x ⟨y, rfl⟩
  exact ⟨j y, by rw [← Scheme.Hom.comp_apply, overlap_chart]⟩

lemma inter_eq {i k : Fin 3} (h : i ≠ k) : U i ⊓ U k = D := by
  apply le_antisymm ?_ (le_inf (overlap_le i) (overlap_le k))
  intro x hx
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hx.2
  obtain ⟨l, fl, gl, c, hc, hd⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := diagram)).mp (ha.trans hb.symm)
  cases fl with
  | id _ =>
    cases gl with
    | id _ => exact (h rfl).elim
  | init _ =>
    change j c = a at hc
    refine ⟨c, ?_⟩
    calc
      overlap c = (chart i) (j c) :=
        (congrArg (fun f : B ⟶ X => f c) (overlap_chart i)).symm
      _ = x := (congrArg (chart i) hc).trans ha

lemma covers (x : X) : ∃ i : Fin 3, x ∈ U i := by
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective diagram x
  cases i with
  | none => exact ⟨0, overlap_le _ ⟨xi, rfl⟩⟩
  | some i => exact ⟨i, xi, rfl⟩

lemma gl_sheaf {Y : Scheme.{0}} {J : GrothendieckTopology Y.Opens} {n : ℕ}
    (hJ : J ≤ Opens.grothendieckTopology Y) : Presheaf.IsSheaf J (gl Y n) := by
  let P := Y.presheaf ⋙ forget CommRingCat
  let G := gl Y n ⋙ forget GrpCat
  have hP : Presieve.IsSheaf J P :=
    (isSheaf_iff_isSheaf_of_type J P).mp <| by
      intro E
      exact Presieve.isSheaf_of_le _ hJ
        (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget CommRingCat) Y.sheaf.property E)
  apply Presheaf.isSheaf_of_isSheaf_comp (s := forget GrpCat)
  apply (isSheaf_iff_isSheaf_of_type J G).mpr
  intro V S hS
  have hS' := hP S hS
  let entry {T : Y.Opens} (i j : Fin n) (z : G.obj (op T)) : P.obj (op T) :=
    (show Matrix.GeneralLinearGroup (Fin n) Γ(Y, T) from z).val i j
  have entry_map {T T' : Y.Opens} (f : T' ⟶ T) (i j : Fin n) (z : G.obj (op T)) :
      entry i j (G.map f.op z) = P.map f.op (entry i j z) := rfl
  have glueMatrix (x : S.arrows.FamilyOfElements G) (hx : x.Compatible) :
      ∃ M : Matrix (Fin n) (Fin n) Γ(Y, V), ∀ ⦃T : Y.Opens⦄ (f : T ⟶ V) (hf : S f),
        (Y.presheaf.map f.op).hom.mapMatrix M =
          (show Matrix.GeneralLinearGroup (Fin n) Γ(Y, T) from x f hf).val := by
    let family (i j : Fin n) : S.arrows.FamilyOfElements P := fun _ f hf => entry i j (x f hf)
    have hc (i j : Fin n) : (family i j).Compatible := by
      intro T₁ T₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ he
      exact (entry_map g₁ i j _).symm.trans <|
        (congrArg (entry i j) (hx g₁ g₂ hf₁ hf₂ he)).trans (entry_map g₂ i j _)
    refine ⟨fun i j => hS'.amalgamate (family i j) (hc i j), fun T f hf => ?_⟩
    exact Matrix.ext fun i j => hS'.valid_glue (hc i j) f hf
  have mat_ext {M N : Matrix (Fin n) (Fin n) Γ(Y, V)}
      (h : ∀ ⦃T : Y.Opens⦄ (f : T ⟶ V), S f →
        (Y.presheaf.map f.op).hom.mapMatrix M = (Y.presheaf.map f.op).hom.mapMatrix N) :
      M = N := by
    apply Matrix.ext
    intro i j
    apply hS'.isSeparatedFor.ext
    intro T f hf
    exact congrFun (congrFun (h f hf) i) j
  intro x hx
  let y : S.arrows.FamilyOfElements G := fun _ f hf => (x f hf)⁻¹
  have hy : y.Compatible := by
    intro T₁ T₂ T g₁ g₂ f₁ f₂ hf₁ hf₂ he
    change (gl Y n).map g₁.op (x f₁ hf₁)⁻¹ = (gl Y n).map g₂.op (x f₂ hf₂)⁻¹
    rw [map_inv, map_inv]
    exact congrArg Inv.inv (hx g₁ g₂ hf₁ hf₂ he)
  obtain ⟨M, hM⟩ := glueMatrix x hx
  obtain ⟨N, hN⟩ := glueMatrix y hy
  have hMN : M * N = 1 := by
    apply mat_ext
    intro T f hf
    rw [map_mul, hM f hf, hN f hf, map_one]
    exact (show Matrix.GeneralLinearGroup (Fin n) Γ(Y, T) from x f hf).val_inv
  have hNM : N * M = 1 := by
    apply mat_ext
    intro T f hf
    rw [map_mul, hM f hf, hN f hf, map_one]
    exact (show Matrix.GeneralLinearGroup (Fin n) Γ(Y, T) from x f hf).inv_val
  let z : Matrix.GeneralLinearGroup (Fin n) Γ(Y, V) := ⟨M, N, hMN, hNM⟩
  refine ⟨z, fun T f hf => Units.ext (hM f hf), fun z' hz' => ?_⟩
  apply Units.ext
  apply mat_ext
  intro T f hf
  exact (congrArg (fun t : Matrix.GeneralLinearGroup (Fin n) Γ(Y, T) => t.val) (hz' f hf)).trans
    (hM f hf).symm

lemma frames_sheaf {Y : Scheme.{0}} {J : GrothendieckTopology Y.Opens} {n : ℕ}
    (hG : Presheaf.IsSheaf J (gl Y n)) (a : Atlas Y n) :
    Presheaf.IsSheaf J (Frames.presheaf a) := by
  let G := gl Y n ⋙ forget GrpCat
  have hg : Presieve.IsSheaf J G := (isSheaf_iff_isSheaf_of_type J G).mp
    (Presheaf.isSheaf_comp_of_isSheaf J (gl Y n) (forget GrpCat) hG)
  apply (isSheaf_iff_isSheaf_of_type J (Frames.presheaf a)).mpr
  intro V S hS s hs
  let fam (i : a.I) {T : Y.Opens} (f : T ⟶ V) (u : T ⟶ a.U i) :
      (S.pullback f).arrows.FamilyOfElements G :=
    fun T' k hk => (s (k ≫ f) hk).coord i (𝟙 T') (k ≫ u)
  have hfam (i : a.I) {T : Y.Opens} (f : T ⟶ V) (u : T ⟶ a.U i) :
      (fam i f u).Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro T' T'' k l hk
    have hh := hs.to_sieveCompatible (k ≫ f) l hk
    have he := congrArg (fun t : Frames a T'' => t.coord i (𝟙 T'') ((l ≫ k) ≫ u)) hh
    exact he.trans ((s (k ≫ f) hk).natural i l (𝟙 T') (k ≫ u)).symm
  let c (i : a.I) {T : Y.Opens} (f : T ⟶ V) (u : T ⟶ a.U i) : (gl Y n).obj (op T) :=
    (hg (S.pullback f) (J.pullback_stable f hS)).amalgamate (fam i f u) (hfam i f u)
  have hc (i : a.I) {T T' : Y.Opens} (f : T ⟶ V) (u : T ⟶ a.U i)
      (k : T' ⟶ T) (hk : S (k ≫ f)) :
      (gl Y n).map k.op (c i f u) = (s (k ≫ f) hk).coord i (𝟙 T') (k ≫ u) :=
    (hg (S.pullback f) (J.pullback_stable f hS)).valid_glue (hfam i f u) k hk
  let b : Frames a V :=
    { coord := fun i _ f u => c i f u
      natural := by
        intro i T' T l f u
        apply (hg (S.pullback (l ≫ f)) (J.pullback_stable (l ≫ f) hS)).isSeparatedFor.ext
        intro R k hk
        change (gl Y n).map k.op ((gl Y n).map l.op (c i f u)) =
          (gl Y n).map k.op (c i (l ≫ f) (l ≫ u))
        have he : S ((k ≫ l) ≫ f) := hk
        calc
          _ = (gl Y n).map (k ≫ l).op (c i f u) :=
            (ConcreteCategory.congr_hom ((gl Y n).map_comp l.op k.op) _).symm
          _ = (s (k ≫ (l ≫ f)) hk).coord i (𝟙 R) (k ≫ (l ≫ u)) := hc i f u (k ≫ l) he
          _ = _ := (hc i (l ≫ f) (l ≫ u) k hk).symm
      compatible := by
        intro i j T f u v
        apply (hg (S.pullback f) (J.pullback_stable f hS)).isSeparatedFor.ext
        intro R k hk
        change (gl Y n).map k.op (c i f u) =
          (gl Y n).map k.op (a.transition.ev i j u v * c j f v)
        rw [map_mul, a.transition.ev_precomp]
        rw [hc i f u k hk, hc j f v k hk]
        exact (s (k ≫ f) hk).compatible i j (𝟙 R) (k ≫ u) (k ≫ v) }
  refine ⟨b, ?_, ?_⟩
  · intro T f hf
    apply frames_ext
    funext i R g u
    have hk : S (𝟙 R ≫ g ≫ f) := S.downward_closed hf g
    have he := hc i (g ≫ f) u (𝟙 R) hk
    have hid : (gl Y n).map (𝟙 (op R)) (c i (g ≫ f) u) = c i (g ≫ f) u :=
      ConcreteCategory.congr_hom ((gl Y n).map_id (op R)) _
    have hh := hs.to_sieveCompatible f g hf
    have hh' := congrArg (fun t : Frames a R => t.coord i (𝟙 R) u) hh
    exact hid.symm.trans (he.trans hh')
  · intro b' hb'
    apply frames_ext
    funext i T f u
    apply (hg (S.pullback f) (J.pullback_stable f hS)).isSeparatedFor.ext
    intro R k hk
    change (gl Y n).map k.op (b'.coord i f u) = (gl Y n).map k.op (c i f u)
    rw [hc i f u k hk]
    have he := congrArg (fun t : Frames a R => t.coord i (𝟙 R) (k ≫ u)) (hb' (k ≫ f) hk)
    exact (b'.natural i k f u).trans he

lemma chart_change_bijective {Y : Scheme.{0}} {n : ℕ} (a : Atlas Y n)
    (i : a.I) {V : Y.Opens} (f : V ⟶ a.U i) :
    Function.Bijective (((Frames.chart a i).restrict f).change) := by
  constructor
  · intro m m' h
    have he := congrArg (fun s : Frames a V => s.coord i (𝟙 V) f) h
    have hid (z : (gl Y n).obj (op V)) : (gl Y n).map (𝟙 (op V)) z = z :=
      ConcreteCategory.congr_hom ((gl Y n).map_id (op V)) z
    simpa only [Frames.change, Frames.restrict, Frames.chart, Category.id_comp,
      OneCocycle.ev_refl, op_id, hid, one_mul] using he
  · intro s
    refine ⟨s.coord i (𝟙 V) f, ?_⟩
    apply frames_ext
    funext j T g u
    change a.transition.ev j i u (g ≫ f) * (gl Y n).map g.op (s.coord i (𝟙 V) f) = _
    rw [s.natural]
    exact (s.compatible j i g u (g ≫ f)).symm

lemma isFrameTorsor_of_cover {Y : Scheme.{0}} {J : GrothendieckTopology Y.Opens}
    {n : ℕ} (hG : Presheaf.IsSheaf J (gl Y n)) {a : Atlas Y n}
    (ha : chartSieve a.U ∈ J ⊤) : IsFrameTorsor J a :=
  ⟨frames_sheaf hG a, chartSieve a.U, ha, fun _ _ ⟨i, hi⟩ =>
    ⟨(Frames.chart a i).restrict (homOfLE hi), fun _ f =>
      chart_change_bijective a i (f ≫ homOfLE hi)⟩⟩


def W : X.Opens := U 0 ⊔ U 1

def primeTwo : A := ⟨Ideal.span {(2 : ℤ)},
  (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).2
    (Nat.prime_iff_prime_int.mp Nat.prime_two)⟩

lemma primeTwo_not_range : primeTwo ∉ j.opensRange := by
  have hj : j.opensRange = PrimeSpectrum.basicOpen (2 : ℤ) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of ℤ) 2
  intro h
  exact (PrimeSpectrum.mem_basicOpen (2 : ℤ) primeTwo).mp (hj ▸ h)
    (Ideal.subset_span (by simp))

lemma point_not_overlap (i : Fin 3) : chart i primeTwo ∉ D := by
  rintro ⟨b, hb⟩
  apply primeTwo_not_range
  refine ⟨b, (chart i).isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun f : B ⟶ X => f b) (overlap_chart i)).trans hb

lemma point_not_other {i k : Fin 3} (h : i ≠ k) : chart i primeTwo ∉ U k := by
  intro hmem
  apply point_not_overlap i
  rw [← inter_eq h]
  exact ⟨⟨primeTwo, rfl⟩, hmem⟩

abbrev twoCharts : Fin 2 → X.Opens := ![W, U 2]

lemma W_lt_top : W < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  have hp : chart 2 primeTwo ∈ W := h ▸ Set.mem_univ _
  rcases hp with h0 | h1
  · exact point_not_other (by decide : (2 : Fin 3) ≠ 0) h0
  · exact point_not_other (by decide : (2 : Fin 3) ≠ 1) h1

lemma U2_lt_top : U 2 < ⊤ := by
  refine lt_of_le_of_ne le_top fun h => ?_
  exact point_not_other (by decide : (0 : Fin 3) ≠ 2)
    (show chart 0 primeTwo ∈ U 2 from h ▸ Set.mem_univ _)

lemma twoCharts_cover : W ⊔ U 2 = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨i, hi⟩ := covers x
  fin_cases i
  · exact Or.inl (Or.inl hi)
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi

lemma inter_two {i k : Fin 2} (h : i ≠ k) : twoCharts i ⊓ twoCharts k = D := by
  have hh : W ⊓ U 2 = D := by
    rw [W, inf_sup_right, inter_eq (by decide : (0 : Fin 3) ≠ 2),
      inter_eq (by decide : (1 : Fin 3) ≠ 2), sup_idem]
  fin_cases i <;> fin_cases k
  · exact (h rfl).elim
  · exact hh
  · rw [inf_comm]; exact hh
  · exact (h rfl).elim

lemma twoCharts_mem : chartSieve twoCharts ∈ markedTopology W ⊤ := by
  constructor
  · intro x _
    obtain ⟨i, hi⟩ := covers x
    fin_cases i
    · exact ⟨W, homOfLE le_top, ⟨0, le_rfl⟩, (show U 0 ≤ W from le_sup_left) hi⟩
    · exact ⟨W, homOfLE le_top, ⟨0, le_rfl⟩, (show U 1 ≤ W from le_sup_right) hi⟩
    · exact ⟨U 2, homOfLE le_top, ⟨1, le_rfl⟩, hi⟩
  · intro _
    exact ⟨W, homOfLE le_top, ⟨0, le_rfl⟩, le_rfl⟩

def affineRestriction {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f] :
    Γ(Z, f.opensRange) ⟶ Γ(Y, ⊤) :=
  f.appLE f.opensRange ⊤ (by simp)

instance affineRestriction_iso {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f] :
    IsIso (affineRestriction f) := by
  have : IsIso (f.app f.opensRange) := f.isIso_app _ le_rfl
  have : IsIso (homOfLE ((f.preimage_opensRange).symm.le)) :=
    isIso_homOfLE (f.preimage_opensRange).symm
  unfold affineRestriction Scheme.Hom.appLE
  infer_instance

def toInt (i : Fin 3) : Γ(X, U i) ⟶ CommRingCat.of ℤ :=
  affineRestriction (chart i) ≫ (Scheme.ΓSpecIso _).hom

def toLoc : Γ(X, D) ⟶ CommRingCat.of R :=
  affineRestriction overlap ≫ (Scheme.ΓSpecIso _).hom

instance : IsIso toLoc := by unfold toLoc; infer_instance

lemma restriction_square (i : Fin 3) :
    X.presheaf.map (homOfLE (overlap_le i)).op ≫ toLoc =
      toInt i ≫ CommRingCat.ofHom (algebraMap ℤ R) := by
  unfold toLoc toInt affineRestriction
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality]
  simp only [Scheme.Hom.map_appLE_assoc]
  have hj : j.appTop = j.appLE ⊤ ⊤ (by simp) := j.app_eq_appLE
  change _ = (chart i).appLE _ _ _ ≫ j.appTop ≫ _
  rw [hj]
  have appLE_congr_hom {f g : B ⟶ X} (h : f = g)
      (hf : (⊤ : B.Opens) ≤ f ⁻¹ᵁ U i) (hg : (⊤ : B.Opens) ≤ g ⁻¹ᵁ U i) :
      f.appLE (U i) ⊤ hf = g.appLE (U i) ⊤ hg := by
    subst g
    rfl
  have hA : (⊤ : A.Opens) ≤ (chart i) ⁻¹ᵁ U i := by simp
  have hB : (⊤ : B.Opens) ≤ j ⁻¹ᵁ (⊤ : A.Opens) := le_rfl
  have hComp := Scheme.Hom.appLE_comp_appLE j (chart i) (U i) ⊤ ⊤ hA hB
  have hDom : (⊤ : B.Opens) ≤ (j ≫ chart i) ⁻¹ᵁ U i :=
    hB.trans ((Opens.map j.base).map (homOfLE hA)).le
  let compose := fun f : Γ(X, U i) ⟶ Γ(B, ⊤) =>
    f ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom
  calc
    _ = compose ((j ≫ chart i).appLE (U i) ⊤ hDom) :=
      congrArg compose (appLE_congr_hom (overlap_chart i).symm _ hDom)
    _ = _ := by
      rw [← Category.assoc]
      exact congrArg compose hComp.symm

def weightUnit : Rˣ := (IsLocalization.Away.algebraMap_isUnit (S := R) (2 : ℤ)).unit

abbrev weight : (Γ(X,D))ˣ := Units.map (inv toLoc).hom weightUnit

abbrev intUnits (i : Fin 3) : (Γ(X, U i))ˣ →* ℤˣ :=
  Units.map (toInt i).hom.toMonoidHom

abbrev locUnits : ℤˣ →* Rˣ := Units.map (algebraMap ℤ R).toMonoidHom

abbrev unitsToLoc : (Γ(X, D))ˣ →* Rˣ := Units.map toLoc.hom.toMonoidHom

abbrev resUnits (i : Fin 3) : (Γ(X, U i))ˣ →* (Γ(X, D))ˣ :=
  Units.map (X.presheaf.map (homOfLE (overlap_le i)).op).hom

lemma resUnits_toLoc (i : Fin 3) (u : (Γ(X,U i))ˣ) :
    unitsToLoc (resUnits i u) = locUnits (intUnits i u) := by
  apply Units.ext
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (restriction_square i)) u.val

lemma weight_toLoc : unitsToLoc weight = weightUnit := by
  apply Units.ext
  exact Iso.inv_hom_id_apply (asIso toLoc) weightUnit.val

lemma determinant_obstruction {n : ℕ} (hn : 0 < n) (i k : Fin 3)
    (a : (Γ(X, U i))ˣ) (b : (Γ(X, U k))ˣ)
    (h : resUnits k b = weight ^ n * resUnits i a) : False := by
  have h' := congrArg unitsToLoc h
  rw [map_mul, map_pow, weight_toLoc, resUnits_toLoc, resUnits_toLoc] at h'
  have heq := congrArg Units.val h'
  change algebraMap ℤ R ((intUnits k b).val) =
    (algebraMap ℤ R 2) ^ n * algebraMap ℤ R ((intUnits i a).val) at heq
  rw [← map_pow, ← map_mul] at heq
  have hpow : Submonoid.powers (2 : ℤ) ≤ nonZeroDivisors ℤ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  have hinj : Function.Injective (algebraMap ℤ R) := IsLocalization.injective R hpow
  have hu : IsUnit ((2 : ℤ) ^ n * (intUnits i a).val) := by
    rw [← hinj heq]
    exact (intUnits k b).isUnit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ', mul_assoc] at hu
  have hbad : IsUnit (2 : ℤ) := isUnit_of_mul_isUnit_left hu
  simp [Int.isUnit_iff] at hbad

abbrev scalarWeight (n : ℕ) : (gl X n).obj (op D) :=
  Matrix.GeneralLinearGroup.scalar (Fin n) weight

lemma frames_obstruction {n : ℕ} (hn : 0 < n) {a : Atlas X n} {V : X.Opens}
    (i k : Fin 3) (I K : a.I) (f : U i ⟶ V) (g : U k ⟶ V)
    (u : U i ⟶ a.U I) (v : U k ⟶ a.U K)
    (h : a.transition.ev K I (homOfLE (overlap_le k) ≫ v)
      (homOfLE (overlap_le i) ≫ u) = scalarWeight n) :
    ¬ Nonempty (Frames a V) := by
  rintro ⟨s⟩
  let fi := homOfLE (overlap_le i)
  let fk := homOfLE (overlap_le k)
  have he := s.compatible K I (fk ≫ g) (fk ≫ v) (fi ≫ u)
  rw [← s.natural K fk g v] at he
  have he' := s.natural I fi f u
  have hf : fk ≫ g = fi ≫ f := Subsingleton.elim _ _
  rw [hf, ← he', h] at he
  change Matrix.GeneralLinearGroup.map (X.presheaf.map fk.op).hom (s.coord K g v) =
    Matrix.GeneralLinearGroup.scalar (Fin n) weight *
      Matrix.GeneralLinearGroup.map (X.presheaf.map fi.op).hom (s.coord I f u) at he
  have hdet := congrArg (Matrix.GeneralLinearGroup.det (n := Fin n)) he
  simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdet
  rw [Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.map_det] at hdet
  exact determinant_obstruction hn i k _ _ hdet

def weightedEv {I : Type} [DecidableEq I] {C : I → X.Opens}
    (p : ∀ i j, i ≠ j → C i ⊓ C j = D) {n : ℕ} (w : I → (gl X n).obj (op D))
    (i j : I) {T : X.Opens} (f : T ⟶ C i) (g : T ⟶ C j) :
    (gl X n).obj (op T) :=
  if h : i = j then 1 else
    (gl X n).map (homOfLE ((le_inf f.le g.le).trans (p i j h).le)).op (w i * (w j)⁻¹)

def weightedAtlas {I : Type} [DecidableEq I] (C : I → X.Opens)
    (p : ∀ i j, i ≠ j → C i ⊓ C j = D) {n : ℕ} (w : I → (gl X n).obj (op D)) :
    Atlas X n where
  I := I
  U := C
  transition :=
    { ev := fun i j _ f g => weightedEv p w i j f g
      ev_precomp := by
        intro i j T T' φ f g
        by_cases h : i = j
        · simp [weightedEv, h]
        · simp only [weightedEv, dif_neg h]
          let q : T' ⟶ D := homOfLE ((le_inf f.le g.le).trans (p i j h).le)
          change (gl X n).map φ.op ((gl X n).map q.op (w i * (w j)⁻¹)) =
            (gl X n).map (q.op ≫ φ.op) (w i * (w j)⁻¹)
          rw [(gl X n).map_comp q.op φ.op]
          rfl
      ev_trans := by
        intro i j k T f g u
        by_cases hij : i = j
        · subst j; simp [weightedEv]
        by_cases hjk : j = k
        · subst k; simp [weightedEv]
        by_cases hik : i = k
        · subst k
          simp only [weightedEv, dif_neg hij, dif_neg (Ne.symm hij), dite_true]
          rw [← map_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, map_one]
        · simp only [weightedEv, dif_neg hij, dif_neg hjk, dif_neg hik]
          rw [← map_mul, mul_assoc, inv_mul_cancel_left] }

def missedAtlas (n : ℕ) : Atlas X n :=
  weightedAtlas U (fun _ _ => inter_eq) (fun i => if i = 1 then scalarWeight n else 1)

def retainedAtlas (n : ℕ) : Atlas X n :=
  weightedAtlas twoCharts (fun _ _ => inter_two) (fun i => if i = 1 then scalarWeight n else 1)

lemma weightedEv_atD {I : Type} [DecidableEq I] {C : I → X.Opens}
    (p : ∀ i j, i ≠ j → C i ⊓ C j = D) {n : ℕ} (w : I → (gl X n).obj (op D))
    {i j : I} (h : i ≠ j) (f : D ⟶ C i) (g : D ⟶ C j) :
    weightedEv p w i j f g = w i * (w j)⁻¹ := by
  rw [weightedEv, dif_neg h]
  change (gl X n).map (𝟙 (op D)) _ = _
  exact ConcreteCategory.congr_hom ((gl X n).map_id (op D)) _

lemma missed_no_frame {n : ℕ} (hn : 0 < n) : ¬ Nonempty (Frames (missedAtlas n) W) := by
  refine frames_obstruction hn (a := missedAtlas n) 0 1 (0 : Fin 3) (1 : Fin 3)
    (homOfLE le_sup_left) (homOfLE le_sup_right) (𝟙 _) (𝟙 _) ?_
  show weightedEv (fun _ _ => inter_eq) (fun i : Fin 3 => if i = 1 then scalarWeight n else 1)
      (1 : Fin 3) 0 (homOfLE (overlap_le 1)) (homOfLE (overlap_le 0)) = scalarWeight n
  rw [weightedEv_atD _ _ (by decide : (1 : Fin 3) ≠ 0)]
  simp only [ite_true, if_neg (by decide : (0 : Fin 3) ≠ 1), inv_one, mul_one]

lemma retained_no_frame {n : ℕ} (hn : 0 < n) :
    ¬ Nonempty (Frames (retainedAtlas n) (⊤ : X.Opens)) := by
  refine frames_obstruction hn (a := retainedAtlas n) 0 2 (0 : Fin 2) (1 : Fin 2)
    (homOfLE le_top) (homOfLE le_top) (homOfLE le_sup_left) (𝟙 _) ?_
  show weightedEv (fun _ _ => inter_two) (fun i : Fin 2 => if i = 1 then scalarWeight n else 1)
      (1 : Fin 2) 0 (homOfLE (overlap_le 2)) (homOfLE ((overlap_le 0).trans le_sup_left)) =
      scalarWeight n
  rw [weightedEv_atD _ _ (by decide : (1 : Fin 2) ≠ 0)]
  simp only [ite_true, if_neg (by decide : (0 : Fin 2) ≠ 1), inv_one, mul_one]

lemma frameIso_equivalence {Y : Scheme.{0}} {n : ℕ} :
    Equivalence (fun a b : Atlas Y n => Nonempty (FrameIso a b)) where
  refl a := ⟨⟨fun _ => Equiv.refl _, fun _ _ => rfl, fun _ _ _ => rfl⟩⟩
  symm := by
    rintro a b ⟨e⟩
    refine ⟨⟨fun V => (e.app V).symm, ?_, ?_⟩⟩
    · intro V V' f s
      apply (e.app V').injective
      rw [Equiv.apply_symm_apply, e.natural, Equiv.apply_symm_apply]
    · intro V s m
      apply (e.app V).injective
      rw [Equiv.apply_symm_apply, e.equivariant, Equiv.apply_symm_apply]
  trans := by
    rintro a b c ⟨e⟩ ⟨f⟩
    refine ⟨⟨fun V => (e.app V).trans (f.app V), ?_, ?_⟩⟩
    · intro V V' g s
      change f.app V' (e.app V' _) = (f.app V (e.app V s)).restrict g
      rw [e.natural, f.natural]
    · intro V s m
      change f.app V (e.app V _) = (f.app V (e.app V s)).change m
      rw [e.equivariant, f.equivariant]

lemma comparison_injective {Y : Scheme.{0}} {J : GrothendieckTopology Y.Opens} {n : ℕ}
    (hJ : J ≤ Opens.grothendieckTopology Y) : Function.Injective (@comparison Y J n hJ) := by
  intro a b h
  induction a using Quot.inductionOn with
  | _ a =>
    induction b using Quot.inductionOn with
    | _ b =>
      apply Quot.sound
      exact ((frameIso_equivalence (Y := Y) (n := n)).comap
        (Subtype.val : VectorBundle Y n → Atlas Y n)).quot_mk_eq_iff _ _ |>.mp h

lemma bundle_cover {Y : Scheme.{0}} {n : ℕ} (b : VectorBundle Y n) :
    chartSieve b.val.U ∈ Opens.grothendieckTopology Y ⊤ := by
  intro x _
  obtain ⟨i, hx⟩ := b.property x
  exact ⟨b.val.U i, homOfLE le_top, ⟨i, le_rfl⟩, hx⟩

lemma comparison_zariski_bijective {Y : Scheme.{0}} {n : ℕ} :
    Function.Bijective (@comparison Y (Opens.grothendieckTopology Y) n le_rfl) := by
  refine ⟨comparison_injective le_rfl, ?_⟩
  intro b
  induction b using Quot.inductionOn with
  | _ b =>
    exact ⟨Quot.mk _ (⟨b.val, bundle_cover b⟩ : CoveringCocycle Y _ n), rfl⟩

lemma comparison_not_surjective {n : ℕ} (hn : 0 < n)
    (hJ : markedTopology W ≤ Opens.grothendieckTopology X) :
    ¬ Function.Surjective (@comparison X (markedTopology W) n hJ) := by
  let b : VectorBundle X n := ⟨missedAtlas n, covers⟩
  intro hs
  obtain ⟨a, ha⟩ := hs (Quot.mk _ b)
  induction a using Quot.inductionOn with
  | _ a =>
    obtain ⟨e⟩ := ((frameIso_equivalence (Y := X) (n := n)).comap
      (Subtype.val : VectorBundle X n → Atlas X n)).quot_mk_eq_iff _ _ |>.mp ha
    have hc := a.property
    change _ ∧ (W ≤ ⊤ → ∃ (V : X.Opens) (f : V ⟶ ⊤), chartSieve a.val.U f ∧ W ≤ V) at hc
    obtain ⟨V, f, ⟨i, hi⟩, hWV⟩ := hc.2 le_top
    exact missed_no_frame hn ⟨e.app W ((Frames.chart a.val i).restrict (homOfLE (hWV.trans hi)))⟩

lemma nontrivial_h1 {n : ℕ} (hn : 0 < n) : Nontrivial (H1 X (markedTopology W) n) := by
  let a : CoveringCocycle X (markedTopology W) n := ⟨retainedAtlas n, twoCharts_mem⟩
  let b : CoveringCocycle X (markedTopology W) n :=
    ⟨⟨Unit, fun _ => ⊤, 1⟩, by
      have he : chartSieve (fun _ : Unit => (⊤ : X.Opens)) = ⊤ := by
        ext V f
        exact ⟨fun _ => trivial, fun _ => ⟨(), le_top⟩⟩
      change chartSieve (fun _ : Unit => (⊤ : X.Opens)) ∈ markedTopology W ⊤
      rw [he]
      exact (markedTopology W).top_mem _⟩
  refine ⟨⟨Quot.mk _ a, Quot.mk _ b, fun hab => ?_⟩⟩
  obtain ⟨e⟩ := ((frameIso_equivalence (Y := X) (n := n)).comap
    (Subtype.val : CoveringCocycle X (markedTopology W) n → Atlas X n)).quot_mk_eq_iff _ _ |>.mp hab
  exact retained_no_frame hn ⟨(e.app ⊤).symm (Frames.chart b.val ())⟩

end OMA.P_mo_176409

open OMA.P_mo_176409

theorem OMA.solution : type_of% @OMA.S_mo_176409.main := by
  have hl : markedTopology W ≤ Opens.grothendieckTopology X :=
    GrothendieckTopology.le_def.mpr fun _ _ h => h.1
  refine ⟨X, markedTopology W, hl, W, U 2, W_lt_top, U2_lt_top, twoCharts_cover,
    twoCharts_mem, ?_, ?_⟩
  · intro V hV
    ext S
    exact ⟨And.left, fun h => ⟨h, fun hW => (hV hW).elim⟩⟩
  · intro n hn
    exact ⟨gl_sheaf hl, fun a => isFrameTorsor_of_cover (gl_sheaf hl) a.property,
      fun b => isFrameTorsor_of_cover (gl_sheaf le_rfl) (bundle_cover b),
      comparison_zariski_bijective, nontrivial_h1 hn, comparison_injective hl,
      comparison_not_surjective hn hl⟩
