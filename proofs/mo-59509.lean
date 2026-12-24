import OMAStatements.S_mo_59509

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open OMA.S_mo_59509

namespace OMA.P_mo_59509

abbrev X := TopCat.of ℝ
abbrev C := X.Sheaf (ModuleCat.{0} ℚ)
abbrev D (U : Opens X) := {x : ℚ // (x : ℝ) ∈ U}

def inc {U V : Opens X} (i : U ⟶ V) : C(D U, D V) :=
  ⟨fun x => ⟨x.1, i.le x.2⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable abbrev P : X.Presheaf (ModuleCat.{0} ℚ) where
  obj U := ModuleCat.of ℚ (LocallyConstant (D U.unop) ℚ)
  map i := ModuleCat.ofHom (LocallyConstant.comapₗ ℚ (inc i.unop))
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

lemma P_sheaf : P.IsSheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P).2
  intro ι U sf hc
  let idx (x : D (iSup U)) : ι := (Opens.mem_iSup.mp x.2).choose
  have hi (x : D (iSup U)) : (x.1 : ℝ) ∈ U (idx x) :=
    (Opens.mem_iSup.mp x.2).choose_spec
  let f (x : D (iSup U)) : ℚ := sf (idx x) ⟨x.1, hi x⟩
  have hf (x : D (iSup U)) (i : ι) (hx : (x.1 : ℝ) ∈ U i) :
      f x = sf i ⟨x.1, hx⟩ := by
    exact LocallyConstant.congr_fun (hc (idx x) i) ⟨x.1, hi x, hx⟩
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_exists_open f).mpr
    intro x
    let i := idx x
    obtain ⟨V, hV, hxV, hconst⟩ := (sf i).isLocallyConstant.exists_open ⟨x.1, hi x⟩
    obtain ⟨W, hW, hWV⟩ := (Rat.isEmbedding_coe_real.isInducing.comp
      (IsInducing.subtypeVal (t := {q : ℚ | (q : ℝ) ∈ U i}))).isOpen_iff.mp hV
    refine ⟨{y | (y.1 : ℝ) ∈ W ∩ U i}, (hW.inter (U i).2).preimage
      (Rat.continuous_coe_real.comp continuous_subtype_val), ?_, ?_⟩
    · exact ⟨by rw [← hWV] at hxV; exact hxV, hi x⟩
    · intro y hy
      rw [hf y i hy.2, hf x i (hi x)]
      apply hconst
      rw [← hWV]
      exact hy.1
  refine ⟨⟨f, hloc⟩, ?_, ?_⟩
  · intro i
    apply LocallyConstant.ext
    intro x
    exact hf ⟨x.1, le_iSup U i x.2⟩ i x.2
  · intro g hg
    apply LocallyConstant.ext
    intro x
    exact LocallyConstant.congr_fun (hg (idx x)) ⟨x.1, hi x⟩

noncomputable abbrev F : C := ⟨P, P_sheaf⟩

noncomputable def coeff (e : F ⟶ F) : LocallyConstant (D ⊤) ℚ :=
  e.1.app (op ⊤) 1

lemma pointwise (e : F ⟶ F) (U : Opens X) (f : LocallyConstant (D U) ℚ) (x : D U) :
    (e.1.app (op U) f : LocallyConstant (D U) ℚ) x = coeff e ⟨x.1, trivial⟩ * f x := by
  obtain ⟨V, hV, hxV, hconst⟩ := f.isLocallyConstant.exists_open x
  obtain ⟨W, hW, hWV⟩ := (Rat.isEmbedding_coe_real.isInducing.comp
    (IsInducing.subtypeVal (t := {q : ℚ | (q : ℝ) ∈ U}))).isOpen_iff.mp hV
  let T : Opens X := ⟨W ∩ U, hW.inter U.2⟩
  have hxT : (x.1 : ℝ) ∈ T := ⟨by rw [← hWV] at hxV; exact hxV, x.2⟩
  let a : op U ⟶ op T := (homOfLE (show T ≤ U from fun _ h => h.2)).op
  let b : op (⊤ : Opens X) ⟶ op T := (homOfLE le_top).op
  have ha : P.map a f = (f x) • (1 : LocallyConstant (D T) ℚ) := by
    apply LocallyConstant.ext
    intro y
    change f ⟨y.1, y.2.2⟩ = f x * 1
    rw [mul_one]
    apply hconst
    rw [← hWV]
    exact y.2.1
  have hb : P.map b (1 : LocallyConstant (D ⊤) ℚ) = 1 := rfl
  have na := ConcreteCategory.congr_hom (e.1.naturality a) f
  have nb := ConcreteCategory.congr_hom (e.1.naturality b) (1 : LocallyConstant (D ⊤) ℚ)
  change (e.1.app (op T)) (P.map a f) = P.map a (e.1.app (op U) f) at na
  change (e.1.app (op T)) (P.map b 1) = P.map b (coeff e) at nb
  rw [ha, map_smul] at na
  rw [hb] at nb
  rw [nb] at na
  have h := LocallyConstant.congr_fun na ⟨x.1, hxT⟩
  change f x * coeff e ⟨x.1, trivial⟩ = _ at h
  rw [mul_comm] at h
  exact h.symm

noncomputable def mult (a : LocallyConstant (D ⊤) ℚ) : F ⟶ F :=
  ObjectProperty.homMk {
    app := fun U => ModuleCat.ofHom {
      toFun := fun f => a.comap (inc (homOfLE le_top : U.unop ⟶ ⊤)) * f
      map_add' := by intros; apply LocallyConstant.ext; intro x; simp [mul_add]
      map_smul' := by intros; apply LocallyConstant.ext; intro x; simp [mul_left_comm] }
    naturality := by intros; ext f x; rfl }

lemma end_ext (e g : F ⟶ F) (h : coeff e = coeff g) : e = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext f x
  exact (pointwise e U.unop f x).trans (by rw [h, ← pointwise g])

lemma coeff_mult (a : LocallyConstant (D ⊤) ℚ) : coeff (mult a) = a := by
  apply LocallyConstant.ext; intro x
  change a x * 1 = a x
  simp

lemma coeff_comp (e g : F ⟶ F) : coeff (e ≫ g) = coeff g * coeff e := by
  apply LocallyConstant.ext; intro x
  exact pointwise g ⊤ (coeff e) x

lemma coeff_zero : coeff (0 : F ⟶ F) = 0 := rfl

lemma coeff_id : coeff (𝟙 F) = 1 := by
  change (𝟙 (P.obj (op ⊤))) 1 = 1
  simp

lemma F_nonzero : ¬ IsZero F := by
  intro h
  have he := congrArg coeff ((IsZero.iff_id_eq_zero F).mp h)
  rw [coeff_id, coeff_zero] at he
  have := LocallyConstant.congr_fun he ⟨0, trivial⟩
  exact one_ne_zero this

lemma indecomp_idem {S : C} (hs : Indecomposable S) (p : S ⟶ S) (hp : p ≫ p = p) :
    p = 0 ∨ p = 𝟙 S := by
  letI : IsIdempotentComplete C :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).2
      (fun _ _ _ => inferInstance)
  obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split S p hp
  obtain ⟨Z, j, s, hjs, hsj⟩ := IsIdempotentComplete.idempotents_split S (𝟙 S - p)
    (Idempotents.idem_of_id_sub_idem p hp)
  have hip : i ≫ p = i := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
  have hjp : j ≫ p = 0 := by
    have w : j ≫ (𝟙 S - p) = j := by rw [← hsj, ← Category.assoc, hjs, Category.id_comp]
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_self] at w
    exact w
  have his : i ≫ s = 0 := by
    have w : (𝟙 S - p) ≫ s = s := by rw [← hsj, Category.assoc, hjs, Category.comp_id]
    rw [← w, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, hip, sub_self, zero_comp]
  have hjr : j ≫ r = 0 := by
    calc
      j ≫ r = j ≫ r ≫ (i ≫ r) := by rw [hir, Category.comp_id]
      _ = (j ≫ p) ≫ r := by rw [← hri]; simp only [Category.assoc]
      _ = 0 := by rw [hjp, zero_comp]
  let iso : S ≅ Y ⊞ Z :=
    ⟨biprod.lift r s, biprod.desc i j,
      by rw [biprod.lift_desc, hri, hsj]; abel,
      by
        apply biprod.hom_ext
        · apply biprod.hom_ext'
          · simp [hir]
          · simp [hjr]
        · apply biprod.hom_ext'
          · simp [his]
          · simp [hjs]⟩
  rcases hs.2 Y Z iso with h | h
  · left; rw [← hri, h.eq_of_tgt r 0, zero_comp]
  · right
    have : 𝟙 S - p = 0 := by rw [← hsj, h.eq_of_tgt s 0, zero_comp]
    exact (sub_eq_zero.mp this).symm

set_option maxHeartbeats 1000000 in
lemma no_retract (S : C) (j : S ⟶ F) (r : F ⟶ S) (hr : j ≫ r = 𝟙 S) :
    ¬ Indecomposable S := by
  intro hs
  let e := r ≫ j
  have he : e ≫ e = e := by dsimp [e]; simp [Category.assoc, ← Category.assoc j r j, hr]
  have hn : e ≠ 0 := by
    intro h
    apply hs.1
    apply (IsZero.iff_id_eq_zero S).2
    have hh := congrArg (fun z : F ⟶ F => j ≫ z ≫ r) h
    simpa [e, ← Category.assoc, hr] using hh
  have hc : coeff e ≠ 0 := fun h => hn (end_ext e 0 (h.trans coeff_zero.symm))
  obtain ⟨x, hx⟩ : ∃ x : D ⊤, coeff e x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (LocallyConstant.ext h)
  let a := coeff e
  have hopen : IsOpen {y : D ⊤ | a y = a x} := a.isLocallyConstant.isOpen_fiber (a x)
  obtain ⟨W, hW, hWV⟩ := (Rat.isEmbedding_coe_real.isInducing.comp
    (IsInducing.subtypeVal (t := {q : ℚ | (q : ℝ) ∈ (⊤ : Opens X)}))).isOpen_iff.mp hopen
  have hxW : (x.1 : ℝ) ∈ W := by
    have hxmem : x ∈ {y : D ⊤ | a y = a x} := rfl
    rw [← hWV] at hxmem
    exact hxmem
  obtain ⟨l, u, hlu, hsub⟩ := hW.exists_Ioo_subset ⟨_, hxW⟩
  obtain ⟨t, ht, hlt, htu⟩ := exists_irrational_btwn hlu
  obtain ⟨q, hlq, hqt⟩ := exists_rat_btwn hlt
  obtain ⟨v, htv, hvu⟩ := exists_rat_btwn htu
  let q' : D ⊤ := ⟨q, trivial⟩
  let v' : D ⊤ := ⟨v, trivial⟩
  have hq : a q' = a x := by
    change q' ∈ {y | a y = a x}
    rw [← hWV]
    exact hsub ⟨hlq, hqt.trans htu⟩
  have hv : a v' = a x := by
    change v' ∈ {y | a y = a x}
    rw [← hWV]
    exact hsub ⟨hlt.trans htv, hvu⟩
  let B : Set (D ⊤) := {y | (y.1 : ℝ) < t}
  have hB : IsClopen B := by
    refine ⟨?_, isOpen_lt (Rat.continuous_coe_real.comp continuous_subtype_val) continuous_const⟩
    have hEq : B = {y | (y.1 : ℝ) ≤ t} := by
      ext y
      change ((y.1 : ℝ) < t) ↔ ((y.1 : ℝ) ≤ t)
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun he => ht ⟨y.1, he⟩)⟩
    rw [hEq]
    exact isClosed_le (Rat.continuous_coe_real.comp continuous_subtype_val) continuous_const
  let b := (1 : LocallyConstant (D ⊤) ℚ).indicator hB
  let k := mult b
  have hb (y : D ⊤) : b y = if y ∈ B then 1 else 0 :=
    LocallyConstant.indicator_apply_eq_if _ _ _
  have hk : k ≫ k = k := by
    apply end_ext
    rw [coeff_comp, coeff_mult]
    apply LocallyConstant.ext
    intro y
    change b y * b y = b y
    rw [hb]; split_ifs <;> simp
  have hcomm : k ≫ e = e ≫ k := by
    apply end_ext
    rw [coeff_comp, coeff_comp]
    exact mul_comm _ _
  let p := j ≫ k ≫ r
  have hp : p ≫ p = p := by
    calc
      p ≫ p = j ≫ k ≫ e ≫ k ≫ r := by simp [p, e, Category.assoc]
      _ = j ≫ e ≫ k ≫ k ≫ r := by rw [← Category.assoc k e, hcomm, Category.assoc]
      _ = p := by simp [p, e, ← Category.assoc, hr, hk]
  have hpe : r ≫ p ≫ j = e ≫ k := by
    calc
      r ≫ p ≫ j = e ≫ k ≫ e := by simp [p, e, Category.assoc]
      _ = e ≫ e ≫ k := by rw [hcomm]
      _ = e ≫ k := by rw [← Category.assoc, he]
  have hqB : q' ∈ B := hqt
  have hvB : v' ∉ B := not_lt.mpr htv.le
  rcases indecomp_idem hs p hp with h | h
  · have h0 : e ≫ k = 0 := by rw [← hpe, h, zero_comp, comp_zero]
    have hh := congrArg (fun g : F ⟶ F => coeff g q') h0
    change coeff (e ≫ k) q' = _ at hh
    rw [coeff_comp, coeff_mult, coeff_zero] at hh
    change b q' * a q' = 0 at hh
    rw [hb, if_pos hqB, hq, one_mul] at hh
    exact hx hh
  · have h1 : e ≫ k = e := by rw [← hpe, h, Category.id_comp]
    have hh := congrArg (fun g : F ⟶ F => coeff g v') h1
    change coeff (e ≫ k) v' = _ at hh
    rw [coeff_comp, coeff_mult] at hh
    change b v' * a v' = a v' at hh
    rw [hb, if_neg hvB, zero_mul, hv] at hh
    exact hx hh.symm

end OMA.P_mo_59509

open OMA.P_mo_59509

theorem OMA.solution : type_of% @OMA.S_mo_59509.main := by
  classical
  refine ⟨F, F_nonzero, ?_⟩
  intro ι S j hj
  by_contra hh
  push_neg at hh
  have nz := F_nonzero
  apply nz
  apply (IsZero.iff_id_eq_zero F).2
  apply Cofan.IsColimit.hom_ext hj
  intro i
  let r := Cofan.IsColimit.desc hj (fun k => if h : k = i then eqToHom (congrArg S h) else 0)
  have hr : j i ≫ r = 𝟙 (S i) := by
    change (Cofan.mk F j).inj i ≫ Cofan.IsColimit.desc hj _ = _
    rw [Cofan.IsColimit.fac]
    simp
  exact False.elim (no_retract (S i) (j i) r hr (hh i))
