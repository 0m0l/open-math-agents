import OMAStatements.S_mo_495142

namespace OMA.P_mo_495142

open CategoryTheory CategoryTheory.Limits Order Set Topology TopologicalSpace
open OMA.S_mo_495142

/-! ### Helper lemmas for finite meets in Frames and Opens -/

lemma frameHom_map_iInf_fintype {ι : Type*} [Fintype ι] {A B : Type*}
    [Order.Frame A] [Order.Frame B] (h : FrameHom A B) (f : ι → A) :
    h (⨅ i, f i) = ⨅ i, h (f i) := by
  have h1 : (⨅ i : ι, f i) = Finset.univ.inf f := by
    rw [Finset.inf_eq_iInf]
    simp
  have h2 : (⨅ i : ι, h (f i)) = Finset.univ.inf (fun i => h (f i)) := by
    rw [Finset.inf_eq_iInf]
    simp
  rw [h1, h2]
  exact map_finset_inf h Finset.univ f

lemma opens_mem_iInf_fintype {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X]
    (f : ι → Opens X) (x : X) :
    x ∈ (⨅ i, f i : Opens X) ↔ ∀ i, x ∈ f i := by
  have h1 : (⨅ i : ι, f i) = Finset.univ.inf f := by
    rw [Finset.inf_eq_iInf]
    simp
  rw [h1]
  have hfin : ∀ (s : Finset ι), x ∈ (s.inf f : Opens X) ↔ ∀ i ∈ s, x ∈ f i := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.inf_cons, Opens.mem_inf, ih, Finset.mem_cons, forall_eq_or_imp]
  simpa using hfin Finset.univ

lemma frame_finset_inf_iSup_eq {ι : Type*} {α : ι → Type*} {M : Type*} [Order.Frame M]
    (s : Finset ι) (f : ∀ i : ι, α i → M) :
    s.inf (fun i => ⨆ j : α i, f i j) =
      ⨆ (c : ∀ i : s, α i.1), s.attach.inf (fun i => f i.1 (c i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.inf_empty]
    refine le_antisymm ?_ le_top
    exact le_iSup_of_le (fun i => False.elim (Finset.notMem_empty i.1 i.2)) le_rfl
  | cons a s ha ih =>
    rw [Finset.inf_cons, ih, iSup_inf_eq]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun c => ?_
      let c' : ∀ i : Finset.cons a s ha, α i.1 := fun i =>
        if hi : i.1 = a then cast (congrArg α hi.symm) x else c ⟨i.1, by
          rcases Finset.mem_cons.mp i.2 with h | h
          · exact absurd h hi
          · exact h⟩
      refine le_iSup_of_le c' ?_
      refine Finset.le_inf fun i _ => ?_
      by_cases hi : i.1 = a
      · rcases i with ⟨i, hi'⟩
        dsimp at hi
        subst hi
        simp only [c', dite_true]
        exact inf_le_left
      · have his : i.1 ∈ s := by
          rcases Finset.mem_cons.mp i.2 with h | h
          · exact absurd h hi
          · exact h
        refine inf_le_right.trans ?_
        have hle := Finset.inf_le (f := fun j : s => f j.1 (c j))
          (Finset.mem_attach s ⟨i.1, his⟩)
        simpa [c', hi] using hle
    · refine iSup_le fun c' => ?_
      refine le_iSup_of_le (c' ⟨a, Finset.mem_cons_self a s⟩) ?_
      rw [inf_iSup_eq]
      let c : ∀ i : s, α i.1 := fun i => c' ⟨i.1, Finset.mem_cons.mpr (Or.inr i.2)⟩
      refine le_iSup_of_le c ?_
      refine le_inf ?_ ?_
      · exact Finset.inf_le (f := fun i : Finset.cons a s ha => f i.1 (c' i))
          (Finset.mem_attach _ ⟨a, Finset.mem_cons_self a s⟩)
      · refine Finset.le_inf fun i _ => ?_
        exact Finset.inf_le (f := fun j : Finset.cons a s ha => f j.1 (c' j))
          (Finset.mem_attach _ ⟨i.1, Finset.mem_cons.mpr (Or.inr i.2)⟩)

lemma frame_iInf_iSup_eq {ι : Type*} [Fintype ι] {α : ι → Type*} {M : Type*} [Order.Frame M]
    (f : ∀ i : ι, α i → M) :
    (⨅ i : ι, ⨆ j : α i, f i j) = ⨆ (c : ∀ i : ι, α i), ⨅ i : ι, f i (c i) := by
  have h1 : (⨅ i : ι, ⨆ j : α i, f i j) = Finset.univ.inf (fun i => ⨆ j : α i, f i j) := by
    rw [Finset.inf_eq_iInf]; simp
  rw [h1, frame_finset_inf_iSup_eq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun c => ?_
    refine le_iSup_of_le (fun i => c ⟨i, Finset.mem_univ i⟩) ?_
    refine le_iInf fun i => ?_
    exact Finset.inf_le (f := fun j : Finset.univ => f j.1 (c j))
      (Finset.mem_attach _ ⟨i, Finset.mem_univ i⟩)
  · refine iSup_le fun c => ?_
    refine le_iSup_of_le (fun i => c i.1) ?_
    refine Finset.le_inf fun i _ => iInf_le _ i.1

/-! ### Section 1: Homeomorphism `ℚ ≃ₜ QUnit` -/

abbrev IUnit : Type := Set.Icc (0 : ℝ) 1

def qSet : Set IUnit :=
  {x : IUnit | ∃ q : ℚ, (q : ℝ) = x.1 ∧ 0 < q ∧ q < 1}

abbrev QUnit : Type := {x : IUnit // x ∈ qSet}

def qUnitValMap : C(QUnit, IUnit) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma rat_cast_isometry : Isometry (Rat.cast : ℚ → ℝ) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [Rat.dist_eq, Real.dist_eq]

lemma qSet_dense : Dense qSet := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  rw [Metric.isOpen_iff] at hV
  rcases hV x.1 hxU with ⟨ε, hε, hball⟩
  have hlo : max (0 : ℝ) (x.1 - ε / 2) < min (1 : ℝ) (x.1 + ε / 2) := by
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rcases exists_rat_btwn hlo with ⟨q, hq1, hq2⟩
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq1' : (q : ℝ) < (1 : ℝ) := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hqI : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq0, le_of_lt hq1'⟩
  have hqV : (q : ℝ) ∈ V := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right (0 : ℝ) (x.1 - ε / 2)]
    · linarith [min_le_right (1 : ℝ) (x.1 + ε / 2)]
  refine ⟨⟨(q : ℝ), hqI⟩, hqV, q, rfl, ?_, ?_⟩
  · exact_mod_cast hq0
  · exact_mod_cast hq1'

def ratToQUnitFun (q : ℚ) : QUnit :=
  let r : ℚ := (1 : ℚ) / 2 + q / (2 * (1 + |q|))
  have hden : (0 : ℚ) < 1 + |q| := by positivity
  have hlt1 : -((1 : ℚ) + |q|) < q := by linarith [neg_abs_le q]
  have hlt2 : q < (1 : ℚ) + |q| := by linarith [le_abs_self q]
  have hr0 : (0 : ℚ) < r := by
    dsimp [r]
    have h1 : -(1 : ℚ) / 2 < q / (2 * (1 + |q|)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hr1 : r < 1 := by
    dsimp [r]
    have h1 : q / (2 * (1 + |q|)) < (1 : ℚ) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  ⟨⟨(r : ℝ), ⟨by exact_mod_cast le_of_lt hr0, by exact_mod_cast le_of_lt hr1⟩⟩,
    ⟨r, rfl, hr0, hr1⟩⟩

noncomputable def qUnitToRatFun (y : QUnit) : ℚ :=
  let q := y.2.choose
  let t : ℚ := 2 * q - 1
  t / (1 - |t|)

lemma ratToQUnit_inv (q : ℚ) : qUnitToRatFun (ratToQUnitFun q) = q := by
  dsimp [qUnitToRatFun, ratToQUnitFun]
  set r : ℚ := (1 : ℚ) / 2 + q / (2 * (1 + |q|))
  have hq : (ratToQUnitFun q).2.choose = r := by
    have hc := (ratToQUnitFun q).2.choose_spec.1
    exact Rat.cast_injective (α := ℝ) hc
  change (2 * (ratToQUnitFun q).2.choose - 1) / (1 - |2 * (ratToQUnitFun q).2.choose - 1|) = q
  rw [hq]
  have hden : (0 : ℚ) < 1 + |q| := by positivity
  have ht : 2 * r - 1 = q / (1 + |q|) := by
    dsimp [r]; field_simp; ring
  rw [ht, abs_div, abs_of_pos hden]
  have h1 : 1 - |q| / (1 + |q|) = 1 / (1 + |q|) := by
    field_simp; ring
  rw [h1]
  field_simp

lemma qUnitToRat_inv (y : QUnit) : ratToQUnitFun (qUnitToRatFun y) = y := by
  apply Subtype.ext
  apply Subtype.ext
  set q : ℚ := y.2.choose
  have hqx : (q : ℝ) = y.1.1 := y.2.choose_spec.1
  have hq0 : 0 < q := y.2.choose_spec.2.1
  have hq1 : q < 1 := y.2.choose_spec.2.2
  have hrat : (1 : ℚ) / 2 + qUnitToRatFun y / (2 * (1 + |qUnitToRatFun y|)) = q := by
    change (1 : ℚ) / 2 + ((2 * q - 1) / (1 - |2 * q - 1|)) /
        (2 * (1 + |(2 * q - 1) / (1 - |2 * q - 1|)|)) = q
    set t : ℚ := 2 * q - 1
    have ht1 : |t| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hden : (0 : ℚ) < 1 - |t| := by linarith
    rw [abs_div, abs_of_pos hden]
    have h1 : 1 + |t| / (1 - |t|) = 1 / (1 - |t|) := by
      field_simp; ring
    rw [h1]
    have h2 : (t / (1 - |t|)) / (2 * (1 / (1 - |t|))) = t / 2 := by
      field_simp
    rw [h2]
    dsimp [t]; ring
  calc
    (ratToQUnitFun (qUnitToRatFun y)).1.1
        = (((1 : ℚ) / 2 + qUnitToRatFun y / (2 * (1 + |qUnitToRatFun y|)) : ℚ) : ℝ) := rfl
    _ = (q : ℝ) := by rw [hrat]
    _ = y.1.1 := hqx

lemma continuous_ratToQUnitFun : Continuous ratToQUnitFun := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hc : Continuous (Rat.cast : ℚ → ℝ) := rat_cast_isometry.continuous
  have hcont : Continuous (fun q : ℚ => (1 : ℝ) / 2 + (q : ℝ) / (2 * (1 + |(q : ℝ)|))) :=
    continuous_const.add
      (hc.div (continuous_const.mul (continuous_const.add hc.abs)) (fun q => by positivity))
  refine hcont.congr fun q => ?_
  simp

lemma continuous_qUnitToRatFun : Continuous qUnitToRatFun := by
  rw [rat_cast_isometry.isUniformInducing.isInducing.continuous_iff]
  have hc : Continuous (fun y : QUnit => y.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hnum : Continuous (fun y : QUnit => 2 * y.1.1 - 1) :=
    (continuous_const.mul hc).sub continuous_const
  have hcont : Continuous (fun y : QUnit => (2 * y.1.1 - 1) / (1 - |2 * y.1.1 - 1|)) := by
    refine hnum.div (continuous_const.sub hnum.abs) (fun y => ?_)
    rcases y.2 with ⟨q, hq, hq0, hq1⟩
    have h0 : (0 : ℝ) < y.1.1 := by rw [← hq]; exact_mod_cast hq0
    have h1 : y.1.1 < (1 : ℝ) := by rw [← hq]; exact_mod_cast hq1
    have habs : |2 * y.1.1 - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
    linarith
  refine hcont.congr fun y => ?_
  dsimp [qUnitToRatFun]
  have h := y.2.choose_spec.1
  push_cast [h]
  rfl

noncomputable def ratHomeomorphQUnit : ℚ ≃ₜ QUnit where
  toFun := ratToQUnitFun
  invFun := qUnitToRatFun
  left_inv := ratToQUnit_inv
  right_inv := qUnitToRat_inv
  continuous_toFun := continuous_ratToQUnitFun
  continuous_invFun := continuous_qUnitToRatFun

noncomputable def ratLocaleIsoQUnit :
    ratLocale ≅ topToLocale.obj (TopCat.of QUnit) :=
  topToLocale.mapIso (TopCat.isoOfHomeo ratHomeomorphQUnit)

/-! ### Section 2: Spatial Nuclei and `QPowFrame n` -/

def spatialNucleus {X : Type*} [TopologicalSpace X] (A : Set X) : Nucleus (Opens X) where
  toFun W := ⟨interior ((W : Set X) ∪ Aᶜ), isOpen_interior⟩
  map_inf' U V := by
    ext x
    change x ∈ interior (((U : Set X) ∩ V) ∪ Aᶜ) ↔
      x ∈ interior ((U : Set X) ∪ Aᶜ) ∩ interior ((V : Set X) ∪ Aᶜ)
    rw [inter_union_distrib_right, interior_inter]
  idempotent' W := by
    change interior (interior ((W : Set X) ∪ Aᶜ) ∪ Aᶜ) ⊆ interior ((W : Set X) ∪ Aᶜ)
    refine interior_mono ?_
    rintro x (hx | hx)
    · exact interior_subset hx
    · exact Or.inr hx
  le_apply' W := by
    change (W : Set X) ⊆ interior ((W : Set X) ∪ Aᶜ)
    exact interior_maximal subset_union_left W.isOpen

lemma spatialNucleus_eq_iff_closure {X : Type*} [TopologicalSpace X] (A : Set X) (W : Opens X) :
    spatialNucleus A W = W ↔ closure ((W : Set X)ᶜ ∩ A) = (W : Set X)ᶜ := by
  constructor
  · intro h
    have h1 : interior ((W : Set X) ∪ Aᶜ) = (W : Set X) := congrArg SetLike.coe h
    have h2 : ((W : Set X) ∪ Aᶜ)ᶜ = (W : Set X)ᶜ ∩ A := by
      rw [compl_union, compl_compl]
    rw [← h2, closure_compl, h1]
  · intro h
    ext x
    change x ∈ interior ((W : Set X) ∪ Aᶜ) ↔ x ∈ (W : Set X)
    have h2 : (W : Set X) ∪ Aᶜ = ((W : Set X)ᶜ ∩ A)ᶜ := by
      rw [compl_inter, compl_compl]
    rw [h2, interior_compl, h, compl_compl]

abbrev Cube (n : ℕ) : Type := Fin n → IUnit

def cubeProjMap (n : ℕ) (i : Fin n) : C(Cube n, IUnit) :=
  ⟨fun x => x i, continuous_apply i⟩

def sliceSet (n : ℕ) (i : Fin n) : Set (Cube n) :=
  {x : Cube n | x i ∈ qSet}

lemma sliceSet_dense (n : ℕ) (i : Fin n) : Dense (sliceSet n i) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  rcases hU x hxU with ⟨I, u, hu, hsub⟩
  by_cases hi : i ∈ I
  · rcases qSet_dense.inter_open_nonempty (u i) (hu i hi).1 ⟨x i, (hu i hi).2⟩ with ⟨y, hyu, hyq⟩
    refine ⟨Function.update x i y, hsub ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; simpa using hyu
      · simp [hji, (hu j hj).2]
    · simp [sliceSet, hyq]
  · rcases qSet_dense.nonempty with ⟨y, hyq⟩
    refine ⟨Function.update x i y, hsub ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji, (hu j hj).2]
    · simp [sliceSet, hyq]

def QPowSublocale (n : ℕ) : Sublocale (Opens (Cube n)) where
  carrier := {W : Opens (Cube n) | ∀ i : Fin n, spatialNucleus (sliceSet n i) W = W}
  sInf_mem' s hs i := by
    have hmem : ∀ W ∈ s, W ∈ (spatialNucleus (sliceSet n i)).toSublocale :=
      fun W hW => ⟨W, hs hW i⟩
    rcases (spatialNucleus (sliceSet n i)).toSublocale.sInf_mem hmem with ⟨V, hV⟩
    rw [← hV, Nucleus.idempotent]
  himp_mem' a b hb i := by
    have hmem : b ∈ (spatialNucleus (sliceSet n i)).toSublocale := ⟨b, hb i⟩
    rcases (spatialNucleus (sliceSet n i)).toSublocale.himp_mem (a := a) hmem with ⟨V, hV⟩
    rw [← hV, Nucleus.idempotent]

abbrev QPowFrame (n : ℕ) : Type := QPowSublocale n

abbrev QPowLocale (n : ℕ) : Locale.{0} := Locale.of (QPowFrame n)

abbrev jPow (n : ℕ) : Nucleus (Opens (Cube n)) := (QPowSublocale n).toNucleus

lemma mem_QPowSublocale_iff (n : ℕ) (W : Opens (Cube n)) :
    W ∈ QPowSublocale n ↔ ∀ i : Fin n, spatialNucleus (sliceSet n i) W = W :=
  Iff.rfl

lemma bot_mem_QPowSublocale (n : ℕ) : (⊥ : Opens (Cube n)) ∈ QPowSublocale n := by
  intro i
  rw [spatialNucleus_eq_iff_closure]
  simp [(sliceSet_dense n i).closure_eq]

lemma QPowFrame_bot_val (n : ℕ) : ((⊥ : QPowFrame n) : Opens (Cube n)) = ⊥ := by
  have h : (⟨⊥, bot_mem_QPowSublocale n⟩ : QPowFrame n) = ⊥ :=
    eq_bot_iff.mpr (show (⊥ : Opens (Cube n)) ≤ (⊥ : QPowFrame n).val from bot_le)
  exact congrArg Subtype.val h.symm

lemma QPowFrame_top_ne_bot (n : ℕ) : (⊤ : QPowFrame n) ≠ ⊥ := by
  intro h
  have hval := congrArg Subtype.val h
  rw [QPowFrame_bot_val] at hval
  have hmem : (fun _ : Fin n => (⟨0, by norm_num, by norm_num⟩ : IUnit)) ∈
      ((⊤ : QPowFrame n) : Opens (Cube n)) := trivial
  rw [hval] at hmem
  exact hmem

lemma toSublocale_jPow (n : ℕ) : (jPow n).toSublocale = QPowSublocale n := by
  ext W
  constructor
  · rintro ⟨y, rfl⟩
    exact ((QPowSublocale n).restrict y).2
  · intro hW
    exact ⟨W, congrArg Subtype.val ((QPowSublocale n).restrict_of_mem hW)⟩

lemma spatialNucleus_le_jPow (n : ℕ) (i : Fin n) :
    spatialNucleus (sliceSet n i) ≤ jPow n := by
  rw [← Nucleus.toSublocale_le_toSublocale, toSublocale_jPow]
  intro W hW
  exact ⟨W, hW i⟩

lemma jPow_le_of_forall_spatialNucleus_le {n : ℕ} {j : Nucleus (Opens (Cube n))}
    (h : ∀ i : Fin n, spatialNucleus (sliceSet n i) ≤ j) :
    jPow n ≤ j := by
  rw [← Nucleus.toSublocale_le_toSublocale, toSublocale_jPow]
  intro W hW
  rcases hW with ⟨V, rfl⟩
  intro i
  exact le_antisymm (by simpa using h i (j V)) (spatialNucleus (sliceSet n i)).le_apply

/-- Lift an open set `U` of `QUnit` to its largest open representative in `IUnit`. -/
def liftOpenQUnit (U : Opens QUnit) : Opens IUnit :=
  ⟨interior ((Subtype.val '' (U : Set QUnit)) ∪ qSetᶜ), isOpen_interior⟩

lemma comap_liftOpenQUnit (U : Opens QUnit) :
    Opens.comap qUnitValMap (liftOpenQUnit U) = U := by
  rcases isOpen_induced_iff.mp U.isOpen with ⟨V, hV, hVU⟩
  have heq : (Subtype.val '' (U : Set QUnit)) ∪ qSetᶜ = V ∪ qSetᶜ := by
    ext x
    by_cases hx : x ∈ qSet
    · simp only [mem_union, mem_image, mem_compl_iff, hx, not_true_eq_false, or_false]
      constructor
      · rintro ⟨⟨y, hy⟩, hyU, rfl⟩
        have : ⟨y, hy⟩ ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hyU
        exact this
      · intro hxV
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        rw [← hVU]; exact hxV
    · simp [hx]
  ext ⟨x, hx⟩
  simp only [Opens.comap, qUnitValMap, liftOpenQUnit, heq]
  constructor
  · intro h
    have h1 := interior_subset h
    rcases h1 with hV' | hnc
    · rw [← hVU]; exact hV'
    · exact absurd hx hnc
  · intro h
    have hxV : x ∈ V := by rw [← hVU] at h; exact h
    exact interior_maximal subset_union_left hV hxV

lemma spatialNucleus_comap_eq {n : ℕ} (i : Fin n) {V₁ V₂ : Opens IUnit}
    (h : Opens.comap qUnitValMap V₁ = Opens.comap qUnitValMap V₂) :
    spatialNucleus (sliceSet n i) (Opens.comap (cubeProjMap n i) V₁) =
      spatialNucleus (sliceSet n i) (Opens.comap (cubeProjMap n i) V₂) := by
  have hset : ((Opens.comap (cubeProjMap n i) V₁ : Opens (Cube n)) : Set (Cube n)) ∪ (sliceSet n i)ᶜ =
      ((Opens.comap (cubeProjMap n i) V₂ : Opens (Cube n)) : Set (Cube n)) ∪ (sliceSet n i)ᶜ := by
    ext y
    by_cases hy : y i ∈ qSet
    · have hmem : y i ∈ (V₁ : Set IUnit) ↔ y i ∈ (V₂ : Set IUnit) := by
        have := congrArg (fun S : Opens QUnit => (⟨y i, hy⟩ : QUnit) ∈ S) h
        simpa [Opens.comap, qUnitValMap] using this
      simp [sliceSet, Opens.comap, cubeProjMap, hy, hmem]
    · simp [sliceSet, hy]
  ext x
  change x ∈ interior (((Opens.comap (cubeProjMap n i) V₁ : Opens (Cube n)) : Set (Cube n)) ∪ (sliceSet n i)ᶜ) ↔
    x ∈ interior (((Opens.comap (cubeProjMap n i) V₂ : Opens (Cube n)) : Set (Cube n)) ∪ (sliceSet n i)ᶜ)
  rw [hset]

lemma restrict_comap_eq {n : ℕ} (i : Fin n) {V₁ V₂ : Opens IUnit}
    (h : Opens.comap qUnitValMap V₁ = Opens.comap qUnitValMap V₂) :
    (QPowSublocale n).restrict (Opens.comap (cubeProjMap n i) V₁) =
      (QPowSublocale n).restrict (Opens.comap (cubeProjMap n i) V₂) := by
  apply Subtype.ext
  change jPow n (Opens.comap (cubeProjMap n i) V₁) =
    jPow n (Opens.comap (cubeProjMap n i) V₂)
  have h1 : jPow n (spatialNucleus (sliceSet n i) (Opens.comap (cubeProjMap n i) V₁)) =
      jPow n (Opens.comap (cubeProjMap n i) V₁) :=
    le_antisymm (by simpa using (jPow n).monotone (spatialNucleus_le_jPow n i _))
      ((jPow n).monotone (spatialNucleus (sliceSet n i)).le_apply)
  have h2 : jPow n (spatialNucleus (sliceSet n i) (Opens.comap (cubeProjMap n i) V₂)) =
      jPow n (Opens.comap (cubeProjMap n i) V₂) :=
    le_antisymm (by simpa using (jPow n).monotone (spatialNucleus_le_jPow n i _))
      ((jPow n).monotone (spatialNucleus (sliceSet n i)).le_apply)
  rw [← h1, ← h2, spatialNucleus_comap_eq i h]

def qPowProj (n : ℕ) (i : Fin n) : FrameHom (Opens QUnit) (QPowFrame n) where
  toFun U := (QPowSublocale n).restrict (Opens.comap (cubeProjMap n i) (liftOpenQUnit U))
  map_inf' U V := by
    rw [← map_inf]
    have hinf : Opens.comap (cubeProjMap n i) (liftOpenQUnit U) ⊓
        Opens.comap (cubeProjMap n i) (liftOpenQUnit V) =
        Opens.comap (cubeProjMap n i) (liftOpenQUnit U ⊓ liftOpenQUnit V) := rfl
    rw [hinf]
    apply restrict_comap_eq i
    rw [comap_liftOpenQUnit]
    ext x
    change x ∈ U ⊓ V ↔ x ∈ Opens.comap qUnitValMap (liftOpenQUnit U) ⊓
      Opens.comap qUnitValMap (liftOpenQUnit V)
    rw [comap_liftOpenQUnit, comap_liftOpenQUnit]
  map_top' := by
    rw [← map_top (QPowSublocale n).restrict]
    have htop : (⊤ : Opens (Cube n)) = Opens.comap (cubeProjMap n i) ⊤ := rfl
    rw [htop]
    apply restrict_comap_eq i
    rw [comap_liftOpenQUnit]
    rfl
  map_sSup' S := by
    have hU : Opens.comap qUnitValMap (sSup (liftOpenQUnit '' S)) = sSup S := by
      ext x
      change x.1 ∈ sSup (liftOpenQUnit '' S) ↔ x ∈ sSup S
      simp only [Opens.mem_sSup, mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨U, hUS, hx⟩
        refine ⟨U, hUS, ?_⟩
        rw [← comap_liftOpenQUnit U]; exact hx
      · rintro ⟨U, hUS, hx⟩
        refine ⟨U, hUS, ?_⟩
        rw [← comap_liftOpenQUnit U] at hx; exact hx
    have h1 := restrict_comap_eq i (V₁ := liftOpenQUnit (sSup S))
      (V₂ := sSup (liftOpenQUnit '' S)) (by rw [comap_liftOpenQUnit, hU])
    rw [h1]
    have h2 : Opens.comap (cubeProjMap n i) (sSup (liftOpenQUnit '' S)) =
        sSup ((fun U => Opens.comap (cubeProjMap n i) (liftOpenQUnit U)) '' S) := by
      ext x
      change x i ∈ sSup (liftOpenQUnit '' S) ↔
        x ∈ sSup ((fun U => Opens.comap (cubeProjMap n i) (liftOpenQUnit U)) '' S)
      simp only [Opens.mem_sSup, mem_image, exists_exists_and_eq_and]
      rfl
    rw [h2, map_sSup, ← Set.image_comp]
    rfl

lemma qPowProj_comap (n : ℕ) (i : Fin n) (V : Opens IUnit) :
    qPowProj n i (Opens.comap qUnitValMap V) =
      (QPowSublocale n).restrict (Opens.comap (cubeProjMap n i) V) :=
  restrict_comap_eq i (comap_liftOpenQUnit _)

/-! ### Section 3: Universal Property of `QPowFrame n` -/

lemma box_cover_le : ∀ {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M)
    (U : Fin n → Opens IUnit) (K : Fin n → Set IUnit)
    (_ : ∀ i, (U i : Set IUnit) ⊆ K i)
    {ι : Type*} [Fintype ι] (A : ι → Fin n → Opens IUnit)
    (_ : Set.univ.pi K ⊆ ⋃ r : ι, Set.univ.pi fun i => (A r i : Set IUnit)),
    (⨅ i : Fin n, g i (Opens.comap qUnitValMap (U i))) ≤
      ⨆ r : ι, ⨅ i : Fin n, g i (Opens.comap qUnitValMap (A r i))
  | 0, M, _, g, U, K, _, ι, _, A, hcov => by
    have hmem : (Fin.elim0 : Fin 0 → IUnit) ∈ Set.univ.pi K := fun i _ => i.elim0
    rcases mem_iUnion.mp (hcov hmem) with ⟨r, _⟩
    exact le_iSup_of_le r (by simp)
  | n + 1, M, _, g, U, K, hUK, ι, _, A, hcov => by
    classical
    have hUlast : Opens.comap qUnitValMap (U (Fin.last n)) ≤
        ⨆ (y : K (Fin.last n)),
          Opens.comap qUnitValMap
            (⨅ (r : {r : ι // y.1 ∈ (A r (Fin.last n) : Set IUnit)}), A r.1 (Fin.last n)) := by
      intro x hx
      have hyK : x.1 ∈ K (Fin.last n) := hUK (Fin.last n) hx
      change x ∈ ⨆ (y : K (Fin.last n)),
        Opens.comap qUnitValMap
          (⨅ (r : {r : ι // y.1 ∈ (A r (Fin.last n) : Set IUnit)}), A r.1 (Fin.last n))
      rw [Opens.mem_iSup]
      refine ⟨⟨x.1, hyK⟩, ?_⟩
      change x.1 ∈ (⨅ r : {r : ι // x.1 ∈ (A r (Fin.last n) : Set IUnit)}, A r.1 (Fin.last n))
      rw [opens_mem_iInf_fintype]
      exact fun r => r.2
    have hsplit : (⨅ i : Fin (n + 1), g i (Opens.comap qUnitValMap (U i))) =
        (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (U i.castSucc))) ⊓
          g (Fin.last n) (Opens.comap qUnitValMap (U (Fin.last n))) := by
      refine le_antisymm
        (le_inf (le_iInf fun i => iInf_le _ i.castSucc) (iInf_le _ (Fin.last n)))
        (le_iInf fun i => Fin.lastCases inf_le_right (fun j => inf_le_left.trans (iInf_le _ j)) i)
    rw [hsplit]
    calc
      (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (U i.castSucc))) ⊓
          g (Fin.last n) (Opens.comap qUnitValMap (U (Fin.last n)))
        ≤ (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (U i.castSucc))) ⊓
            ⨆ (y : K (Fin.last n)),
              g (Fin.last n) (Opens.comap qUnitValMap
                (⨅ (r : {r : ι // y.1 ∈ (A r (Fin.last n) : Set IUnit)}), A r.1 (Fin.last n))) := by
          refine inf_le_inf_left _ ?_
          rw [← map_iSup]
          exact OrderHomClass.mono (g (Fin.last n)) hUlast
      _ = ⨆ (y : K (Fin.last n)),
            (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (U i.castSucc))) ⊓
              g (Fin.last n) (Opens.comap qUnitValMap
                (⨅ (r : {r : ι // y.1 ∈ (A r (Fin.last n) : Set IUnit)}), A r.1 (Fin.last n))) := by
          rw [inf_iSup_eq]
      _ ≤ ⨆ r : ι, ⨅ i : Fin (n + 1), g i (Opens.comap qUnitValMap (A r i)) := by
          refine iSup_le fun y => ?_
          let J := {r : ι // y.1 ∈ (A r (Fin.last n) : Set IUnit)}
          have hcov' : Set.univ.pi (fun i : Fin n => K i.castSucc) ⊆
              ⋃ r : J, Set.univ.pi fun i : Fin n => (A r.1 i.castSucc : Set IUnit) := by
            intro x hx
            let x' : Fin (n + 1) → IUnit := Fin.snoc x y.1
            have hx' : x' ∈ Set.univ.pi K := by
              intro i _
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [x', y.2]
              · simpa [x'] using hx j (mem_univ j)
            rcases mem_iUnion.mp (hcov hx') with ⟨r, hr⟩
            have hry : y.1 ∈ (A r (Fin.last n) : Set IUnit) := by
              have := hr (Fin.last n) (mem_univ _)
              simpa [x'] using this
            refine mem_iUnion.mpr ⟨⟨r, hry⟩, fun j _ => ?_⟩
            have := hr j.castSucc (mem_univ _)
            simpa [x'] using this
          have hIH := box_cover_le (n := n) (fun i => g i.castSucc)
            (fun i => U i.castSucc) (fun i => K i.castSucc) (fun i => hUK i.castSucc)
            (ι := J) (fun r i => A r.1 i.castSucc) hcov'
          let O : Opens IUnit := ⨅ r : J, A r.1 (Fin.last n)
          calc
            (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (U i.castSucc))) ⊓
                g (Fin.last n) (Opens.comap qUnitValMap O)
              ≤ (⨆ r : J, ⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (A r.1 i.castSucc))) ⊓
                  g (Fin.last n) (Opens.comap qUnitValMap O) :=
                inf_le_inf_right _ hIH
            _ = ⨆ r : J,
                  (⨅ i : Fin n, g i.castSucc (Opens.comap qUnitValMap (A r.1 i.castSucc))) ⊓
                    g (Fin.last n) (Opens.comap qUnitValMap O) := by
                rw [iSup_inf_eq]
            _ ≤ ⨆ r : ι, ⨅ i : Fin (n + 1), g i (Opens.comap qUnitValMap (A r i)) := by
                refine iSup_le fun r => le_iSup_of_le r.1 ?_
                refine le_iInf fun i => Fin.lastCases ?_ (fun j => inf_le_left.trans (iInf_le _ j)) i
                refine inf_le_right.trans ?_
                apply OrderHomClass.mono (g (Fin.last n))
                intro z hz
                have : O ≤ A r.1 (Fin.last n) := iInf_le _ r
                exact this hz

lemma exists_open_closure_subset_IUnit {V : Opens IUnit} {x : IUnit} (hx : x ∈ V) :
    ∃ U : Opens IUnit, x ∈ U ∧ closure (U : Set IUnit) ⊆ (V : Set IUnit) := by
  rcases Metric.isOpen_iff.mp V.isOpen x hx with ⟨ε, hε, hball⟩
  refine ⟨⟨Metric.ball x (ε / 2), Metric.isOpen_ball⟩, Metric.mem_ball_self (by positivity), ?_⟩
  exact Subset.trans Metric.closure_ball_subset_closedBall
    (Subset.trans (Metric.closedBall_subset_ball (by linarith)) hball)

noncomputable def qPowLiftAux {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M) : FrameHom (Opens (Cube n)) M where
  toFun W :=
    ⨆ (V : Fin n → Opens IUnit) (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W : Set (Cube n))),
      ⨅ i : Fin n, g i (Opens.comap qUnitValMap (V i))
  map_top' := by
    refine le_antisymm le_top ?_
    refine le_iSup₂_of_le (fun _ => (⊤ : Opens IUnit)) (fun _ _ => trivial) ?_
    simp
  map_inf' W₁ W₂ := by
    refine le_antisymm ?_ ?_
    · refine le_inf ?_ ?_
      · exact iSup₂_le fun V hV => le_iSup₂_of_le V (hV.trans inter_subset_left) le_rfl
      · exact iSup₂_le fun V hV => le_iSup₂_of_le V (hV.trans inter_subset_right) le_rfl
    · rw [iSup_inf_eq]
      refine iSup_le fun V₁ => ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hV₁ => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun V₂ => ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hV₂ => ?_
      have hsub : (Set.univ.pi fun i => ((V₁ i ⊓ V₂ i : Opens IUnit) : Set IUnit)) ⊆
          ((W₁ ⊓ W₂ : Opens (Cube n)) : Set (Cube n)) := by
        intro x hx
        exact ⟨hV₁ (fun i hi => (hx i hi).1), hV₂ (fun i hi => (hx i hi).2)⟩
      refine le_iSup₂_of_le (fun i => V₁ i ⊓ V₂ i) hsub ?_
      rw [← iInf_inf_eq]
      refine le_iInf fun i => ?_
      have hle := iInf_le (fun j => g j (Opens.comap qUnitValMap (V₁ j)) ⊓
        g j (Opens.comap qUnitValMap (V₂ j))) i
      simpa only [← map_inf] using hle
  map_sSup' S := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun V hV => ?_
      have hV_eq : ∀ i : Fin n, Opens.comap qUnitValMap (V i) =
          ⨆ (U : {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V i : Set IUnit)}),
            Opens.comap qUnitValMap U.1 := by
        intro i
        ext ⟨x, hx⟩
        change x ∈ V i ↔ ⟨x, hx⟩ ∈ ⨆ (U : {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V i : Set IUnit)}),
          Opens.comap qUnitValMap U.1
        rw [Opens.mem_iSup]
        constructor
        · intro hxV
          rcases exists_open_closure_subset_IUnit hxV with ⟨U, hxU, hcl⟩
          exact ⟨⟨U, hcl⟩, hxU⟩
        · rintro ⟨⟨U, hcl⟩, hxU⟩
          exact hcl (subset_closure hxU)
      have hterm : (⨅ i : Fin n, g i (Opens.comap qUnitValMap (V i))) =
          ⨆ (U : ∀ i : Fin n, {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V i : Set IUnit)}),
            ⨅ i : Fin n, g i (Opens.comap qUnitValMap (U i).1) := by
        have h1 : ∀ i : Fin n, g i (Opens.comap qUnitValMap (V i)) =
            ⨆ (U : {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V i : Set IUnit)}),
              g i (Opens.comap qUnitValMap U.1) := by
          intro i; rw [hV_eq i, map_iSup]
        simp_rw [h1]
        exact frame_iInf_iSup_eq _
      rw [hterm]
      refine iSup_le fun U => ?_
      let K : Fin n → Set IUnit := fun i => closure ((U i).1 : Set IUnit)
      have hKcomp : IsCompact (Set.univ.pi K) :=
        isCompact_univ_pi fun i => isClosed_closure.isCompact
      have hKsub : Set.univ.pi K ⊆ ⋃ W ∈ S, (W : Set (Cube n)) := by
        intro x hx
        have hxV : x ∈ Set.univ.pi (fun i => (V i : Set IUnit)) :=
          fun i _ => (U i).2 (hx i (mem_univ i))
        have hxS : x ∈ sSup S := hV hxV
        rcases Opens.mem_sSup.mp hxS with ⟨W, hWS, hxW⟩
        exact mem_iUnion₂.mpr ⟨W, hWS, hxW⟩
      have hex : ∀ x : Cube n, x ∈ Set.univ.pi K →
          ∃ (W : Opens (Cube n)) (_ : W ∈ S) (A : Fin n → Opens IUnit),
            x ∈ (Set.univ.pi fun i => (A i : Set IUnit)) ∧
            (Set.univ.pi fun i => (A i : Set IUnit)) ⊆ (W : Set (Cube n)) := by
        intro x hx
        rcases mem_iUnion₂.mp (hKsub hx) with ⟨W, hWS, hxW⟩
        rcases (isOpen_pi_iff.mp W.isOpen) x hxW with ⟨I, u, hu, hsub⟩
        classical
        let A : Fin n → Opens IUnit := fun i =>
          if hi : i ∈ I then ⟨u i, (hu i hi).1⟩ else ⊤
        refine ⟨W, hWS, A, ?_, ?_⟩
        · intro i _
          by_cases hi : i ∈ I
          · simp [A, hi, (hu i hi).2]
          · simp [A, hi]
        · intro y hy
          refine hsub fun i hi => ?_
          have hi' : i ∈ I := Finset.mem_coe.mp hi
          have h1 : y i ∈ (A i : Set IUnit) := hy i (mem_univ i)
          dsimp only [A] at h1
          rw [dif_pos hi'] at h1
          exact h1
      let BoxData := {p : (Opens (Cube n)) × (Fin n → Opens IUnit) //
        p.1 ∈ S ∧ (Set.univ.pi fun i => (p.2 i : Set IUnit)) ⊆ (p.1 : Set (Cube n))}
      have hcov_all : Set.univ.pi K ⊆
          ⋃ d : BoxData, Set.univ.pi fun i => (d.1.2 i : Set IUnit) := by
        intro x hx
        rcases hex x hx with ⟨W, hWS, A, hxA, hAW⟩
        exact mem_iUnion.mpr ⟨⟨(W, A), hWS, hAW⟩, hxA⟩
      rcases hKcomp.elim_finite_subcover (fun d : BoxData => Set.univ.pi fun i => (d.1.2 i : Set IUnit))
        (fun d => isOpen_set_pi finite_univ fun i _ => (d.1.2 i).isOpen) hcov_all with ⟨t, ht⟩
      have hcov_fin : Set.univ.pi K ⊆
          ⋃ d : t, Set.univ.pi fun i => (d.1.1.2 i : Set IUnit) := by
        intro x hx
        rcases mem_iUnion₂.mp (ht hx) with ⟨d, hdt, hxd⟩
        exact mem_iUnion.mpr ⟨⟨d, hdt⟩, hxd⟩
      have hle := box_cover_le g (fun i => (U i).1) K (fun i => subset_closure)
        (fun d : t => d.1.1.2) hcov_fin
      refine hle.trans (iSup_le fun d => ?_)
      refine le_sSup_of_le (mem_image_of_mem _ d.1.2.1) ?_
      exact le_iSup₂_of_le d.1.1.2 d.1.2.2 le_rfl
    · refine sSup_le ?_
      rintro _ ⟨W, hWS, rfl⟩
      refine iSup₂_le fun V hV => le_iSup₂_of_le V ?_ le_rfl
      intro x hx
      exact Opens.mem_sSup.mpr ⟨W, hWS, hV hx⟩

lemma qPowLiftAux_factor {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M) (W : Opens (Cube n)) :
    qPowLiftAux g (jPow n W) = qPowLiftAux g W := by
  let H := qPowLiftAux g
  have hH_sSup : ∀ U, H (sSup {U' : Opens (Cube n) | H U' ≤ H U}) = H U := fun U =>
    le_antisymm (by rw [map_sSup]; exact sSup_le fun _ ⟨_, h', hEq⟩ => hEq ▸ h')
      (OrderHomClass.mono H (le_sSup le_rfl))
  let jH : Nucleus (Opens (Cube n)) :=
    { toFun := fun U => sSup {U' : Opens (Cube n) | H U' ≤ H U}
      map_inf' := fun U₁ U₂ => by
        refine le_antisymm ?_ ?_
        · refine le_inf ?_ ?_
          · exact sSup_le fun U' hU' => le_sSup (hU'.trans (by rw [map_inf]; exact inf_le_left))
          · exact sSup_le fun U' hU' => le_sSup (hU'.trans (by rw [map_inf]; exact inf_le_right))
        · refine le_sSup ?_
          show H (sSup {U' | H U' ≤ H U₁} ⊓ sSup {U' | H U' ≤ H U₂}) ≤ H (U₁ ⊓ U₂)
          rw [map_inf, hH_sSup U₁, hH_sSup U₂, ← map_inf]
      idempotent' := fun U =>
        sSup_le fun U' hU' => le_sSup (hU'.trans (le_of_eq (hH_sSup U)))
      le_apply' := fun U => le_sSup le_rfl }
  have hjH_le : ∀ i : Fin n, spatialNucleus (sliceSet n i) ≤ jH := by
    intro i U
    refine le_sSup ?_
    change (⨆ (V : Fin n → Opens IUnit)
      (_ : (Set.univ.pi fun j => (V j : Set IUnit)) ⊆
        ((spatialNucleus (sliceSet n i) U : Opens (Cube n)) : Set (Cube n))),
      ⨅ j : Fin n, g j (Opens.comap qUnitValMap (V j))) ≤ H U
    refine iSup₂_le fun V hV => ?_
    have hV_eq : ∀ j : Fin n, j ≠ i → Opens.comap qUnitValMap (V j) =
        ⨆ (U' : {U' : Opens IUnit // closure (U' : Set IUnit) ⊆ (V j : Set IUnit)}),
          Opens.comap qUnitValMap U'.1 := by
      intro j _
      ext ⟨x, hx⟩
      change x ∈ V j ↔ ⟨x, hx⟩ ∈ ⨆ (U' : {U' : Opens IUnit // closure (U' : Set IUnit) ⊆ (V j : Set IUnit)}),
        Opens.comap qUnitValMap U'.1
      rw [Opens.mem_iSup]
      constructor
      · intro hxV
        rcases exists_open_closure_subset_IUnit hxV with ⟨U', hxU', hcl⟩
        exact ⟨⟨U', hcl⟩, hxU'⟩
      · rintro ⟨⟨U', hcl⟩, hxU'⟩
        exact hcl (subset_closure hxU')
    let Choice := ∀ j : {j : Fin n // j ≠ i},
      {U' : Opens IUnit // closure (U' : Set IUnit) ⊆ (V j.1 : Set IUnit)}
    have hsplit : (⨅ j : Fin n, g j (Opens.comap qUnitValMap (V j))) =
        g i (Opens.comap qUnitValMap (V i)) ⊓
          ⨅ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (V j.1)) := by
      refine le_antisymm (le_inf (iInf_le _ i) (le_iInf fun j => iInf_le _ j.1)) ?_
      refine le_iInf fun j => ?_
      by_cases hji : j = i
      · subst hji; exact inf_le_left
      · exact inf_le_right.trans (iInf_le (fun k : {k : Fin n // k ≠ i} => _) ⟨j, hji⟩)
    rw [hsplit]
    have hrest : (⨅ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (V j.1))) =
        ⨆ c : Choice, ⨅ j : {j : Fin n // j ≠ i},
          g j.1 (Opens.comap qUnitValMap (c j).1) := by
      have h1 : ∀ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (V j.1)) =
          ⨆ (U' : {U' : Opens IUnit // closure (U' : Set IUnit) ⊆ (V j.1 : Set IUnit)}),
            g j.1 (Opens.comap qUnitValMap U'.1) := by
        intro j; rw [hV_eq j.1 j.2, map_iSup]
      simp_rw [h1]
      exact frame_iInf_iSup_eq _
    rw [hrest, inf_iSup_eq]
    refine iSup_le fun c => ?_
    let QSub := {q : QUnit // q.1 ∈ (V i : Set IUnit)}
    have htube : ∀ q : QSub, ∃ O : Opens IUnit, q.1.1 ∈ O ∧ O ≤ V i ∧
        (Set.univ.pi fun j : Fin n =>
          if hj : j = i then (O : Set IUnit) else ((c ⟨j, hj⟩).1 : Set IUnit)) ⊆ (U : Set (Cube n)) := by
      intro q
      let e : Cube n ≃ₜ IUnit × ({j : Fin n // j ≠ i} → IUnit) :=
        { toFun := fun x => (x i, fun j => x j.1)
          invFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
          left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
          right_inv := fun p => by
            apply Prod.ext
            · simp
            · funext j; simp [j.2]
          continuous_toFun := (continuous_apply i).prodMk (continuous_pi fun j => continuous_apply j.1)
          continuous_invFun := continuous_pi fun j => by
            by_cases hj : j = i
            · simp only [hj, dite_true]; exact continuous_fst
            · simp only [hj, dite_false]; exact (continuous_apply (⟨j, hj⟩ : {k : Fin n // k ≠ i})).comp continuous_snd }
      let K' : Set ({j : Fin n // j ≠ i} → IUnit) :=
        Set.univ.pi fun j => closure ((c j).1 : Set IUnit)
      have hK'comp : IsCompact K' := isCompact_univ_pi fun j => isClosed_closure.isCompact
      have hprod_sub : ({q.1.1} : Set IUnit) ×ˢ K' ⊆ e.symm ⁻¹' (U : Set (Cube n)) := by
        rintro ⟨y, z⟩ ⟨hy, hz⟩
        have hyq : y = q.1.1 := mem_singleton_iff.mp hy
        have hmemV : e.symm (y, z) ∈ Set.univ.pi (fun j => (V j : Set IUnit)) := by
          intro j _
          by_cases hj : j = i
          · subst hj; simpa [e, hyq] using q.2
          · change (if hj' : j = i then y else z ⟨j, hj'⟩) ∈ (V j : Set IUnit)
            simp only [hj, dite_false]
            exact (c ⟨j, hj⟩).2 (hz ⟨j, hj⟩ (mem_univ _))
        have hmemS : e.symm (y, z) ∈ sliceSet n i := by
          simp [sliceSet, e, hyq, q.1.2]
        have hmemInt := interior_subset (hV hmemV)
        rcases hmemInt with hU' | hnc
        · exact hU'
        · exact absurd hmemS hnc
      rcases generalized_tube_lemma isCompact_singleton hK'comp
        (U.isOpen.preimage e.symm.continuous) hprod_sub with ⟨O₁, O₂, hO₁, _, hqO₁, hK'O₂, hsub⟩
      let O : Opens IUnit := ⟨O₁, hO₁⟩ ⊓ V i
      refine ⟨O, ⟨hqO₁ (mem_singleton _), q.2⟩, inf_le_right, ?_⟩
      intro x hx
      have hx1 : x i ∈ O₁ := by
        have := hx i (mem_univ i)
        simp only [dite_true] at this
        exact this.1
      have hx2 : (fun j : {j : Fin n // j ≠ i} => x j.1) ∈ O₂ := by
        apply hK'O₂
        intro j _
        have := hx j.1 (mem_univ j.1)
        simp only [j.2, dite_false] at this
        exact subset_closure this
      have hres := hsub (mk_mem_prod hx1 hx2)
      have heq : e.symm (x i, fun j : {j : Fin n // j ≠ i} => x j.1) = x := e.left_inv x
      exact heq ▸ hres
    choose O hqO hOV hOsub using htube
    have hVi_le : Opens.comap qUnitValMap (V i) ≤
        ⨆ q : QSub, Opens.comap qUnitValMap (O q) := by
      intro x hx
      rw [Opens.mem_iSup]
      exact ⟨⟨x, hx⟩, hqO ⟨x, hx⟩⟩
    calc
      g i (Opens.comap qUnitValMap (V i)) ⊓
          ⨅ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (c j).1)
        ≤ (⨆ q : QSub, g i (Opens.comap qUnitValMap (O q))) ⊓
            ⨅ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (c j).1) := by
          refine inf_le_inf_right _ ?_
          rw [← map_iSup]
          exact OrderHomClass.mono (g i) hVi_le
      _ = ⨆ q : QSub, g i (Opens.comap qUnitValMap (O q)) ⊓
            ⨅ j : {j : Fin n // j ≠ i}, g j.1 (Opens.comap qUnitValMap (c j).1) := by
          rw [iSup_inf_eq]
      _ ≤ H U := by
          refine iSup_le fun q => ?_
          let V' : Fin n → Opens IUnit := fun j =>
            if hj : j = i then O q else (c ⟨j, hj⟩).1
          have hsub' : (Set.univ.pi fun j => (V' j : Set IUnit)) ⊆ (U : Set (Cube n)) := by
            intro x hx
            apply hOsub q
            intro j _
            have := hx j (mem_univ j)
            by_cases hj : j = i <;> simpa [V', hj] using this
          refine le_iSup₂_of_le V' hsub' ?_
          refine le_iInf fun j => ?_
          by_cases hj : j = i
          · subst hj; simp [V']
          · simp only [V', hj, dite_false]
            exact inf_le_right.trans (iInf_le (fun k : {k : Fin n // k ≠ i} => _) ⟨j, hj⟩)
  have hle : jPow n W ≤ jH W := jPow_le_of_forall_spatialNucleus_le hjH_le W
  exact le_antisymm ((OrderHomClass.mono H hle).trans (le_of_eq (hH_sSup W)))
    (OrderHomClass.mono H (jPow n).le_apply)

noncomputable def qPowLift {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M) : FrameHom (QPowFrame n) M where
  toFun W := qPowLiftAux g W.1
  map_inf' W₁ W₂ := map_inf (qPowLiftAux g) W₁.1 W₂.1
  map_top' := map_top (qPowLiftAux g)
  map_sSup' S := by
    have hsSup_eq : (QPowSublocale n).restrict (sSup (Subtype.val '' S)) = sSup S := by
      refine le_antisymm ?_ ?_
      · rw [(QPowSublocale n).giRestrict.gc.le_iff_le]
        refine sSup_le ?_
        rintro _ ⟨W, hWS, rfl⟩
        exact le_sSup hWS
      · refine sSup_le fun W hWS => ?_
        have hW : (QPowSublocale n).restrict W.1 = W := (QPowSublocale n).restrict_of_mem W.2
        rw [← hW]
        exact OrderHomClass.mono (QPowSublocale n).restrict (le_sSup (mem_image_of_mem _ hWS))
    have hsSup : ((sSup S : QPowFrame n) : Opens (Cube n)) =
        jPow n (sSup (Subtype.val '' S)) :=
      congrArg Subtype.val hsSup_eq.symm
    rw [hsSup, qPowLiftAux_factor, map_sSup, ← Set.image_comp]
    rfl

lemma qPowLift_comp_proj {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M) (i : Fin n) :
    (qPowLift g).comp (qPowProj n i) = g i := by
  ext U
  change qPowLiftAux g (jPow n (Opens.comap (cubeProjMap n i) (liftOpenQUnit U))) = g i U
  rw [qPowLiftAux_factor]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun V hV => ?_
    by_cases hne : ∀ j : Fin n, (V j : Set IUnit).Nonempty
    · have hVi : (V i : Set IUnit) ⊆ (liftOpenQUnit U : Set IUnit) := by
        intro y hy
        choose z hz using hne
        let x : Cube n := Function.update z i y
        have hx : x ∈ Set.univ.pi (fun j => (V j : Set IUnit)) := by
          intro j _
          by_cases hj : j = i
          · subst hj; simpa [x] using hy
          · simp [x, hj, hz j]
        have := hV hx
        simpa [x, Opens.comap, cubeProjMap] using this
      refine (iInf_le _ i).trans ?_
      apply OrderHomClass.mono (g i)
      intro x hx
      rw [← comap_liftOpenQUnit U]
      exact hVi hx
    · push Not at hne
      rcases hne with ⟨j, hj⟩
      have hVj : Opens.comap qUnitValMap (V j) = ⊥ := by
        ext x; simp [hj, Opens.comap, qUnitValMap]
      refine (iInf_le _ j).trans ?_
      rw [hVj, map_bot]
      exact bot_le
  · let V : Fin n → Opens IUnit := fun j => if j = i then liftOpenQUnit U else ⊤
    have hsub : (Set.univ.pi fun j => (V j : Set IUnit)) ⊆
        (Opens.comap (cubeProjMap n i) (liftOpenQUnit U) : Set (Cube n)) := by
      intro x hx
      have := hx i (mem_univ i)
      simpa [V, Opens.comap, cubeProjMap] using this
    refine le_iSup₂_of_le V hsub ?_
    refine le_iInf fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [V, ↓reduceIte, comap_liftOpenQUnit, le_rfl]
    · simp only [V, hj, ↓reduceIte]
      have htop : Opens.comap qUnitValMap (⊤ : Opens IUnit) = ⊤ := rfl
      rw [htop, map_top]
      exact le_top

lemma qPowLift_unique {n : ℕ} {M : Type*} [Order.Frame M]
    (g : Fin n → FrameHom (Opens QUnit) M) (h : FrameHom (QPowFrame n) M)
    (hh : ∀ i : Fin n, h.comp (qPowProj n i) = g i) :
    h = qPowLift g := by
  ext W
  have hW : W = ⨆ (V : Fin n → Opens IUnit)
      (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W.1 : Set (Cube n))),
      ⨅ i : Fin n, qPowProj n i (Opens.comap qUnitValMap (V i)) := by
    have hopen : W.1 = ⨆ (V : Fin n → Opens IUnit)
        (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W.1 : Set (Cube n))),
        ⨅ i : Fin n, Opens.comap (cubeProjMap n i) (V i) := by
      ext x
      simp only [Opens.coe_iSup, mem_iUnion]
      constructor
      · intro hxW
        rcases (isOpen_pi_iff.mp W.1.isOpen) x hxW with ⟨I, u, hu, hsub⟩
        classical
        let V : Fin n → Opens IUnit := fun i => if hi : i ∈ I then ⟨u i, (hu i hi).1⟩ else ⊤
        refine ⟨V, ?_, ?_⟩
        · intro y hy
          refine hsub fun i hi => ?_
          have hi' : i ∈ I := Finset.mem_coe.mp hi
          have h1 : y i ∈ (V i : Set IUnit) := hy i (mem_univ i)
          dsimp only [V] at h1
          rw [dif_pos hi'] at h1
          exact h1
        · change x ∈ (⨅ i : Fin n, Opens.comap (cubeProjMap n i) (V i))
          rw [opens_mem_iInf_fintype]
          intro i
          by_cases hi : i ∈ I
          · simp [V, hi, (hu i hi).2, Opens.comap, cubeProjMap]
          · simp [V, hi, Opens.comap, cubeProjMap]
      · rintro ⟨V, hV, hx⟩
        change x ∈ (⨅ i : Fin n, Opens.comap (cubeProjMap n i) (V i)) at hx
        rw [opens_mem_iInf_fintype] at hx
        exact hV (fun i _ => hx i)
    calc
      W = (QPowSublocale n).restrict W.1 := ((QPowSublocale n).restrict_of_mem W.2).symm
      _ = (QPowSublocale n).restrict (⨆ (V : Fin n → Opens IUnit)
            (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W.1 : Set (Cube n))),
            ⨅ i : Fin n, Opens.comap (cubeProjMap n i) (V i)) := by rw [← hopen]
      _ = ⨆ (V : Fin n → Opens IUnit)
            (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W.1 : Set (Cube n))),
            ⨅ i : Fin n, qPowProj n i (Opens.comap qUnitValMap (V i)) := by
          simp_rw [map_iSup, frameHom_map_iInf_fintype, qPowProj_comap]
  conv_lhs => rw [hW]
  simp_rw [map_iSup, frameHom_map_iInf_fintype]
  change (⨆ (V : Fin n → Opens IUnit)
      (_ : (Set.univ.pi fun i => (V i : Set IUnit)) ⊆ (W.1 : Set (Cube n))),
      ⨅ i : Fin n, (h.comp (qPowProj n i)) (Opens.comap qUnitValMap (V i))) =
    qPowLift g W
  simp_rw [hh]
  rfl

noncomputable def isLimitQPowLocale (n : ℕ) :
    IsLimit (Fan.mk (f := fun _ : Fin n => topToLocale.obj (TopCat.of QUnit))
      (QPowLocale n) (fun i => (⟨Frm.ofHom (qPowProj n i)⟩ : QPowLocale n ⟶ topToLocale.obj (TopCat.of QUnit)))) :=
  Fan.IsLimit.mk _
    (fun s => ⟨Frm.ofHom (qPowLift (fun i => (s.proj i).unop.hom))⟩)
    (fun s i => by
      apply Quiver.Hom.unop_inj
      apply Frm.hom_ext
      exact qPowLift_comp_proj (fun j => (s.proj j).unop.hom) i)
    (fun s m hm => by
      apply Quiver.Hom.unop_inj
      apply Frm.hom_ext
      apply qPowLift_unique
      intro i
      have := congrArg (fun f : s.pt ⟶ topToLocale.obj (TopCat.of QUnit) => f.unop.hom) (hm i)
      exact this)

lemma isRatPower_QPowLocale (n : ℕ) : IsRatPower n (QPowLocale n) := by
  let e := ratLocaleIsoQUnit.symm
  let π₀ : Fin n → (QPowLocale n ⟶ topToLocale.obj (TopCat.of QUnit)) :=
    fun i => ⟨Frm.ofHom (qPowProj n i)⟩
  refine ⟨fun i => π₀ i ≫ e.hom, ⟨?_⟩⟩
  refine Fan.IsLimit.mk _
    (fun s => (isLimitQPowLocale n).lift (Fan.mk s.pt (fun i => s.proj i ≫ e.inv)))
    (fun s i => ?_)
    (fun s m hm => ?_)
  · change (isLimitQPowLocale n).lift (Fan.mk s.pt (fun i => s.proj i ≫ e.inv)) ≫ (π₀ i ≫ e.hom) = s.proj i
    rw [← Category.assoc]
    have hfac := (isLimitQPowLocale n).fac (Fan.mk s.pt (fun j => s.proj j ≫ e.inv)) ⟨i⟩
    change (isLimitQPowLocale n).lift (Fan.mk s.pt (fun j => s.proj j ≫ e.inv)) ≫ π₀ i = s.proj i ≫ e.inv at hfac
    rw [hfac, Category.assoc, e.inv_hom_id, Category.comp_id]
  · apply (isLimitQPowLocale n).uniq (Fan.mk s.pt (fun j => s.proj j ≫ e.inv))
    rintro ⟨i⟩
    change m ≫ π₀ i = s.proj i ≫ e.inv
    have hmi : m ≫ (π₀ i ≫ e.hom) = s.proj i := hm i
    calc
      m ≫ π₀ i = m ≫ π₀ i ≫ (e.hom ≫ e.inv) := by simp
      _ = (m ≫ (π₀ i ≫ e.hom)) ≫ e.inv := by simp [Category.assoc]
      _ = s.proj i ≫ e.inv := by rw [hmi]

/-! ### Section 4: `HasLocDimLe`, Closed/Open Sublocales, and Monotonicity -/

def closedSublocale {X : Type*} [Order.Frame X] (a : X) : Sublocale X where
  carrier := {x : X | a ≤ x}
  sInf_mem' _ hs := le_sInf hs
  himp_mem' _ _ hb := le_trans hb (le_himp_iff.mpr inf_le_left)

lemma closedSublocale_restrict_val {X : Type*} [Order.Frame X] (a x : X) :
    ((closedSublocale a).restrict x : X) = a ⊔ x := by
  refine le_antisymm ?_ ?_
  · exact (closedSublocale a).giRestrict.gc.l_le (a := x) (b := ⟨a ⊔ x, le_sup_left⟩) le_sup_right
  · exact sup_le ((closedSublocale a).restrict x).2 ((closedSublocale a).giRestrict.gc.le_u_l x)

lemma openSublocale_restrict_val {X : Type*} [Order.Frame X] (u x : X) :
    ((openSublocale u).restrict x : X) = u ⇨ x := by
  have hmem : u ⇨ x ∈ openSublocale u := by
    change u ⇨ (u ⇨ x) = u ⇨ x
    refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
    rw [le_himp_iff]
    calc
      (u ⇨ (u ⇨ x)) ⊓ u = (u ⇨ (u ⇨ x)) ⊓ u ⊓ u := by rw [inf_assoc, inf_idem]
      _ ≤ (u ⇨ x) ⊓ u := inf_le_inf_right u (le_himp_iff.mp le_rfl)
      _ ≤ x := le_himp_iff.mp le_rfl
  refine le_antisymm ?_ ?_
  · exact (openSublocale u).giRestrict.gc.l_le (a := x) (b := ⟨u ⇨ x, hmem⟩)
      (le_himp_iff.mpr inf_le_left)
  · have hx : x ≤ ((openSublocale u).restrict x : X) := (openSublocale u).giRestrict.gc.le_u_l x
    have hfix : u ⇨ ((openSublocale u).restrict x : X) = ((openSublocale u).restrict x : X) :=
      ((openSublocale u).restrict x).2
    rw [← hfix]
    exact himp_le_himp_left hx

def complSingleton (r : QUnit) : Opens QUnit :=
  ⟨{r}ᶜ, isOpen_compl_singleton⟩

def HasLocDimLe : ℕ → ∀ (X : Type) [Order.Frame X], Prop
  | 0, X, _ => ∀ a : X, a = ⊥ ∨ a = ⊤
  | d + 1, X, _ =>
      ∃ f : FrameHom (Opens QUnit) X,
        ∀ r : QUnit, HasLocDimLe d (closedSublocale (f (complSingleton r)))

def orderIsoToFrameHom {X Y : Type*} [Order.Frame X] [Order.Frame Y] (e : X ≃o Y) :
    FrameHom X Y where
  toFun := e
  map_inf' := e.map_inf
  map_top' := e.map_top
  map_sSup' S := by rw [e.map_sSup, sSup_image]

def closedSublocaleLift {X Y : Type*} [Order.Frame X] [Order.Frame Y] {a : X}
    (ψ : FrameHom X Y) (hψ : ψ a = ⊥) : FrameHom (closedSublocale a) Y where
  toFun x := ψ x.1
  map_inf' x y := map_inf ψ x.1 y.1
  map_top' := map_top ψ
  map_sSup' S := by
    have hs : ((sSup S : closedSublocale a) : X) = a ⊔ sSup (Subtype.val '' S) := by
      have h1 : (closedSublocale a).restrict (sSup (Subtype.val '' S)) = sSup S := by
        refine le_antisymm ?_ ?_
        · rw [(closedSublocale a).giRestrict.gc.le_iff_le]
          refine sSup_le ?_
          rintro _ ⟨x, hxS, rfl⟩
          exact le_sSup hxS
        · refine sSup_le fun x hxS => ?_
          have hx : (closedSublocale a).restrict x.1 = x := (closedSublocale a).restrict_of_mem x.2
          rw [← hx]
          exact OrderHomClass.mono (closedSublocale a).restrict (le_sSup (mem_image_of_mem _ hxS))
      rw [← h1, closedSublocale_restrict_val]
    rw [hs, map_sup, hψ, bot_sup_eq, map_sSup, ← Set.image_comp]
    rfl

def openSublocaleLift {X Y : Type*} [Order.Frame X] [Order.Frame Y] {u : X}
    (ψ : FrameHom X Y) (hψ : ψ u = ⊤) : FrameHom (openSublocale u) Y where
  toFun x := ψ x.1
  map_inf' x y := map_inf ψ x.1 y.1
  map_top' := map_top ψ
  map_sSup' S := by
    have hs : ((sSup S : openSublocale u) : X) = u ⇨ sSup (Subtype.val '' S) := by
      have h1 : (openSublocale u).restrict (sSup (Subtype.val '' S)) = sSup S := by
        refine le_antisymm ?_ ?_
        · rw [(openSublocale u).giRestrict.gc.le_iff_le]
          refine sSup_le ?_
          rintro _ ⟨x, hxS, rfl⟩
          exact le_sSup hxS
        · refine sSup_le fun x hxS => ?_
          have hx : (openSublocale u).restrict x.1 = x := (openSublocale u).restrict_of_mem x.2
          rw [← hx]
          exact OrderHomClass.mono (openSublocale u).restrict (le_sSup (mem_image_of_mem _ hxS))
      rw [← h1, openSublocale_restrict_val]
    have hhimp : ∀ z : X, ψ (u ⇨ z) = ψ z := fun z => by
      refine le_antisymm ?_ (OrderHomClass.mono ψ (le_himp_iff.mpr inf_le_left))
      calc
        ψ (u ⇨ z) = ψ (u ⇨ z) ⊓ ⊤ := by simp
        _ = ψ (u ⇨ z) ⊓ ψ u := by rw [hψ]
        _ = ψ ((u ⇨ z) ⊓ u) := (map_inf ψ _ _).symm
        _ ≤ ψ z := OrderHomClass.mono ψ (le_himp_iff.mp le_rfl)
    rw [hs, hhimp, map_sSup, ← Set.image_comp]
    rfl

lemma frameHom_ext_of_orderIso {X Y : Type*} [Order.Frame X] [Order.Frame Y]
    (f : FrameHom X Y) (g : FrameHom Y X)
    (hfg : g.comp f = FrameHom.id X) (hgf : f.comp g = FrameHom.id Y) :
    Nonempty (X ≃o Y) :=
  ⟨{ toFun := f
     invFun := g
     left_inv := fun x => congrArg (fun h : FrameHom X X => h x) hfg
     right_inv := fun y => congrArg (fun h : FrameHom Y Y => h y) hgf
     map_rel_iff' := fun {a b} => by
       constructor
       · intro h
         have h1 : g (f a) ≤ g (f b) := OrderHomClass.mono g h
         have ha : g (f a) = a := congrArg (fun h : FrameHom X X => h a) hfg
         have hb : g (f b) = b := congrArg (fun h : FrameHom X X => h b) hfg
         rwa [ha, hb] at h1
       · exact fun h => OrderHomClass.mono f h }⟩

noncomputable def constPointFrameHom (r₀ : QUnit) (X : Type*) [Order.Frame X] :
    FrameHom (Opens QUnit) X where
  toFun U := by classical exact if r₀ ∈ U then ⊤ else ⊥
  map_inf' U V := by
    classical
    by_cases hU : r₀ ∈ U <;> by_cases hV : r₀ ∈ V <;> simp [hU, hV]
  map_top' := by classical simp
  map_sSup' S := by
    classical
    by_cases h : r₀ ∈ sSup S
    · rw [if_pos h]
      rcases Opens.mem_sSup.mp h with ⟨U, hUS, hrU⟩
      refine le_antisymm ?_ le_top
      refine le_sSup_of_le (mem_image_of_mem _ hUS) ?_
      rw [if_pos hrU]
    · rw [if_neg h]
      refine le_antisymm bot_le ?_
      refine sSup_le ?_
      rintro _ ⟨U, hUS, rfl⟩
      have hrU : r₀ ∉ U := fun hrU => h (Opens.mem_sSup.mpr ⟨U, hUS, hrU⟩)
      dsimp only
      rw [if_neg hrU]

noncomputable def qUnitHalf : QUnit :=
  ⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩,
    ⟨(1 : ℚ) / 2, by norm_num, by norm_num, by norm_num⟩⟩

lemma hasLocDimLe_of_subsingleton : ∀ (d : ℕ) (X : Type) [Order.Frame X] [Subsingleton X],
    HasLocDimLe d X
  | 0, X, _, _ => fun a => Or.inl (Subsingleton.elim a ⊥)
  | d + 1, X, _, _ => by
    refine ⟨constPointFrameHom qUnitHalf X, fun r => ?_⟩
    have : Subsingleton (closedSublocale (constPointFrameHom qUnitHalf X (complSingleton r))) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    exact hasLocDimLe_of_subsingleton d _

lemma hasLocDimLe_of_orderIso : ∀ {d : ℕ} {X Y : Type} [Order.Frame X] [Order.Frame Y]
    (_ : X ≃o Y), HasLocDimLe d X → HasLocDimLe d Y
  | 0, X, Y, _, _, e, h => fun b => by
    rcases h (e.symm b) with h1 | h2
    · left
      calc b = e (e.symm b) := (e.apply_symm_apply b).symm
        _ = e ⊥ := by rw [h1]
        _ = ⊥ := e.map_bot
    · right
      calc b = e (e.symm b) := (e.apply_symm_apply b).symm
        _ = e ⊤ := by rw [h2]
        _ = ⊤ := e.map_top
  | d + 1, X, Y, _, _, e, ⟨f, hf⟩ => by
    refine ⟨(orderIsoToFrameHom e).comp f, fun r => ?_⟩
    let a := f (complSingleton r)
    let e' : closedSublocale a ≃o closedSublocale (e a) :=
      { toFun := fun x => ⟨e x.1, e.monotone x.2⟩
        invFun := fun y => ⟨e.symm y.1, by
          have h := e.symm.monotone y.2
          rwa [e.symm_apply_apply] at h⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := fun {x₁ x₂} => e.map_rel_iff }
    exact hasLocDimLe_of_orderIso e' (hf r)

lemma hasLocDimLe_succ {d : ℕ} {X : Type} [Order.Frame X] (h : HasLocDimLe d X) :
    HasLocDimLe (d + 1) X := by
  refine ⟨constPointFrameHom qUnitHalf X, fun r => ?_⟩
  by_cases hr : r = qUnitHalf
  · subst hr
    have hbot : constPointFrameHom qUnitHalf X (complSingleton qUnitHalf) = ⊥ := by
      classical
      change (if qUnitHalf ∈ complSingleton qUnitHalf then (⊤ : X) else ⊥) = ⊥
      have hnot : qUnitHalf ∉ complSingleton qUnitHalf := fun h => h rfl
      rw [if_neg hnot]
    let e : X ≃o closedSublocale (constPointFrameHom qUnitHalf X (complSingleton qUnitHalf)) :=
      { toFun := fun x => ⟨x, by rw [hbot]; exact bot_le⟩
        invFun := fun y => y.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hasLocDimLe_of_orderIso e h
  · have htop : constPointFrameHom qUnitHalf X (complSingleton r) = ⊤ := by
      classical
      change (if qUnitHalf ∈ complSingleton r then (⊤ : X) else ⊥) = ⊤
      have hmem : qUnitHalf ∈ complSingleton r := fun h => hr h.symm
      rw [if_pos hmem]
    have : Subsingleton (closedSublocale (constPointFrameHom qUnitHalf X (complSingleton r))) :=
      ⟨fun x y => Subtype.ext (by
        have hx : x.1 = ⊤ := top_unique (htop ▸ x.2)
        have hy : y.1 = ⊤ := top_unique (htop ▸ y.2)
        rw [hx, hy])⟩
    exact hasLocDimLe_of_subsingleton d _

lemma hasLocDimLe_mono_dim {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {X : Type} [Order.Frame X]
    (h : HasLocDimLe d₁ X) : HasLocDimLe d₂ X := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasLocDimLe_succ ih

lemma hasLocDimLe_closedSublocale : ∀ {d : ℕ} {X : Type} [Order.Frame X] (a : X),
    HasLocDimLe d X → HasLocDimLe d (closedSublocale a)
  | 0, X, _, a, h => fun x => by
    rcases h x.1 with h1 | h2
    · left
      apply eq_bot_iff.mpr
      show x.1 ≤ (⊥ : closedSublocale a).1
      rw [h1]; exact bot_le
    · right
      apply Subtype.ext
      exact h2
  | d + 1, X, _, a, ⟨f, hf⟩ => by
    refine ⟨(closedSublocale a).restrict.comp f, fun r => ?_⟩
    let b := f (complSingleton r)
    let a' : closedSublocale b := ⟨b ⊔ a, le_sup_left⟩
    let e : closedSublocale a' ≃o
        closedSublocale (((closedSublocale a).restrict.comp f) (complSingleton r)) :=
      { toFun := fun x =>
          have hax : a ≤ x.1.1 := le_trans le_sup_right x.2
          have hbx : b ≤ x.1.1 := x.1.2
          ⟨⟨x.1.1, hax⟩, by
            change ((closedSublocale a).restrict b : X) ≤ x.1.1
            rw [closedSublocale_restrict_val]
            exact sup_le hax hbx⟩
        invFun := fun y =>
          have hsup : a ⊔ b ≤ y.1.1 := by
            have := y.2
            change ((closedSublocale a).restrict b : X) ≤ y.1.1 at this
            rwa [closedSublocale_restrict_val] at this
          ⟨⟨y.1.1, le_trans le_sup_right hsup⟩, sup_le (le_trans le_sup_right hsup) (le_trans le_sup_left hsup)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hasLocDimLe_of_orderIso e (hasLocDimLe_closedSublocale a' (hf r))

lemma himp_sup_of_le {X : Type*} [Order.Frame X] {b u x : X} (hbx : b ≤ x) :
    (b ⊔ u) ⇨ x = u ⇨ x := by
  refine le_antisymm (himp_le_himp_right le_sup_right) ?_
  rw [le_himp_iff, inf_sup_left]
  exact sup_le (le_trans inf_le_right hbx) (le_himp_iff.mp le_rfl)

lemma hasLocDimLe_openSublocale : ∀ {d : ℕ} {X : Type} [Order.Frame X] (u : X),
    HasLocDimLe d X → HasLocDimLe d (openSublocale u)
  | 0, X, _, u, h => fun x => by
    rcases h x.1 with h1 | h2
    · left
      apply eq_bot_iff.mpr
      show x.1 ≤ (⊥ : openSublocale u).1
      rw [h1]; exact bot_le
    · right
      apply Subtype.ext
      exact h2
  | d + 1, X, _, u, ⟨f, hf⟩ => by
    refine ⟨(openSublocale u).restrict.comp f, fun r => ?_⟩
    let b := f (complSingleton r)
    let u' : closedSublocale b := ⟨b ⊔ u, le_sup_left⟩
    let e : openSublocale u' ≃o
        closedSublocale (((openSublocale u).restrict.comp f) (complSingleton r)) :=
      { toFun := fun x =>
          have hbx : b ≤ x.1.1 := x.1.2
          have hfix : u ⇨ x.1.1 = x.1.1 := by
            have hx : ((u' ⇨ x.1 : closedSublocale b) : X) = x.1.1 := congrArg Subtype.val x.2
            change (b ⊔ u) ⇨ x.1.1 = x.1.1 at hx
            rwa [himp_sup_of_le hbx] at hx
          ⟨⟨x.1.1, hfix⟩, by
            change ((openSublocale u).restrict b : X) ≤ x.1.1
            rw [openSublocale_restrict_val, ← hfix]
            exact himp_le_himp_left hbx⟩
        invFun := fun y =>
          have hfix : u ⇨ y.1.1 = y.1.1 := y.1.2
          have hby : b ≤ y.1.1 := by
            have := y.2
            change ((openSublocale u).restrict b : X) ≤ y.1.1 at this
            rw [openSublocale_restrict_val] at this
            exact le_trans (le_himp_iff.mpr inf_le_left) this
          ⟨⟨y.1.1, hby⟩, by
            apply Subtype.ext
            change (b ⊔ u) ⇨ y.1.1 = y.1.1
            rw [himp_sup_of_le hby, hfix]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact hasLocDimLe_of_orderIso e (hasLocDimLe_openSublocale u' (hf r))

lemma hasLocDimLe_of_inf_le {d : ℕ} {X : Type} [Order.Frame X] {a b u : X}
    (hle : b ⊓ u ≤ a) (hb : HasLocDimLe d (closedSublocale b)) :
    HasLocDimLe d (openSublocale ((closedSublocale a).restrict u)) := by
  let a' : closedSublocale b := ⟨b ⊔ a, le_sup_left⟩
  let u' : closedSublocale a' := ⟨⟨b ⊔ a ⊔ u, le_trans le_sup_left le_sup_left⟩, le_sup_left⟩
  let e : openSublocale u' ≃o openSublocale ((closedSublocale a).restrict u) :=
    { toFun := fun x =>
        have hbx : b ≤ x.1.1.1 := x.1.1.2
        have hax : a ≤ x.1.1.1 := le_trans le_sup_right x.1.2
        have hfix : (a ⊔ u) ⇨ x.1.1.1 = x.1.1.1 := by
          have hx : (b ⊔ a ⊔ u) ⇨ x.1.1.1 = x.1.1.1 := congrArg (fun z : closedSublocale a' => z.1.1) x.2
          have h1 : (b ⊔ a ⊔ u) ⇨ x.1.1.1 = u ⇨ x.1.1.1 := himp_sup_of_le (sup_le hbx hax)
          rw [h1] at hx
          rw [himp_sup_of_le hax, hx]
        ⟨⟨x.1.1.1, hax⟩, by
          apply Subtype.ext
          change ((closedSublocale a).restrict u : X) ⇨ x.1.1.1 = x.1.1.1
          rw [closedSublocale_restrict_val, hfix]⟩
      invFun := fun y =>
        have hay : a ≤ y.1.1 := y.1.2
        have hfix : u ⇨ y.1.1 = y.1.1 := by
          have hy : ((closedSublocale a).restrict u : X) ⇨ y.1.1 = y.1.1 := congrArg Subtype.val y.2
          rw [closedSublocale_restrict_val, himp_sup_of_le hay] at hy
          exact hy
        have hby : b ≤ y.1.1 := by
          rw [← hfix, le_himp_iff]
          exact le_trans hle hay
        ⟨⟨⟨y.1.1, hby⟩, sup_le hby hay⟩, by
          apply Subtype.ext; apply Subtype.ext
          change (b ⊔ a ⊔ u) ⇨ y.1.1 = y.1.1
          rw [himp_sup_of_le (sup_le hby hay), hfix]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact hasLocDimLe_of_orderIso e
    (hasLocDimLe_openSublocale u' (hasLocDimLe_closedSublocale a' hb))

/-! ### Section 5: Upper Bound `HasLocDimLe n (QPowFrame n)` and Rational Box Isomorphism -/

lemma closedFiberIsoQPow (n : ℕ) (i : Fin (n + 1)) (r : QUnit) :
    ∃ e : closedSublocale (qPowProj (n + 1) i (complSingleton r)) ≃o QPowFrame n,
      ∀ (j : Fin n) (U : Opens QUnit),
        e.symm (qPowProj n j U) =
          (closedSublocale (qPowProj (n + 1) i (complSingleton r))).restrict
            (qPowProj (n + 1) (i.succAbove j) U) := by
  let a := qPowProj (n + 1) i (complSingleton r)
  let fwd : FrameHom (QPowFrame n) (closedSublocale a) :=
    qPowLift (fun j : Fin n => (closedSublocale a).restrict.comp (qPowProj (n + 1) (i.succAbove j)))
  let g : Fin (n + 1) → FrameHom (Opens QUnit) (QPowFrame n) :=
    i.insertNth (constPointFrameHom r (QPowFrame n)) (fun j => qPowProj n j)
  let ψ : FrameHom (QPowFrame (n + 1)) (QPowFrame n) := qPowLift g
  have hψa : ψ a = ⊥ := by
    have h1 : ψ (qPowProj (n + 1) i (complSingleton r)) = g i (complSingleton r) :=
      congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h (complSingleton r))
        (qPowLift_comp_proj g i)
    rw [h1]
    simp only [g, Fin.insertNth_apply_same]
    classical
    change (if r ∈ complSingleton r then (⊤ : QPowFrame n) else ⊥) = ⊥
    have hnot : r ∉ complSingleton r := fun h => h rfl
    rw [if_neg hnot]
  let bwd : FrameHom (closedSublocale a) (QPowFrame n) := closedSublocaleLift ψ hψa
  have hfg : fwd.comp bwd = FrameHom.id (closedSublocale a) := by
    have hcomp : (fwd.comp bwd).comp (closedSublocale a).restrict = (closedSublocale a).restrict := by
      have h1 : (fwd.comp bwd).comp (closedSublocale a).restrict =
          qPowLift (fun j => (closedSublocale a).restrict.comp (qPowProj (n + 1) j)) := by
        apply qPowLift_unique
        intro j
        induction j using i.succAboveCases with
        | x =>
          refine FrameHom.ext fun U => ?_
          change fwd (ψ ((closedSublocale a).restrict (qPowProj (n + 1) i U)).1) =
            (closedSublocale a).restrict (qPowProj (n + 1) i U)
          rw [closedSublocale_restrict_val, map_sup, hψa, bot_sup_eq]
          have hgi : ψ (qPowProj (n + 1) i U) = constPointFrameHom r (QPowFrame n) U := by
            have := congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h U)
              (qPowLift_comp_proj g i)
            simpa [g] using this
          rw [hgi]
          apply Subtype.ext
          rw [closedSublocale_restrict_val]
          classical
          by_cases hrU : r ∈ U
          · rw [show constPointFrameHom r (QPowFrame n) U = ⊤ by simp [constPointFrameHom, hrU],
              map_top]
            have hcov : complSingleton r ⊔ U = ⊤ := by
              ext x
              by_cases hxr : x = r
              · subst hxr; simp [hrU]
              · simp [complSingleton, hxr]
            have hsup : a ⊔ qPowProj (n + 1) i U = ⊤ := by
              rw [← map_sup, hcov, map_top]
            exact hsup.symm
          · rw [show constPointFrameHom r (QPowFrame n) U = ⊥ by simp [constPointFrameHom, hrU],
              map_bot]
            have hsub : U ≤ complSingleton r := fun x hx hxr => hrU (hxr ▸ hx)
            have hle : qPowProj (n + 1) i U ≤ a := OrderHomClass.mono (qPowProj (n + 1) i) hsub
            have hbot_val : ((⊥ : closedSublocale a) : QPowFrame (n + 1)) = a := by
              have h2 : (⟨a, le_refl a⟩ : closedSublocale a) = ⊥ :=
                eq_bot_iff.mpr (show a ≤ (⊥ : closedSublocale a).1 from (⊥ : closedSublocale a).2)
              exact congrArg Subtype.val h2.symm
            rw [hbot_val, sup_eq_left.mpr hle]
        | p j =>
          refine FrameHom.ext fun U => ?_
          change fwd (ψ ((closedSublocale a).restrict (qPowProj (n + 1) (i.succAbove j) U)).1) =
            (closedSublocale a).restrict (qPowProj (n + 1) (i.succAbove j) U)
          rw [closedSublocale_restrict_val, map_sup, hψa, bot_sup_eq]
          have hgj : ψ (qPowProj (n + 1) (i.succAbove j) U) = qPowProj n j U := by
            have := congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h U)
              (qPowLift_comp_proj g (i.succAbove j))
            simpa [g] using this
          rw [hgj]
          exact congrArg (fun h : FrameHom (Opens QUnit) (closedSublocale a) => h U)
            (qPowLift_comp_proj _ j)
      have h2 : (closedSublocale a).restrict =
          qPowLift (fun j => (closedSublocale a).restrict.comp (qPowProj (n + 1) j)) :=
        qPowLift_unique _ _ (fun _ => rfl)
      exact h1.trans h2.symm
    refine FrameHom.ext fun x => ?_
    have hx := congrArg (fun h : FrameHom (QPowFrame (n + 1)) (closedSublocale a) => h x.1) hcomp
    simpa [(closedSublocale a).restrict_of_mem x.2] using hx
  have hgf : bwd.comp fwd = FrameHom.id (QPowFrame n) := by
    have h1 : bwd.comp fwd = qPowLift (fun j : Fin n => qPowProj n j) := by
      apply qPowLift_unique
      intro j
      refine FrameHom.ext fun U => ?_
      change ψ (fwd (qPowProj n j U)).1 = qPowProj n j U
      have hfj : fwd (qPowProj n j U) =
          (closedSublocale a).restrict (qPowProj (n + 1) (i.succAbove j) U) :=
        congrArg (fun h : FrameHom (Opens QUnit) (closedSublocale a) => h U)
          (qPowLift_comp_proj _ j)
      rw [hfj, closedSublocale_restrict_val, map_sup, hψa, bot_sup_eq]
      have := congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h U)
        (qPowLift_comp_proj g (i.succAbove j))
      simpa [g] using this
    have h2 : FrameHom.id (QPowFrame n) = qPowLift (fun j : Fin n => qPowProj n j) :=
      qPowLift_unique _ _ (fun _ => rfl)
    exact h1.trans h2.symm
  let e : closedSublocale a ≃o QPowFrame n :=
    { toFun := bwd
      invFun := fwd
      left_inv := fun x => congrArg (fun h : FrameHom _ _ => h x) hfg
      right_inv := fun y => congrArg (fun h : FrameHom _ _ => h y) hgf
      map_rel_iff' := fun {x₁ x₂} => by
        constructor
        · intro h
          have h1 : fwd (bwd x₁) ≤ fwd (bwd x₂) := OrderHomClass.mono fwd h
          have hx1 : fwd (bwd x₁) = x₁ := congrArg (fun h : FrameHom _ _ => h x₁) hfg
          have hx2 : fwd (bwd x₂) = x₂ := congrArg (fun h : FrameHom _ _ => h x₂) hfg
          rwa [hx1, hx2] at h1
        · exact fun h => OrderHomClass.mono bwd h }
  refine ⟨e, fun j U => ?_⟩
  exact congrArg (fun h : FrameHom (Opens QUnit) (closedSublocale a) => h U)
    (qPowLift_comp_proj _ j)

lemma hasLocDimLe_QPowFrame : ∀ n : ℕ, HasLocDimLe n (QPowFrame n)
  | 0 => by
    intro a
    by_cases h : (Fin.elim0 : Cube 0) ∈ (a.1 : Opens (Cube 0))
    · right
      apply Subtype.ext; ext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx
      exact ⟨fun _ => trivial, fun _ => h⟩
    · left
      apply Subtype.ext
      rw [QPowFrame_bot_val]
      ext x
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst hx; simp [h]
  | n + 1 => by
    refine ⟨qPowProj (n + 1) 0, fun r => ?_⟩
    rcases closedFiberIsoQPow n 0 r with ⟨e, _⟩
    exact hasLocDimLe_of_orderIso e.symm (hasLocDimLe_QPowFrame n)

/-- Open rational interval `(a, b) ∩ QUnit` inside `QUnit`. -/
def ratIntervalOpen (a b : ℚ) : Opens QUnit :=
  Opens.comap qUnitValMap ⟨{x : IUnit | (a : ℝ) < x.1 ∧ x.1 < (b : ℝ)},
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)⟩

noncomputable def qUnitToIntervalFun {a b : ℚ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (y : QUnit) : {x : QUnit // x ∈ ratIntervalOpen a b} :=
  let q := y.2.choose
  let r : ℚ := a + (b - a) * q
  have hq0 : 0 < q := y.2.choose_spec.2.1
  have hq1 : q < 1 := y.2.choose_spec.2.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hra : a < r := by dsimp [r]; nlinarith
  have hrb : r < b := by dsimp [r]; nlinarith
  have hr0 : 0 < r := lt_trans h0 hra
  have hr1 : r < 1 := lt_trans hrb h1
  ⟨⟨⟨(r : ℝ), ⟨by exact_mod_cast le_of_lt hr0, by exact_mod_cast le_of_lt hr1⟩⟩,
      ⟨r, rfl, hr0, hr1⟩⟩,
    by
      change (a : ℝ) < (r : ℝ) ∧ (r : ℝ) < (b : ℝ)
      exact ⟨by exact_mod_cast hra, by exact_mod_cast hrb⟩⟩

noncomputable def intervalToQUnitFun {a b : ℚ} (hab : a < b)
    (z : {x : QUnit // x ∈ ratIntervalOpen a b}) : QUnit :=
  let q := z.1.2.choose
  let s : ℚ := (q - a) / (b - a)
  have hqz : (q : ℝ) = z.1.1.1 := z.1.2.choose_spec.1
  have hqa : a < q := by exact_mod_cast (hqz.symm ▸ z.2.1 : (a : ℝ) < (q : ℝ))
  have hqb : q < b := by exact_mod_cast (hqz.symm ▸ z.2.2 : (q : ℝ) < (b : ℝ))
  have hba : 0 < b - a := sub_pos.mpr hab
  have hs0 : 0 < s := div_pos (sub_pos.mpr hqa) hba
  have hs1 : s < 1 := (div_lt_one hba).mpr (by linarith)
  ⟨⟨(s : ℝ), ⟨by exact_mod_cast le_of_lt hs0, by exact_mod_cast le_of_lt hs1⟩⟩,
    ⟨s, rfl, hs0, hs1⟩⟩

/-- Homeomorphism `QUnit ≃ₜ {x : QUnit // x ∈ ratIntervalOpen a b}` via affine scaling. -/
noncomputable def ratIntervalHomeo {a b : ℚ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1) :
    QUnit ≃ₜ {x : QUnit // x ∈ ratIntervalOpen a b} where
  toFun := qUnitToIntervalFun h0 hab h1
  invFun := intervalToQUnitFun hab
  left_inv y := by
    apply Subtype.ext; apply Subtype.ext
    set z := qUnitToIntervalFun h0 hab h1 y
    have hq1 : (z.1.2.choose : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * y.1.1 := by
      rw [z.1.2.choose_spec.1]
      dsimp [z, qUnitToIntervalFun]
      have hy := y.2.choose_spec.1
      push_cast [hy]; rfl
    have hba : ((b : ℝ) - (a : ℝ)) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    calc
      (intervalToQUnitFun hab z).1.1
          = ((z.1.2.choose : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
            dsimp [intervalToQUnitFun]; push_cast; rfl
      _ = y.1.1 := by rw [hq1]; field_simp; ring
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    set y := intervalToQUnitFun hab z
    have hq1 : (y.2.choose : ℝ) = (z.1.1.1 - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) := by
      rw [y.2.choose_spec.1]
      dsimp [y, intervalToQUnitFun]
      have hz := z.1.2.choose_spec.1
      push_cast [hz]; rfl
    have hba : ((b : ℝ) - (a : ℝ)) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      linarith
    calc
      (qUnitToIntervalFun h0 hab h1 y).1.1.1
          = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (y.2.choose : ℝ) := by
            dsimp [qUnitToIntervalFun]; push_cast; rfl
      _ = z.1.1.1 := by rw [hq1]; field_simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    have hc : Continuous (fun y : QUnit => y.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hcont : Continuous (fun y : QUnit => (a : ℝ) + ((b : ℝ) - (a : ℝ)) * y.1.1) :=
      continuous_const.add (continuous_const.mul hc)
    refine hcont.congr fun y => ?_
    have hy := y.2.choose_spec.1
    change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * y.1.1 =
      (((a + (b - a) * y.2.choose : ℚ) : ℝ))
    push_cast [hy]
    rfl
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hc : Continuous (fun z : {x : QUnit // x ∈ ratIntervalOpen a b} => z.1.1.1) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hcont : Continuous (fun z : {x : QUnit // x ∈ ratIntervalOpen a b} =>
        (z.1.1.1 - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) :=
      (hc.sub continuous_const).div_const _
    refine hcont.congr fun z => ?_
    have hz := z.1.2.choose_spec.1
    change (z.1.1.1 - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) =
      ((((z.1.2.choose - a) / (b - a) : ℚ) : ℝ))
    push_cast [hz]
    rfl

/-- `openSublocale U` of `Opens X` is order-isomorphic to `Opens {x : X // x ∈ U}`. -/
def openSublocaleOpensIso {X : Type*} [TopologicalSpace X] (U : Opens X) :
    openSublocale U ≃o Opens {x : X // x ∈ U} where
  toFun V := Opens.comap (⟨Subtype.val, continuous_subtype_val⟩ : C({x : X // x ∈ U}, X)) V.1
  invFun W := (openSublocale U).restrict
    ⟨Subtype.val '' (W : Set {x : X // x ∈ U}),
      U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
  left_inv V := by
    apply Subtype.ext
    rw [openSublocale_restrict_val]
    let W : Opens {x : X // x ∈ U} :=
      Opens.comap (⟨Subtype.val, continuous_subtype_val⟩ : C({x : X // x ∈ U}, X)) V.1
    let S : Opens X := ⟨Subtype.val '' (W : Set {x : X // x ∈ U}),
      U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
    have hle : S = V.1 ⊓ U := by
      ext x
      change x ∈ Subtype.val '' {y : {x : X // x ∈ U} | y.1 ∈ V.1} ↔ x ∈ V.1 ∧ x ∈ U
      constructor
      · rintro ⟨⟨y, hyU⟩, hyV, rfl⟩; exact ⟨hyV, hyU⟩
      · rintro ⟨hxV, hxU⟩; exact ⟨⟨x, hxU⟩, hxV, rfl⟩
    change U ⇨ S = V.1
    rw [hle]
    refine le_antisymm ?_ (le_himp_iff.mpr le_rfl)
    calc
      U ⇨ (V.1 ⊓ U) ≤ U ⇨ V.1 := himp_le_himp_left inf_le_left
      _ = V.1 := V.2
  right_inv W := by
    ext ⟨x, hxU⟩
    let S : Opens X := ⟨Subtype.val '' (W : Set {x : X // x ∈ U}),
      U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
    change x ∈ ((openSublocale U).restrict S : Opens X) ↔ ⟨x, hxU⟩ ∈ W
    rw [openSublocale_restrict_val]
    have h1 : (U ⇨ S) ⊓ U ≤ S := le_himp_iff.mp le_rfl
    constructor
    · intro hx
      rcases h1 ⟨hx, hxU⟩ with ⟨y, hyW, hyx⟩
      have : y = ⟨x, hxU⟩ := Subtype.ext hyx
      exact this ▸ hyW
    · intro hxW
      have hle : S ≤ U ⇨ S := le_himp_iff.mpr inf_le_left
      exact hle ⟨⟨x, hxU⟩, hxW, rfl⟩
  map_rel_iff' := by
    intro V₁ V₂
    constructor
    · intro h
      have hinf : V₁.1 ⊓ U ≤ V₂.1 := by
        intro x ⟨hx1, hxU⟩
        exact h (show (⟨x, hxU⟩ : {x : X // x ∈ U}) ∈
          Opens.comap (⟨Subtype.val, continuous_subtype_val⟩ : C({x : X // x ∈ U}, X)) V₁.1 from hx1)
      calc
        V₁.1 ≤ U ⇨ V₂.1 := le_himp_iff.mpr hinf
        _ = V₂.1 := V₂.2
    · intro h x hx
      exact h hx

def homeoToOpensIso {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) :
    Opens X ≃o Opens Y where
  toFun U := Opens.comap ⟨h.symm, h.symm.continuous⟩ U
  invFun V := Opens.comap ⟨h, h.continuous⟩ V
  left_inv U := by ext x; change h.symm (h x) ∈ U ↔ x ∈ U; simp
  right_inv V := by ext y; change h (h.symm y) ∈ V ↔ y ∈ V; simp
  map_rel_iff' := by
    intro U₁ U₂
    constructor
    · intro hle x hx
      have : h.symm (h x) ∈ U₁ := by simpa using hx
      have := hle this
      simpa using this
    · intro hle y hy
      exact hle hy

lemma openBoxIsoQPow (n : ℕ) (a b : Fin n → ℚ)
    (h0 : ∀ j, 0 < a j) (hab : ∀ j, a j < b j) (h1 : ∀ j, b j < 1) :
    Nonempty (openSublocale (⨅ j : Fin n, qPowProj n j (ratIntervalOpen (a j) (b j))) ≃o QPowFrame n) := by
  let U : Fin n → Opens QUnit := fun j => ratIntervalOpen (a j) (b j)
  let u : QPowFrame n := ⨅ j : Fin n, qPowProj n j (U j)
  let e : ∀ j : Fin n, Opens QUnit ≃o openSublocale (U j) := fun j =>
    (homeoToOpensIso (ratIntervalHomeo (h0 j) (hab j) (h1 j))).trans
      (openSublocaleOpensIso (U j)).symm
  have hproj_top : ∀ j : Fin n, ((openSublocale u).restrict.comp (qPowProj n j)) (U j) = ⊤ := by
    intro j
    apply Subtype.ext
    change ((openSublocale u).restrict (qPowProj n j (U j)) : QPowFrame n) = ⊤
    rw [openSublocale_restrict_val]
    have hle : u ≤ qPowProj n j (U j) := iInf_le _ j
    exact top_unique (le_himp_iff.mpr (le_trans inf_le_right hle))
  let g_fwd : Fin n → FrameHom (Opens QUnit) (openSublocale u) := fun j =>
    (openSublocaleLift ((openSublocale u).restrict.comp (qPowProj n j)) (hproj_top j)).comp
      (orderIsoToFrameHom (e j))
  let fwd : FrameHom (QPowFrame n) (openSublocale u) := qPowLift g_fwd
  let g_bwd : Fin n → FrameHom (Opens QUnit) (QPowFrame n) := fun j =>
    (qPowProj n j).comp ((orderIsoToFrameHom (e j).symm).comp (openSublocale (U j)).restrict)
  let ψ : FrameHom (QPowFrame n) (QPowFrame n) := qPowLift g_bwd
  have hψu : ψ u = ⊤ := by
    dsimp only [u]
    rw [frameHom_map_iInf_fintype]
    refine le_antisymm le_top (le_iInf fun j => ?_)
    have h1 := congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h (U j))
      (qPowLift_comp_proj g_bwd j)
    change ψ (qPowProj n j (U j)) = g_bwd j (U j) at h1
    rw [h1]
    have hUtop : (openSublocale (U j)).restrict (U j) = ⊤ := by
      apply Subtype.ext
      rw [openSublocale_restrict_val]
      exact top_unique (le_himp_iff.mpr inf_le_right)
    have htop_eq : g_bwd j (U j) = ⊤ := by
      change qPowProj n j ((e j).symm ((openSublocale (U j)).restrict (U j))) = ⊤
      rw [hUtop, map_top, map_top]
    rw [htop_eq]
  let bwd : FrameHom (openSublocale u) (QPowFrame n) := openSublocaleLift ψ hψu
  refine frameHom_ext_of_orderIso bwd fwd ?_ ?_
  · have hcomp : (fwd.comp bwd).comp (openSublocale u).restrict = (openSublocale u).restrict := by
      have heq : (fwd.comp bwd).comp (openSublocale u).restrict =
          qPowLift (fun j => (openSublocale u).restrict.comp (qPowProj n j)) := by
        apply qPowLift_unique
        intro j
        refine FrameHom.ext fun W => ?_
        have hψW : ψ ((openSublocale u).restrict (qPowProj n j W)).1 = ψ (qPowProj n j W) := by
          rw [openSublocale_restrict_val]
          refine le_antisymm ?_ (OrderHomClass.mono ψ (le_himp_iff.mpr inf_le_left))
          calc
            ψ (u ⇨ qPowProj n j W) = ψ (u ⇨ qPowProj n j W) ⊓ ψ u := by rw [hψu]; simp
            _ = ψ ((u ⇨ qPowProj n j W) ⊓ u) := (map_inf ψ _ _).symm
            _ ≤ ψ (qPowProj n j W) := OrderHomClass.mono ψ (le_himp_iff.mp le_rfl)
        change fwd (ψ ((openSublocale u).restrict (qPowProj n j W)).1) =
          (openSublocale u).restrict (qPowProj n j W)
        rw [hψW]
        have hgj : ψ (qPowProj n j W) = qPowProj n j ((e j).symm ((openSublocale (U j)).restrict W)) :=
          congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h W) (qPowLift_comp_proj g_bwd j)
        rw [hgj]
        have hfj := congrArg (fun h : FrameHom (Opens QUnit) (openSublocale u) =>
          h ((e j).symm ((openSublocale (U j)).restrict W))) (qPowLift_comp_proj g_fwd j)
        change fwd (qPowProj n j ((e j).symm ((openSublocale (U j)).restrict W))) =
          g_fwd j ((e j).symm ((openSublocale (U j)).restrict W)) at hfj
        rw [hfj]
        change (openSublocale u).restrict (qPowProj n j ((e j ((e j).symm ((openSublocale (U j)).restrict W))).1)) =
          (openSublocale u).restrict (qPowProj n j W)
        rw [(e j).apply_symm_apply]
        apply Subtype.ext
        rw [openSublocale_restrict_val, openSublocale_restrict_val, openSublocale_restrict_val]
        refine le_antisymm ?_ (himp_le_himp_left (OrderHomClass.mono (qPowProj n j) (le_himp_iff.mpr inf_le_left)))
        rw [le_himp_iff]
        calc
          (u ⇨ qPowProj n j (U j ⇨ W)) ⊓ u
              = (u ⇨ qPowProj n j (U j ⇨ W)) ⊓ u ⊓ u := by rw [inf_assoc, inf_idem]
          _ ≤ qPowProj n j (U j ⇨ W) ⊓ u :=
            inf_le_inf_right u (le_himp_iff.mp le_rfl)
          _ ≤ qPowProj n j (U j ⇨ W) ⊓ qPowProj n j (U j) :=
            inf_le_inf_left _ (iInf_le _ j)
          _ = qPowProj n j ((U j ⇨ W) ⊓ U j) := (map_inf (qPowProj n j) _ _).symm
          _ ≤ qPowProj n j W := OrderHomClass.mono (qPowProj n j) (le_himp_iff.mp le_rfl)
      have h2 : (openSublocale u).restrict =
          qPowLift (fun j => (openSublocale u).restrict.comp (qPowProj n j)) :=
        qPowLift_unique _ _ (fun _ => rfl)
      exact heq.trans h2.symm
    refine FrameHom.ext fun x => ?_
    have hx := congrArg (fun h : FrameHom (QPowFrame n) (openSublocale u) => h x.1) hcomp
    simpa [(openSublocale u).restrict_of_mem x.2] using hx
  · have h1 : bwd.comp fwd = qPowLift (fun j : Fin n => qPowProj n j) := by
      apply qPowLift_unique
      intro j
      refine FrameHom.ext fun W => ?_
      change ψ (fwd (qPowProj n j W)).1 = qPowProj n j W
      have hfj := congrArg (fun h : FrameHom (Opens QUnit) (openSublocale u) => h W)
        (qPowLift_comp_proj g_fwd j)
      change fwd (qPowProj n j W) = g_fwd j W at hfj
      rw [hfj]
      change ψ ((openSublocale u).restrict (qPowProj n j (e j W).1)).1 = qPowProj n j W
      rw [openSublocale_restrict_val]
      have hψh : ψ (u ⇨ qPowProj n j (e j W).1) = ψ (qPowProj n j (e j W).1) := by
        refine le_antisymm ?_ (OrderHomClass.mono ψ (le_himp_iff.mpr inf_le_left))
        calc
          ψ (u ⇨ qPowProj n j (e j W).1) = ψ (u ⇨ qPowProj n j (e j W).1) ⊓ ψ u := by rw [hψu]; simp
          _ = ψ ((u ⇨ qPowProj n j (e j W).1) ⊓ u) := (map_inf ψ _ _).symm
          _ ≤ ψ (qPowProj n j (e j W).1) := OrderHomClass.mono ψ (le_himp_iff.mp le_rfl)
      rw [hψh]
      have hgj := congrArg (fun h : FrameHom (Opens QUnit) (QPowFrame n) => h (e j W).1)
        (qPowLift_comp_proj g_bwd j)
      change ψ (qPowProj n j (e j W).1) = qPowProj n j ((e j).symm ((openSublocale (U j)).restrict (e j W).1)) at hgj
      rw [hgj, (openSublocale (U j)).restrict_of_mem (e j W).2, (e j).symm_apply_apply]
    have h2 : FrameHom.id (QPowFrame n) = qPowLift (fun j : Fin n => qPowProj n j) :=
      qPowLift_unique _ _ (fun _ => rfl)
    exact h1.trans h2.symm

/-! ### Section 6: Extension Theorem for Locale Maps `QPowFrame m → Opens QUnit` -/

noncomputable def ballCenter (k : ℕ) (r : Fin (k + 3)) : IUnit :=
  ⟨(r.1 : ℝ) / (k + 2 : ℝ),
    div_nonneg (Nat.cast_nonneg r.1) (by positivity),
    (div_le_one (by positivity)).mpr (by
      have hr : r.1 ≤ k + 2 := Nat.lt_succ_iff.mp r.2
      exact_mod_cast hr)⟩

noncomputable def ballCover (k : ℕ) (r : Fin (k + 3)) : Opens IUnit :=
  ⟨Metric.ball (ballCenter k r) (1 / (k + 2 : ℝ)), Metric.isOpen_ball⟩

lemma iSup_ballCover (k : ℕ) : (⨆ r : Fin (k + 3), ballCover k r) = ⊤ := by
  ext x
  change x ∈ (⨆ r : Fin (k + 3), ballCover k r) ↔ x ∈ (⊤ : Opens IUnit)
  rw [Opens.mem_iSup]
  simp only [Opens.mem_top, iff_true]
  let q : ℕ := Nat.floor (x.1 * (k + 2 : ℝ))
  have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
  have hq_le : q ≤ k + 2 := by
    have hmul : x.1 * (k + 2 : ℝ) ≤ (k + 2 : ℝ) := by nlinarith [x.2.2]
    exact Nat.floor_le_of_le (by exact_mod_cast hmul)
  let r : Fin (k + 3) := ⟨q, Nat.lt_succ_of_le hq_le⟩
  refine ⟨r, ?_⟩
  change dist x (ballCenter k r) < 1 / (k + 2 : ℝ)
  rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
  have h1 : (q : ℝ) ≤ x.1 * (k + 2 : ℝ) := Nat.floor_le (mul_nonneg x.2.1 (le_of_lt hpos))
  have h2 : x.1 * (k + 2 : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1 : (r.1 : ℝ) / (k + 2 : ℝ) ≤ x.1 := (div_le_iff₀ hpos).mpr h1
  have hd2 : x.1 - (r.1 : ℝ) / (k + 2 : ℝ) < 1 / (k + 2 : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div]
    exact (lt_div_iff₀ hpos).mpr (by linarith)
  constructor <;> dsimp [ballCenter] <;> linarith

lemma exists_extension_to_gdelta {m : ℕ} (f : FrameHom (Opens QUnit) (QPowFrame m)) :
    ∃ (W : ℕ → Opens (Cube m)) (fTilde : {x : Cube m // x ∈ ⋂ k : ℕ, (W k : Set (Cube m))} → IUnit),
      (∀ k : ℕ, jPow m (W k) = ⊤) ∧
      Continuous fTilde ∧
      (∀ (V : Opens IUnit) (Vtilde : Opens (Cube m)),
        (Subtype.val ⁻¹' (Vtilde : Set (Cube m)) : Set {x : Cube m // x ∈ ⋂ k : ℕ, (W k : Set (Cube m))}) =
          fTilde ⁻¹' (V : Set IUnit) →
        jPow m Vtilde = (f (Opens.comap qUnitValMap V)).1) := by
  let W : ℕ → Opens (Cube m) := fun k =>
    ⨆ r : Fin (k + 3), (f (Opens.comap qUnitValMap (ballCover k r))).1
  have hW_top : ∀ k : ℕ, jPow m (W k) = ⊤ := fun k => by
    have hsup_eq : (QPowSublocale m).restrict (W k) =
        ⨆ r : Fin (k + 3), f (Opens.comap qUnitValMap (ballCover k r)) := by
      dsimp only [W]
      rw [map_iSup]
      refine iSup_congr fun r => (QPowSublocale m).restrict_of_mem _
    have htop_Q : (⨆ r : Fin (k + 3), Opens.comap qUnitValMap (ballCover k r)) = ⊤ := by
      ext y
      have hy := congrArg (fun S : Opens IUnit => y.1 ∈ S) (iSup_ballCover k)
      rw [Opens.mem_iSup] at hy
      change y ∈ (⨆ r : Fin (k + 3), Opens.comap qUnitValMap (ballCover k r)) ↔ y ∈ (⊤ : Opens QUnit)
      rw [Opens.mem_iSup]
      simpa [Opens.comap, qUnitValMap] using hy
    have htop : (QPowSublocale m).restrict (W k) = ⊤ := by
      rw [hsup_eq, ← map_iSup, htop_Q, map_top]
    exact congrArg Subtype.val htop
  let H : Set (Cube m) := ⋂ k : ℕ, (W k : Set (Cube m))
  have hcompat : ∀ {x : Cube m} {k₁ k₂ : ℕ} {r₁ : Fin (k₁ + 3)} {r₂ : Fin (k₂ + 3)},
      x ∈ (f (Opens.comap qUnitValMap (ballCover k₁ r₁))).1 →
      x ∈ (f (Opens.comap qUnitValMap (ballCover k₂ r₂))).1 →
      dist (ballCenter k₁ r₁) (ballCenter k₂ r₂) < 1 / (k₁ + 2 : ℝ) + 1 / (k₂ + 2 : ℝ) := by
    intro x k₁ k₂ r₁ r₂ hx1 hx2
    have hxinf : x ∈ (f (Opens.comap qUnitValMap (ballCover k₁ r₁ ⊓ ballCover k₂ r₂))).1 := by
      have : Opens.comap qUnitValMap (ballCover k₁ r₁ ⊓ ballCover k₂ r₂) =
          Opens.comap qUnitValMap (ballCover k₁ r₁) ⊓ Opens.comap qUnitValMap (ballCover k₂ r₂) := rfl
      rw [this, map_inf]
      exact ⟨hx1, hx2⟩
    have hne : (Opens.comap qUnitValMap (ballCover k₁ r₁ ⊓ ballCover k₂ r₂) : Set QUnit).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hbot : Opens.comap qUnitValMap (ballCover k₁ r₁ ⊓ ballCover k₂ r₂) = ⊥ :=
        SetLike.coe_injective hempty
      rw [hbot, map_bot, QPowFrame_bot_val] at hxinf
      exact hxinf
    rcases hne with ⟨z, hz1, hz2⟩
    calc
      dist (ballCenter k₁ r₁) (ballCenter k₂ r₂)
          ≤ dist (ballCenter k₁ r₁) z.1 + dist z.1 (ballCenter k₂ r₂) := dist_triangle _ _ _
      _ = dist z.1 (ballCenter k₁ r₁) + dist z.1 (ballCenter k₂ r₂) := by rw [dist_comm]
      _ < 1 / (k₁ + 2 : ℝ) + 1 / (k₂ + 2 : ℝ) := add_lt_add hz1 hz2
  have hex_r : ∀ (x : H) (k : ℕ), ∃ r : Fin (k + 3),
      x.1 ∈ (f (Opens.comap qUnitValMap (ballCover k r))).1 := fun x k => by
    have hxk : x.1 ∈ W k := mem_iInter.mp x.2 k
    exact Opens.mem_iSup.mp hxk
  let cseq : H → ℕ → IUnit := fun x k => ballCenter k (hex_r x k).choose
  have hcauchy : ∀ x : H, CauchySeq (cseq x) := fun x => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun a ha b hb => ?_⟩
    have hlt := hcompat (hex_r x a).choose_spec (hex_r x b).choose_spec
    have hNa : (2 / ε : ℝ) < (a + 2 : ℝ) := by
      have : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hNb : (2 / ε : ℝ) < (b + 2 : ℝ) := by
      have : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have ha' : 1 / (a + 2 : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hε).mp hNa
      linarith
    have hb' : 1 / (b + 2 : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hε).mp hNb
      linarith
    linarith
  have : CompleteSpace IUnit := isClosed_Icc.completeSpace_coe
  have hlim : ∀ x : H, ∃ y : IUnit, Filter.Tendsto (cseq x) Filter.atTop (nhds y) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  let fTilde : H → IUnit := fun x => (hlim x).choose
  have hfTilde_tendsto : ∀ x : H, Filter.Tendsto (cseq x) Filter.atTop (nhds (fTilde x)) :=
    fun x => (hlim x).choose_spec
  have hfTilde_dist : ∀ {x : H} {k : ℕ} {r : Fin (k + 3)},
      x.1 ∈ (f (Opens.comap qUnitValMap (ballCover k r))).1 →
      dist (fTilde x) (ballCenter k r) ≤ 1 / (k + 2 : ℝ) := by
    intro x k r hxr
    have htd : Filter.Tendsto (fun n : ℕ => dist (cseq x n) (ballCenter k r))
        Filter.atTop (nhds (dist (fTilde x) (ballCenter k r))) :=
      (hfTilde_tendsto x).dist tendsto_const_nhds
    have hbd : Filter.Tendsto (fun n : ℕ => 1 / (n + 2 : ℝ) + 1 / (k + 2 : ℝ))
        Filter.atTop (nhds (0 + 1 / (k + 2 : ℝ))) := by
      refine Filter.Tendsto.add ?_ tendsto_const_nhds
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h1
    rw [zero_add] at hbd
    exact le_of_tendsto_of_tendsto htd hbd (Filter.Eventually.of_forall fun n =>
      le_of_lt (hcompat (hex_r x n).choose_spec hxr))
  have hfTilde_cont : Continuous fTilde := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    rcases exists_nat_gt (2 / ε) with ⟨k, hk⟩
    rcases hex_r x k with ⟨r, hxr⟩
    have hopen : IsOpen (Subtype.val ⁻¹' ((f (Opens.comap qUnitValMap (ballCover k r))).1 : Set (Cube m)) : Set H) :=
      (f (Opens.comap qUnitValMap (ballCover k r))).1.isOpen.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hxr] with x' hx'
    have h1 := hfTilde_dist hx'
    have h2 := hfTilde_dist hxr
    have hlt : 2 / (k + 2 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hk
      linarith
    calc
      dist (fTilde x') (fTilde x)
          ≤ dist (fTilde x') (ballCenter k r) + dist (ballCenter k r) (fTilde x) := dist_triangle _ _ _
      _ = dist (fTilde x') (ballCenter k r) + dist (fTilde x) (ballCenter k r) := by rw [dist_comm (ballCenter k r)]
      _ ≤ 1 / (k + 2 : ℝ) + 1 / (k + 2 : ℝ) := add_le_add h1 h2
      _ = 2 / (k + 2 : ℝ) := by ring
      _ < ε := hlt
  -- Key Baire lemma for QPowSublocale m
  have hbaire : ∀ {A U : Opens (Cube m)}, U ∈ QPowSublocale m →
      (A : Set (Cube m)) ∩ H ⊆ (U : Set (Cube m)) → A ≤ U := by
    intro A U hU hsub x hxA
    by_contra hxU
    let F : Set (Cube m) := (U : Set (Cube m))ᶜ
    have hFcl : IsClosed F := U.isOpen.isClosed_compl
    have : CompactSpace F := isCompact_iff_compactSpace.mp hFcl.isCompact
    have hWdense : ∀ k : ℕ, Dense (Subtype.val ⁻¹' (W k : Set (Cube m)) : Set F) := by
      intro k
      rw [dense_iff_inter_open]
      intro O hO ⟨⟨y, hyF⟩, hyO⟩
      rcases isOpen_induced_iff.mp hO with ⟨O', hO'open, rfl⟩
      by_contra hdisj
      have hle_inf : (⟨O', hO'open⟩ : Opens (Cube m)) ⊓ W k ≤ U := by
        intro z ⟨hzO, hzW⟩
        by_contra hzU
        exact hdisj ⟨⟨z, hzU⟩, hzO, hzW⟩
      have hj : jPow m ⟨O', hO'open⟩ ≤ U := by
        calc
          jPow m ⟨O', hO'open⟩ = jPow m ⟨O', hO'open⟩ ⊓ ⊤ := by simp
          _ = jPow m ⟨O', hO'open⟩ ⊓ jPow m (W k) := by rw [hW_top k]
          _ = jPow m (⟨O', hO'open⟩ ⊓ W k) := (jPow m).map_inf.symm
          _ ≤ jPow m U := (jPow m).monotone hle_inf
          _ = U := congrArg Subtype.val ((QPowSublocale m).restrict_of_mem hU)
      exact hyF (hj ((jPow m).le_apply hyO))
    have hHdense : Dense (Subtype.val ⁻¹' H : Set F) := by
      have heq : (Subtype.val ⁻¹' H : Set F) = ⋂ k : ℕ, (Subtype.val ⁻¹' (W k : Set (Cube m)) : Set F) := by
        ext z; simp [H]
      rw [heq]
      exact dense_iInter_of_isOpen_nat (fun k => (W k).isOpen.preimage continuous_subtype_val) hWdense
    rcases hHdense.inter_open_nonempty (Subtype.val ⁻¹' (A : Set (Cube m)))
      (A.isOpen.preimage continuous_subtype_val) ⟨⟨x, hxU⟩, hxA⟩ with ⟨⟨y, hyF⟩, hyA, hyH⟩
    exact hyF (hsub ⟨hyA, hyH⟩)
  -- Proof of extension equality
  refine ⟨W, fTilde, hW_top, hfTilde_cont, ?_⟩
  have hle_dir : ∀ (V : Opens IUnit) (Vtilde : Opens (Cube m)),
      (Subtype.val ⁻¹' (Vtilde : Set (Cube m)) : Set H) = fTilde ⁻¹' (V : Set IUnit) →
      jPow m Vtilde ≤ (f (Opens.comap qUnitValMap V)).1 := by
    intro V Vtilde hVt
    have hsub : (Vtilde : Set (Cube m)) ∩ H ⊆ ((f (Opens.comap qUnitValMap V)).1 : Set (Cube m)) := by
      intro x ⟨hxV, hxH⟩
      have hfx : fTilde ⟨x, hxH⟩ ∈ V := by
        have : (⟨x, hxH⟩ : H) ∈ Subtype.val ⁻¹' (Vtilde : Set (Cube m)) := hxV
        rw [hVt] at this
        exact this
      rcases Metric.isOpen_iff.mp V.isOpen (fTilde ⟨x, hxH⟩) hfx with ⟨ε, hε, hball⟩
      rcases exists_nat_gt (2 / ε) with ⟨k, hk⟩
      rcases hex_r ⟨x, hxH⟩ k with ⟨r, hxr⟩
      have hbr_sub : ballCover k r ≤ V := by
        intro z hz
        apply hball
        rw [Metric.mem_ball]
        have h1 : dist z (ballCenter k r) < 1 / (k + 2 : ℝ) := hz
        have h2 : dist (fTilde ⟨x, hxH⟩) (ballCenter k r) ≤ 1 / (k + 2 : ℝ) := hfTilde_dist hxr
        have hlt : 2 / (k + 2 : ℝ) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hε).mp hk
          linarith
        calc
          dist z (fTilde ⟨x, hxH⟩)
              ≤ dist z (ballCenter k r) + dist (ballCenter k r) (fTilde ⟨x, hxH⟩) := dist_triangle _ _ _
          _ = dist z (ballCenter k r) + dist (fTilde ⟨x, hxH⟩) (ballCenter k r) := by rw [dist_comm (ballCenter k r)]
          _ < 1 / (k + 2 : ℝ) + 1 / (k + 2 : ℝ) := add_lt_add_of_lt_of_le h1 h2
          _ = 2 / (k + 2 : ℝ) := by ring
          _ < ε := hlt
      have hmono : f (Opens.comap qUnitValMap (ballCover k r)) ≤ f (Opens.comap qUnitValMap V) :=
        OrderHomClass.mono f (fun z hz => hbr_sub hz)
      exact hmono hxr
    have hVt_le : Vtilde ≤ (f (Opens.comap qUnitValMap V)).1 :=
      hbaire (f (Opens.comap qUnitValMap V)).2 hsub
    calc
      jPow m Vtilde ≤ jPow m (f (Opens.comap qUnitValMap V)).1 := (jPow m).monotone hVt_le
      _ = (f (Opens.comap qUnitValMap V)).1 :=
        congrArg Subtype.val ((QPowSublocale m).restrict_of_mem (f (Opens.comap qUnitValMap V)).2)
  intro V Vtilde hVt
  refine le_antisymm (hle_dir V Vtilde hVt) ?_
  have hV_eq : Opens.comap qUnitValMap V =
      ⨆ (U : {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V : Set IUnit)}),
        Opens.comap qUnitValMap U.1 := by
    ext ⟨x, hx⟩
    change x ∈ V ↔ ⟨x, hx⟩ ∈ ⨆ (U : {U : Opens IUnit // closure (U : Set IUnit) ⊆ (V : Set IUnit)}),
      Opens.comap qUnitValMap U.1
    rw [Opens.mem_iSup]
    constructor
    · intro hxV
      rcases exists_open_closure_subset_IUnit hxV with ⟨U, hxU, hcl⟩
      exact ⟨⟨U, hcl⟩, hxU⟩
    · rintro ⟨⟨U, hcl⟩, hxU⟩
      exact hcl (subset_closure hxU)
  change (f (Opens.comap qUnitValMap V)) ≤ (QPowSublocale m).restrict Vtilde
  rw [hV_eq, map_iSup]
  refine iSup_le fun U => ?_
  let W' : Opens IUnit := ⟨(closure (U.1 : Set IUnit))ᶜ, isClosed_closure.isOpen_compl⟩
  rcases isOpen_induced_iff.mp (W'.isOpen.preimage hfTilde_cont) with ⟨W'tilde_set, hW'open, hW'eq⟩
  let W'tilde : Opens (Cube m) := ⟨W'tilde_set, hW'open⟩
  have hcov_H : ((⊤ : Opens (Cube m)) : Set (Cube m)) ∩ H ⊆ (jPow m (Vtilde ⊔ W'tilde) : Set (Cube m)) := by
    intro x ⟨_, hxH⟩
    apply (jPow m).le_apply
    by_cases hfx : fTilde ⟨x, hxH⟩ ∈ closure (U.1 : Set IUnit)
    · left
      have : (⟨x, hxH⟩ : H) ∈ fTilde ⁻¹' (V : Set IUnit) := U.2 hfx
      rw [← hVt] at this
      exact this
    · right
      have : (⟨x, hxH⟩ : H) ∈ fTilde ⁻¹' (W' : Set IUnit) := hfx
      rw [← hW'eq] at this
      exact this
  have hcov_top : jPow m (Vtilde ⊔ W'tilde) = ⊤ :=
    top_unique (hbaire ((QPowSublocale m).restrict (Vtilde ⊔ W'tilde)).2 hcov_H)
  have hdisj : (f (Opens.comap qUnitValMap U.1)).1 ⊓ W'tilde = ⊥ := by
    have h1 := hle_dir W' W'tilde hW'eq
    have hUW : Opens.comap qUnitValMap U.1 ⊓ Opens.comap qUnitValMap W' = ⊥ := by
      ext z
      change (z.1 ∈ U.1 ∧ z.1 ∈ W') ↔ False
      simp only [iff_false, not_and]
      intro hzU hzW
      exact hzW (subset_closure hzU)
    refine eq_bot_iff.mpr ?_
    calc
      (f (Opens.comap qUnitValMap U.1)).1 ⊓ W'tilde
          ≤ (f (Opens.comap qUnitValMap U.1)).1 ⊓ jPow m W'tilde :=
            inf_le_inf_left _ (jPow m).le_apply
      _ ≤ (f (Opens.comap qUnitValMap U.1)).1 ⊓ (f (Opens.comap qUnitValMap W')).1 :=
            inf_le_inf_left _ h1
      _ = (f (Opens.comap qUnitValMap U.1 ⊓ Opens.comap qUnitValMap W')).1 := by rw [map_inf]; rfl
      _ = (f ⊥).1 := by rw [hUW]
      _ = ⊥ := by rw [map_bot, QPowFrame_bot_val]
  show (f (Opens.comap qUnitValMap U.1)).1 ≤ jPow m Vtilde
  have hfixU : jPow m (f (Opens.comap qUnitValMap U.1)).1 = (f (Opens.comap qUnitValMap U.1)).1 :=
    congrArg Subtype.val ((QPowSublocale m).restrict_of_mem (f (Opens.comap qUnitValMap U.1)).2)
  calc
    (f (Opens.comap qUnitValMap U.1)).1
        = (f (Opens.comap qUnitValMap U.1)).1 ⊓ ⊤ := by simp
    _ = jPow m (f (Opens.comap qUnitValMap U.1)).1 ⊓ jPow m (Vtilde ⊔ W'tilde) := by
          rw [hcov_top, hfixU]
    _ = jPow m ((f (Opens.comap qUnitValMap U.1)).1 ⊓ (Vtilde ⊔ W'tilde)) := (jPow m).map_inf.symm
    _ = jPow m (((f (Opens.comap qUnitValMap U.1)).1 ⊓ Vtilde) ⊔
          ((f (Opens.comap qUnitValMap U.1)).1 ⊓ W'tilde)) := by rw [inf_sup_left]
    _ = jPow m ((f (Opens.comap qUnitValMap U.1)).1 ⊓ Vtilde) := by rw [hdisj, sup_bot_eq]
    _ ≤ jPow m Vtilde := (jPow m).monotone inf_le_right

/-! ### Section 7: Cantor-Tree Construction and Localic Dimension Lower Bound -/

structure CubeBox (m : ℕ) (E : ℕ → Set (Cube m)) where
  lo : Fin m → IUnit
  hi : Fin m → IUnit
  lt : ∀ i, lo i < hi i
  pt : Cube m
  pt_mem : ∀ i, lo i ≤ pt i ∧ pt i ≤ hi i
  pt_avoid : ∀ k, pt ∉ E k

def CubeBox.set {m : ℕ} {E : ℕ → Set (Cube m)} (B : CubeBox m E) : Set (Cube m) :=
  Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i)

lemma CubeBox.isClosed_set {m : ℕ} {E : ℕ → Set (Cube m)} (B : CubeBox m E) :
    IsClosed B.set :=
  isClosed_set_pi fun _ _ => isClosed_Icc

lemma CubeBox.shrink {m : ℕ} {E : ℕ → Set (Cube m)}
    (hE : ∀ k, IsClosed (E k))
    (B : CubeBox m E) (p : Cube m) (hpB : p ∈ B.set) (hpE : ∀ k, p ∉ E k) (d : ℕ) :
    ∃ B' : CubeBox m E,
      B'.set ⊆ B.set ∧
      B'.pt = p ∧
      (∀ i : Fin m, (B'.hi i : ℝ) - (B'.lo i : ℝ) ≤ (1 / 2 : ℝ) ^ d) ∧
      (∀ k ≤ d, Disjoint B'.set (E k)) := by
  let U : Set (Cube m) := (⋃ k ∈ Finset.range (d + 1), E k)ᶜ
  have hUopen : IsOpen U :=
    (isClosed_biUnion_finset fun k _ => hE k).isOpen_compl
  have hpU : p ∈ U := by
    simp only [U, mem_compl_iff, mem_iUnion, Finset.mem_range, not_exists]
    intro k _
    exact hpE k
  rcases Metric.isOpen_iff.mp hUopen p hpU with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) ((1 / 2 : ℝ) ^ (d + 1))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  let lo' : Fin m → IUnit := fun i =>
    ⟨max (B.lo i).1 ((p i).1 - δ),
      le_trans (B.lo i).2.1 (le_max_left _ _),
      max_le (B.lo i).2.2 (by linarith [(p i).2.2])⟩
  let hi' : Fin m → IUnit := fun i =>
    ⟨min (B.hi i).1 ((p i).1 + δ),
      le_min (B.hi i).2.1 (by linarith [(p i).2.1]),
      le_trans (min_le_left _ _) (B.hi i).2.2⟩
  have hlt' : ∀ i, lo' i < hi' i := fun i => by
    change max (B.lo i).1 ((p i).1 - δ) < min (B.hi i).1 ((p i).1 + δ)
    have h1 : (B.lo i).1 < (B.hi i).1 := B.lt i
    have h2 : (B.lo i).1 ≤ (p i).1 := (hpB i (mem_univ i)).1
    have h3 : (p i).1 ≤ (B.hi i).1 := (hpB i (mem_univ i)).2
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpmem : ∀ i, lo' i ≤ p i ∧ p i ≤ hi' i := fun i => by
    have h2 : (B.lo i).1 ≤ (p i).1 := (hpB i (mem_univ i)).1
    have h3 : (p i).1 ≤ (B.hi i).1 := (hpB i (mem_univ i)).2
    exact ⟨max_le h2 (by linarith), le_min h3 (by linarith)⟩
  let B' : CubeBox m E := ⟨lo', hi', hlt', p, hpmem, hpE⟩
  refine ⟨B', ?_, rfl, ?_, ?_⟩
  · intro x hx i _
    exact ⟨le_trans (show (B.lo i).1 ≤ (lo' i).1 from le_max_left _ _) (hx i (mem_univ i)).1,
      le_trans (hx i (mem_univ i)).2 (show (hi' i).1 ≤ (B.hi i).1 from min_le_left _ _)⟩
  · intro i
    have h1 : (hi' i).1 ≤ (p i).1 + δ := min_le_right _ _
    have h2 : (p i).1 - δ ≤ (lo' i).1 := le_max_right _ _
    have h3 : δ ≤ (1 / 2 : ℝ) ^ (d + 1) := min_le_right _ _
    calc
      (hi' i).1 - (lo' i).1 ≤ 2 * δ := by linarith
      _ ≤ 2 * (1 / 2 : ℝ) ^ (d + 1) := by linarith
      _ = (1 / 2 : ℝ) ^ d := by ring
  · intro k hk
    rw [Set.disjoint_left]
    intro x hxB hxE
    have hxb : x ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (p i).1 - δ ≤ (x i).1 := le_trans (le_max_right _ _) (hxB i (mem_univ i)).1
      have h2 : (x i).1 ≤ (p i).1 + δ := le_trans (hxB i (mem_univ i)).2 (min_le_right _ _)
      have hδe : δ ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith
    have hxU : x ∈ U := hball hxb
    simp only [U, mem_compl_iff, mem_iUnion, Finset.mem_range, not_exists] at hxU
    exact hxU k (Nat.lt_succ_of_le hk) hxE

lemma CubeBox.pick_slice {m : ℕ} {E : ℕ → Set (Cube m)}
    (hE : ∀ k, IsClosed (E k))
    (hEdense : ∀ (i : Fin m) (q : QUnit) (k : ℕ),
      Dense ((Subtype.val ⁻¹' (E k) : Set {x : Cube m // x i = q.1})ᶜ))
    (B : CubeBox m E) (i : Fin m) :
    ∃ p : Cube m, p ∈ B.set ∧ p ∈ sliceSet m i ∧ ∀ k, p ∉ E k := by
  rcases exists_rat_btwn (show (B.lo i).1 < (B.hi i).1 from B.lt i) with ⟨q, hq1, hq2⟩
  have hq0 : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (B.lo i).2.1 hq1
    exact_mod_cast this
  have hq1' : q < (1 : ℚ) := by
    have : (q : ℝ) < (1 : ℝ) := lt_of_lt_of_le hq2 (B.hi i).2.2
    exact_mod_cast this
  let qI : IUnit := ⟨(q : ℝ), le_of_lt (by exact_mod_cast hq0), le_of_lt (by exact_mod_cast hq1')⟩
  let qU : QUnit := ⟨qI, q, rfl, hq0, hq1'⟩
  let Slice := {x : Cube m // x i = qI}
  have hScl : IsClosed {x : Cube m | x i = qI} := isClosed_eq (continuous_apply i) continuous_const
  have : CompactSpace Slice := isCompact_iff_compactSpace.mp hScl.isCompact
  have hHdense : Dense (⋂ k : ℕ, (Subtype.val ⁻¹' (E k) : Set Slice)ᶜ) :=
    dense_iInter_of_isOpen_nat
      (fun k => ((hE k).preimage continuous_subtype_val).isOpen_compl)
      (fun k => hEdense i qU k)
  let U : Set Slice := {x : Slice | ∀ j : Fin m, j ≠ i → B.lo j < x.1 j ∧ x.1 j < B.hi j}
  have hUopen : IsOpen U := by
    have hUeq : U = ⋂ (j : Fin m) (_ : j ≠ i),
        {x : Slice | B.lo j < x.1 j ∧ x.1 j < B.hi j} := by
      ext x; simp [U]
    rw [hUeq]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
    have hc : Continuous (fun x : Slice => (x.1 j).1) :=
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_subtype_val)
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hUne : U.Nonempty := by
    let mid : Cube m := fun j =>
      if j = i then qI
      else ⟨((B.lo j).1 + (B.hi j).1) / 2,
        by linarith [(B.lo j).2.1, (B.hi j).2.1],
        by linarith [(B.lo j).2.2, (B.hi j).2.2]⟩
    refine ⟨⟨mid, by simp [mid]⟩, fun j hj => ?_⟩
    have hlt : (B.lo j).1 < (B.hi j).1 := B.lt j
    simp only [mid, hj, ↓reduceIte]
    exact ⟨by change (B.lo j).1 < ((B.lo j).1 + (B.hi j).1) / 2; linarith,
      by change ((B.lo j).1 + (B.hi j).1) / 2 < (B.hi j).1; linarith⟩
  rcases hHdense.inter_open_nonempty U hUopen hUne with ⟨⟨p, hpi⟩, hpU, hpAvoid⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro j _
    by_cases hj : j = i
    · subst hj
      rw [hpi]
      exact ⟨le_of_lt hq1, le_of_lt hq2⟩
    · exact ⟨le_of_lt (hpU j hj).1, le_of_lt (hpU j hj).2⟩
  · change p i ∈ qSet
    rw [hpi]
    exact ⟨q, rfl, hq0, hq1'⟩
  · intro k
    have := mem_iInter.mp hpAvoid k
    exact this

def iterFlatMap {α : Type*} (a : α) (step : ℕ → α → List α) : ℕ → List α
  | 0 => [a]
  | d + 1 => (iterFlatMap a step d).flatMap (step d)

lemma isClosed_biUnion_list {α X : Type*} [TopologicalSpace X] (l : List α) (f : α → Set X)
    (hf : ∀ a ∈ l, IsClosed (f a)) : IsClosed (⋃ a ∈ l, f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have heq : (⋃ b ∈ a :: l, f b) = f a ∪ ⋃ b ∈ l, f b := by
      ext x; simp
    rw [heq]
    exact (hf a (by simp)).union (ih fun b hb => hf b (by simp [hb]))

lemma exists_compact_kernel_disjoint {m : ℕ} (hm : 0 < m) (E : ℕ → Set (Cube m))
    (hE : ∀ k, IsClosed (E k))
    (hEdense : ∀ (i : Fin m) (q : QUnit) (k : ℕ),
      Dense ((Subtype.val ⁻¹' (E k) : Set {x : Cube m // x i = q.1})ᶜ)) :
    ∃ K : Set (Cube m),
      IsClosed K ∧ K.Nonempty ∧
      (∀ k, Disjoint K (E k)) ∧
      (∀ i : Fin m, closure (K ∩ sliceSet m i) = K) := by
  let i0 : Fin m := ⟨0, hm⟩
  have hp0 : ∃ p : Cube m, ∀ k, p ∉ E k := by
    let Slice := {x : Cube m // x i0 = qUnitHalf.1}
    have hScl : IsClosed {x : Cube m | x i0 = qUnitHalf.1} :=
      isClosed_eq (continuous_apply i0) continuous_const
    have : CompactSpace Slice := isCompact_iff_compactSpace.mp hScl.isCompact
    have hHdense : Dense (⋂ k : ℕ, (Subtype.val ⁻¹' (E k) : Set Slice)ᶜ) :=
      dense_iInter_of_isOpen_nat
        (fun k => ((hE k).preimage continuous_subtype_val).isOpen_compl)
        (fun k => hEdense i0 qUnitHalf k)
    have hSne : (Set.univ : Set Slice).Nonempty :=
      ⟨⟨fun _ => qUnitHalf.1, rfl⟩, trivial⟩
    rcases hHdense.inter_open_nonempty Set.univ isOpen_univ hSne with ⟨⟨p, _⟩, _, hpAvoid⟩
    exact ⟨p, fun k => mem_iInter.mp hpAvoid k⟩
  rcases hp0 with ⟨p0, hp0⟩
  let Bfull : CubeBox m E :=
    ⟨fun _ => ⟨0, by norm_num, by norm_num⟩,
     fun _ => ⟨1, by norm_num, by norm_num⟩,
     fun _ => by change (0 : ℝ) < 1; norm_num,
     p0,
     fun i => ⟨(p0 i).2.1, (p0 i).2.2⟩,
     hp0⟩
  let B0 : CubeBox m E :=
    (Bfull.shrink hE p0 (fun i _ => ⟨(p0 i).2.1, (p0 i).2.2⟩) hp0 0).choose
  have hB0 := (Bfull.shrink hE p0 (fun i _ => ⟨(p0 i).2.1, (p0 i).2.2⟩) hp0 0).choose_spec
  let stepKeep (d : ℕ) (B : CubeBox m E) : CubeBox m E :=
    (B.shrink hE B.pt (fun i _ => B.pt_mem i) B.pt_avoid (d + 1)).choose
  let stepSlice (d : ℕ) (B : CubeBox m E) (i : Fin m) : CubeBox m E :=
    let hp := B.pick_slice hE hEdense i
    (B.shrink hE hp.choose hp.choose_spec.1 hp.choose_spec.2.2 (d + 1)).choose
  let children (d : ℕ) (B : CubeBox m E) : List (CubeBox m E) :=
    stepKeep d B :: (List.finRange m).map (stepSlice d B)
  let boxes : ℕ → List (CubeBox m E) := iterFlatMap B0 children
  have hboxes_diam : ∀ d, ∀ B ∈ boxes d,
      ∀ i : Fin m, (B.hi i : ℝ) - (B.lo i : ℝ) ≤ (1 / 2 : ℝ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro B hB
      have hBeq : B = B0 := List.mem_singleton.mp hB
      subst hBeq
      exact hB0.2.2.1
    | succ d _ =>
      intro B hB
      rcases List.mem_flatMap.mp hB with ⟨Bprev, _, hchild⟩
      simp only [children, List.mem_cons, List.mem_map] at hchild
      rcases hchild with rfl | ⟨i, _, rfl⟩
      · exact (Bprev.shrink hE Bprev.pt (fun i _ => Bprev.pt_mem i) Bprev.pt_avoid (d + 1)).choose_spec.2.2.1
      · let hp := Bprev.pick_slice hE hEdense i
        exact (Bprev.shrink hE hp.choose hp.choose_spec.1 hp.choose_spec.2.2 (d + 1)).choose_spec.2.2.1
  have hboxes_disj : ∀ d, ∀ B ∈ boxes d, ∀ k ≤ d, Disjoint B.set (E k) := by
    intro d
    induction d with
    | zero =>
      intro B hB
      have hBeq : B = B0 := List.mem_singleton.mp hB
      subst hBeq
      exact hB0.2.2.2
    | succ d _ =>
      intro B hB
      rcases List.mem_flatMap.mp hB with ⟨Bprev, _, hchild⟩
      simp only [children, List.mem_cons, List.mem_map] at hchild
      rcases hchild with rfl | ⟨i, _, rfl⟩
      · exact (Bprev.shrink hE Bprev.pt (fun i _ => Bprev.pt_mem i) Bprev.pt_avoid (d + 1)).choose_spec.2.2.2
      · let hp := Bprev.pick_slice hE hEdense i
        exact (Bprev.shrink hE hp.choose hp.choose_spec.1 hp.choose_spec.2.2 (d + 1)).choose_spec.2.2.2
  have hboxes_sub : ∀ d, ∀ B ∈ boxes (d + 1), ∃ Bprev ∈ boxes d, B.set ⊆ Bprev.set := by
    intro d B hB
    rcases List.mem_flatMap.mp hB with ⟨Bprev, hprev, hchild⟩
    refine ⟨Bprev, hprev, ?_⟩
    simp only [children, List.mem_cons, List.mem_map] at hchild
    rcases hchild with rfl | ⟨i, _, rfl⟩
    · exact (Bprev.shrink hE Bprev.pt (fun i _ => Bprev.pt_mem i) Bprev.pt_avoid (d + 1)).choose_spec.1
    · let hp := Bprev.pick_slice hE hEdense i
      exact (Bprev.shrink hE hp.choose hp.choose_spec.1 hp.choose_spec.2.2 (d + 1)).choose_spec.1
  let F : ℕ → Set (Cube m) := fun d => ⋃ B ∈ boxes d, B.set
  have hF_anti : ∀ d, F (d + 1) ⊆ F d := by
    intro d x hx
    rcases mem_iUnion₂.mp hx with ⟨B, hB, hxB⟩
    rcases hboxes_sub d B hB with ⟨Bprev, hprev, hsub⟩
    exact mem_iUnion₂.mpr ⟨Bprev, hprev, hsub hxB⟩
  have hF_anti_le : ∀ {d₁ d₂}, d₁ ≤ d₂ → F d₂ ⊆ F d₁ := by
    intro d₁ d₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => exact (hF_anti _).trans ih
  have hpt_in_boxes : ∀ d, ∀ B ∈ boxes d, ∀ t, ∃ B' ∈ boxes (d + t), B'.pt = B.pt := by
    intro d B hB t
    induction t with
    | zero => exact ⟨B, hB, rfl⟩
    | succ t ih =>
      rcases ih with ⟨B', hB', hpt'⟩
      refine ⟨stepKeep (d + t) B', ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨B', hB', by simp [children]⟩
      · rw [← hpt']
        exact (B'.shrink hE B'.pt (fun i _ => B'.pt_mem i) B'.pt_avoid (d + t + 1)).choose_spec.2.1
  let K : Set (Cube m) := ⋂ d : ℕ, F d
  have hpt_mem_K : ∀ d, ∀ B ∈ boxes d, B.pt ∈ K := by
    intro d B hB
    rw [mem_iInter]
    intro k
    by_cases hkd : k ≤ d
    · exact hF_anti_le hkd (mem_iUnion₂.mpr ⟨B, hB, fun i _ => B.pt_mem i⟩)
    · have hdk : d ≤ k := Nat.le_of_not_ge hkd
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdk
      rcases hpt_in_boxes d B hB t with ⟨B', hB', hpt'⟩
      rw [← hpt']
      exact mem_iUnion₂.mpr ⟨B', hB', fun i _ => B'.pt_mem i⟩
  have hKcl : IsClosed K :=
    isClosed_iInter fun d => isClosed_biUnion_list (boxes d) (fun B => B.set) (fun B _ => B.isClosed_set)
  have hKne : K.Nonempty := ⟨B0.pt, hpt_mem_K 0 B0 (List.mem_singleton.mpr rfl)⟩
  have hKdisj : ∀ k, Disjoint K (E k) := by
    intro k
    rw [Set.disjoint_left]
    intro x hxK hxE
    have hxFk : x ∈ F k := mem_iInter.mp hxK k
    rcases mem_iUnion₂.mp hxFk with ⟨B, hB, hxB⟩
    exact Set.disjoint_left.mp (hboxes_disj k B hB k le_rfl) hxB hxE
  have hKker : ∀ i : Fin m, closure (K ∩ sliceSet m i) = K := by
    intro i
    refine le_antisymm (closure_minimal inter_subset_left hKcl) ?_
    intro x hxK
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨d, hd⟩
    have hxFd : x ∈ F d := mem_iInter.mp hxK d
    rcases mem_iUnion₂.mp hxFd with ⟨B, hB, hxB⟩
    let Bslice := stepSlice d B i
    have hBslice_mem : Bslice ∈ boxes (d + 1) :=
      List.mem_flatMap.mpr ⟨B, hB, by simp [children, Bslice]⟩
    have hp_K : Bslice.pt ∈ K := hpt_mem_K (d + 1) Bslice hBslice_mem
    let hp := B.pick_slice hE hEdense i
    have hp_eq : Bslice.pt = hp.choose :=
      (B.shrink hE hp.choose hp.choose_spec.1 hp.choose_spec.2.2 (d + 1)).choose_spec.2.1
    have hp_S : Bslice.pt ∈ sliceSet m i := hp_eq ▸ hp.choose_spec.2.1
    have hp_B : Bslice.pt ∈ B.set := hp_eq ▸ hp.choose_spec.1
    refine ⟨Bslice.pt, ⟨hp_K, hp_S⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hx1 : (B.lo j).1 ≤ (x j).1 := (hxB j (mem_univ j)).1
    have hx2 : (x j).1 ≤ (B.hi j).1 := (hxB j (mem_univ j)).2
    have hp1 : (B.lo j).1 ≤ (Bslice.pt j).1 := (hp_B j (mem_univ j)).1
    have hp2 : (Bslice.pt j).1 ≤ (B.hi j).1 := (hp_B j (mem_univ j)).2
    have hdiam := hboxes_diam d B hB j
    constructor <;> linarith
  exact ⟨K, hKcl, hKne, hKdisj, hKker⟩

lemma exists_rat_box_in_open_slice {n : ℕ} (i : Fin (n + 2)) (q : QUnit)
    {O : Set {x : Cube (n + 2) // x i = q.1}} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ (a b : Fin (n + 1) → ℚ),
      (∀ j, 0 < a j) ∧ (∀ j, a j < b j) ∧ (∀ j, b j < 1) ∧
      ∀ (x : Cube (n + 2)) (hxi : x i = q.1),
        (∀ j : Fin (n + 1), (a j : ℝ) < (x (i.succAbove j)).1 ∧ (x (i.succAbove j)).1 < (b j : ℝ)) →
        (⟨x, hxi⟩ : {x : Cube (n + 2) // x i = q.1}) ∈ O := by
  rcases hOne with ⟨⟨x0, hx0i⟩, hx0O⟩
  rcases isOpen_induced_iff.mp hO with ⟨U, hUopen, hUO⟩
  have hx0U : x0 ∈ U := by rw [← hUO] at hx0O; exact hx0O
  rcases Metric.isOpen_iff.mp hUopen x0 hx0U with ⟨ε, hε, hball⟩
  have hex_ab : ∀ j : Fin (n + 1), ∃ a b : ℚ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ y : IUnit, (a : ℝ) < y.1 → y.1 < (b : ℝ) → dist y (x0 (i.succAbove j)) < ε := by
    intro j
    let t : ℝ := (x0 (i.succAbove j)).1
    have ht0 : 0 ≤ t := (x0 (i.succAbove j)).2.1
    have ht1 : t ≤ 1 := (x0 (i.succAbove j)).2.2
    have hlo_lt_hi : max (0 : ℝ) (t - ε / 2) < min (1 : ℝ) (t + ε / 2) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rcases exists_rat_btwn hlo_lt_hi with ⟨a, ha1, ha2⟩
    rcases exists_rat_btwn ha2 with ⟨b, hb1, hb2⟩
    have ha0 : (0 : ℚ) < a := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) ha1
    have hab : a < b := by exact_mod_cast hb1
    have hb1' : b < 1 := by exact_mod_cast lt_of_lt_of_le hb2 (min_le_left _ _)
    refine ⟨a, b, ha0, hab, hb1', fun y hya hyb => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha' : t - ε / 2 < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha1
    have hb' : (b : ℝ) < t + ε / 2 := lt_of_lt_of_le hb2 (min_le_right _ _)
    constructor <;> linarith
  choose a b h0 hab h1 hdist using hex_ab
  refine ⟨a, b, h0, hab, h1, fun x hxi hbox => ?_⟩
  rw [← hUO]
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro k
  induction k using i.succAboveCases with
  | x => dsimp only; rw [hxi, hx0i, dist_self]; exact hε
  | p j => exact hdist j (x (i.succAbove j)) (hbox j).1 (hbox j).2

lemma slice_compl_mem_QPowSublocale {m : ℕ} (i : Fin m) (q : QUnit) :
    (⟨{x : Cube m | x i = q.1}ᶜ, (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl⟩ :
      Opens (Cube m)) ∈ QPowSublocale m := by
  intro k
  rw [spatialNucleus_eq_iff_closure]
  change closure ({x : Cube m | x i = q.1}ᶜᶜ ∩ sliceSet m k) = {x : Cube m | x i = q.1}ᶜᶜ
  rw [compl_compl]
  refine le_antisymm (closure_minimal inter_subset_left (isClosed_eq (continuous_apply i) continuous_const)) ?_
  intro x hxi
  by_cases hki : k = i
  · subst hki
    refine subset_closure ⟨hxi, ?_⟩
    change x k ∈ qSet
    rw [show x k = q.1 from hxi]
    exact q.2
  · rw [Metric.mem_closure_iff]
    intro ε hε
    rcases qSet_dense.inter_open_nonempty (Metric.ball (x k) ε) Metric.isOpen_ball
      ⟨x k, Metric.mem_ball_self hε⟩ with ⟨y, hyball, hyq⟩
    refine ⟨Function.update x k y, ⟨?_, ?_⟩, ?_⟩
    · change Function.update x k y i = q.1
      rw [Function.update_of_ne (Ne.symm hki)]
      exact hxi
    · simp [sliceSet, hyq]
    · rw [dist_pi_lt_iff hε]
      intro j
      by_cases hjk : j = k
      · subst hjk
        simpa [dist_comm] using hyball
      · rw [Function.update_of_ne hjk, dist_self]
        exact hε

lemma not_hasLocDimLe_QPowFrame : ∀ n : ℕ, ¬ HasLocDimLe n (QPowFrame (n + 1))
  | 0 => by
    intro h
    let V : Opens IUnit := ⟨{x : IUnit | x.1 < (1 : ℝ) / 2}, isOpen_lt continuous_subtype_val continuous_const⟩
    let u : QPowFrame 1 := qPowProj 1 0 (Opens.comap qUnitValMap V)
    have hVmem : Opens.comap (cubeProjMap 1 0) V ∈ QPowSublocale 1 := by
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [spatialNucleus_eq_iff_closure]
      refine le_antisymm (closure_minimal inter_subset_left (Opens.comap (cubeProjMap 1 0) V).isOpen.isClosed_compl) ?_
      intro x hx
      have hxge : (1 : ℝ) / 2 ≤ (x 0).1 := le_of_not_gt hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hlo : max ((x 0).1) ((1 : ℝ) / 2) = (x 0).1 := max_eq_left hxge
      by_cases hx1 : (x 0).1 < 1
      · rcases exists_rat_btwn (show (x 0).1 < min 1 ((x 0).1 + ε / 2) from
            lt_min hx1 (by linarith)) with ⟨q, hq1, hq2⟩
        have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
        have hq1' : (q : ℝ) < 1 := lt_of_lt_of_le hq2 (min_le_left _ _)
        let y : Cube 1 := fun _ => ⟨(q : ℝ), le_of_lt hq0, le_of_lt hq1'⟩
        refine ⟨y, ⟨?_, ?_⟩, ?_⟩
        · change ¬ (q : ℝ) < (1 : ℝ) / 2; linarith
        · exact ⟨q, rfl, by exact_mod_cast hq0, by exact_mod_cast hq1'⟩
        · rw [dist_pi_lt_iff hε]
          intro j; have hj : j = 0 := Subsingleton.elim _ _; subst hj
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          have hq2' : (q : ℝ) < (x 0).1 + ε / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
          constructor <;> linarith
      · have hx_eq : (x 0).1 = 1 := le_antisymm (x 0).2.2 (le_of_not_gt hx1)
        rcases exists_rat_btwn (show max ((1 : ℝ) / 2) (1 - ε / 2) < 1 from
            max_lt (by norm_num) (by linarith)) with ⟨q, hq1, hq2⟩
        have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_of_lt hq1))
        let y : Cube 1 := fun _ => ⟨(q : ℝ), le_of_lt hq0, le_of_lt hq2⟩
        refine ⟨y, ⟨?_, ?_⟩, ?_⟩
        · change ¬ (q : ℝ) < (1 : ℝ) / 2
          linarith [le_max_left ((1 : ℝ) / 2) (1 - ε / 2)]
        · exact ⟨q, rfl, by exact_mod_cast hq0, by exact_mod_cast hq2⟩
        · rw [dist_pi_lt_iff hε]
          intro j; have hj : j = 0 := Subsingleton.elim _ _; subst hj
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          have hq1' : 1 - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
          constructor <;> linarith
    have hu_val : u.1 = Opens.comap (cubeProjMap 1 0) V := by
      dsimp only [u]
      rw [qPowProj_comap]
      exact congrArg Subtype.val ((QPowSublocale 1).restrict_of_mem hVmem)
    rcases h u with hbot | htop
    · have hval := congrArg Subtype.val hbot
      rw [hu_val, QPowFrame_bot_val] at hval
      have hmem : (fun _ : Fin 1 => (⟨0, by norm_num, by norm_num⟩ : IUnit)) ∈
          Opens.comap (cubeProjMap 1 0) V := by
        change (0 : ℝ) < (1 : ℝ) / 2; norm_num
      rw [hval] at hmem
      exact hmem
    · have hval := congrArg Subtype.val htop
      rw [hu_val] at hval
      have hmem : (fun _ : Fin 1 => (⟨1, by norm_num, by norm_num⟩ : IUnit)) ∈
          Opens.comap (cubeProjMap 1 0) V := by
        rw [hval]; trivial
      change (1 : ℝ) < (1 : ℝ) / 2 at hmem
      linarith
  | n + 1 => by
    intro ⟨f, hf⟩
    have hIH := not_hasLocDimLe_QPowFrame n
    rcases exists_extension_to_gdelta f with ⟨W, fTilde, hW_top, hfTilde_cont, hfTilde_ext⟩
    let H : Set (Cube (n + 2)) := ⋂ k : ℕ, (W k : Set (Cube (n + 2)))
    have hex_Vr : ∀ r : QUnit, ∃ V : Opens (Cube (n + 2)),
        (Subtype.val ⁻¹' (V : Set (Cube (n + 2))) : Set H) =
          fTilde ⁻¹' ({r.1}ᶜ : Set IUnit) := by
      intro r
      have hopen : IsOpen (fTilde ⁻¹' ({r.1}ᶜ : Set IUnit)) :=
        isOpen_compl_singleton.preimage hfTilde_cont
      rcases isOpen_induced_iff.mp hopen with ⟨S, hSopen, hSeq⟩
      exact ⟨⟨S, hSopen⟩, hSeq⟩
    choose Vr hVr using hex_Vr
    have hVr_j : ∀ r : QUnit, jPow (n + 2) (Vr r) = (f (complSingleton r)).1 := fun r => by
      have heq : Opens.comap qUnitValMap ⟨{r.1}ᶜ, isOpen_compl_singleton⟩ = complSingleton r := by
        ext x
        change x.1 ≠ r.1 ↔ x ≠ r
        exact Subtype.coe_ne_coe
      rw [← heq]
      exact hfTilde_ext ⟨{r.1}ᶜ, isOpen_compl_singleton⟩ (Vr r) (hVr r)
    -- Show every W kᶜ and every (Vr r)ᶜ is nowhere dense on every rational slice.
    have hW_dense : ∀ (i : Fin (n + 2)) (q : QUnit) (k : ℕ),
        Dense ((Subtype.val ⁻¹' ((W k : Set (Cube (n + 2)))ᶜ) :
          Set {x : Cube (n + 2) // x i = q.1})ᶜ) := by
      intro i q k
      rw [dense_iff_inter_open]
      intro O hO hOne
      by_contra hdisj
      have hOsub : ∀ x : {x : Cube (n + 2) // x i = q.1}, x ∈ O → x.1 ∉ W k := by
        intro x hxO hxW
        exact hdisj ⟨x, hxO, by simpa using hxW⟩
      rcases exists_rat_box_in_open_slice i q hO hOne with ⟨a, b, h0, hab, h1, hbox⟩
      let Wbox : Opens (Cube (n + 2)) :=
        ⟨{x : Cube (n + 2) | ∀ j : Fin (n + 1),
            (a j : ℝ) < (x (i.succAbove j)).1 ∧ (x (i.succAbove j)).1 < (b j : ℝ)},
         by
           have heq : {x : Cube (n + 2) | ∀ j : Fin (n + 1),
               (a j : ℝ) < (x (i.succAbove j)).1 ∧ (x (i.succAbove j)).1 < (b j : ℝ)} =
               ⋂ j : Fin (n + 1), {x : Cube (n + 2) |
                 (a j : ℝ) < (x (i.succAbove j)).1 ∧ (x (i.succAbove j)).1 < (b j : ℝ)} := by
             ext x; simp
           rw [heq]
           exact isOpen_iInter_of_finite fun j =>
             (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply (i.succAbove j) : Continuous fun x : Cube (n + 2) => x (i.succAbove j)))).inter
               (isOpen_lt (continuous_subtype_val.comp (continuous_apply (i.succAbove j) : Continuous fun x : Cube (n + 2) => x (i.succAbove j))) continuous_const)⟩
      let Pcompl : Opens (Cube (n + 2)) :=
        ⟨{x : Cube (n + 2) | x i = q.1}ᶜ, (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl⟩
      have hle : W k ⊓ Wbox ≤ Pcompl := by
        intro x ⟨hxW, hxBox⟩ hxi
        exact hOsub ⟨x, hxi⟩ (hbox x hxi hxBox) hxW
      have hj : jPow (n + 2) Wbox ≤ Pcompl := by
        calc
          jPow (n + 2) Wbox = ⊤ ⊓ jPow (n + 2) Wbox := by simp
          _ = jPow (n + 2) (W k) ⊓ jPow (n + 2) Wbox := by rw [hW_top k]
          _ = jPow (n + 2) (W k ⊓ Wbox) := (jPow (n + 2)).map_inf.symm
          _ ≤ jPow (n + 2) Pcompl := (jPow (n + 2)).monotone hle
          _ = Pcompl := congrArg Subtype.val ((QPowSublocale (n + 2)).restrict_of_mem
                (slice_compl_mem_QPowSublocale i q))
      let x0 : Cube (n + 2) :=
        i.insertNth q.1 (fun j => ⟨((a j : ℝ) + (b j : ℝ)) / 2,
          by
            have ha0 : (0 : ℝ) < a j := by exact_mod_cast h0 j
            have hab' : (a j : ℝ) < b j := by exact_mod_cast hab j
            linarith,
          by
            have hb1 : (b j : ℝ) < 1 := by exact_mod_cast h1 j
            have hab' : (a j : ℝ) < b j := by exact_mod_cast hab j
            linarith⟩)
      have hx0_box : x0 ∈ Wbox := by
        intro j
        simp only [x0, Fin.insertNth_apply_succAbove]
        have hab' : (a j : ℝ) < b j := by exact_mod_cast hab j
        exact ⟨by linarith, by linarith⟩
      have hx0_P : x0 ∈ Pcompl := hj ((jPow (n + 2)).le_apply hx0_box)
      exact hx0_P (by simp [x0])
    have hVr_dense : ∀ (i : Fin (n + 2)) (q : QUnit) (r : QUnit),
        Dense ((Subtype.val ⁻¹' ((Vr r : Set (Cube (n + 2)))ᶜ) :
          Set {x : Cube (n + 2) // x i = q.1})ᶜ) := by
      intro i q r
      rw [dense_iff_inter_open]
      intro O hO hOne
      by_contra hdisj
      have hOsub : ∀ x : {x : Cube (n + 2) // x i = q.1}, x ∈ O → x.1 ∉ Vr r := by
        intro x hxO hxV
        exact hdisj ⟨x, hxO, by simpa using hxV⟩
      rcases exists_rat_box_in_open_slice i q hO hOne with ⟨a, b, h0, hab, h1, hbox⟩
      let Wbox : Opens (Cube (n + 2)) :=
        ⨅ j : Fin (n + 1), Opens.comap (cubeProjMap (n + 2) (i.succAbove j))
          ⟨{y : IUnit | (a j : ℝ) < y.1 ∧ y.1 < (b j : ℝ)},
           (isOpen_lt continuous_const continuous_subtype_val).inter
             (isOpen_lt continuous_subtype_val continuous_const)⟩
      let Pcompl : Opens (Cube (n + 2)) :=
        Opens.comap (cubeProjMap (n + 2) i) ⟨{q.1}ᶜ, isOpen_compl_singleton⟩
      have hle_open : Vr r ⊓ Wbox ≤ Pcompl := by
        intro x ⟨hxV, hxBox⟩ hxi
        have hxBox' : ∀ j : Fin (n + 1),
            (a j : ℝ) < (x (i.succAbove j)).1 ∧ (x (i.succAbove j)).1 < (b j : ℝ) := by
          intro j
          have := (opens_mem_iInf_fintype _ x).mp hxBox j
          exact this
        exact hOsub ⟨x, hxi⟩ (hbox x hxi hxBox') hxV
      let a_el : QPowFrame (n + 2) := qPowProj (n + 2) i (complSingleton q)
      let b_el : QPowFrame (n + 2) := f (complSingleton r)
      let u_el : QPowFrame (n + 2) :=
        ⨅ j : Fin (n + 1), qPowProj (n + 2) (i.succAbove j) (ratIntervalOpen (a j) (b j))
      have ha_eq : a_el = (QPowSublocale (n + 2)).restrict Pcompl := by
        have hqeq : complSingleton q = Opens.comap qUnitValMap ⟨{q.1}ᶜ, isOpen_compl_singleton⟩ := by
          ext y; exact Subtype.coe_ne_coe.symm
        dsimp only [a_el]
        rw [hqeq, qPowProj_comap]
      have hb_eq : b_el = (QPowSublocale (n + 2)).restrict (Vr r) :=
        Subtype.ext (hVr_j r).symm
      have hu_eq : u_el = (QPowSublocale (n + 2)).restrict Wbox := by
        dsimp only [u_el, Wbox]
        rw [frameHom_map_iInf_fintype]
        refine iInf_congr fun j => qPowProj_comap (n + 2) (i.succAbove j) _
      have hinf_le : b_el ⊓ u_el ≤ a_el := by
        rw [ha_eq, hb_eq, hu_eq, ← map_inf]
        exact OrderHomClass.mono (QPowSublocale (n + 2)).restrict hle_open
      have hdim1 : HasLocDimLe n (openSublocale ((closedSublocale a_el).restrict u_el)) :=
        hasLocDimLe_of_inf_le hinf_le (hf r)
      -- Now transport via `closedFiberIsoQPow` and `openBoxIsoQPow`!
      rcases closedFiberIsoQPow (n + 1) i q with ⟨e_fiber, he_fiber⟩
      let u_box : QPowFrame (n + 1) :=
        ⨅ j : Fin (n + 1), qPowProj (n + 1) j (ratIntervalOpen (a j) (b j))
      have he_ubox : e_fiber.symm u_box = (closedSublocale a_el).restrict u_el := by
        change (orderIsoToFrameHom e_fiber.symm)
            (⨅ j : Fin (n + 1), qPowProj (n + 1) j (ratIntervalOpen (a j) (b j))) =
          (closedSublocale a_el).restrict
            (⨅ j : Fin (n + 1), qPowProj (n + 2) (i.succAbove j) (ratIntervalOpen (a j) (b j)))
        rw [frameHom_map_iInf_fintype (orderIsoToFrameHom e_fiber.symm),
          frameHom_map_iInf_fintype (closedSublocale a_el).restrict]
        refine iInf_congr fun j => he_fiber j _
      let e_open : openSublocale ((closedSublocale a_el).restrict u_el) ≃o openSublocale u_box :=
        { toFun := fun x => ⟨e_fiber x.1, by
            change u_box ⇨ e_fiber x.1 = e_fiber x.1
            have hx : ((closedSublocale a_el).restrict u_el) ⇨ x.1 = x.1 := x.2
            have he_himp : ∀ p q : closedSublocale a_el, e_fiber (p ⇨ q) = e_fiber p ⇨ e_fiber q := by
              intro p q
              refine le_antisymm ?_ ?_
              · rw [le_himp_iff, ← e_fiber.map_inf]; exact e_fiber.monotone (le_himp_iff.mp le_rfl)
              · rw [← e_fiber.apply_symm_apply (e_fiber p ⇨ e_fiber q)]
                apply e_fiber.monotone
                rw [le_himp_iff, ← e_fiber.map_rel_iff, e_fiber.map_inf, e_fiber.apply_symm_apply]
                exact le_himp_iff.mp le_rfl
            have h1 := congrArg e_fiber hx
            rw [he_himp] at h1
            have h2 : e_fiber ((closedSublocale a_el).restrict u_el) = u_box := by
              rw [← he_ubox, e_fiber.apply_symm_apply]
            rwa [h2] at h1⟩
          invFun := fun y => ⟨e_fiber.symm y.1, by
            change ((closedSublocale a_el).restrict u_el) ⇨ e_fiber.symm y.1 = e_fiber.symm y.1
            have hy : u_box ⇨ y.1 = y.1 := y.2
            have he_himp : ∀ p q : QPowFrame (n + 1), e_fiber.symm (p ⇨ q) = e_fiber.symm p ⇨ e_fiber.symm q := by
              intro p q
              refine le_antisymm ?_ ?_
              · rw [le_himp_iff, ← e_fiber.symm.map_inf]; exact e_fiber.symm.monotone (le_himp_iff.mp le_rfl)
              · rw [← e_fiber.symm.apply_symm_apply (e_fiber.symm p ⇨ e_fiber.symm q)]
                apply e_fiber.symm.monotone
                rw [le_himp_iff, ← e_fiber.symm.map_rel_iff, e_fiber.symm.map_inf, e_fiber.symm.apply_symm_apply]
                exact le_himp_iff.mp le_rfl
            have h1 := congrArg e_fiber.symm hy
            rw [he_himp, he_ubox] at h1
            exact h1⟩
          left_inv := fun x => Subtype.ext (e_fiber.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e_fiber.apply_symm_apply y.1)
          map_rel_iff' := fun {x₁ x₂} => e_fiber.map_rel_iff }
      rcases openBoxIsoQPow (n + 1) a b h0 hab h1 with ⟨e_box⟩
      have hdim_box : HasLocDimLe n (QPowFrame (n + 1)) :=
        hasLocDimLe_of_orderIso (e_open.trans e_box) hdim1
      exact hIH hdim_box
    -- Now combine W kᶜ and (Vr r)ᶜ into a single sequence `E : ℕ → Set (Cube (n + 2))`!
    have : Countable QUnit := Countable.of_equiv ℚ ratHomeomorphQUnit.toEquiv
    have : Countable (ℕ ⊕ QUnit) := inferInstance
    rcases exists_surjective_nat (ℕ ⊕ QUnit) with ⟨enum, henum⟩
    let E : ℕ → Set (Cube (n + 2)) := fun k =>
      match enum k with
      | Sum.inl j => (W j : Set (Cube (n + 2)))ᶜ
      | Sum.inr r => (Vr r : Set (Cube (n + 2)))ᶜ
    have hEcl : ∀ k, IsClosed (E k) := fun k => by
      dsimp only [E]
      cases enum k with
      | inl j => exact (W j).isOpen.isClosed_compl
      | inr r => exact (Vr r).isOpen.isClosed_compl
    have hEdense : ∀ (i : Fin (n + 2)) (q : QUnit) (k : ℕ),
        Dense ((Subtype.val ⁻¹' (E k) : Set {x : Cube (n + 2) // x i = q.1})ᶜ) := fun i q k => by
      dsimp only [E]
      cases h : enum k with
      | inl j => exact hW_dense i q j
      | inr r => exact hVr_dense i q r
    rcases exists_compact_kernel_disjoint (by omega : 0 < n + 2) E hEcl hEdense with
      ⟨K, hKcl, hKne, hKdisj, hKker⟩
    have hKH : K ⊆ H := by
      intro x hxK
      rw [mem_iInter]
      intro j
      rcases henum (Sum.inl j) with ⟨k, hk⟩
      have hdis := Set.disjoint_left.mp (hKdisj k) hxK
      dsimp only [E] at hdis
      rw [hk] at hdis
      exact not_not.mp hdis
    have hKmiss : ∀ r : QUnit, ∀ x ∈ K, x ∈ Vr r := by
      intro r x hxK
      rcases henum (Sum.inr r) with ⟨k, hk⟩
      have hdis := Set.disjoint_left.mp (hKdisj k) hxK
      dsimp only [E] at hdis
      rw [hk] at hdis
      exact not_not.mp hdis
    -- Image of K under fTilde is compact in IUnit and disjoint from qSet.
    let Ksub : Set H := Subtype.val ⁻¹' K
    have hKsub_comp : IsCompact Ksub := by
      have h1 : IsCompact K := hKcl.isCompact
      -- Wait: `Ksub` is compact because `K ⊆ H` and `Subtype.val '' Ksub = K`!
      rw [isCompact_iff_isCompact_univ]
      have hhomeo : Ksub ≃ₜ K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hKH y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
          continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
      have : CompactSpace K := isCompact_iff_compactSpace.mp h1
      have hcomp_img : IsCompact (hhomeo.symm '' (Set.univ : Set K)) :=
        isCompact_univ.image hhomeo.symm.continuous
      rwa [Set.image_univ, hhomeo.symm.range_coe] at hcomp_img
    have himg_cl : IsClosed (fTilde '' Ksub) := (hKsub_comp.image hfTilde_cont).isClosed
    let Wopen : Opens IUnit := ⟨(fTilde '' Ksub)ᶜ, himg_cl.isOpen_compl⟩
    have hWopen_Q : Opens.comap qUnitValMap Wopen = ⊤ := by
      ext r
      change r.1 ∉ fTilde '' Ksub ↔ True
      simp only [iff_true]
      rintro ⟨⟨x, hxH⟩, hxK, hfxr⟩
      have hxVr : x ∈ Vr r := hKmiss r x hxK
      have hxpre : (⟨x, hxH⟩ : H) ∈ Subtype.val ⁻¹' (Vr r : Set (Cube (n + 2))) := hxVr
      rw [hVr r] at hxpre
      exact hxpre hfxr
    rcases isOpen_induced_iff.mp (Wopen.isOpen.preimage hfTilde_cont) with ⟨Wt_set, hWt_open, hWt_eq⟩
    let Wt : Opens (Cube (n + 2)) := ⟨Wt_set, hWt_open⟩
    have hWt_j : jPow (n + 2) Wt = ⊤ := by
      rw [hfTilde_ext Wopen Wt hWt_eq, hWopen_Q, map_top]
      rfl
    have hWt_le : Wt ≤ ⟨Kᶜ, hKcl.isOpen_compl⟩ := by
      intro x hxWt hxK
      have hxH : x ∈ H := hKH hxK
      have h1 : (⟨x, hxH⟩ : H) ∈ Subtype.val ⁻¹' Wt_set := hxWt
      rw [hWt_eq] at h1
      exact h1 ⟨⟨x, hxH⟩, hxK, rfl⟩
    have hKcompl_mem : (⟨Kᶜ, hKcl.isOpen_compl⟩ : Opens (Cube (n + 2))) ∈ QPowSublocale (n + 2) := by
      intro i
      rw [spatialNucleus_eq_iff_closure]
      change closure (Kᶜᶜ ∩ sliceSet (n + 2) i) = Kᶜᶜ
      rw [compl_compl]
      exact hKker i
    have htop_le : (⊤ : Opens (Cube (n + 2))) ≤ ⟨Kᶜ, hKcl.isOpen_compl⟩ := by
      calc
        (⊤ : Opens (Cube (n + 2))) = jPow (n + 2) Wt := hWt_j.symm
        _ ≤ jPow (n + 2) ⟨Kᶜ, hKcl.isOpen_compl⟩ := (jPow (n + 2)).monotone hWt_le
        _ = ⟨Kᶜ, hKcl.isOpen_compl⟩ :=
          congrArg Subtype.val ((QPowSublocale (n + 2)).restrict_of_mem hKcompl_mem)
    rcases hKne with ⟨x0, hx0K⟩
    exact htop_le (show x0 ∈ (⊤ : Opens (Cube (n + 2))) from trivial) hx0K

/-! ### Section 8: Open Sublocales of `QPowFrame n` and Main Theorem -/

lemma exists_rat_box_in_open_cube {m : ℕ} {U : Opens (Cube m)} (hU : (U : Set (Cube m)).Nonempty) :
    ∃ (a b : Fin m → ℚ),
      (∀ j, 0 < a j) ∧ (∀ j, a j < b j) ∧ (∀ j, b j < 1) ∧
      (⨅ j : Fin m, Opens.comap (cubeProjMap m j)
        ⟨{y : IUnit | (a j : ℝ) < y.1 ∧ y.1 < (b j : ℝ)},
         (isOpen_lt continuous_const continuous_subtype_val).inter
           (isOpen_lt continuous_subtype_val continuous_const)⟩) ≤ U := by
  rcases hU with ⟨x0, hx0U⟩
  rcases Metric.isOpen_iff.mp U.isOpen x0 hx0U with ⟨ε, hε, hball⟩
  have hex_ab : ∀ j : Fin m, ∃ a b : ℚ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ y : IUnit, (a : ℝ) < y.1 → y.1 < (b : ℝ) → dist y (x0 j) < ε := by
    intro j
    let t : ℝ := (x0 j).1
    have ht0 : 0 ≤ t := (x0 j).2.1
    have ht1 : t ≤ 1 := (x0 j).2.2
    have hlo_lt_hi : max (0 : ℝ) (t - ε / 2) < min (1 : ℝ) (t + ε / 2) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rcases exists_rat_btwn hlo_lt_hi with ⟨a, ha1, ha2⟩
    rcases exists_rat_btwn ha2 with ⟨b, hb1, hb2⟩
    have ha0 : (0 : ℚ) < a := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) ha1
    have hab : a < b := by exact_mod_cast hb1
    have hb1' : b < 1 := by exact_mod_cast lt_of_lt_of_le hb2 (min_le_left _ _)
    refine ⟨a, b, ha0, hab, hb1', fun y hya hyb => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha' : t - ε / 2 < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha1
    have hb' : (b : ℝ) < t + ε / 2 := lt_of_lt_of_le hb2 (min_le_right _ _)
    constructor <;> linarith
  choose a b h0 hab h1 hdist using hex_ab
  refine ⟨a, b, h0, hab, h1, fun x hx => ?_⟩
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  have hj := (opens_mem_iInf_fintype _ x).mp hx j
  exact hdist j (x j) hj.1 hj.2

lemma hasLocDimLe_openSublocale_of_le {d : ℕ} {X : Type} [Order.Frame X] {u v : X}
    (hle : u ≤ v) (hv : HasLocDimLe d (openSublocale v)) :
    HasLocDimLe d (openSublocale u) := by
  let u' : openSublocale v := (openSublocale v).restrict u
  let e : openSublocale u' ≃o openSublocale u :=
    { toFun := fun x => ⟨x.1.1, by
        have hvx : v ⇨ x.1.1 = x.1.1 := x.1.2
        have hux : (v ⇨ u) ⇨ x.1.1 = x.1.1 := by
          have := congrArg Subtype.val x.2
          change ((openSublocale v).restrict u : X) ⇨ x.1.1 = x.1.1 at this
          rwa [openSublocale_restrict_val] at this
        refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
        calc
          u ⇨ x.1.1 ≤ (v ⇨ u) ⇨ x.1.1 := by
            rw [le_himp_iff]
            calc
              (u ⇨ x.1.1) ⊓ (v ⇨ u) ≤ v ⇨ x.1.1 := by
                rw [le_himp_iff]
                calc
                  (u ⇨ x.1.1) ⊓ (v ⇨ u) ⊓ v = (u ⇨ x.1.1) ⊓ ((v ⇨ u) ⊓ v) := inf_assoc _ _ _
                  _ ≤ (u ⇨ x.1.1) ⊓ u := inf_le_inf_left _ (le_himp_iff.mp le_rfl)
                  _ ≤ x.1.1 := le_himp_iff.mp le_rfl
              _ = x.1.1 := hvx
          _ = x.1.1 := hux⟩
      invFun := fun y =>
        have huy : u ⇨ y.1 = y.1 := y.2
        have hvy : v ⇨ y.1 = y.1 := by
          refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
          calc
            v ⇨ y.1 ≤ u ⇨ y.1 := himp_le_himp_right hle
            _ = y.1 := huy
        ⟨⟨y.1, hvy⟩, by
          apply Subtype.ext
          change ((openSublocale v).restrict u : X) ⇨ y.1 = y.1
          rw [openSublocale_restrict_val]
          refine le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
          calc
            (v ⇨ u) ⇨ y.1 ≤ u ⇨ y.1 := himp_le_himp_right (le_himp_iff.mpr inf_le_left)
            _ = y.1 := huy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact hasLocDimLe_of_orderIso e (hasLocDimLe_openSublocale u' hv)

lemma not_hasLocDimLe_openSublocale_QPowFrame {n : ℕ} {u : QPowFrame (n + 1)} (hu : u ≠ ⊥) :
    ¬ HasLocDimLe n (openSublocale u) := by
  intro hdim
  have hne : (u.1 : Set (Cube (n + 1))).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hu
    apply Subtype.ext
    rw [QPowFrame_bot_val]
    exact SetLike.coe_injective hempty
  rcases exists_rat_box_in_open_cube hne with ⟨a, b, h0, hab, h1, hsub⟩
  let u_box : QPowFrame (n + 1) :=
    ⨅ j : Fin (n + 1), qPowProj (n + 1) j (ratIntervalOpen (a j) (b j))
  have hubox_le : u_box ≤ u := by
    have h1' : u_box = (QPowSublocale (n + 1)).restrict
        (⨅ j : Fin (n + 1), Opens.comap (cubeProjMap (n + 1) j)
          ⟨{y : IUnit | (a j : ℝ) < y.1 ∧ y.1 < (b j : ℝ)},
           (isOpen_lt continuous_const continuous_subtype_val).inter
             (isOpen_lt continuous_subtype_val continuous_const)⟩) := by
      dsimp only [u_box]
      rw [frameHom_map_iInf_fintype]
      refine iInf_congr fun j => qPowProj_comap (n + 1) j _
    have hu_eq : (QPowSublocale (n + 1)).restrict u.1 = u :=
      (QPowSublocale (n + 1)).restrict_of_mem u.2
    rw [h1', ← hu_eq]
    exact OrderHomClass.mono (QPowSublocale (n + 1)).restrict hsub
  have hdim_box : HasLocDimLe n (openSublocale u_box) :=
    hasLocDimLe_openSublocale_of_le hubox_le hdim
  rcases openBoxIsoQPow (n + 1) a b h0 hab h1 with ⟨e_box⟩
  exact not_hasLocDimLe_QPowFrame n (hasLocDimLe_of_orderIso e_box hdim_box)

def localeIsoToOrderIso {P Q : Locale.{0}} (e : P ≅ Q) : (P : Type) ≃o (Q : Type) where
  toFun := e.inv.unop.hom
  invFun := e.hom.unop.hom
  left_inv x := by
    have h : e.inv.unop ≫ e.hom.unop = 𝟙 P.unop := Quiver.Hom.op_inj e.hom_inv_id
    have := congrArg (fun f : P.unop ⟶ P.unop => f.hom x) h
    simpa using this
  right_inv y := by
    have h : e.hom.unop ≫ e.inv.unop = 𝟙 Q.unop := Quiver.Hom.op_inj e.inv_hom_id
    have := congrArg (fun f : Q.unop ⟶ Q.unop => f.hom y) h
    simpa using this
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have h1 : e.hom.unop.hom (e.inv.unop.hom a) ≤ e.hom.unop.hom (e.inv.unop.hom b) :=
        OrderHomClass.mono e.hom.unop.hom h
      have hl : e.hom.unop.hom (e.inv.unop.hom a) = a := by
        have h' : e.inv.unop ≫ e.hom.unop = 𝟙 P.unop := Quiver.Hom.op_inj e.hom_inv_id
        simpa using congrArg (fun f : P.unop ⟶ P.unop => f.hom a) h'
      have hr : e.hom.unop.hom (e.inv.unop.hom b) = b := by
        have h' : e.inv.unop ≫ e.hom.unop = 𝟙 P.unop := Quiver.Hom.op_inj e.hom_inv_id
        simpa using congrArg (fun f : P.unop ⟶ P.unop => f.hom b) h'
      rwa [hl, hr] at h1
    · exact fun h => OrderHomClass.mono e.inv.unop.hom h

lemma isRatPower_iso_QPowLocale {n : ℕ} {P : Locale.{0}} (hP : IsRatPower n P) :
    Nonempty (P ≅ QPowLocale n) := by
  rcases hP with ⟨πP, ⟨hlimP⟩⟩
  rcases isRatPower_QPowLocale n with ⟨πQ, ⟨hlimQ⟩⟩
  exact ⟨hlimP.conePointUniqueUpToIso hlimQ⟩

lemma openSublocale_iso_of_orderIso {X Y : Type} [Order.Frame X] [Order.Frame Y]
    (e : X ≃o Y) (u : X) :
    Nonempty (openSublocale u ≃o openSublocale (e u)) := by
  have he_himp : ∀ p q : X, e (p ⇨ q) = e p ⇨ e q := by
    intro p q
    refine le_antisymm ?_ ?_
    · rw [le_himp_iff, ← e.map_inf]; exact e.monotone (le_himp_iff.mp le_rfl)
    · rw [← e.apply_symm_apply (e p ⇨ e q)]
      apply e.monotone
      rw [le_himp_iff, ← e.map_rel_iff, e.map_inf, e.apply_symm_apply]
      exact le_himp_iff.mp le_rfl
  have he_himp' : ∀ p q : Y, e.symm (p ⇨ q) = e.symm p ⇨ e.symm q := by
    intro p q
    refine le_antisymm ?_ ?_
    · rw [le_himp_iff, ← e.symm.map_inf]; exact e.symm.monotone (le_himp_iff.mp le_rfl)
    · rw [← e.symm.apply_symm_apply (e.symm p ⇨ e.symm q)]
      apply e.symm.monotone
      rw [le_himp_iff, ← e.symm.map_rel_iff, e.symm.map_inf, e.symm.apply_symm_apply]
      exact le_himp_iff.mp le_rfl
  exact ⟨{
    toFun := fun x => ⟨e x.1, by change e u ⇨ e x.1 = e x.1; rw [← he_himp, x.2]⟩
    invFun := fun y => ⟨e.symm y.1, by
      change u ⇨ e.symm y.1 = e.symm y.1
      have h1 := congrArg e.symm y.2
      change e.symm (e u ⇨ y.1) = e.symm y.1 at h1
      rwa [he_himp', e.symm_apply_apply] at h1⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    map_rel_iff' := fun {x₁ x₂} => e.map_rel_iff }⟩

lemma domain_invariance (m n : ℕ) (P Q : Locale.{0})
    (hP : IsRatPower m P) (hQ : IsRatPower n Q)
    (u : P) (v : Q) (hu : u ≠ ⊥) (hv : v ≠ ⊥)
    (hiso : Nonempty (Locale.of (openSublocale u) ≅ Locale.of (openSublocale v))) :
    m = n := by
  rcases isRatPower_iso_QPowLocale hP with ⟨eP⟩
  rcases isRatPower_iso_QPowLocale hQ with ⟨eQ⟩
  rcases hiso with ⟨eUV⟩
  let oP : (P : Type) ≃o QPowFrame m := localeIsoToOrderIso eP
  let oQ : (Q : Type) ≃o QPowFrame n := localeIsoToOrderIso eQ
  let oUV : openSublocale u ≃o openSublocale v := localeIsoToOrderIso eUV
  rcases openSublocale_iso_of_orderIso oP u with ⟨oU⟩
  rcases openSublocale_iso_of_orderIso oQ v with ⟨oV⟩
  have hu' : oP u ≠ ⊥ := fun h => hu (oP.injective (h.trans oP.map_bot.symm))
  have hv' : oQ v ≠ ⊥ := fun h => hv (oQ.injective (h.trans oQ.map_bot.symm))
  let oFinal : openSublocale (oP u) ≃o openSublocale (oQ v) := (oU.symm.trans oUV).trans oV
  have hdim_u : HasLocDimLe m (openSublocale (oP u)) :=
    hasLocDimLe_openSublocale (oP u) (hasLocDimLe_QPowFrame m)
  have hdim_v : HasLocDimLe n (openSublocale (oQ v)) :=
    hasLocDimLe_openSublocale (oQ v) (hasLocDimLe_QPowFrame n)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
    have h1 : HasLocDimLe k (openSublocale (oQ v)) :=
      hasLocDimLe_of_orderIso oFinal (hasLocDimLe_mono_dim hmk hdim_u)
    exact not_hasLocDimLe_openSublocale_QPowFrame hv' h1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hnk : n ≤ k := Nat.lt_succ_iff.mp hgt
    have h1 : HasLocDimLe k (openSublocale (oP u)) :=
      hasLocDimLe_of_orderIso oFinal.symm (hasLocDimLe_mono_dim hnk hdim_v)
    exact not_hasLocDimLe_openSublocale_QPowFrame hu' h1

lemma main_proof :
    (∀ n : ℕ, ∃ P : Locale.{0}, IsRatPower n P) ∧
    (∀ m n : ℕ, ∀ P Q : Locale.{0},
      IsRatPower m P → IsRatPower n Q →
      (Nonempty (P ≅ Q) ↔ m = n)) ∧
    (∀ m n : ℕ, ∀ P Q : Locale.{0},
      IsRatPower m P → IsRatPower n Q →
      ∀ (u : P) (v : Q), u ≠ ⊥ → v ≠ ⊥ →
      Nonempty (Locale.of (openSublocale u) ≅ Locale.of (openSublocale v)) → m = n) := by
  refine ⟨fun n => ⟨QPowLocale n, isRatPower_QPowLocale n⟩, ?_, domain_invariance⟩
  intro m n P Q hP hQ
  constructor
  · rintro ⟨ePQ⟩
    rcases isRatPower_iso_QPowLocale hP with ⟨eP⟩
    rcases isRatPower_iso_QPowLocale hQ with ⟨eQ⟩
    let oP := localeIsoToOrderIso eP
    let oQ := localeIsoToOrderIso eQ
    have htopP : (⊤ : P) ≠ ⊥ := fun h => by
      have h1 := congrArg oP h
      rw [oP.map_top, oP.map_bot] at h1
      exact QPowFrame_top_ne_bot m h1
    have htopQ : (⊤ : Q) ≠ ⊥ := fun h => by
      have h1 := congrArg oQ h
      rw [oQ.map_top, oQ.map_bot] at h1
      exact QPowFrame_top_ne_bot n h1
    have hopenTop : ∀ (R : Locale.{0}), Nonempty (Locale.of (openSublocale (⊤ : R)) ≅ R) := fun R => by
      let e : openSublocale (⊤ : R) ≃o (R : Type) :=
        { toFun := fun x => x.1
          invFun := fun y => ⟨y, top_himp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact ⟨(Frm.Iso.mk e.symm).op⟩
    rcases hopenTop P with ⟨e1⟩
    rcases hopenTop Q with ⟨e2⟩
    exact domain_invariance m n P Q hP hQ ⊤ ⊤ htopP htopQ ⟨e1 ≪≫ ePQ ≪≫ e2.symm⟩
  · rintro rfl
    rcases isRatPower_iso_QPowLocale hP with ⟨eP⟩
    rcases isRatPower_iso_QPowLocale hQ with ⟨eQ⟩
    exact ⟨eP ≪≫ eQ.symm⟩

end OMA.P_mo_495142




theorem OMA.solution : type_of% @OMA.S_mo_495142.main :=
  OMA.P_mo_495142.main_proof
