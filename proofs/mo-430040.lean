import OMAStatements.S_mo_430040
import Mathlib

open CategoryTheory Limits TopologicalSpace Opposite

namespace OMA_mo_430040_proof

/-- Local constancy of a function defined on an open set `U ⊆ ℝ`. -/
def IsLocConst {α : Type} (U : Opens (TopCat.of ℝ)) (f : ↥U → α) : Prop :=
  ∀ x : U, ∃ V : Opens (TopCat.of ℝ), x.1 ∈ V ∧ ∀ y : U, y.1 ∈ V → f y = f x

lemma isLocConst_const {α : Type} (U : Opens (TopCat.of ℝ)) (a : α) :
    IsLocConst U (fun _ => a) :=
  fun _ => ⟨⊤, Set.mem_univ _, fun _ _ => rfl⟩

lemma isLocConst_comp {α : Type} {U V : Opens (TopCat.of ℝ)} (h : V ≤ U)
    {f : U → α} (hf : IsLocConst U f) :
    IsLocConst V (fun x => f ⟨x.1, h x.2⟩) := by
  intro x
  obtain ⟨W, hxW, hW⟩ := hf ⟨x.1, h x.2⟩
  exact ⟨W, hxW, fun y hyW => hW ⟨y.1, h y.2⟩ hyW⟩

/-- A locally constant function on an open set containing an interval `Ioo a b` is constant on `Ioo a b`. -/
lemma isLocConst_eq_on_Ioo {α : Type} {U : Opens (TopCat.of ℝ)} {f : U → α}
    (hf : IsLocConst U f) {a b : ℝ} (hsub : Set.Ioo a b ⊆ (U : Set ℝ))
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    f ⟨x, hsub hx⟩ = f ⟨y, hsub hy⟩ := by
  let S : Set ℝ := { z ∈ Set.Ioo a b | ∃ hz : z ∈ (U : Set ℝ), f ⟨z, hz⟩ = f ⟨x, hsub hx⟩ }
  have hopenS : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzI, hzU, hfz⟩
    obtain ⟨W, hzW, hW⟩ := hf ⟨z, hzU⟩
    have hOW : IsOpen (Set.Ioo a b ∩ (W : Set ℝ)) := isOpen_Ioo.inter W.isOpen
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hOW z ⟨hzI, hzW⟩
    refine ⟨δ, hδpos, fun w hw => ?_⟩
    obtain ⟨hwI, hwW⟩ := hδsub hw
    exact ⟨hwI, hsub hwI, (hW ⟨w, hsub hwI⟩ hwW).trans hfz⟩
  have hopenC : IsOpen (Set.Ioo a b \ S) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzI, hznotS⟩
    obtain ⟨W, hzW, hW⟩ := hf ⟨z, hsub hzI⟩
    have hOW : IsOpen (Set.Ioo a b ∩ (W : Set ℝ)) := isOpen_Ioo.inter W.isOpen
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hOW z ⟨hzI, hzW⟩
    refine ⟨δ, hδpos, fun w hw => ?_⟩
    obtain ⟨hwI, hwW⟩ := hδsub hw
    refine ⟨hwI, fun ⟨_, hwU, hfw⟩ => hznotS ?_⟩
    exact ⟨hzI, hsub hzI, (hW ⟨w, hwU⟩ hwW).symm.trans hfw⟩
  have hS_ne : (Set.Ioo a b ∩ S).Nonempty := ⟨x, hx, hx, hsub hx, rfl⟩
  by_contra hne
  have hC_ne : (Set.Ioo a b ∩ (Set.Ioo a b \ S)).Nonempty :=
    ⟨y, hy, hy, fun ⟨_, hyU, hfy⟩ => hne (hfy.symm)⟩
  have hcov : Set.Ioo a b ⊆ S ∪ (Set.Ioo a b \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  obtain ⟨z, _, hzS, hzC⟩ := isPreconnected_Ioo S (Set.Ioo a b \ S) hopenS hopenC hcov hS_ne hC_ne
  exact hzC.2 hzS

/-- The bound defining sections of `approxSheaf n`. -/
def ApproxBound (n : ℕ) (x : ℝ) (k : ℤ) : Prop :=
  ((k : ℝ) - 1) / ((n : ℝ) + 1) < x ∧ x < ((k : ℝ) + 1) / ((n : ℝ) + 1)

/-- The presheaf of locally constant `ℤ`-valued functions approximating `id_ℝ` within `1/(n+1)`. -/
def approxPresheaf (n : ℕ) : TopCat.Presheaf (Type 0) (TopCat.of ℝ) where
  obj U := { f : U.unop → ℤ // IsLocConst U.unop f ∧ ∀ x : U.unop, ApproxBound n x.1 (f x) }
  map {U V} i := TypeCat.ofHom fun f =>
    ⟨fun x => f.1 ⟨x.1, leOfHom i.unop x.2⟩,
      isLocConst_comp (leOfHom i.unop) f.2.1,
      fun x => f.2.2 ⟨x.1, leOfHom i.unop x.2⟩⟩
  map_id _ := by ext f; rfl
  map_comp _ _ := by ext f; rfl

lemma approxPresheaf_isSheaf (n : ℕ) : (approxPresheaf n).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hcompat
  let g : ↥(iSup U : Opens (TopCat.of ℝ)) → ℤ := fun x =>
    let hx := Opens.mem_iSup.mp x.2
    (sf hx.choose).1 ⟨x.1, hx.choose_spec⟩
  have hg_eq : ∀ (i : ι) (x : ℝ) (hx : x ∈ U i),
      g ⟨x, Opens.mem_iSup.mpr ⟨i, hx⟩⟩ = (sf i).1 ⟨x, hx⟩ := by
    intro i x hx
    dsimp only [g]
    set hx' := Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩)
    have hcomp := hcompat hx'.choose i
    have hval := congrArg (fun s => s.1 ⟨x, hx'.choose_spec, hx⟩) hcomp
    exact hval
  have hg_lc : IsLocConst (iSup U) g := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
    obtain ⟨W, hxW, hW⟩ := (sf i).2.1 ⟨x.1, hxi⟩
    refine ⟨W ⊓ U i, ⟨hxW, hxi⟩, fun y ⟨hyW, hyi⟩ => ?_⟩
    rw [hg_eq i y.1 hyi, hg_eq i x.1 hxi]
    exact hW ⟨y.1, hyi⟩ hyW
  have hg_bd : ∀ x : ↥(iSup U), ApproxBound n x.1 (g x) := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
    rw [hg_eq i x.1 hxi]
    exact (sf i).2.2 ⟨x.1, hxi⟩
  refine ⟨⟨g, hg_lc, hg_bd⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hg_eq i x.1 x.2
  · intro h hh
    apply Subtype.ext
    funext x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
    change h.1 x = g x
    rw [hg_eq i x.1 hxi]
    exact congrArg (fun s => s.1 ⟨x.1, hxi⟩) (hh i)

/-- The sheaf `F n` on `ℝ` of locally constant `1/(n+1)`-approximations. -/
def approxSheaf (n : ℕ) : TopCat.Sheaf (Type 0) (TopCat.of ℝ) :=
  ⟨approxPresheaf n, approxPresheaf_isSheaf n⟩

/-- The constant sheaf `Δ(Bool)` on `ℝ` of locally constant `Bool`-valued functions. -/
def boolPresheaf : TopCat.Presheaf (Type 0) (TopCat.of ℝ) where
  obj U := { f : U.unop → Bool // IsLocConst U.unop f }
  map {U V} i := TypeCat.ofHom fun f =>
    ⟨fun x => f.1 ⟨x.1, leOfHom i.unop x.2⟩, isLocConst_comp (leOfHom i.unop) f.2⟩
  map_id _ := by ext f; rfl
  map_comp _ _ := by ext f; rfl

lemma boolPresheaf_isSheaf : boolPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  intro ι U sf hcompat
  let g : ↥(iSup U : Opens (TopCat.of ℝ)) → Bool := fun x =>
    let hx := Opens.mem_iSup.mp x.2
    (sf hx.choose).1 ⟨x.1, hx.choose_spec⟩
  have hg_eq : ∀ (i : ι) (x : ℝ) (hx : x ∈ U i),
      g ⟨x, Opens.mem_iSup.mpr ⟨i, hx⟩⟩ = (sf i).1 ⟨x, hx⟩ := by
    intro i x hx
    dsimp only [g]
    set hx' := Opens.mem_iSup.mp (Opens.mem_iSup.mpr ⟨i, hx⟩)
    have hcomp := hcompat hx'.choose i
    exact congrArg (fun s => s.1 ⟨x, hx'.choose_spec, hx⟩) hcomp
  have hg_lc : IsLocConst (iSup U) g := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
    obtain ⟨W, hxW, hW⟩ := (sf i).2 ⟨x.1, hxi⟩
    refine ⟨W ⊓ U i, ⟨hxW, hxi⟩, fun y ⟨hyW, hyi⟩ => ?_⟩
    rw [hg_eq i y.1 hyi, hg_eq i x.1 hxi]
    exact hW ⟨y.1, hyi⟩ hyW
  refine ⟨⟨g, hg_lc⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hg_eq i x.1 x.2
  · intro h hh
    apply Subtype.ext
    funext x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp x.2
    change h.1 x = g x
    rw [hg_eq i x.1 hxi]
    exact congrArg (fun s => s.1 ⟨x.1, hxi⟩) (hh i)

def boolSheaf : TopCat.Sheaf (Type 0) (TopCat.of ℝ) :=
  ⟨boolPresheaf, boolPresheaf_isSheaf⟩

lemma epi_terminal_from_approxSheaf (n : ℕ) :
    Epi (terminal.from (approxSheaf n)) := by
  constructor
  intro Z α β hαβ
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext ⟨U⟩
  ext t
  have hZsh : TopCat.Presheaf.IsSheaf Z.obj := Z.property
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types] at hZsh
  let V : U → Opens (TopCat.of ℝ) := fun x =>
    let k : ℤ := ⌊x.1 * ((n : ℝ) + 1)⌋
    U ⊓ ⟨Set.Ioo (((k : ℝ) - 1) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)), isOpen_Ioo⟩
  have hVcov : iSup V = U := by
    apply le_antisymm
    · exact iSup_le fun x => inf_le_left
    · intro x hx
      refine Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hx, ?_⟩
      set k : ℤ := ⌊x * ((n : ℝ) + 1)⌋
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (k : ℝ) ≤ x * ((n : ℝ) + 1) := Int.floor_le _
      have h2 : x * ((n : ℝ) + 1) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨(div_lt_iff₀ hpos).mpr (by linarith), (lt_div_iff₀ hpos).mpr h2⟩
  let s₁ := Z.obj.map (eqToHom (congrArg op hVcov.symm)) (α.hom.app (op U) t)
  let s₂ := Z.obj.map (eqToHom (congrArg op hVcov.symm)) (β.hom.app (op U) t)
  have hagree : ∀ x : U,
      Z.obj.map (homOfLE (le_iSup V x)).op s₁ =
      Z.obj.map (homOfLE (le_iSup V x)).op s₂ := by
    intro x
    set k : ℤ := ⌊x.1 * ((n : ℝ) + 1)⌋
    let sec : (approxSheaf n).obj.obj (op (V x)) :=
      ⟨fun _ => k, isLocConst_const _ k, fun y => y.2.2⟩
    have hVle : V x ≤ U := inf_le_left
    have hcomp_eq : homOfLE (le_iSup V x) ≫ eqToHom hVcov = homOfLE hVle :=
      Subsingleton.elim _ _
    have hnat₁ : Z.obj.map (homOfLE (le_iSup V x)).op s₁ =
        α.hom.app (op (V x)) ((terminal (C := TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.map (homOfLE hVle).op t) := by
      dsimp only [s₁]
      rw [← types_comp_apply (Z.obj.map _), ← Z.obj.map_comp]
      have : (eqToHom (congrArg op hVcov.symm)) ≫ (homOfLE (le_iSup V x)).op = (homOfLE hVle).op := by
        exact Subsingleton.elim _ _
      rw [this]
      exact (congrArg (fun f => f t) (α.hom.naturality (homOfLE hVle).op)).symm
    have hnat₂ : Z.obj.map (homOfLE (le_iSup V x)).op s₂ =
        β.hom.app (op (V x)) ((terminal (C := TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.map (homOfLE hVle).op t) := by
      dsimp only [s₂]
      rw [← types_comp_apply (Z.obj.map _), ← Z.obj.map_comp]
      have : (eqToHom (congrArg op hVcov.symm)) ≫ (homOfLE (le_iSup V x)).op = (homOfLE hVle).op := by
        exact Subsingleton.elim _ _
      rw [this]
      exact (congrArg (fun f => f t) (β.hom.naturality (homOfLE hVle).op)).symm
    rw [hnat₁, hnat₂]
    have ht_eq : (terminal (C := TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.map (homOfLE hVle).op t =
        (terminal.from (approxSheaf n)).hom.app (op (V x)) sec := by
      let hc := isLimitOfPreserves (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of ℝ)) (Type 0) ⋙
          (evaluation _ _).obj (op (V x))) terminalIsTerminal
      have hsec : IsTerminal ((⊤_ (TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.obj (op (V x))) :=
        IsTerminal.ofUniqueHom
          (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
          (fun Y f => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ f (by rintro ⟨⟨⟩⟩))
      exact ((Types.isTerminalEquivUnique _ hsec).uniq _).trans
        ((Types.isTerminalEquivUnique _ hsec).uniq _).symm
    rw [ht_eq]
    have hαβ_app := congrArg (fun m => m.hom.app (op (V x)) sec) hαβ
    exact hαβ_app
  have hs_eq : s₁ = s₂ := by
    let sf : ∀ x : U, Z.obj.obj (op (V x)) := fun x => Z.obj.map (homOfLE (le_iSup V x)).op s₁
    have hcomp : TopCat.Presheaf.IsCompatible Z.obj V sf := by
      intro i j
      change (Z.obj.map (homOfLE (le_iSup V i)).op ≫ Z.obj.map ((V i).infLELeft (V j)).op) s₁ =
        (Z.obj.map (homOfLE (le_iSup V j)).op ≫ Z.obj.map ((V i).infLERight (V j)).op) s₁
      rw [← Z.obj.map_comp, ← Z.obj.map_comp]
      have heq_hom : (homOfLE (le_iSup V i)).op ≫ ((V i).infLELeft (V j)).op =
          (homOfLE (le_iSup V j)).op ≫ ((V i).infLERight (V j)).op :=
        Subsingleton.elim _ _
      rw [heq_hom]
    obtain ⟨g, _, huniq⟩ := hZsh V sf hcomp
    have h1 : s₁ = g := huniq s₁ (fun _ => rfl)
    have h2 : s₂ = g := huniq s₂ (fun x => (hagree x).symm)
    exact h1.trans h2.symm
  have hback := congrArg (Z.obj.map (eqToHom (congrArg op hVcov))) hs_eq
  have hL : Z.obj.map (eqToHom (congrArg op hVcov)) s₁ = α.hom.app (op U) t := by
    dsimp only [s₁]
    rw [← types_comp_apply (Z.obj.map _), ← Z.obj.map_comp, eqToHom_trans, eqToHom_refl, Z.obj.map_id]
    rfl
  have hR : Z.obj.map (eqToHom (congrArg op hVcov)) s₂ = β.hom.app (op U) t := by
    dsimp only [s₂]
    rw [← types_comp_apply (Z.obj.map _), ← Z.obj.map_comp, eqToHom_trans, eqToHom_refl, Z.obj.map_id]
    rfl
  exact hL.symm.trans (hback.trans hR)

lemma isEmpty_approxSheaf_of_diam (U : Opens (TopCat.of ℝ)) {x ε : ℝ} (hε : 0 < ε)
    (hsub : Set.Ioo (x - ε) (x + ε) ⊆ (U : Set ℝ)) {n : ℕ}
    (hn : 2 / ((n : ℝ) + 1) < ε) :
    IsEmpty ((approxSheaf n).obj.obj (op U)) := by
  refine ⟨fun f => ?_⟩
  have hx1 : x - ε / 2 ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have hx2 : x + ε / 2 ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have heq : f.1 ⟨x - ε / 2, hsub hx1⟩ = f.1 ⟨x + ε / 2, hsub hx2⟩ :=
    isLocConst_eq_on_Ioo f.2.1 hsub hx1 hx2
  have hb1 := f.2.2 ⟨x - ε / 2, hsub hx1⟩
  have hb2 := f.2.2 ⟨x + ε / 2, hsub hx2⟩
  rw [heq] at hb1
  set k : ℤ := f.1 ⟨x + ε / 2, hsub hx2⟩
  have hdiff : ε < (((k : ℝ) + 1) / ((n : ℝ) + 1)) - (((k : ℝ) - 1) / ((n : ℝ) + 1)) := by
    linarith [hb1.1, hb2.2]
  have halg : (((k : ℝ) + 1) / ((n : ℝ) + 1)) - (((k : ℝ) - 1) / ((n : ℝ) + 1)) =
      2 / ((n : ℝ) + 1) := by ring
  rw [halg] at hdiff
  linarith

lemma isEmpty_prod_nonempty (U : Opens (TopCat.of ℝ)) (hU : (U : Set ℝ).Nonempty) :
    IsEmpty ((∏ᶜ approxSheaf).obj.obj (op U)) := by
  obtain ⟨x, hxU⟩ := hU
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp U.isOpen x hxU
  have hsub : Set.Ioo (x - ε) (x + ε) ⊆ (U : Set ℝ) := fun y hy => by
    apply hεsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn' : 2 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hpos]
    have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hεpos).mp hn
    nlinarith
  exact ⟨fun s => (isEmpty_approxSheaf_of_diam U hεpos hsub hn').false
    ((Pi.π approxSheaf n).hom.app (op U) s)⟩

lemma not_epi_terminal_from_prod :
    ¬ Epi (terminal.from (∏ᶜ approxSheaf)) := by
  intro hepi
  let mkConst (b : Bool) : (⊤_ (TopCat.Sheaf (Type 0) (TopCat.of ℝ))) ⟶ boolSheaf :=
    ObjectProperty.homMk
      { app := fun U => TypeCat.ofHom fun _ => ⟨fun _ => b, isLocConst_const U.unop b⟩
        naturality := fun _ _ _ => by ext _ ; rfl }
  have hcomp : terminal.from (∏ᶜ approxSheaf) ≫ mkConst true =
      terminal.from (∏ᶜ approxSheaf) ≫ mkConst false := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨U⟩
    ext s
    by_cases hU : (U : Set ℝ).Nonempty
    · exact ((isEmpty_prod_nonempty U hU).false s).elim
    · apply Subtype.ext
      funext x
      exact (hU ⟨x.1, x.2⟩).elim
  have htf : mkConst true = mkConst false := hepi.left_cancellation (mkConst true) (mkConst false) hcomp
  let hc := isLimitOfPreserves (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of ℝ)) (Type 0) ⋙
      (evaluation _ _).obj (op ⊤)) terminalIsTerminal
  let hsec : IsTerminal ((⊤_ (TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.obj (op ⊤)) :=
    IsTerminal.ofUniqueHom
      (fun Y => hc.lift ⟨Y, Discrete.natTrans fun j => j.as.elim⟩)
      (fun Y f => hc.uniq ⟨Y, Discrete.natTrans fun j => j.as.elim⟩ f (by rintro ⟨⟨⟩⟩))
  let t0 : (⊤_ (TopCat.Sheaf (Type 0) (TopCat.of ℝ))).obj.obj (op ⊤) :=
    hsec.from (PUnit : Type 0) PUnit.unit
  have h0 := congrArg (fun m => (m.hom.app (op (⊤ : Opens (TopCat.of ℝ))) t0).1 ⟨0, Set.mem_univ _⟩) htf
  exact Bool.noConfusion h0

end OMA_mo_430040_proof

theorem OMA.solution : type_of% @OMA.S_mo_430040.main := by
  refine ⟨OMA_mo_430040_proof.approxSheaf,
    OMA_mo_430040_proof.epi_terminal_from_approxSheaf,
    OMA_mo_430040_proof.not_epi_terminal_from_prod,
    OMA_mo_430040_proof.isEmpty_prod_nonempty⟩
