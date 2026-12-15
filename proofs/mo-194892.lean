import OMAStatements.S_mo_194892
import Mathlib
-- Credit: @pankajarm

namespace X209w4C

open OMA.S_mo_194892

universe u

variable {C : SSchemeCat.{u}}

theorem toBase_comp {X Y : C.Obj} (t : C.Hom X Y) : C.comp (C.toBase Y) t = C.toBase X :=
  C.toBase_unique _ _

theorem pair_comp {T T' X Y : C.Obj} (a : C.Hom T X) (b : C.Hom T Y) (t : C.Hom T' T) :
    C.comp (C.pair a b) t = C.pair (C.comp a t) (C.comp b t) := by
  apply C.pair_unique
  · rw [← C.comp_assoc, C.fst_pair, C.fst_pair]
  · rw [← C.comp_assoc, C.snd_pair, C.snd_pair]

theorem prodMap_pair {T X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂)
    (a : C.Hom T X₁) (b : C.Hom T X₂) :
    C.comp (prodMap C f g) (C.pair a b) = C.pair (C.comp f a) (C.comp g b) := by
  unfold prodMap
  rw [pair_comp, C.comp_assoc, C.comp_assoc, C.fst_pair, C.snd_pair]

def gm (G : SGroupScheme C) {T : C.Obj} (a b : C.Hom T G.carrier) : C.Hom T G.carrier :=
  C.comp G.mul (C.pair a b)

def gi (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) : C.Hom T G.carrier :=
  C.comp G.inv a

def ge (G : SGroupScheme C) (T : C.Obj) : C.Hom T G.carrier :=
  C.comp G.one (C.toBase T)

theorem gm_comp (G : SGroupScheme C) {T T' : C.Obj} (a b : C.Hom T G.carrier) (t : C.Hom T' T) :
    C.comp (gm G a b) t = gm G (C.comp a t) (C.comp b t) := by
  unfold gm; rw [C.comp_assoc, pair_comp]

theorem gi_comp (G : SGroupScheme C) {T T' : C.Obj} (a : C.Hom T G.carrier) (t : C.Hom T' T) :
    C.comp (gi G a) t = gi G (C.comp a t) := by
  unfold gi; rw [C.comp_assoc]

theorem ge_comp (G : SGroupScheme C) {T T' : C.Obj} (t : C.Hom T' T) :
    C.comp (ge G T) t = ge G T' := by
  unfold ge; rw [C.comp_assoc, toBase_comp]

theorem g_one_mul (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
    gm G (ge G T) a = a := by
  have := congrArg (fun z => C.comp z a) G.one_mul
  simp only [C.comp_assoc, pair_comp, C.id_comp, toBase_comp] at this
  exact this

theorem g_mul_one (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
    gm G a (ge G T) = a := by
  have := congrArg (fun z => C.comp z a) G.mul_one
  simp only [C.comp_assoc, pair_comp, C.id_comp, toBase_comp] at this
  exact this

theorem g_inv_mul (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
    gm G (gi G a) a = ge G T := by
  have := congrArg (fun z => C.comp z a) G.mul_left_inv
  simp only [C.comp_assoc, pair_comp, C.id_comp, toBase_comp] at this
  exact this

theorem g_mul_inv (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
    gm G a (gi G a) = ge G T := by
  have := congrArg (fun z => C.comp z a) G.mul_right_inv
  simp only [C.comp_assoc, pair_comp, C.id_comp, toBase_comp] at this
  exact this

theorem g_assoc (G : SGroupScheme C) {T : C.Obj} (a b c : C.Hom T G.carrier) :
    gm G (gm G a b) c = gm G a (gm G b c) := by
  have := congrArg (fun z => C.comp z (C.pair (C.pair a b) c)) G.mul_assoc
  simp only [C.comp_assoc, pair_comp, C.id_comp, prodMap_pair, C.fst_pair, C.snd_pair] at this
  exact this

theorem g_cancel (G : SGroupScheme C) {T : C.Obj} (a b : C.Hom T G.carrier)
    (h : gm G a (gi G b) = ge G T) : a = b :=
  calc a = gm G a (ge G T) := (g_mul_one G a).symm
    _ = gm G a (gm G (gi G b) b) := by rw [g_inv_mul]
    _ = gm G (gm G a (gi G b)) b := (g_assoc G _ _ _).symm
    _ = b := by rw [h, g_one_mul]

theorem hom_gm (G₁ G₂ : SGroupScheme C) (f : C.Hom G₁.carrier G₂.carrier)
    (hf : IsGroupHom C G₁ G₂ f) {T : C.Obj} (a b : C.Hom T G₁.carrier) :
    C.comp f (gm G₁ a b) = gm G₂ (C.comp f a) (C.comp f b) := by
  unfold gm
  rw [← C.comp_assoc, hf, C.comp_assoc, prodMap_pair]

end X209w4C

namespace X209w4C

open OMA.S_mo_194892

universe v

variable {C : SSchemeCat.{v}}

theorem factorV {X Y : C.Obj} (e₁ : C.Hom C.base X) (e₂ : C.Hom C.base Y)
    (htp : HasTrivialPushforward C X) (h : C.Hom (C.prod X X) Y)
    (hB : C.comp h (C.pair (C.comp e₁ (C.toBase X)) (C.id X)) = C.comp e₂ (C.toBase X))
    (U : C.Pt Y → Prop) (hU : C.IsOpen Y U) (hUaff : C.IsAffine (C.openObj Y U hU))
    (V : C.Pt X → Prop) (hV : C.IsOpen X V)
    (hVU : ∀ t : C.Pt (C.prod X (C.openObj X V hV)),
      U (C.mapPt h (C.mapPt (prodMap C (C.id X) (C.openIncl X V hV)) t))) :
    C.comp h (prodMap C (C.id X) (C.openIncl X V hV)) = C.comp e₂ (C.toBase _) := by
  obtain ⟨h'', hh''⟩ := C.open_factor U hU (C.comp h (prodMap C (C.id X) (C.openIncl X V hV)))
    (fun t => by rw [C.mapPt_comp]; exact hVU t)
  obtain ⟨ψ, _, hψ2⟩ := htp (C.openObj X V hV)
  obtain ⟨k, hk, -⟩ := C.affine_spec hUaff (C.openObj X V hV) (RingMap.comp ψ (C.pullSec h''))
  obtain ⟨f0, -, hf0⟩ := C.affine_spec hUaff (C.prod X (C.openObj X V hV)) (C.pullSec h'')
  have e1' : h'' = f0 := hf0 h'' rfl
  have e2' : C.comp k (C.snd X _) = f0 := by
    apply hf0
    rw [C.pullSec_comp, hk]
    show RingMap.comp (RingMap.comp (C.pullSec (C.snd X _)) ψ) (C.pullSec h'') = _
    rw [hψ2]
    rfl
  have hfac : C.comp h (prodMap C (C.id X) (C.openIncl X V hV)) =
      C.comp (C.openIncl Y U hU) (C.comp k (C.snd X _)) := by
    rw [← hh'', e1', e2']
  have hσ : C.comp (C.comp h (prodMap C (C.id X) (C.openIncl X V hV)))
      (C.pair (C.comp e₁ (C.toBase _)) (C.id _)) = C.comp e₂ (C.toBase _) := by
    rw [C.comp_assoc, prodMap_pair, C.id_comp, C.comp_id]
    have : C.pair (C.comp e₁ (C.toBase (C.openObj X V hV))) (C.openIncl X V hV) =
        C.comp (C.pair (C.comp e₁ (C.toBase X)) (C.id X)) (C.openIncl X V hV) := by
      rw [pair_comp, C.comp_assoc, toBase_comp, C.id_comp]
    rw [this, ← C.comp_assoc, hB, C.comp_assoc, toBase_comp]
  have hk2 : C.comp (C.openIncl Y U hU) k = C.comp e₂ (C.toBase _) := by
    rw [hfac, C.comp_assoc, C.comp_assoc, C.snd_pair, C.comp_id] at hσ
    exact hσ
  rw [hfac, ← C.comp_assoc, hk2, C.comp_assoc, toBase_comp]

theorem restrictO {X Y : C.Obj} (e₂ : C.Hom C.base Y) (h : C.Hom (C.prod X X) Y)
    (V : C.Pt X → Prop) (hV : C.IsOpen X V)
    (hfv : C.comp h (prodMap C (C.id X) (C.openIncl X V hV)) = C.comp e₂ (C.toBase _))
    (O : C.Pt (C.prod X X) → Prop) (hO : C.IsOpen _ O)
    (hOV : ∀ q, O q → V (C.mapPt (C.snd X X) q)) :
    C.comp h (C.openIncl _ O hO) = C.comp (C.comp e₂ (C.toBase _)) (C.openIncl _ O hO) := by
  obtain ⟨g', hg'⟩ := C.open_factor V hV (C.comp (C.snd X X) (C.openIncl _ O hO))
    (fun t => by rw [C.mapPt_comp]; exact hOV _ (C.openIncl_mem _ O hO t))
  have hj : C.comp (prodMap C (C.id X) (C.openIncl X V hV))
      (C.pair (C.comp (C.fst X X) (C.openIncl _ O hO)) g') = C.openIncl _ O hO := by
    rw [prodMap_pair, C.id_comp, hg']
    apply C.pair_unique
    · rw [C.fst_pair]
    · rw [C.snd_pair]
  conv_lhs => rw [← hj]
  rw [← C.comp_assoc, hfv, C.comp_assoc, C.comp_assoc, toBase_comp, toBase_comp]

theorem rigid {X Y : C.Obj} (e₁ : C.Hom C.base X) (e₂ : C.Hom C.base Y)
    (hprop : IsProper C X) (htp : HasTrivialPushforward C X) (hfl : C.IsFlatGeomIntegral X)
    (hsep : C.IsSeparated Y) (h : C.Hom (C.prod X X) Y)
    (hA : C.comp h (C.pair (C.id X) (C.comp e₁ (C.toBase X))) = C.comp e₂ (C.toBase X))
    (hB : C.comp h (C.pair (C.comp e₁ (C.toBase X)) (C.id X)) = C.comp e₂ (C.toBase X)) :
    h = C.comp e₂ (C.toBase _) := by
  apply C.zariski_local
  intro p
  obtain ⟨U, hU, hUs, hUaff⟩ := C.exists_affine_open Y (C.mapPt e₂ (C.mapPt (C.toBase _) p))
  have hW₀ : C.IsOpen C.base (fun s => U (C.mapPt e₂ s)) := C.isOpen_preimage e₂ hU
  have hV : C.IsOpen X (fun y => ∀ q : C.Pt (C.prod X X), C.mapPt (C.snd X X) q = y →
      U (C.mapPt h q)) := hprop X (fun q => U (C.mapPt h q)) (C.isOpen_preimage h hU)
  have hmeet : ∀ s, U (C.mapPt e₂ s) → ∃ y, C.mapPt (C.toBase X) y = s ∧
      (∀ q : C.Pt (C.prod X X), C.mapPt (C.snd X X) q = y → U (C.mapPt h q)) := by
    intro s hs0
    have hb : C.mapPt (C.toBase X) (C.mapPt e₁ s) = s := by
      rw [← C.mapPt_comp, C.toBase_unique (C.comp (C.toBase X) e₁) (C.id C.base), C.mapPt_id]
    refine ⟨C.mapPt e₁ s, hb, ?_⟩
    intro q hq
    have e := C.prod_section_fiber e₁ q s hq
    have hs : C.mapPt (C.toBase X) (C.mapPt (C.fst X X) q) = s := by
      rw [← C.mapPt_comp, C.toBase_unique (C.comp (C.toBase X) (C.fst X X))
        (C.comp (C.toBase X) (C.snd X X)), C.mapPt_comp, hq, hb]
    rw [e, ← C.mapPt_comp, hA, C.mapPt_comp, hs]
    exact hs0
  have hfv := factorV e₁ e₂ htp h hB U hU hUaff _ hV (by
    intro t
    apply C.openIncl_mem X _ hV (C.mapPt (C.snd X _) t)
    rw [← C.mapPt_comp, ← C.mapPt_comp]
    unfold prodMap
    rw [C.snd_pair])
  have key := restrictO e₂ h _ hV hfv _
    (C.isOpen_inter (C.isOpen_preimage (C.snd X X) hV)
      (C.isOpen_preimage (C.toBase (C.prod X X)) hW₀)) (fun q hq => hq.1)
  exact ⟨_, C.isOpen_preimage (C.toBase _) hW₀, hUs,
    C.flat_geom_integral_dense hfl hfl hsep _ hW₀ _ hV hmeet h _ key⟩

end X209w4C

namespace X209w4C

open OMA.S_mo_194892

universe w

theorem solAux (C : SSchemeCat.{w}) (E₁ E₂ : EllipticCurve C)
    (f : C.Hom E₁.grp.carrier E₂.grp.carrier) (hf1 : C.comp f E₁.grp.one = E₂.grp.one) :
      IsGroupHom C E₁.grp E₂.grp f ∧
      C.comp f E₁.grp.inv = C.comp E₂.grp.inv f ∧
      (∀ P : C.Hom C.base E₁.grp.carrier,
        C.comp f (OMA.S_mo_194892.translate C E₁.grp P) = C.comp (OMA.S_mo_194892.translate C E₂.grp (C.comp f P)) f) ∧
      (∀ (P : C.Hom C.base E₁.grp.carrier) (T : C.Obj) (x : C.Hom T E₁.grp.carrier),
        preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
        translatedKernelSubfunctor C E₁.grp E₂.grp f P T x) ∧
      (∀ (I : CartierIdealData C f) (P : C.Hom C.base E₁.grp.carrier),
        I.pullIdeal (I.divIdeal (sectionSubfunctor C (C.comp f P))) =
        I.divIdeal (translatedKernelSubfunctor C E₁.grp E₂.grp f P)) := by
  have fe : ∀ T : C.Obj, C.comp f (ge E₁.grp T) = ge E₂.grp T := by
    intro T; unfold ge; rw [← C.comp_assoc, hf1]
  have hom : IsGroupHom C E₁.grp E₂.grp f := by
    have hr := rigid E₁.grp.one E₂.grp.one E₁.proper E₁.trivial_pushforward
      E₁.flat_geom_integral E₂.separated
      (gm E₂.grp (C.comp f E₁.grp.mul) (gi E₂.grp (C.comp E₂.grp.mul (prodMap C f f))))
      (by
        rw [gm_comp, gi_comp, C.comp_assoc, C.comp_assoc, prodMap_pair, C.comp_id]
        have h1 : C.comp E₁.grp.mul (C.pair (C.id _) (C.comp E₁.grp.one (C.toBase _))) =
          C.id _ := E₁.grp.mul_one
        rw [h1, C.comp_id, ← C.comp_assoc f, hf1]
        rw [show C.comp E₂.grp.mul (C.pair f (C.comp E₂.grp.one (C.toBase _))) = f from
          g_mul_one E₂.grp f]
        exact g_mul_inv E₂.grp f)
      (by
        rw [gm_comp, gi_comp, C.comp_assoc, C.comp_assoc, prodMap_pair, C.comp_id]
        have h1 : C.comp E₁.grp.mul (C.pair (C.comp E₁.grp.one (C.toBase _)) (C.id _)) =
          C.id _ := E₁.grp.one_mul
        rw [h1, C.comp_id, ← C.comp_assoc f, hf1]
        rw [show C.comp E₂.grp.mul (C.pair (C.comp E₂.grp.one (C.toBase _)) f) = f from
          g_one_mul E₂.grp f]
        exact g_mul_inv E₂.grp f)
    exact g_cancel E₂.grp _ _ hr
  have hinv : ∀ {T : C.Obj} (a : C.Hom T E₁.grp.carrier),
      C.comp f (gi E₁.grp a) = gi E₂.grp (C.comp f a) := by
    intro T a
    have h1 : gm E₂.grp (C.comp f (gi E₁.grp a)) (C.comp f a) = ge E₂.grp T := by
      rw [← hom_gm _ _ f hom, g_inv_mul, fe]
    calc C.comp f (gi E₁.grp a)
        = gm E₂.grp (C.comp f (gi E₁.grp a)) (ge E₂.grp T) := (g_mul_one _ _).symm
      _ = gm E₂.grp (C.comp f (gi E₁.grp a)) (gm E₂.grp (C.comp f a) (gi E₂.grp (C.comp f a))) := by
          rw [g_mul_inv]
      _ = gm E₂.grp (gm E₂.grp (C.comp f (gi E₁.grp a)) (C.comp f a)) (gi E₂.grp (C.comp f a)) :=
          (g_assoc _ _ _ _).symm
      _ = gi E₂.grp (C.comp f a) := by rw [h1, g_one_mul]
  have part4 : ∀ (P : C.Hom C.base E₁.grp.carrier) (T : C.Obj) (x : C.Hom T E₁.grp.carrier),
      preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
      translatedKernelSubfunctor C E₁.grp E₂.grp f P T x := by
    intro P T x
    show C.comp f x = C.comp (C.comp f P) (C.toBase T) ↔
      C.comp f (C.comp (OMA.S_mo_194892.translate C E₁.grp (C.comp E₁.grp.inv P)) x) = ge E₂.grp T
    have ht : C.comp (OMA.S_mo_194892.translate C E₁.grp (C.comp E₁.grp.inv P)) x =
        gm E₁.grp (gi E₁.grp (C.comp P (C.toBase T))) x := by
      unfold OMA.S_mo_194892.translate gm gi
      rw [C.comp_assoc, pair_comp, C.id_comp, C.comp_assoc, C.comp_assoc, toBase_comp]
    rw [ht, hom_gm _ _ f hom, hinv, C.comp_assoc]
    constructor
    · intro hx
      rw [hx, g_inv_mul]
    · intro hx
      have hx' := congrArg (fun z => gm E₂.grp (C.comp (C.comp f P) (C.toBase T)) z) hx
      rw [← g_assoc, ← C.comp_assoc, g_mul_inv, g_one_mul, g_mul_one] at hx'
      rw [C.comp_assoc] at hx'
      exact hx'
  refine ⟨hom, ?_, ?_, part4, ?_⟩
  · have := hinv (C.id E₁.grp.carrier)
    unfold gi at this
    rw [C.comp_id, C.comp_id] at this
    exact this
  · intro P
    unfold OMA.S_mo_194892.translate
    have := hom_gm _ _ f hom (C.comp P (C.toBase E₁.grp.carrier)) (C.id _)
    unfold gm at this
    rw [this]
    simp only [C.comp_assoc, pair_comp, toBase_comp, C.id_comp, C.comp_id]
  · intro I P
    rw [I.pull_divIdeal]
    congr 1
    funext T x
    exact propext (part4 P T x)

end X209w4C

theorem OMA.solution : type_of% @OMA.S_mo_194892.main := @X209w4C.solAux
