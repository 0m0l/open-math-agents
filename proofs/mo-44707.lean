import OMAStatements.S_mo_44707

open OMA.S_mo_44707

namespace OMA.P_mo_44707

/-! ## Helpers for `castSqCore` and `HEq` -/

lemma castSqCore_eq_of_heq {Obj : Type} {HHom VHom : Obj → Obj → Type}
    {Sq : ∀ {a b c d : Obj}, HHom a b → HHom c d → VHom a c → VHom b d → Type}
    {a b c d : Obj}
    {t₁ t₂ : HHom a b} {b₁ b₂ : HHom c d}
    {l₁ l₂ : VHom a c} {r₁ r₂ : VHom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    {α : Sq t₁ b₁ l₁ r₁} {β : Sq t₂ b₂ l₂ r₂}
    (h : HEq α β) :
    castSqCore ht hb hl hr α = β := by
  subst ht; subst hb; subst hl; subst hr; exact eq_of_heq h

lemma heq_castSqCore {Obj : Type} {HHom VHom : Obj → Obj → Type}
    {Sq : ∀ {a b c d : Obj}, HHom a b → HHom c d → VHom a c → VHom b d → Type}
    {a b c d : Obj}
    {t₁ t₂ : HHom a b} {b₁ b₂ : HHom c d}
    {l₁ l₂ : VHom a c} {r₁ r₂ : VHom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (α : Sq t₁ b₁ l₁ r₁) :
    HEq (castSqCore ht hb hl hr α) α := by
  subst ht; subst hb; subst hl; subst hr; rfl

lemma heq_compH {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b e c d f : C.Obj}
    {t₁ t₁' : C.Hom a b} {t₂ t₂' : C.Hom b e}
    {b₁ b₁' : C.Hom c d} {b₂ b₂' : C.Hom d f}
    {l l' : C.Hom a c} {m m' : C.Hom b d} {r r' : C.Hom e f}
    {α : D.Sq t₁ b₁ l m} {α' : D.Sq t₁' b₁' l' m'}
    {β : D.Sq t₂ b₂ m r} {β' : D.Sq t₂' b₂' m' r'}
    (ht₁ : t₁ = t₁') (ht₂ : t₂ = t₂')
    (hb₁ : b₁ = b₁') (hb₂ : b₂ = b₂')
    (hl : l = l') (hm : m = m') (hr : r = r')
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (D.compH α β) (D.compH α' β') := by
  subst ht₁; subst ht₂; subst hb₁; subst hb₂; subst hl; subst hm; subst hr
  cases eq_of_heq hα; cases eq_of_heq hβ; rfl

lemma heq_compV {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d e f : C.Obj}
    {t t' : C.Hom a b} {m m' : C.Hom c d} {bt bt' : C.Hom e f}
    {l₁ l₁' : C.Hom a c} {l₂ l₂' : C.Hom c e}
    {r₁ r₁' : C.Hom b d} {r₂ r₂' : C.Hom d f}
    {α : D.Sq t m l₁ r₁} {α' : D.Sq t' m' l₁' r₁'}
    {β : D.Sq m bt l₂ r₂} {β' : D.Sq m' bt' l₂' r₂'}
    (ht : t = t') (hm : m = m') (hbt : bt = bt')
    (hl₁ : l₁ = l₁') (hl₂ : l₂ = l₂') (hr₁ : r₁ = r₁') (hr₂ : r₂ = r₂')
    (hα : HEq α α') (hβ : HEq β β') :
    HEq (D.compV α β) (D.compV α' β') := by
  subst ht; subst hm; subst hbt; subst hl₁; subst hl₂; subst hr₁; subst hr₂
  cases eq_of_heq hα; cases eq_of_heq hβ; rfl

lemma heq_idV {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b : C.Obj} {f f' : C.Hom a b} (hf : f = f') :
    HEq (D.idV f) (D.idV f') := by
  subst hf; rfl

lemma heq_idH {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a c : C.Obj} {u u' : C.Hom a c} (hu : u = u') :
    HEq (D.idH u) (D.idH u') := by
  subst hu; rfl

lemma heq_plus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} {f f' : C.Hom a b} (hf : f = f') :
    HEq (Γ.plus f) (Γ.plus f') := by
  subst hf; rfl

lemma heq_minus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} {f f' : C.Hom a b} (hf : f = f') :
    HEq (Γ.minus f) (Γ.minus f') := by
  subst hf; rfl

lemma heq_thin {C : SmallCat} {D : EdgeSymDoubleCat C} (Θ : ThinStructure D)
    {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {bt₁ bt₂ : C.Hom c d} {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hbt : bt₁ = bt₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (h₁ : C.comp t₁ r₁ = C.comp l₁ bt₁) (h₂ : C.comp t₂ r₂ = C.comp l₂ bt₂) :
    HEq (Θ.thin h₁) (Θ.thin h₂) := by
  subst ht; subst hbt; subst hl; subst hr; rfl

lemma heq_idH_compH {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    HEq (D.compH (D.idH l) α) α :=
  (heq_castSqCore (C.id_comp t) (C.id_comp bt) rfl rfl (D.compH (D.idH l) α)).symm.trans
    (heq_of_eq (D.idH_compH α))

lemma heq_compH_idH {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    HEq (D.compH α (D.idH r)) α :=
  (heq_castSqCore (C.comp_id t) (C.comp_id bt) rfl rfl (D.compH α (D.idH r))).symm.trans
    (heq_of_eq (D.compH_idH α))

lemma heq_compH_assoc {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b e g c d f h : C.Obj}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {t₃ : C.Hom e g}
    {b₁ : C.Hom c d} {b₂ : C.Hom d f} {b₃ : C.Hom f h}
    {l : C.Hom a c} {m₁ : C.Hom b d} {m₂ : C.Hom e f} {r : C.Hom g h}
    (α : D.Sq t₁ b₁ l m₁) (β : D.Sq t₂ b₂ m₁ m₂) (γ : D.Sq t₃ b₃ m₂ r) :
    HEq (D.compH (D.compH α β) γ) (D.compH α (D.compH β γ)) :=
  (heq_castSqCore (C.comp_assoc t₁ t₂ t₃) (C.comp_assoc b₁ b₂ b₃) rfl rfl
      (D.compH (D.compH α β) γ)).symm.trans
    (heq_of_eq (D.compH_assoc α β γ))

lemma heq_idV_compV {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    HEq (D.compV (D.idV t) α) α :=
  (heq_castSqCore rfl rfl (C.id_comp l) (C.id_comp r) (D.compV (D.idV t) α)).symm.trans
    (heq_of_eq (D.idV_compV α))

lemma heq_compV_idV {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    HEq (D.compV α (D.idV bt)) α :=
  (heq_castSqCore rfl rfl (C.comp_id l) (C.comp_id r) (D.compV α (D.idV bt))).symm.trans
    (heq_of_eq (D.compV_idV α))

lemma heq_compV_assoc {C : SmallCat} (D : EdgeSymDoubleCat C)
    {a b c d e f g h : C.Obj}
    {t : C.Hom a b} {m₁ : C.Hom c d} {m₂ : C.Hom e f} {bt : C.Hom g h}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {l₃ : C.Hom e g}
    {r₁ : C.Hom b d} {r₂ : C.Hom d f} {r₃ : C.Hom f h}
    (α : D.Sq t m₁ l₁ r₁) (β : D.Sq m₁ m₂ l₂ r₂) (γ : D.Sq m₂ bt l₃ r₃) :
    HEq (D.compV (D.compV α β) γ) (D.compV α (D.compV β γ)) :=
  (heq_castSqCore rfl rfl (C.comp_assoc l₁ l₂ l₃) (C.comp_assoc r₁ r₂ r₃)
      (D.compV (D.compV α β) γ)).symm.trans
    (heq_of_eq (D.compV_assoc α β γ))

lemma heq_plus_comp {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    HEq (D.compV (Γ.plus f)
      (castSqCore (C.comp_id f) rfl rfl rfl (D.compH (D.idV f) (Γ.plus g))))
      (Γ.plus (C.comp f g)) :=
  (heq_castSqCore rfl rfl (C.id_comp (C.id a)) rfl _).symm.trans
    (heq_of_eq (Γ.plus_comp f g))

lemma heq_minus_comp {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c : C.Obj} (f : C.Hom a b) (g : C.Hom b c) :
    HEq (D.compV
      (castSqCore rfl (C.id_comp g) rfl rfl (D.compH (Γ.minus f) (D.idV g)))
      (Γ.minus g))
      (Γ.minus (C.comp f g)) :=
  (heq_castSqCore rfl rfl rfl (C.comp_id (C.id c)) _).symm.trans
    (heq_of_eq (Γ.minus_comp f g))

lemma heq_cancelH {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (Γ.plus f) (Γ.minus f)) (D.idV f) :=
  (heq_castSqCore (C.id_comp f) (C.comp_id f) rfl rfl _).symm.trans
    (heq_of_eq (Γ.cancelH f))

lemma heq_cancelV {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compV (Γ.plus f) (Γ.minus f)) (D.idH f) :=
  (heq_castSqCore rfl rfl (C.id_comp f) (C.comp_id f) _).symm.trans
    (heq_of_eq (Γ.cancelV f))

/-! ## Part 1: Brown-Mosa Equivalence `ConnectionPair D ≃ ThinStructure D` -/

def thinToConn {C : SmallCat} {D : EdgeSymDoubleCat C} (Θ : ThinStructure D) :
    ConnectionPair D where
  plus f := Θ.thin rfl
  minus f := Θ.thin rfl
  plus_id a := Θ.thin_idV (C.id a)
  minus_id a := Θ.thin_idV (C.id a)
  plus_comp {a b c} f g := by
    apply castSqCore_eq_of_heq
    have hidV : D.idV f = Θ.thin (by rw [C.comp_id, C.id_comp]) := (Θ.thin_idV f).symm
    have hcompH : D.compH (D.idV f) (Θ.thin (rfl : C.comp (C.id b) g = C.comp (C.id b) g)) =
        Θ.thin (by rw [C.comp_id, C.id_comp]) := by
      rw [hidV, Θ.thin_compH]
    have hplus : HEq (Θ.thin (rfl : C.comp (C.id a) f = C.comp (C.id a) f))
        (Θ.thin (by rw [C.comp_id] : C.comp (C.id a) f = C.comp (C.id a) (C.comp f (C.id b)))) :=
      heq_thin Θ rfl (C.comp_id f).symm rfl rfl _ _
    refine (heq_compV D rfl (C.comp_id f).symm rfl rfl rfl rfl rfl hplus
      ((heq_castSqCore _ _ _ _ _).trans (heq_of_eq hcompH))).trans ?_
    rw [Θ.thin_compV]
    exact heq_thin Θ rfl rfl (C.id_comp (C.id a)) rfl _ _
  minus_comp {a b c} f g := by
    apply castSqCore_eq_of_heq
    have hidV : D.idV g = Θ.thin (by rw [C.comp_id, C.id_comp]) := (Θ.thin_idV g).symm
    have hcompH : D.compH (Θ.thin (rfl : C.comp f (C.id b) = C.comp f (C.id b))) (D.idV g) =
        Θ.thin (by rw [C.comp_id, C.id_comp]) := by
      rw [hidV, Θ.thin_compH]
    have hminus : HEq (Θ.thin (rfl : C.comp g (C.id c) = C.comp g (C.id c)))
        (Θ.thin (by rw [C.id_comp] : C.comp (C.comp (C.id b) g) (C.id c) = C.comp g (C.id c))) :=
      heq_thin Θ (C.id_comp g).symm rfl rfl rfl _ _
    refine (heq_compV D rfl (C.id_comp g).symm rfl rfl rfl rfl rfl
      ((heq_castSqCore _ _ _ _ _).trans (heq_of_eq hcompH)) hminus).trans ?_
    rw [Θ.thin_compV]
    exact heq_thin Θ rfl rfl rfl (C.id_comp (C.id c)) _ _
  cancelH {a b} f := by
    apply castSqCore_eq_of_heq
    rw [Θ.thin_compH, ← Θ.thin_idV f]
    exact heq_thin Θ (C.id_comp f) (C.comp_id f) rfl rfl _ _
  cancelV {a b} f := by
    apply castSqCore_eq_of_heq
    rw [Θ.thin_compV, ← Θ.thin_idH f]
    exact heq_thin Θ rfl rfl (C.id_comp f) (C.comp_id f) _ _

def connToThinMap {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) : D.Sq t bt l r :=
  castSqCore (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r)
    (D.compV
      (D.compH (D.idV t) (Γ.plus r))
      (castSqCore h.symm rfl rfl rfl (D.compH (Γ.minus l) (D.idV bt))))

lemma heq_connToThinMap {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) :
    HEq (connToThinMap Γ h)
      (D.compV
        (D.compH (D.idV t) (Γ.plus r))
        (castSqCore h.symm rfl rfl rfl (D.compH (Γ.minus l) (D.idV bt)))) :=
  heq_castSqCore _ _ _ _ _

lemma connToThin_top_id {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (D.idV (C.id a)) (Γ.plus f)) (Γ.plus f) := by
  have h1 : D.compH (D.idV (C.id a)) (Γ.plus f) = D.compH (D.idH (C.id a)) (Γ.plus f) := by
    rw [D.idH_idV]
  exact (heq_of_eq h1).trans (heq_idH_compH D (Γ.plus f))

lemma connToThin_bot_id {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (Γ.minus (C.id a)) (D.idV f)) (D.idV f) := by
  have h1 : D.compH (Γ.minus (C.id a)) (D.idV f) = D.idV (C.comp (C.id a) f) := by
    rw [Γ.minus_id, D.idV_compH]
  exact (heq_of_eq h1).trans (heq_idV D (C.id_comp f))

lemma connToThin_top_idR {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (D.idV f) (Γ.plus (C.id b))) (D.idV f) := by
  have h1 : D.compH (D.idV f) (Γ.plus (C.id b)) = D.idV (C.comp f (C.id b)) := by
    rw [Γ.plus_id, D.idV_compH]
  exact (heq_of_eq h1).trans (heq_idV D (C.comp_id f))

lemma connToThin_bot_idR {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    HEq (D.compH (Γ.minus f) (D.idV (C.id b))) (Γ.minus f) := by
  have h1 : D.compH (Γ.minus f) (D.idV (C.id b)) = D.compH (Γ.minus f) (D.idH (C.id b)) := by
    rw [D.idH_idV]
  exact (heq_of_eq h1).trans (heq_compH_idH D (Γ.minus f))

lemma connToThinMap_plus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    connToThinMap Γ (rfl : C.comp (C.id a) f = C.comp (C.id a) f) = Γ.plus f := by
  apply eq_of_heq
  refine (heq_connToThinMap Γ _).trans ?_
  refine (heq_compV D (C.id_comp (C.id a)) (C.id_comp f) (C.id_comp f) rfl rfl rfl rfl
    (connToThin_top_id Γ f) ((heq_castSqCore _ _ _ _ _).trans (connToThin_bot_id Γ f))).trans ?_
  exact heq_compV_idV D (Γ.plus f)

lemma connToThinMap_minus {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b : C.Obj} (f : C.Hom a b) :
    connToThinMap Γ (rfl : C.comp f (C.id b) = C.comp f (C.id b)) = Γ.minus f := by
  apply eq_of_heq
  refine (heq_connToThinMap Γ _).trans ?_
  refine (heq_compV D (C.comp_id f) (C.comp_id f) (C.id_comp (C.id b)) rfl rfl rfl rfl
    (connToThin_top_idR Γ f) ((heq_castSqCore _ _ _ _ _).trans (connToThin_bot_idR Γ f))).trans ?_
  exact heq_idV_compV D (Γ.minus f)

lemma connToThin_compH {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b e c d f : C.Obj}
    {t₁ : C.Hom a b} {t₂ : C.Hom b e} {b₁ : C.Hom c d} {b₂ : C.Hom d f}
    {l : C.Hom a c} {m : C.Hom b d} {r : C.Hom e f}
    (h₁ : C.comp t₁ m = C.comp l b₁) (h₂ : C.comp t₂ r = C.comp m b₂) :
    D.compH (connToThinMap Γ h₁) (connToThinMap Γ h₂) =
      connToThinMap Γ (by rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc]) := by
  apply eq_of_heq
  let L1 := D.compH (D.idV t₁) (Γ.plus m)
  let L3 := castSqCore h₁.symm rfl rfl rfl (D.compH (Γ.minus l) (D.idV b₁))
  let R1 := D.compH (D.idV t₂) (Γ.plus r)
  let R3 := castSqCore h₂.symm rfl rfl rfl (D.compH (Γ.minus m) (D.idV b₂))
  let t1id := D.idV (C.comp t₁ (C.id b))
  let b2id := D.idV (C.comp (C.id d) b₂)
  have hLHS : HEq (D.compH (connToThinMap Γ h₁) (connToThinMap Γ h₂))
      (D.compH
        (D.compV (D.compV t1id L1) L3)
        (D.compV (D.compV R1 R3) b2id)) := by
    refine heq_compH D (C.comp_id t₁).symm (C.comp_id t₂).symm (C.id_comp b₁).symm (C.id_comp b₂).symm
      (by rw [C.id_comp, C.id_comp]) (by rw [C.id_comp, C.comp_id]) (by rw [C.comp_id, C.comp_id]) ?_ ?_
    · refine (heq_connToThinMap Γ h₁).trans ?_
      exact heq_compV D rfl rfl rfl (C.id_comp (C.id a)).symm rfl
        (C.id_comp m).symm rfl (heq_idV_compV D L1).symm HEq.rfl
    · refine (heq_connToThinMap Γ h₂).trans ?_
      refine (heq_compV D rfl rfl rfl rfl (C.comp_id m).symm rfl
        (C.comp_id (C.id f)).symm HEq.rfl (heq_compV_idV D R3).symm).trans ?_
      exact (heq_compV_assoc D R1 R3 b2id).symm
  have hInt1 : D.compH
      (D.compV (D.compV t1id L1) L3)
      (D.compV (D.compV R1 R3) b2id) =
      D.compV
        (D.compH (D.compV t1id L1) (D.compV R1 R3))
        (D.compH L3 b2id) := (D.interchange _ _ _ _).symm
  have hInt2 : D.compH (D.compV t1id L1) (D.compV R1 R3) =
      D.compV (D.compH t1id R1) (D.compH L1 R3) := (D.interchange _ _ _ _).symm
  have hTop : HEq (D.compH t1id R1)
      (D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r)) := by
    refine (heq_compH D (C.comp_id t₁) rfl (C.comp_id t₁) rfl rfl rfl rfl
      (heq_idV D (C.comp_id t₁)) HEq.rfl).trans ?_
    refine (heq_compH_assoc D (D.idV t₁) (D.idV t₂) (Γ.plus r)).symm.trans ?_
    rw [D.idV_compH]
  have hMid : HEq (D.compH L1 R3) (D.idV (C.comp (C.comp t₁ t₂) r)) := by
    have hR3 : HEq (D.compH L1 R3)
        (D.compH (D.compH (D.idV t₁) (Γ.plus m)) (D.compH (Γ.minus m) (D.idV b₂))) :=
      heq_compH D rfl h₂ rfl rfl rfl rfl rfl HEq.rfl (heq_castSqCore _ _ _ _ _)
    refine hR3.trans ?_
    refine (heq_compH_assoc D (D.idV t₁) (Γ.plus m) (D.compH (Γ.minus m) (D.idV b₂))).trans ?_
    refine (heq_compH D rfl (C.id_comp (C.comp m b₂)) rfl (congrArg (C.comp m) (C.id_comp b₂))
      rfl rfl rfl HEq.rfl
      ((heq_compH_assoc D (Γ.plus m) (Γ.minus m) (D.idV b₂)).symm.trans
        (heq_compH D (C.id_comp m) rfl (C.comp_id m) rfl rfl rfl rfl (heq_cancelH Γ m) HEq.rfl))).trans ?_
    rw [D.idV_compH, D.idV_compH]
    exact heq_idV D (by rw [← h₂, ← C.comp_assoc])
  have hBot : HEq (D.compH L3 b2id)
      (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂))) := by
    have hL3 : HEq (D.compH L3 b2id)
        (D.compH (D.compH (Γ.minus l) (D.idV b₁)) (D.idV b₂)) :=
      heq_compH D h₁ (C.id_comp b₂) rfl (C.id_comp b₂) rfl rfl rfl
        (heq_castSqCore _ _ _ _ _) (heq_idV D (C.id_comp b₂))
    refine hL3.trans ?_
    refine (heq_compH_assoc D (Γ.minus l) (D.idV b₁) (D.idV b₂)).trans ?_
    rw [D.idV_compH]
  have h12 : HEq (D.compV (D.compH t1id R1) (D.compH L1 R3))
      (D.compH (D.idV (C.comp t₁ t₂)) (Γ.plus r)) := by
    refine (heq_compV D (by rw [C.comp_id t₁, C.comp_id t₂, C.comp_id (C.comp t₁ t₂)])
      (by rw [C.comp_id t₁, C.comp_assoc])
      (by rw [C.id_comp b₂, C.comp_assoc, ← h₂, ← C.comp_assoc]) rfl rfl rfl rfl hTop hMid).trans ?_
    exact heq_compV_idV D _
  have h_total : C.comp (C.comp t₁ t₂) r = C.comp l (C.comp b₁ b₂) := by
    rw [C.comp_assoc, h₂, ← C.comp_assoc, h₁, C.comp_assoc]
  have hRHS := (heq_connToThinMap Γ h_total).symm
  have ht_eq : C.comp (C.comp t₁ (C.id b)) (C.comp t₂ (C.id e)) = C.comp (C.comp t₁ t₂) (C.id e) := by
    rw [C.comp_id t₁, C.comp_id t₂, C.comp_id (C.comp t₁ t₂)]
  have hm_eq : C.comp (C.comp t₁ m) (C.comp (C.id d) b₂) = C.comp (C.comp t₁ t₂) r := by
    rw [C.id_comp b₂, C.comp_assoc, ← h₂, ← C.comp_assoc]
  have hbt_eq : C.comp (C.comp (C.id c) b₁) (C.comp (C.id d) b₂) = C.comp (C.id c) (C.comp b₁ b₂) := by
    rw [C.id_comp b₁, C.id_comp b₂, C.id_comp (C.comp b₁ b₂)]
  refine hLHS.trans ((heq_of_eq hInt1).trans ?_)
  refine (heq_compV D ht_eq hm_eq hbt_eq (C.id_comp (C.id a)) rfl (C.comp_id r)
    rfl ((heq_of_eq hInt2).trans h12)
    (hBot.trans (heq_castSqCore h_total.symm rfl rfl rfl (D.compH (Γ.minus l) (D.idV (C.comp b₁ b₂)))).symm)).trans hRHS

lemma connToThin_compV {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d e f : C.Obj}
    {t : C.Hom a b} {m : C.Hom c d} {bt : C.Hom e f}
    {l₁ : C.Hom a c} {l₂ : C.Hom c e} {r₁ : C.Hom b d} {r₂ : C.Hom d f}
    (h₁ : C.comp t r₁ = C.comp l₁ m) (h₂ : C.comp m r₂ = C.comp l₂ bt) :
    D.compV (connToThinMap Γ h₁) (connToThinMap Γ h₂) =
      connToThinMap Γ (by rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc]) := by
  apply eq_of_heq
  let T1 := D.compH (D.idV t) (Γ.plus r₁)
  let B1 := castSqCore h₁.symm rfl rfl rfl (D.compH (Γ.minus l₁) (D.idV m))
  let T2 := D.compH (D.idV m) (Γ.plus r₂)
  let T2c := castSqCore (by rw [C.comp_id, C.id_comp] : C.comp m (C.id d) = C.comp (C.id c) m) rfl rfl rfl T2
  let B2 := castSqCore h₂.symm rfl rfl rfl (D.compH (Γ.minus l₂) (D.idV bt))
  have hLHS : HEq (D.compV (connToThinMap Γ h₁) (connToThinMap Γ h₂))
      (D.compV (D.compV T1 B1) (D.compV T2c B2)) :=
    heq_compV D (C.comp_id t).symm (C.id_comp m).symm (C.id_comp bt).symm
      (C.id_comp l₁).symm (C.id_comp l₂).symm (C.comp_id r₁).symm (C.comp_id r₂).symm
      (heq_connToThinMap Γ h₁)
      ((heq_connToThinMap Γ h₂).trans (heq_compV D (by rw [C.comp_id, C.id_comp]) rfl rfl rfl rfl rfl rfl
        (heq_castSqCore _ _ _ _ _).symm HEq.rfl))
  have hB1 : HEq B1 (D.compH (Γ.minus l₁) (D.compH (D.idV m) (D.idV (C.id d)))) := by
    refine (heq_castSqCore _ _ _ _ _).trans ?_
    have hr : HEq (D.idV m) (D.compH (D.idV m) (D.idV (C.id d))) := by
      rw [D.idV_compH]; exact heq_idV D (C.comp_id m).symm
    exact heq_compH D rfl (C.comp_id m).symm rfl (C.comp_id m).symm rfl rfl rfl HEq.rfl hr
  have hT2 : HEq T2 (D.compH (D.idV (C.id c)) (D.compH (D.idV m) (Γ.plus r₂))) := by
    have hl : HEq (D.idV m) (D.compH (D.idV (C.id c)) (D.idV m)) := by
      rw [D.idV_compH]; exact heq_idV D (C.id_comp m).symm
    refine (heq_compH D (C.id_comp m).symm rfl (C.id_comp m).symm rfl rfl rfl rfl hl HEq.rfl).trans ?_
    exact heq_compH_assoc D (D.idV (C.id c)) (D.idV m) (Γ.plus r₂)
  let M_mid := D.compH (Γ.minus l₁) (D.compH (D.idV m) (Γ.plus r₂))
  have hMid1 : HEq (D.compV B1 T2c) M_mid := by
    have h1 : HEq (D.compV B1 T2c)
        (D.compV
          (D.compH (Γ.minus l₁) (D.compH (D.idV m) (D.idV (C.id d))))
          (D.compH (D.idV (C.id c)) (D.compH (D.idV m) (Γ.plus r₂)))) :=
      heq_compV D (by rw [h₁, C.comp_id]) (congrArg (C.comp (C.id c)) (C.comp_id m).symm)
        (C.id_comp (C.comp m r₂)).symm rfl rfl rfl rfl hB1
        ((heq_castSqCore _ _ _ _ _).trans hT2)
    refine h1.trans ?_
    rw [D.interchange]
    refine heq_compH D rfl rfl rfl rfl (C.comp_id l₁) (C.id_comp (C.id c)) (C.id_comp r₂)
      (heq_compV_idV D (Γ.minus l₁)) ?_
    rw [D.idV_compH]
    exact heq_idV_compV D (D.compH (D.idV m) (Γ.plus r₂))
  let M1 := D.compH (D.idV l₁) (D.compH (D.idV m) (Γ.plus r₂))
  let M2 := D.compH (Γ.minus l₁) (D.compH (D.idV m) (D.idV r₂))
  have hMid2 : HEq M_mid (D.compV M1 M2) := by
    have h1 : D.compV M1 M2 =
        D.compH (D.compV (D.idV l₁) (Γ.minus l₁))
          (D.compV (D.compH (D.idV m) (Γ.plus r₂)) (D.compH (D.idV m) (D.idV r₂))) :=
      D.interchange _ _ _ _
    refine (heq_compH D rfl rfl rfl rfl (C.id_comp l₁).symm (C.id_comp (C.id c)).symm
      (C.comp_id r₂).symm (heq_idV_compV D (Γ.minus l₁)).symm ?_).trans (heq_of_eq h1.symm)
    rw [D.idV_compH]
    exact (heq_compV_idV D (D.compH (D.idV m) (Γ.plus r₂))).symm
  have hMid := hMid1.trans hMid2
  have hM1 : HEq M1 (D.compH (D.idV t) (D.compH (D.idV r₁) (Γ.plus r₂))) := by
    have h1 : HEq M1 (D.compH (D.compH (D.idV l₁) (D.idV m)) (Γ.plus r₂)) :=
      (heq_compH_assoc D (D.idV l₁) (D.idV m) (Γ.plus r₂)).symm
    have h2 : HEq (D.compH (D.compH (D.idV l₁) (D.idV m)) (Γ.plus r₂))
        (D.compH (D.compH (D.idV t) (D.idV r₁)) (Γ.plus r₂)) := by
      rw [D.idV_compH, D.idV_compH]
      exact heq_compH D h₁.symm rfl h₁.symm rfl rfl rfl rfl (heq_idV D h₁.symm) HEq.rfl
    exact h1.trans (h2.trans (heq_compH_assoc D (D.idV t) (D.idV r₁) (Γ.plus r₂)))
  have hM2 : HEq M2 (D.compH (D.compH (Γ.minus l₁) (D.idV l₂)) (D.idV bt)) := by
    have h1 : HEq M2 (D.compH (Γ.minus l₁) (D.idV (C.comp l₂ bt))) := by
      refine heq_compH D rfl h₂ rfl h₂ rfl rfl rfl HEq.rfl ?_
      rw [D.idV_compH]
      exact heq_idV D h₂
    refine h1.trans ?_
    rw [← D.idV_compH]
    exact (heq_compH_assoc D (Γ.minus l₁) (D.idV l₂) (D.idV bt)).symm
  let M1c := castSqCore (by rw [C.comp_id, h₁] : C.comp l₁ (C.comp m (C.id d)) = C.comp t r₁) rfl rfl rfl M1
  let M2c := castSqCore rfl (C.id_comp (C.comp m r₂)) rfl rfl M2
  have hReassoc1 : HEq (D.compV (D.compV T1 B1) (D.compV T2c B2))
      (D.compV T1 (D.compV (D.compV B1 T2c) B2)) := by
    refine (heq_compV_assoc D T1 B1 (D.compV T2c B2)).trans ?_
    refine heq_compV D rfl rfl rfl rfl (C.comp_assoc l₁ (C.id c) l₂).symm rfl
      (C.comp_assoc (C.id d) r₂ (C.id f)).symm HEq.rfl ?_
    exact (heq_compV_assoc D B1 T2c B2).symm
  have hMid_c : HEq (D.compV (D.compV B1 T2c) B2) (D.compV (D.compV M1c M2c) B2) :=
    heq_compV D rfl rfl rfl (by rw [C.comp_id, C.id_comp]) rfl (by rw [C.id_comp, C.comp_id]) rfl
      (hMid.trans (heq_compV D (by rw [C.comp_id, h₁]) rfl (C.id_comp _) rfl rfl rfl rfl
        (heq_castSqCore _ _ _ _ _).symm (heq_castSqCore _ _ _ _ _).symm)) HEq.rfl
  have hReassoc2 : HEq (D.compV T1 (D.compV (D.compV M1c M2c) B2))
      (D.compV (D.compV T1 M1c) (D.compV M2c B2)) := by
    refine (heq_compV D rfl rfl rfl rfl (C.comp_assoc (C.id a) l₁ l₂) rfl
      (C.comp_assoc r₂ (C.id f) (C.id f)) HEq.rfl (heq_compV_assoc D M1c M2c B2)).trans ?_
    exact (heq_compV_assoc D T1 M1c (D.compV M2c B2)).symm
  have hTop_c : HEq (D.compV T1 M1c) (D.compH (D.idV t) (Γ.plus (C.comp r₁ r₂))) := by
    have hM1c : HEq M1c
        (D.compH (D.idV t) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂)))) :=
      (heq_castSqCore _ _ _ _ _).trans
        (hM1.trans (heq_compH D rfl (C.comp_id r₁) rfl rfl rfl rfl rfl HEq.rfl
          (heq_castSqCore _ _ _ _ _).symm))
    have h1 : HEq (D.compV T1 M1c)
        (D.compV (D.compH (D.idV t) (Γ.plus r₁))
          (D.compH (D.idV t) (castSqCore (C.comp_id r₁) rfl rfl rfl (D.compH (D.idV r₁) (Γ.plus r₂))))) :=
      heq_compV D rfl rfl (by rw [← C.comp_assoc, ← h₁, C.comp_assoc]) rfl rfl rfl rfl HEq.rfl hM1c
    refine h1.trans ?_
    rw [D.interchange]
    exact heq_compH D rfl rfl rfl rfl (C.id_comp (C.id a)) (C.id_comp (C.id b)) rfl
      (heq_idV_compV D (D.idV t)) (heq_plus_comp Γ r₁ r₂)
  have hBot_c : HEq (D.compV M2c B2) (D.compH (Γ.minus (C.comp l₁ l₂)) (D.idV bt)) := by
    have hM2c : HEq M2c
        (D.compH (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (D.idV bt)) :=
      (heq_castSqCore _ _ _ _ _).trans
        (hM2.trans (heq_compH D rfl rfl (C.id_comp l₂) rfl rfl rfl rfl
          (heq_castSqCore _ _ _ _ _).symm HEq.rfl))
    have h1 : HEq (D.compV M2c B2)
        (D.compV
          (D.compH (castSqCore rfl (C.id_comp l₂) rfl rfl (D.compH (Γ.minus l₁) (D.idV l₂))) (D.idV bt))
          (D.compH (Γ.minus l₂) (D.idV bt))) :=
      heq_compV D (by rw [h₂, ← C.comp_assoc]) h₂ rfl rfl rfl rfl rfl
        hM2c (heq_castSqCore _ _ _ _ _)
    refine h1.trans ?_
    rw [D.interchange]
    exact heq_compH D rfl rfl rfl rfl rfl (C.id_comp (C.id e)) (C.id_comp (C.id f))
      (heq_minus_comp Γ l₁ l₂) (heq_idV_compV D (D.idV bt))
  have h_total : C.comp t (C.comp r₁ r₂) = C.comp (C.comp l₁ l₂) bt := by
    rw [← C.comp_assoc, h₁, C.comp_assoc, h₂, ← C.comp_assoc]
  have hFinal : HEq (D.compV (D.compV T1 M1c) (D.compV M2c B2)) (connToThinMap Γ h_total) := by
    have hgoal : HEq (D.compV (D.compV T1 M1c) (D.compV M2c B2))
        (D.compV
          (D.compH (D.idV t) (Γ.plus (C.comp r₁ r₂)))
          (castSqCore h_total.symm rfl rfl rfl
            (D.compH (Γ.minus (C.comp l₁ l₂)) (D.idV bt)))) :=
      heq_compV D rfl (by rw [← C.comp_assoc, ← h₁, C.comp_assoc]) rfl
        (C.id_comp (C.id a)) rfl rfl (C.id_comp (C.id f))
        hTop_c (hBot_c.trans (heq_castSqCore _ _ _ _ _).symm)
    exact hgoal.trans (heq_connToThinMap Γ h_total).symm
  exact hLHS.trans (hReassoc1.trans ((heq_compV D rfl rfl rfl rfl
    (by rw [C.comp_id, C.id_comp]) rfl (by rw [C.id_comp, C.comp_id, C.comp_id]) HEq.rfl hMid_c).trans
    (hReassoc2.trans hFinal)))

def connToThin {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D) :
    ThinStructure D where
  thin := connToThinMap Γ
  thin_idV {a b} f := by
    apply eq_of_heq
    refine (heq_connToThinMap Γ _).trans ?_
    refine (heq_compV D (C.comp_id f) (C.comp_id f) (C.id_comp f) rfl rfl rfl rfl
      (connToThin_top_idR Γ f) ((heq_castSqCore _ _ _ _ _).trans (connToThin_bot_id Γ f))).trans ?_
    exact heq_idV_compV D (D.idV f)
  thin_idH {a c} u := by
    apply eq_of_heq
    refine (heq_connToThinMap Γ _).trans ?_
    refine (heq_compV D (C.id_comp (C.id a)) (C.id_comp u) (C.id_comp (C.id c)) rfl rfl rfl rfl
      (connToThin_top_id Γ u) ((heq_castSqCore _ _ _ _ _).trans (connToThin_bot_idR Γ u))).trans ?_
    exact heq_cancelV Γ u
  thin_compH := connToThin_compH Γ
  thin_compV := connToThin_compV Γ

lemma connPair_eq {C : SmallCat} {D : EdgeSymDoubleCat C} {Γ₁ Γ₂ : ConnectionPair D}
    (hp : ∀ {a b} (f : C.Hom a b), Γ₁.plus f = Γ₂.plus f)
    (hm : ∀ {a b} (f : C.Hom a b), Γ₁.minus f = Γ₂.minus f) :
    Γ₁ = Γ₂ := by
  cases Γ₁ with | mk p1 m1 _ _ _ _ _ _ =>
  cases Γ₂ with | mk p2 m2 _ _ _ _ _ _ =>
  have hp' : @p1 = @p2 := funext fun _ => funext fun _ => funext fun f => hp f
  have hm' : @m1 = @m2 := funext fun _ => funext fun _ => funext fun f => hm f
  subst hp'; subst hm'; rfl

lemma thinStructure_eq {C : SmallCat} {D : EdgeSymDoubleCat C} {Θ₁ Θ₂ : ThinStructure D}
    (ht : ∀ {a b c d} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
      (h : C.comp t r = C.comp l bt), Θ₁.thin h = Θ₂.thin h) :
    Θ₁ = Θ₂ := by
  cases Θ₁ with | mk t1 _ _ _ _ =>
  cases Θ₂ with | mk t2 _ _ _ _ =>
  have ht' : @t1 = @t2 :=
    funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun h => ht h
  subst ht'; rfl

def connEquivThin {C : SmallCat} (D : EdgeSymDoubleCat C) :
    ConnectionPair D ≃ ThinStructure D where
  toFun := connToThin
  invFun := thinToConn
  left_inv Γ := by
    apply connPair_eq
    · intro a b f; exact connToThinMap_plus Γ f
    · intro a b f; exact connToThinMap_minus Γ f
  right_inv Θ := by
    apply thinStructure_eq
    intro a b c d t bt l r h
    apply eq_of_heq
    refine (heq_connToThinMap (thinToConn Θ) h).trans ?_
    have hidVt : D.idV t = Θ.thin (by rw [C.comp_id, C.id_comp]) := (Θ.thin_idV t).symm
    have hidVbt : D.idV bt = Θ.thin (by rw [C.comp_id, C.id_comp]) := (Θ.thin_idV bt).symm
    have h1 : D.compH (D.idV t) ((thinToConn Θ).plus r) =
        Θ.thin (by rw [C.comp_id, C.id_comp]) := by
      dsimp [thinToConn]
      rw [hidVt, Θ.thin_compH]
    have h2 : HEq (D.compH ((thinToConn Θ).minus l) (D.idV bt))
        (Θ.thin (by rw [h, C.comp_id, C.id_comp] :
          C.comp (C.comp t r) (C.id d) = C.comp l (C.comp (C.id c) bt))) := by
      have h2' : D.compH ((thinToConn Θ).minus l) (D.idV bt) =
          Θ.thin (by rw [C.comp_id, C.id_comp]) := by
        dsimp [thinToConn]
        rw [hidVbt, Θ.thin_compH]
      exact (heq_of_eq h2').trans (heq_thin Θ h.symm rfl rfl rfl _ _)
    refine (heq_compV D rfl rfl rfl rfl rfl rfl rfl (heq_of_eq h1)
      ((heq_castSqCore _ _ _ _ _).trans h2)).trans ?_
    rw [Θ.thin_compV]
    exact heq_thin Θ (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r) _ h

/-! ## Part 2: `GeneratedByConn D Γ` = Image of `connToThin Γ` -/

lemma generated_castSq {C : SmallCat} {D : EdgeSymDoubleCat C} {Γ : ConnectionPair D}
    {a b c d : C.Obj}
    {t₁ t₂ : C.Hom a b} {b₁ b₂ : C.Hom c d} {l₁ l₂ : C.Hom a c} {r₁ r₂ : C.Hom b d}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    {α : D.Sq t₁ b₁ l₁ r₁} (h : GeneratedByConn D Γ α) :
    GeneratedByConn D Γ (castSqCore ht hb hl hr α) := by
  subst ht; subst hb; subst hl; subst hr; exact h

lemma generated_connToThinMap {C : SmallCat} {D : EdgeSymDoubleCat C} (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (h : C.comp t r = C.comp l bt) :
    GeneratedByConn D Γ (connToThinMap Γ h) :=
  generated_castSq (C.comp_id t) (C.id_comp bt) (C.id_comp l) (C.comp_id r)
    (GeneratedByConn.compV
      (GeneratedByConn.compH (GeneratedByConn.idV t) (GeneratedByConn.plus r))
      (generated_castSq h.symm rfl rfl rfl
        (GeneratedByConn.compH (GeneratedByConn.minus l) (GeneratedByConn.idV bt))))

lemma generated_iff_thin {C : SmallCat} (D : EdgeSymDoubleCat C) (Γ : ConnectionPair D)
    {a b c d : C.Obj} {t : C.Hom a b} {bt : C.Hom c d} {l : C.Hom a c} {r : C.Hom b d}
    (α : D.Sq t bt l r) :
    GeneratedByConn D Γ α ↔ ∃ h : C.comp t r = C.comp l bt, α = (connToThin Γ).thin h := by
  constructor
  · intro hgen
    induction hgen with
    | idV f => exact ⟨by rw [C.comp_id, C.id_comp], ((connToThin Γ).thin_idV f).symm⟩
    | idH u => exact ⟨by rw [C.id_comp, C.comp_id], ((connToThin Γ).thin_idH u).symm⟩
    | plus f => exact ⟨rfl, (connToThinMap_plus Γ f).symm⟩
    | minus f => exact ⟨rfl, (connToThinMap_minus Γ f).symm⟩
    | compH _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, rfl⟩
      rcases ih₂ with ⟨h₂, rfl⟩
      exact ⟨_, (connToThin Γ).thin_compH h₁ h₂⟩
    | compV _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨h₁, rfl⟩
      rcases ih₂ with ⟨h₂, rfl⟩
      exact ⟨_, (connToThin Γ).thin_compV h₁ h₂⟩
  · rintro ⟨h, rfl⟩
    exact generated_connToThinMap Γ h

/-! ## Part 3: Adjunction `π ⊣ ℚ` and Uniqueness -/

def evalCommPath {C : SmallCat} : {a b : (commSqDoubleCat C).Obj} →
    DblPath (commSqDoubleCat C) a b → C.Hom a b
  | _, _, .nil a => C.id a
  | _, _, .consH f p => C.comp f (evalCommPath p)
  | _, _, .consV u p => C.comp u (evalCommPath p)

lemma evalCommPath_append {C : SmallCat} {a b c : (commSqDoubleCat C).Obj}
    (p : DblPath (commSqDoubleCat C) a b) (q : DblPath (commSqDoubleCat C) b c) :
    evalCommPath (p.append q) = C.comp (evalCommPath p) (evalCommPath q) := by
  induction p with
  | nil a => exact (C.id_comp _).symm
  | consH f p ih =>
    dsimp [DblPath.append, evalCommPath]
    exact (congrArg (C.comp f) (ih q)).trans (C.comp_assoc f _ _).symm
  | consV u p ih =>
    dsimp [DblPath.append, evalCommPath]
    exact (congrArg (C.comp u) (ih q)).trans (C.comp_assoc u _ _).symm

def commCounit (C : SmallCat) : CatFunctor (piCat (commSqDoubleCat C)) C where
  obj a := a
  map := Quot.lift evalCommPath <| by
    intro p q h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | append_congr _ _ ih₁ ih₂ =>
      exact (evalCommPath_append _ _).trans
        ((congrArg₂ C.comp ih₁ ih₂).trans (evalCommPath_append _ _).symm)
    | hid_nil a => exact C.id_comp (C.id a)
    | vid_nil a => exact C.id_comp (C.id a)
    | hcomp_step f g =>
      dsimp [evalCommPath]
      exact (congrArg (C.comp f) (C.comp_id g)).trans (C.comp_id ((commSqDoubleCat C).hcomp f g)).symm
    | vcomp_step u v =>
      dsimp [evalCommPath]
      exact (congrArg (C.comp u) (C.comp_id v)).trans (C.comp_id ((commSqDoubleCat C).vcomp u v)).symm
    | sq_comm α =>
      dsimp [evalCommPath]
      exact (congrArg (C.comp _) (C.comp_id _)).trans
        (α.down.trans (congrArg (C.comp _) (C.comp_id _)).symm)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun p => Quot.inductionOn g fun q =>
    evalCommPath_append p q

lemma doubleFunctor_commSq_eq {C : SmallCat} {A : DoubleCat}
    {F G : DoubleFunctor A (commSqDoubleCat C)}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hH : ∀ {a b} (f : A.HHom a b), HEq (F.mapH f) (G.mapH f))
    (hV : ∀ {a b} (u : A.VHom a b), HEq (F.mapV u) (G.mapV u)) :
    F = G := by
  cases F with | mk obj1 mapH1 _ _ mapV1 _ _ mapSq1 _ _ _ _ =>
  cases G with | mk obj2 mapH2 _ _ mapV2 _ _ mapSq2 _ _ _ _ =>
  have hobj' : obj1 = obj2 := funext hobj
  subst hobj'
  have hH' : @mapH1 = @mapH2 := by
    funext a b f; exact eq_of_heq (hH f)
  have hV' : @mapV1 = @mapV2 := by
    funext a b u; exact eq_of_heq (hV u)
  subst hH'; subst hV'
  have hSq' : @mapSq1 = @mapSq2 := by
    funext a b c d t bt l r α
    dsimp [commSqDoubleCat]
    exact Subsingleton.elim _ _
  subst hSq'
  rfl

def commUnivFunctor {C : SmallCat} (E : DoubleCat) (G : CatFunctor (piCat E) C) :
    DoubleFunctor E (commSqDoubleCat C) where
  obj := G.obj
  mapH {a b} f := G.map (Quot.mk _ (.consH f (.nil b)))
  mapH_id a := by
    have h : Quot.mk (DblPathEq E) (.consH (E.hid a) (.nil a)) = Quot.mk _ (.nil a) :=
      Quot.sound (.hid_nil a)
    rw [h]
    exact G.map_id a
  mapH_comp {a b c} f g := by
    have h : Quot.mk (DblPathEq E) (.consH (E.hcomp f g) (.nil c)) =
        (piCat E).comp (Quot.mk _ (.consH f (.nil b))) (Quot.mk _ (.consH g (.nil c))) :=
      (Quot.sound (.hcomp_step f g)).symm
    rw [h]
    exact G.map_comp _ _
  mapV {a b} u := G.map (Quot.mk _ (.consV u (.nil b)))
  mapV_id a := by
    have h : Quot.mk (DblPathEq E) (.consV (E.vid a) (.nil a)) = Quot.mk _ (.nil a) :=
      Quot.sound (.vid_nil a)
    rw [h]
    exact G.map_id a
  mapV_comp {a b c} u v := by
    have h : Quot.mk (DblPathEq E) (.consV (E.vcomp u v) (.nil c)) =
        (piCat E).comp (Quot.mk _ (.consV u (.nil b))) (Quot.mk _ (.consV v (.nil c))) :=
      (Quot.sound (.vcomp_step u v)).symm
    rw [h]
    exact G.map_comp _ _
  mapSq {a b c d} {t bt l r} α := ⟨by
    have h : (piCat E).comp (Quot.mk _ (.consH t (.nil b))) (Quot.mk _ (.consV r (.nil d))) =
        (piCat E).comp (Quot.mk _ (.consV l (.nil c))) (Quot.mk _ (.consH bt (.nil d))) :=
      Quot.sound (.sq_comm α)
    exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _))⟩
  mapSq_idV _ := by dsimp [commSqDoubleCat]
  mapSq_idH _ := by dsimp [commSqDoubleCat]
  mapSq_compH _ _ := by dsimp [commSqDoubleCat]
  mapSq_compV _ _ := by dsimp [commSqDoubleCat]

lemma catFunctor_map_heq {A B : SmallCat} {K L : CatFunctor A B} (h : K = L)
    {a b : A.Obj} (f : A.Hom a b) : HEq (K.map f) (L.map f) := by
  subst h; rfl

lemma catFunctor_eq_of_map {A B : SmallCat} {F G : CatFunctor A B}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : A.Obj} (f : A.Hom a b), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with | mk o1 m1 _ _ =>
  cases G with | mk o2 m2 _ _ =>
  dsimp at hobj
  subst hobj
  congr 1
  funext a b f
  exact eq_of_heq (hmap f)

def commRightAdj (C : SmallCat) : IsPiRightAdjointValue C (commSqDoubleCat C) where
  counit := commCounit C
  univ E G := by
    refine ⟨commUnivFunctor E G, ?_, ?_⟩
    · apply catFunctor_eq_of_map
      · rfl
      · intro a b x
        refine Quot.inductionOn x fun p => heq_of_eq ?_
        clear x
        induction p with
        | nil a => exact (G.map_id a).symm
        | consH f p ih =>
          have h1 : (CatFunctor.comp (piMap (commUnivFunctor E G)) (commCounit C)).map
              (Quot.mk (DblPathEq E) (.consH f p)) =
              C.comp (G.map (Quot.mk (DblPathEq E) (.consH f (.nil _))))
                ((CatFunctor.comp (piMap (commUnivFunctor E G)) (commCounit C)).map (Quot.mk _ p)) := rfl
          have h3 : G.map (Quot.mk (DblPathEq E) (.consH f p)) =
              C.comp (G.map (Quot.mk (DblPathEq E) (.consH f (.nil _)))) (G.map (Quot.mk _ p)) :=
            G.map_comp (Quot.mk (DblPathEq E) (.consH f (.nil _))) (Quot.mk _ p)
          exact h1.trans ((congrArg (C.comp _) ih).trans h3.symm)
        | consV u p ih =>
          have h1 : (CatFunctor.comp (piMap (commUnivFunctor E G)) (commCounit C)).map
              (Quot.mk (DblPathEq E) (.consV u p)) =
              C.comp (G.map (Quot.mk (DblPathEq E) (.consV u (.nil _))))
                ((CatFunctor.comp (piMap (commUnivFunctor E G)) (commCounit C)).map (Quot.mk _ p)) := rfl
          have h3 : G.map (Quot.mk (DblPathEq E) (.consV u p)) =
              C.comp (G.map (Quot.mk (DblPathEq E) (.consV u (.nil _)))) (G.map (Quot.mk _ p)) :=
            G.map_comp (Quot.mk (DblPathEq E) (.consV u (.nil _))) (Quot.mk _ p)
          exact h1.trans ((congrArg (C.comp _) ih).trans h3.symm)
    · intro F hF
      apply doubleFunctor_commSq_eq
      · intro a
        exact congrArg (fun K : CatFunctor (piCat E) C => K.obj a) hF
      · intro a b f
        have h1 := catFunctor_map_heq hF (Quot.mk (DblPathEq E) (.consH f (.nil b)))
        have h2 : (CatFunctor.comp (piMap F) (commCounit C)).map
            (Quot.mk (DblPathEq E) (.consH f (.nil b))) = F.mapH f := by
          dsimp [CatFunctor.comp, piMap, piMapPath, commCounit, evalCommPath]
          exact C.comp_id (F.mapH f)
        exact (heq_of_eq h2.symm).trans h1
      · intro a b u
        have h1 := catFunctor_map_heq hF (Quot.mk (DblPathEq E) (.consV u (.nil b)))
        have h2 : (CatFunctor.comp (piMap F) (commCounit C)).map
            (Quot.mk (DblPathEq E) (.consV u (.nil b))) = F.mapV u := by
          dsimp [CatFunctor.comp, piMap, piMapPath, commCounit, evalCommPath]
          exact C.comp_id (F.mapV u)
        exact (heq_of_eq h2.symm).trans h1

lemma piMapPath_id {E : DoubleCat} {a b : E.Obj} (p : DblPath E a b) :
    piMapPath (DoubleFunctor.id E) p = p := by
  induction p with
  | nil _ => rfl
  | consH f p ih => exact congrArg (DblPath.consH f) ih
  | consV u p ih => exact congrArg (DblPath.consV u) ih

lemma piMapPath_comp {A B C : DoubleCat} (F : DoubleFunctor A B) (G : DoubleFunctor B C)
    {a b : A.Obj} (p : DblPath A a b) :
    piMapPath (DoubleFunctor.comp F G) p = piMapPath G (piMapPath F p) := by
  induction p with
  | nil _ => rfl
  | consH f p ih => exact congrArg (DblPath.consH _) ih
  | consV u p ih => exact congrArg (DblPath.consV _) ih

lemma comp_piMap_id {C : SmallCat} {X : DoubleCat} (ε : CatFunctor (piCat X) C) :
    CatFunctor.comp (piMap (DoubleFunctor.id X)) ε = ε := by
  apply catFunctor_eq_of_map
  · rfl
  · intro a b x
    exact Quot.inductionOn x fun p =>
      heq_of_eq (congrArg (fun q => ε.map (Quot.mk _ q)) (piMapPath_id p))

lemma comp_piMap_comp {C : SmallCat} {X Y Z : DoubleCat}
    (F : DoubleFunctor X Y) (G : DoubleFunctor Y Z) (ε : CatFunctor (piCat Z) C) :
    CatFunctor.comp (piMap (DoubleFunctor.comp F G)) ε =
      CatFunctor.comp (piMap F) (CatFunctor.comp (piMap G) ε) := by
  apply catFunctor_eq_of_map
  · rfl
  · intro a b x
    exact Quot.inductionOn x fun p =>
      heq_of_eq (congrArg (fun q => ε.map (Quot.mk _ q)) (piMapPath_comp F G p))

lemma adjUniqueIso {C : SmallCat} (X : DoubleCat) (hX : IsPiRightAdjointValue C X) :
    Nonempty (DoubleIso X (commSqDoubleCat C)) := by
  let hQ := commRightAdj C
  rcases hQ.univ X hX.counit with ⟨toFun, hto, hto_u⟩
  rcases hX.univ (commSqDoubleCat C) hQ.counit with ⟨invFun, hinv, hinv_u⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := by
      have h1 : CatFunctor.comp (piMap (DoubleFunctor.comp toFun invFun)) hX.counit = hX.counit := by
        rw [comp_piMap_comp, hinv, hto]
      have h2 : CatFunctor.comp (piMap (DoubleFunctor.id X)) hX.counit = hX.counit :=
        comp_piMap_id hX.counit
      rcases hX.univ X hX.counit with ⟨_, _, hu⟩
      exact (hu _ h1).trans (hu _ h2).symm
    right_inv := by
      have h1 : CatFunctor.comp (piMap (DoubleFunctor.comp invFun toFun)) hQ.counit = hQ.counit := by
        rw [comp_piMap_comp, hto, hinv]
      have h2 : CatFunctor.comp (piMap (DoubleFunctor.id (commSqDoubleCat C))) hQ.counit = hQ.counit :=
        comp_piMap_id hQ.counit
      rcases hQ.univ (commSqDoubleCat C) hQ.counit with ⟨_, _, hu⟩
      exact (hu _ h1).trans (hu _ h2).symm }⟩

/-! ## Part 4 and 5: Witnesses -/

def quintetConn : ConnectionPair quintetBool where
  plus _ := (⟨rfl⟩, false)
  minus _ := (⟨rfl⟩, false)
  plus_id _ := rfl
  minus_id _ := rfl
  plus_comp f g := by cases f <;> cases g <;> rfl
  minus_comp f g := by cases f <;> cases g <;> rfl
  cancelH f := by cases f <;> rfl
  cancelV f := by cases f <;> rfl

lemma quintetConn_snd_false {a b c d : boolXorCat.Obj}
    {t : boolXorCat.Hom a b} {bt : boolXorCat.Hom c d}
    {l : boolXorCat.Hom a c} {r : boolXorCat.Hom b d}
    {α : quintetBool.Sq t bt l r}
    (h : GeneratedByConn quintetBool quintetConn α) : α.2 = false := by
  induction h with
  | idV _ => rfl
  | idH _ => rfl
  | plus _ => rfl
  | minus _ => rfl
  | compH _ _ ih₁ ih₂ =>
    dsimp [quintetBool]
    rw [ih₁, ih₂]
    rfl
  | compV _ _ ih₁ ih₂ =>
    dsimp [quintetBool]
    rw [ih₁, ih₂]
    rfl

lemma noConn_isEmpty : IsEmpty (ConnectionPair noConnDoubleCat) := ⟨fun Γ => by
  have α := Γ.plus (⟨Or.inl rfl⟩ : arrowCat.Hom false true)
  rcases α.down with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Bool.noConfusion h2⟩

end OMA.P_mo_44707

theorem OMA.solution : type_of% @OMA.S_mo_44707.main := by
  refine ⟨fun D => ⟨OMA.P_mo_44707.connEquivThin D⟩, ?_, ?_, ?_, ?_, OMA.P_mo_44707.noConn_isEmpty⟩
  · intro C D Γ
    refine ⟨OMA.P_mo_44707.connToThin Γ, ?_, ?_, ?_⟩
    · intro a b f; exact OMA.P_mo_44707.connToThinMap_plus Γ f
    · intro a b f; exact OMA.P_mo_44707.connToThinMap_minus Γ f
    · intro a b c d t bt l r α; exact OMA.P_mo_44707.generated_iff_thin D Γ α
  · intro C; exact ⟨OMA.P_mo_44707.commRightAdj C⟩
  · intro C X hX; exact OMA.P_mo_44707.adjUniqueIso X hX
  · refine ⟨OMA.P_mo_44707.quintetConn, (⟨rfl⟩, true), fun h => ?_⟩
    have hf := OMA.P_mo_44707.quintetConn_snd_false h
    exact Bool.noConfusion hf
