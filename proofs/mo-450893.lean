import OMAStatements.S_mo_450893

/-!
# Proof of Refined Duskin Nerve (MathOverflow 450893)

We prove that the restricted Yoneda functor `refinedDuskinNerve : Cat₂ ⥤ (OrientalSubcatᵒᵖ ⥤ Type 0)`
from small strict 2-categories to presheaves on the full subcategory of `Cat₂` spanned by the
2-truncated orientals `O_n` (`n ≥ 0`) is fully faithful.
-/

namespace OMA.P_mo_450893

open CategoryTheory Bicategory Opposite OMA.S_mo_450893

section HEqHelpers

lemma strictPseudofunctor_ext {B C : Cat₂} {F G : StrictPseudofunctor B C}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hmap₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η)) :
    F = G := by
  cases F with | mk F _ hF_comp =>
  cases G with | mk G _ hG_comp =>
  cases F with | mk F _ hF_id =>
  cases G with | mk G _ hG_id =>
  cases F with | mk F F_id F_comp _ _ _ _ _ =>
  cases G with | mk G G_id G_comp _ _ _ _ _ =>
  cases F with | mk F _ _ =>
  cases G with | mk G _ _ =>
  cases F with | mk F Fmap₂ =>
  cases G with | mk G Gmap₂ =>
  cases F with | mk Fobj Fmap =>
  cases G with | mk Gobj Gmap =>
  dsimp at hobj hmap hmap₂
  subst hobj
  have hm : @Fmap = @Gmap := by funext a b f; exact eq_of_heq (hmap f)
  subst hm
  have hm₂ : @Fmap₂ = @Gmap₂ := by funext a b f g η; exact eq_of_heq (hmap₂ η)
  subst hm₂
  have hid : F_id = G_id := by funext x; exact (hF_id x).trans (hG_id x).symm
  subst hid
  have hcomp : @F_comp = @G_comp := by
    funext a b c f g; exact (hF_comp f g).trans (hG_comp f g).symm
  subst hcomp
  rfl

lemma oriental_ext {n : ℕ} {i j : Oriental n} (h : i.val = j.val) : i = j := by
  cases i; cases j; cases h; rfl

lemma orientalHom_ext {n : ℕ} {i j : Oriental n} {S T : OrientalHom i j} (h : S.val = T.val) :
    S = T := by
  cases S; cases T; cases h; rfl

lemma heq_id_hom {D : Cat₂} {a₁ a₂ : D} (ha : a₁ = a₂) :
    HEq (𝟙 a₁) (𝟙 a₂) := by
  cases ha; rfl

lemma heq_comp_hom {D : Cat₂} {a₁ a₂ b₁ b₂ c₁ c₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {g₁ : b₁ ⟶ c₁} {g₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  cases ha; cases hb; cases hc; cases hf; cases hg; rfl

lemma heq_id₂ {D : Cat₂} {a₁ a₂ b₁ b₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq (𝟙 f₁) (𝟙 f₂) := by
  cases ha; cases hb; cases hf; rfl

lemma heq_vcomp {D : Cat₂} {a₁ a₂ b₁ b₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ h₁ : a₁ ⟶ b₁} {f₂ g₂ h₂ : a₂ ⟶ b₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂} {β₁ : g₁ ⟶ h₁} {β₂ : g₂ ⟶ h₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) :
    HEq (α₁ ≫ β₁) (α₂ ≫ β₂) := by
  cases ha; cases hb; cases hf; cases hg; cases hh; cases hα; cases hβ; rfl

lemma heq_whiskerLeft {D : Cat₂} {a₁ a₂ b₁ b₂ c₁ c₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂}
    {g₁ h₁ : b₁ ⟶ c₁} {g₂ h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : g₁ ⟶ h₁} {α₂ : g₂ ⟶ h₂} (hα : HEq α₁ α₂) :
    HEq (f₁ ◁ α₁) (f₂ ◁ α₂) := by
  cases ha; cases hb; cases hc; cases hf; cases hg; cases hh; cases hα; rfl

lemma heq_whiskerRight {D : Cat₂} {a₁ a₂ b₁ b₂ c₁ c₂ : D}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂}
    {h₁ : b₁ ⟶ c₁} {h₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hh : HEq h₁ h₂)
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) :
    HEq (α₁ ▷ h₁) (α₂ ▷ h₂) := by
  cases ha; cases hb; cases hc; cases hf; cases hg; cases hh; cases hα; rfl

lemma heq_eqToHom_comp {D : Cat₂} {a b : D} {f f' g : a ⟶ b}
    (hf : f = f') (α : f' ⟶ g) :
    HEq (eqToHom hf ≫ α) α := by
  cases hf; simp

lemma heq_comp_eqToHom {D : Cat₂} {a b : D} {f g g' : a ⟶ b}
    (α : f ⟶ g) (hg : g = g') :
    HEq (α ≫ eqToHom hg) α := by
  cases hg; simp

lemma heq_eqToHom_comp_eqToHom {D : Cat₂} {a b : D} {f f' g g' : a ⟶ b}
    (hf : f = f') (α : f' ⟶ g') (hg : g' = g) :
    HEq (eqToHom hf ≫ α ≫ eqToHom hg) α := by
  cases hf; cases hg; simp

lemma heq_eqToHom_id {D : Cat₂} {a b : D} {f g : a ⟶ b} (h : f = g) :
    HEq (eqToHom h) (𝟙 f) := by
  cases h; simp

lemma heq_id_whiskerLeft {D : Cat₂} {a b : D} {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (𝟙 a ◁ α) α := by
  rw [id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_comp_eqToHom _ _ _

lemma heq_whiskerRight_id {D : Cat₂} {a b : D} {f g : a ⟶ b} (α : f ⟶ g) :
    HEq (α ▷ 𝟙 b) α := by
  rw [whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_comp_eqToHom _ _ _

lemma map₂_heq_of_heq {B C : Cat₂} (F : B ⟶ C) {a b : B} {f₁ f₂ g₁ g₂ : a ⟶ b}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α₁ : f₁ ⟶ g₁) (α₂ : f₂ ⟶ g₂)
    (h : HEq α₁ α₂) : HEq (F.map₂ α₁) (F.map₂ α₂) := by
  cases hf; cases hg; cases eq_of_heq h; rfl

def cast1 {D : Cat₂} {a a' b b' : D} (ha : a = a') (hb : b = b') (f : a ⟶ b) : a' ⟶ b' :=
  ha ▸ hb ▸ f

lemma cast1_heq {D : Cat₂} {a a' b b' : D} (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    HEq (cast1 ha hb f) f := by
  cases ha; cases hb; rfl

def cast2 {D : Cat₂} {a a' b b' : D} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') (α : f ⟶ g) : f' ⟶ g' := by
  cases ha; cases hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact α

lemma cast2_heq {D : Cat₂} {a a' b b' : D} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (hf : HEq f f') (hg : HEq g g') (α : f ⟶ g) :
    HEq (cast2 ha hb hf hg α) α := by
  cases ha; cases hb
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

lemma fun_eq_obj {B C : Cat₂} {F G : B ⟶ C} (h : F = G) (x : B) :
    F.obj x = G.obj x := by
  cases h; rfl

lemma fun_eq_map {B C : Cat₂} {F G : B ⟶ C} (h : F = G) {a b : B} (f : a ⟶ b) :
    HEq (F.map f) (G.map f) := by
  cases h; rfl

lemma fun_eq_map₂ {B C : Cat₂} {F G : B ⟶ C} (h : F = G)
    {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (F.map₂ η) (G.map₂ η) := by
  cases h; rfl

end HEqHelpers

section OrientalBasics

lemma oriental_hom₂_eq {n : ℕ} {i j : Oriental n} {S T : i ⟶ j} (η θ : S ⟶ T) :
    η = θ := by
  change PLift (T.val ⊆ S.val) at η θ
  cases η; cases θ; rfl

lemma orientalHom_le {n : ℕ} {i j : Oriental n} (S : i ⟶ j) :
    i.val.val ≤ j.val.val :=
  (S.mem_range j.val S.mem_right).1

lemma orientalHom_eq_id {n : ℕ} {i : Oriental n} (S : i ⟶ i) :
    S = 𝟙 i := by
  apply orientalHom_ext
  ext x
  simp only [show (𝟙 i : i ⟶ i).val = {i.val} from rfl, Finset.mem_singleton]
  constructor
  · intro hx
    have h := S.mem_range x hx
    exact le_antisymm h.2 h.1
  · rintro rfl
    exact S.mem_left

lemma orientalHom_eq_of_succ {n : ℕ} {i j : Oriental n}
    (hij : j.val.val = i.val.val + 1) (S T : i ⟶ j) : S = T := by
  apply orientalHom_ext
  ext x
  constructor <;> intro hx
  · have hr := S.mem_range x hx
    have hcases : x = i.val ∨ x = j.val := by
      have h1 : i.val.val ≤ x.val := hr.1
      have h2 : x.val ≤ j.val.val := hr.2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left; exact Fin.ext h.symm
      · right; exact Fin.ext (by omega)
    rcases hcases with rfl | rfl
    · exact T.mem_left
    · exact T.mem_right
  · have hr := T.mem_range x hx
    have hcases : x = i.val ∨ x = j.val := by
      have h1 : i.val.val ≤ x.val := hr.1
      have h2 : x.val ≤ j.val.val := hr.2
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · left; exact Fin.ext h.symm
      · right; exact Fin.ext (by omega)
    rcases hcases with rfl | rfl
    · exact S.mem_left
    · exact S.mem_right

lemma oriental_whiskerLeft_of_eq {n : ℕ} {C : Cat₂}
    (objF : Oriental n → C)
    (mapF : ∀ {i j : Oriental n}, (i ⟶ j) → (objF i ⟶ objF j))
    (map₂F : ∀ {i j : Oriental n} {S T : i ⟶ j}, (S ⟶ T) → (mapF S ⟶ mapF T))
    (hmap_comp : ∀ {i j k : Oriental n} (S : i ⟶ j) (T : j ⟶ k),
      mapF (S ≫ T) = mapF S ≫ mapF T)
    (hmap₂_id : ∀ {i j : Oriental n} (S : i ⟶ j), map₂F (𝟙 S) = 𝟙 (mapF S))
    {i j k : Oriental n} (S : i ⟶ j) {T₁ T₂ : j ⟶ k} (hT : T₁ = T₂) (η : T₁ ⟶ T₂) :
    map₂F (S ◁ η) = eqToHom (hmap_comp S T₁) ≫ mapF S ◁ map₂F η ≫ eqToHom (hmap_comp S T₂).symm := by
  subst hT
  have hη : η = 𝟙 T₁ := oriental_hom₂_eq η (𝟙 T₁)
  subst hη
  rw [whiskerLeft_id, hmap₂_id, hmap₂_id, whiskerLeft_id]
  simp

lemma oriental_whiskerRight_of_eq {n : ℕ} {C : Cat₂}
    (objF : Oriental n → C)
    (mapF : ∀ {i j : Oriental n}, (i ⟶ j) → (objF i ⟶ objF j))
    (map₂F : ∀ {i j : Oriental n} {S T : i ⟶ j}, (S ⟶ T) → (mapF S ⟶ mapF T))
    (hmap_comp : ∀ {i j k : Oriental n} (S : i ⟶ j) (T : j ⟶ k),
      mapF (S ≫ T) = mapF S ≫ mapF T)
    (hmap₂_id : ∀ {i j : Oriental n} (S : i ⟶ j), map₂F (𝟙 S) = 𝟙 (mapF S))
    {i j k : Oriental n} {S₁ S₂ : i ⟶ j} (hS : S₁ = S₂) (η : S₁ ⟶ S₂) (T : j ⟶ k) :
    map₂F (η ▷ T) = eqToHom (hmap_comp S₁ T) ≫ map₂F η ▷ mapF T ≫ eqToHom (hmap_comp S₂ T).symm := by
  subst hS
  have hη : η = 𝟙 S₁ := oriental_hom₂_eq η (𝟙 S₁)
  subst hη
  rw [id_whiskerRight, hmap₂_id, hmap₂_id, id_whiskerRight]
  simp

lemma oriental_whiskerLeft_of_id {n : ℕ} {C : Cat₂}
    (objF : Oriental n → C)
    (mapF : ∀ {i j : Oriental n}, (i ⟶ j) → (objF i ⟶ objF j))
    (map₂F : ∀ {i j : Oriental n} {S T : i ⟶ j}, (S ⟶ T) → (mapF S ⟶ mapF T))
    (hmap_id : ∀ i : Oriental n, mapF (𝟙 i) = 𝟙 (objF i))
    (hmap_comp : ∀ {i j k : Oriental n} (S : i ⟶ j) (T : j ⟶ k),
      mapF (S ≫ T) = mapF S ≫ mapF T)
    (hmap₂_id : ∀ {i j : Oriental n} (S : i ⟶ j), map₂F (𝟙 S) = 𝟙 (mapF S))
    (hmap₂_comp : ∀ {i j : Oriental n} {S T U : i ⟶ j} (η : S ⟶ T) (θ : T ⟶ U),
      map₂F (η ≫ θ) = map₂F η ≫ map₂F θ)
    {i j k : Oriental n} (hij : i = j) (S : i ⟶ j) {T₁ T₂ : j ⟶ k} (η : T₁ ⟶ T₂) :
    map₂F (S ◁ η) = eqToHom (hmap_comp S T₁) ≫ mapF S ◁ map₂F η ≫ eqToHom (hmap_comp S T₂).symm := by
  subst hij
  have hS : S = 𝟙 i := orientalHom_eq_id S
  subst hS
  have hmap₂_eqToHom : ∀ {a b : Oriental n} {U V : a ⟶ b} (h : U = V),
      map₂F (eqToHom h) = eqToHom (congrArg mapF h) := by
    intro a b U V h; subst h; simp [hmap₂_id]
  apply eq_of_heq
  refine (?_ : HEq (map₂F (𝟙 i ◁ η)) (map₂F η)).trans ?_
  · rw [id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, hmap₂_comp, hmap₂_eqToHom]
    exact heq_eqToHom_comp_eqToHom _ _ _
  · refine (?_ : HEq (mapF (𝟙 i) ◁ map₂F η) (map₂F η)).symm.trans
      (heq_eqToHom_comp_eqToHom _ _ _).symm
    have h1 : HEq (mapF (𝟙 i) ◁ map₂F η) (𝟙 (objF i) ◁ map₂F η) :=
      heq_whiskerLeft rfl rfl rfl (by rw [hmap_id]) HEq.rfl HEq.rfl HEq.rfl
    exact h1.trans (heq_id_whiskerLeft (map₂F η))

lemma oriental_whiskerRight_of_id {n : ℕ} {C : Cat₂}
    (objF : Oriental n → C)
    (mapF : ∀ {i j : Oriental n}, (i ⟶ j) → (objF i ⟶ objF j))
    (map₂F : ∀ {i j : Oriental n} {S T : i ⟶ j}, (S ⟶ T) → (mapF S ⟶ mapF T))
    (hmap_id : ∀ i : Oriental n, mapF (𝟙 i) = 𝟙 (objF i))
    (hmap_comp : ∀ {i j k : Oriental n} (S : i ⟶ j) (T : j ⟶ k),
      mapF (S ≫ T) = mapF S ≫ mapF T)
    (hmap₂_id : ∀ {i j : Oriental n} (S : i ⟶ j), map₂F (𝟙 S) = 𝟙 (mapF S))
    (hmap₂_comp : ∀ {i j : Oriental n} {S T U : i ⟶ j} (η : S ⟶ T) (θ : T ⟶ U),
      map₂F (η ≫ θ) = map₂F η ≫ map₂F θ)
    {i j k : Oriental n} (hjk : j = k) {S₁ S₂ : i ⟶ j} (η : S₁ ⟶ S₂) (T : j ⟶ k) :
    map₂F (η ▷ T) = eqToHom (hmap_comp S₁ T) ≫ map₂F η ▷ mapF T ≫ eqToHom (hmap_comp S₂ T).symm := by
  subst hjk
  have hT : T = 𝟙 j := orientalHom_eq_id T
  subst hT
  have hmap₂_eqToHom : ∀ {a b : Oriental n} {U V : a ⟶ b} (h : U = V),
      map₂F (eqToHom h) = eqToHom (congrArg mapF h) := by
    intro a b U V h; subst h; simp [hmap₂_id]
  apply eq_of_heq
  refine (?_ : HEq (map₂F (η ▷ 𝟙 j)) (map₂F η)).trans ?_
  · rw [whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, hmap₂_comp, hmap₂_eqToHom]
    exact heq_eqToHom_comp_eqToHom _ _ _
  · refine (?_ : HEq (map₂F η ▷ mapF (𝟙 j)) (map₂F η)).symm.trans
      (heq_eqToHom_comp_eqToHom _ _ _).symm
    have h1 : HEq (map₂F η ▷ mapF (𝟙 j)) (map₂F η ▷ 𝟙 (objF j)) :=
      heq_whiskerRight rfl rfl rfl HEq.rfl HEq.rfl (by rw [hmap_id]) HEq.rfl
    exact h1.trans (heq_whiskerRight_id (map₂F η))

/-- The `n`-th 2-truncated oriental as an object of `OrientalSubcat`. -/
def objO (n : ℕ) : OrientalSubcat :=
  ⟨oriental n, n, rfl⟩

lemma nat_app {C D : Cat₂}
    (η : refinedDuskinNerve.obj C ⟶ refinedDuskinNerve.obj D)
    {m n : ℕ} (φ : oriental m ⟶ oriental n) (X : oriental n ⟶ C) :
    η.app (op (objO m)) (φ ≫ X) = φ ≫ η.app (op (objO n)) X := by
  have h := congrArg (fun k => k X) (η.naturality (ObjectProperty.homMk φ : objO m ⟶ objO n).op)
  exact h

lemma nat_app_eq {C D : Cat₂}
    (η : refinedDuskinNerve.obj C ⟶ refinedDuskinNerve.obj D)
    {m n : ℕ} (φ : oriental m ⟶ oriental n) (X : oriental n ⟶ C) (Y : oriental m ⟶ C)
    (h : φ ≫ X = Y) :
    η.app (op (objO m)) Y = φ ≫ η.app (op (objO n)) X := by
  subst h
  exact nat_app η φ X

/-- Any order-preserving map `Fin (m + 1) →o Fin (n + 1)` induces a strict 2-functor
`oriental m ⟶ oriental n`. -/
def orientalMap {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    oriental m ⟶ oriental n :=
  StrictPseudofunctor.mk''
    { obj := fun i => ⟨φ i.val⟩
      map := fun {i j} S =>
        { val := S.val.image φ
          mem_left := Finset.mem_image_of_mem φ S.mem_left
          mem_right := Finset.mem_image_of_mem φ S.mem_right
          mem_range := fun y hy => by
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact ⟨φ.monotone (S.mem_range x hx).1, φ.monotone (S.mem_range x hx).2⟩ }
      map_id := fun i => by
        apply orientalHom_ext
        change Finset.image φ {i.val} = {φ i.val}
        exact Finset.image_singleton φ i.val
      map_comp := fun S T => by
        apply orientalHom_ext
        change Finset.image φ (S.val ∪ T.val) = Finset.image φ S.val ∪ Finset.image φ T.val
        exact Finset.image_union S.val T.val
      map₂ := fun η => ⟨Finset.image_subset_image η.down⟩
      map₂_id := fun _ => oriental_hom₂_eq _ _
      map₂_comp := fun _ _ => oriental_hom₂_eq _ _
      map₂_whisker_left := by intros; exact oriental_hom₂_eq _ _
      map₂_whisker_right := by intros; exact oriental_hom₂_eq _ _ }

/-- A 2-element 1-morphism `{i, j}` in `Oriental n` for `i ≤ j`. -/
def seg2 {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) :
    (⟨i⟩ : Oriental n) ⟶ ⟨j⟩ where
  val := {i, j}
  mem_left := by simp
  mem_right := by simp
  mem_range x hx := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, hij⟩
    · exact ⟨hij, le_rfl⟩

def e01 : (⟨0⟩ : Oriental 1) ⟶ ⟨1⟩ := seg2 (by decide)

def d01 : (⟨0⟩ : Oriental 2) ⟶ ⟨1⟩ := seg2 (by decide)
def d12 : (⟨1⟩ : Oriental 2) ⟶ ⟨2⟩ := seg2 (by decide)
def d02 : (⟨0⟩ : Oriental 2) ⟶ ⟨2⟩ := seg2 (by decide)

def cell2 : d01 ≫ d12 ⟶ d02 :=
  ⟨by
    intro x hx
    change x ∈ ({0, 2} : Finset (Fin 3)) at hx
    change x ∈ ({0, 1} : Finset (Fin 3)) ∪ {1, 2}
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp⟩

def t01 : (⟨0⟩ : Oriental 3) ⟶ ⟨1⟩ := seg2 (by decide)
def t12 : (⟨1⟩ : Oriental 3) ⟶ ⟨2⟩ := seg2 (by decide)
def t23 : (⟨2⟩ : Oriental 3) ⟶ ⟨3⟩ := seg2 (by decide)
def t02 : (⟨0⟩ : Oriental 3) ⟶ ⟨2⟩ := seg2 (by decide)
def t13 : (⟨1⟩ : Oriental 3) ⟶ ⟨3⟩ := seg2 (by decide)
def t03 : (⟨0⟩ : Oriental 3) ⟶ ⟨3⟩ := seg2 (by decide)

def face012 : t01 ≫ t12 ⟶ t02 :=
  ⟨by
    intro x hx
    change x ∈ ({0, 2} : Finset (Fin 4)) at hx
    change x ∈ ({0, 1} : Finset (Fin 4)) ∪ {1, 2}
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp⟩

def face123 : t12 ≫ t23 ⟶ t13 :=
  ⟨by
    intro x hx
    change x ∈ ({1, 3} : Finset (Fin 4)) at hx
    change x ∈ ({1, 2} : Finset (Fin 4)) ∪ {2, 3}
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp⟩

def face023 : t02 ≫ t23 ⟶ t03 :=
  ⟨by
    intro x hx
    change x ∈ ({0, 3} : Finset (Fin 4)) at hx
    change x ∈ ({0, 2} : Finset (Fin 4)) ∪ {2, 3}
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp⟩

def face013 : t01 ≫ t13 ⟶ t03 :=
  ⟨by
    intro x hx
    change x ∈ ({0, 3} : Finset (Fin 4)) at hx
    change x ∈ ({0, 1} : Finset (Fin 4)) ∪ {1, 3}
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hx ⊢
    rcases hx with rfl | rfl <;> simp⟩

lemma O3_diamond :
    (t01 ◁ face123) ≫ face013 =
      eqToHom (Bicategory.Strict.assoc t01 t12 t23).symm ≫ (face012 ▷ t23) ≫ face023 :=
  oriental_hom₂_eq _ _

end OrientalBasics

section Constructors

/-- The strict 2-functor `O₀ ⟶ C` picking out an object `x : C`. -/
def ofObj {C : Cat₂} (x : C) : oriental 0 ⟶ C :=
  StrictPseudofunctor.mk''
    { obj := fun _ => x
      map := fun _ => 𝟙 x
      map_id := fun _ => rfl
      map_comp := fun _ _ => (Bicategory.Strict.id_comp (𝟙 x)).symm
      map₂ := fun _ => 𝟙 (𝟙 x)
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => (Category.id_comp _).symm
      map₂_whisker_left := fun _ _ => by rw [whiskerLeft_id]; simp
      map₂_whisker_right := fun _ _ => by rw [id_whiskerRight]; simp }

private abbrev ofHomObj {C : Cat₂} (a b : C) (i : Oriental 1) : C :=
  match i.val with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def ofHomMap {C : Cat₂} {a b : C} (f : a ⟶ b) :
    ∀ {i j : Oriental 1}, (i ⟶ j) → (ofHomObj a b i ⟶ ofHomObj a b j)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 a
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 b
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => f
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)

private lemma ofHomMap_id {C : Cat₂} {a b : C} (f : a ⟶ b) (i : Oriental 1) :
    ofHomMap f (𝟙 i) = 𝟙 (ofHomObj a b i) := by
  rcases i with ⟨⟨i, hi⟩⟩
  interval_cases i <;> rfl

private lemma ofHomMap_comp {C : Cat₂} {a b : C} (f : a ⟶ b)
    {i j k : Oriental 1} (S : i ⟶ j) (T : j ⟶ k) :
    ofHomMap f (S ≫ T) = ofHomMap f S ≫ ofHomMap f T := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩; rcases k with ⟨⟨k, hk⟩⟩
  have hij : i ≤ j := orientalHom_le S
  have hjk : j ≤ k := orientalHom_le T
  interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
  · exact (Bicategory.Strict.id_comp _).symm
  · exact (Bicategory.Strict.id_comp _).symm
  · exact (Bicategory.Strict.comp_id _).symm
  · exact (Bicategory.Strict.id_comp _).symm

private lemma ofHomMap_eq {C : Cat₂} {a b : C} (f : a ⟶ b)
    {i j : Oriental 1} (S T : i ⟶ j) :
    ofHomMap f S = ofHomMap f T := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩
  have hij : i ≤ j := orientalHom_le S
  interval_cases i <;> interval_cases j <;> first | omega | rfl

/-- The strict 2-functor `O₁ ⟶ C` picking out a 1-morphism `f : a ⟶ b`. -/
def ofHom {C : Cat₂} {a b : C} (f : a ⟶ b) : oriental 1 ⟶ C :=
  StrictPseudofunctor.mk''
    { obj := ofHomObj a b
      map := ofHomMap f
      map_id := ofHomMap_id f
      map_comp := ofHomMap_comp f
      map₂ := fun {i j} {S T} _ => eqToHom (ofHomMap_eq f S T)
      map₂_id := fun _ => by simp
      map₂_comp := fun _ _ => by simp
      map₂_whisker_left := fun S {g g'} η => by simp [whiskerLeft_eqToHom, eqToHom_trans]
      map₂_whisker_right := fun η T => by simp [eqToHom_whiskerRight, eqToHom_trans] }

private lemma ofHom_map₂_heq_id {C : Cat₂} {a b : C} (f : a ⟶ b)
    {i j : Oriental 1} {S T : i ⟶ j} (θ : S ⟶ T) :
    HEq ((ofHom f).map₂ θ) (𝟙 ((ofHom f).map S)) :=
  heq_eqToHom_id (ofHomMap_eq f S T)

private abbrev ofTriObj {C : Cat₂} (a b c : C) (i : Oriental 2) : C :=
  match i.val with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def ofTriMap {C : Cat₂} {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) :
    ∀ {i j : Oriental 2}, (i ⟶ j) → (ofTriObj a b c i ⟶ ofTriObj a b c j)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 a
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 b
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, _ => 𝟙 c
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => f
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _ => g
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, S => if (1 : Fin 3) ∈ S.val then f ≫ g else h
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)

private def ofTriMap₂ {C : Cat₂} {a b c : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (α : f ≫ g ⟶ h) :
    ∀ {i j : Oriental 2} {S T : i ⟶ j}, (S ⟶ T) → (ofTriMap f g h S ⟶ ofTriMap f g h T)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _, _ => 𝟙 (𝟙 a)
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _ => 𝟙 (𝟙 b)
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _ => 𝟙 (𝟙 c)
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _ => 𝟙 f
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _ => 𝟙 g
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, S, T, η =>
    if hS : (1 : Fin 3) ∈ S.val then
      if hT : (1 : Fin 3) ∈ T.val then
        eqToHom (by dsimp [ofTriMap]; rw [if_pos hS, if_pos hT])
      else
        eqToHom (by dsimp [ofTriMap]; rw [if_pos hS]) ≫ α ≫
          eqToHom (by dsimp [ofTriMap]; rw [if_neg hT])
    else
      have hT : (1 : Fin 3) ∉ T.val := fun ht => hS (η.down ht)
      eqToHom (by dsimp [ofTriMap]; rw [if_neg hS, if_neg hT])
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)

private lemma ofTriMap_id {C : Cat₂} {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (i : Oriental 2) :
    ofTriMap f g h (𝟙 i) = 𝟙 (ofTriObj a b c i) := by
  rcases i with ⟨⟨i, hi⟩⟩
  interval_cases i <;> rfl

private lemma ofTriMap_comp {C : Cat₂} {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c)
    {i j k : Oriental 2} (S : i ⟶ j) (T : j ⟶ k) :
    ofTriMap f g h (S ≫ T) = ofTriMap f g h S ≫ ofTriMap f g h T := by
  have hij := orientalHom_le S
  have hjk := orientalHom_le T
  rcases Nat.eq_or_lt_of_le hij with h1 | h1
  · have hEq : i = j := oriental_ext (Fin.ext h1)
    subst hEq
    rw [orientalHom_eq_id S, Bicategory.Strict.id_comp, ofTriMap_id, Bicategory.Strict.id_comp]
  · rcases Nat.eq_or_lt_of_le hjk with h2 | h2
    · have hEq : j = k := oriental_ext (Fin.ext h2)
      subst hEq
      rw [orientalHom_eq_id T, Bicategory.Strict.comp_id, ofTriMap_id, Bicategory.Strict.comp_id]
    · rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩; rcases k with ⟨⟨k, hk⟩⟩
      change i < j at h1; change j < k at h2
      interval_cases i <;> interval_cases j <;> interval_cases k
      have h1m : (1 : Fin 3) ∈ (S ≫ T).val := Finset.mem_union_left T.val S.mem_right
      dsimp [ofTriMap]; rw [if_pos h1m]

private lemma ofTriMap₂_id {C : Cat₂} {a b c : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (α : f ≫ g ⟶ h)
    {i j : Oriental 2} (S : i ⟶ j) :
    ofTriMap₂ α (𝟙 S) = 𝟙 (ofTriMap f g h S) := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩
  have hij : i ≤ j := orientalHom_le S
  interval_cases i <;> interval_cases j <;> try omega
  · rfl
  · rfl
  · dsimp [ofTriMap₂]; split_ifs <;> simp
  · rfl
  · rfl
  · rfl

private lemma ofTriMap₂_comp {C : Cat₂} {a b c : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (α : f ≫ g ⟶ h)
    {i j : Oriental 2} {S T U : i ⟶ j} (η : S ⟶ T) (θ : T ⟶ U) :
    ofTriMap₂ α (η ≫ θ) = ofTriMap₂ α η ≫ ofTriMap₂ α θ := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩
  have hij : i ≤ j := orientalHom_le S
  interval_cases i <;> interval_cases j <;> try omega
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · dsimp [ofTriMap₂]
    by_cases hS : (1 : Fin 3) ∈ S.val <;>
    by_cases hT : (1 : Fin 3) ∈ T.val <;>
    by_cases hU : (1 : Fin 3) ∈ U.val
    · simp only [hS, hT, hU, dite_true]; exact (eqToHom_trans _ _).symm
    · simp only [hS, hT, hU, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_eqToHom_comp _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hT (θ.down hU))
    · simp only [hS, hT, hU, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_comp_eqToHom _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hS (η.down hT))
    · exact False.elim (hS (η.down hT))
    · exact False.elim (hS (η.down (θ.down hU)))
    · simp only [hS, hT, dite_false]; exact (eqToHom_trans _ _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

/-- The strict 2-functor `O₂ ⟶ C` determined by a triangle `α : f ≫ g ⟶ h`. -/
def ofTri {C : Cat₂} {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (α : f ≫ g ⟶ h) :
    oriental 2 ⟶ C :=
  StrictPseudofunctor.mk''
    { obj := ofTriObj a b c
      map := ofTriMap f g h
      map_id := ofTriMap_id f g h
      map_comp := ofTriMap_comp f g h
      map₂ := ofTriMap₂ α
      map₂_id := ofTriMap₂_id α
      map₂_comp := ofTriMap₂_comp α
      map₂_whisker_left := fun {i j k} S {T₁ T₂} η => by
        have hij := orientalHom_le S
        have hjk := orientalHom_le T₁
        rcases Nat.eq_or_lt_of_le hij with h1 | h1
        · exact oriental_whiskerLeft_of_id _ _ _ (ofTriMap_id f g h) (ofTriMap_comp f g h)
            (ofTriMap₂_id α) (ofTriMap₂_comp α) (oriental_ext (Fin.ext h1)) S η
        · rcases Nat.eq_or_lt_of_le hjk with h2 | h2
          · have hT : T₁ = T₂ := by
              have hjk' : j = k := oriental_ext (Fin.ext h2)
              subst hjk'
              rw [orientalHom_eq_id T₁, orientalHom_eq_id T₂]
            exact oriental_whiskerLeft_of_eq _ _ _ (ofTriMap_comp f g h) (ofTriMap₂_id α) S hT η
          · have hsucc : k.val.val = j.val.val + 1 := by
              have := k.val.isLt; omega
            exact oriental_whiskerLeft_of_eq _ _ _ (ofTriMap_comp f g h) (ofTriMap₂_id α) S
              (orientalHom_eq_of_succ hsucc T₁ T₂) η
      map₂_whisker_right := fun {i j k} {S₁ S₂} η T => by
        have hij := orientalHom_le S₁
        have hjk := orientalHom_le T
        rcases Nat.eq_or_lt_of_le hjk with h2 | h2
        · exact oriental_whiskerRight_of_id _ _ _ (ofTriMap_id f g h) (ofTriMap_comp f g h)
            (ofTriMap₂_id α) (ofTriMap₂_comp α) (oriental_ext (Fin.ext h2)) η T
        · rcases Nat.eq_or_lt_of_le hij with h1 | h1
          · have hS : S₁ = S₂ := by
              have hij' : i = j := oriental_ext (Fin.ext h1)
              subst hij'
              rw [orientalHom_eq_id S₁, orientalHom_eq_id S₂]
            exact oriental_whiskerRight_of_eq _ _ _ (ofTriMap_comp f g h) (ofTriMap₂_id α) hS η T
          · have hsucc : j.val.val = i.val.val + 1 := by
              have := k.val.isLt; omega
            exact oriental_whiskerRight_of_eq _ _ _ (ofTriMap_comp f g h) (ofTriMap₂_id α)
              (orientalHom_eq_of_succ hsucc S₁ S₂) η T }

/-- Data of a commuting 3-simplex (tetrahedron) in a strict 2-category `C`. -/
structure TetData (C : Cat₂) where
  a : C
  b : C
  c : C
  d : C
  f01 : a ⟶ b
  f12 : b ⟶ c
  f23 : c ⟶ d
  f02 : a ⟶ c
  f13 : b ⟶ d
  f03 : a ⟶ d
  α012 : f01 ≫ f12 ⟶ f02
  α123 : f12 ≫ f23 ⟶ f13
  α023 : f02 ≫ f23 ⟶ f03
  α013 : f01 ≫ f13 ⟶ f03
  coh : (f01 ◁ α123) ≫ α013 =
    eqToHom (Bicategory.Strict.assoc f01 f12 f23).symm ≫ (α012 ▷ f23) ≫ α023

private abbrev ofTetObj {C : Cat₂} (T : TetData C) (i : Oriental 3) : C :=
  match i.val with
  | ⟨0, _⟩ => T.a
  | ⟨1, _⟩ => T.b
  | ⟨2, _⟩ => T.c
  | ⟨3, _⟩ => T.d

private abbrev ofTetMap03 {C : Cat₂} (T : TetData C) (b1 b2 : Bool) : T.a ⟶ T.d :=
  match b1, b2 with
  | true, true => T.f01 ≫ (T.f12 ≫ T.f23)
  | true, false => T.f01 ≫ T.f13
  | false, true => T.f02 ≫ T.f23
  | false, false => T.f03

private def ofTetMap {C : Cat₂} (T : TetData C) :
    ∀ {i j : Oriental 3}, (i ⟶ j) → (ofTetObj T i ⟶ ofTetObj T j)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => 𝟙 T.a
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _ => 𝟙 T.b
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, _ => 𝟙 T.c
  | ⟨⟨3, _⟩⟩, ⟨⟨3, _⟩⟩, _ => 𝟙 T.d
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _ => T.f01
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _ => T.f12
  | ⟨⟨2, _⟩⟩, ⟨⟨3, _⟩⟩, _ => T.f23
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, S => if (1 : Fin 4) ∈ S.val then T.f01 ≫ T.f12 else T.f02
  | ⟨⟨1, _⟩⟩, ⟨⟨3, _⟩⟩, S => if (2 : Fin 4) ∈ S.val then T.f12 ≫ T.f23 else T.f13
  | ⟨⟨0, _⟩⟩, ⟨⟨3, _⟩⟩, S => ofTetMap03 T (decide ((1 : Fin 4) ∈ S.val)) (decide ((2 : Fin 4) ∈ S.val))
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨0, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨1, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨2, _⟩⟩, S => False.elim (by have := orientalHom_le S; dsimp at this; omega)

private def ofTetMap₂03 {C : Cat₂} (T : TetData C) :
    ∀ (b1 b2 c1 c2 : Bool), (c1 = true → b1 = true) → (c2 = true → b2 = true) →
      (ofTetMap03 T b1 b2 ⟶ ofTetMap03 T c1 c2)
  | true, true, true, true, _, _ => 𝟙 _
  | true, false, true, false, _, _ => 𝟙 _
  | false, true, false, true, _, _ => 𝟙 _
  | false, false, false, false, _, _ => 𝟙 _
  | true, true, true, false, _, _ => T.f01 ◁ T.α123
  | true, true, false, true, _, _ =>
    eqToHom (Bicategory.Strict.assoc T.f01 T.f12 T.f23).symm ≫ (T.α012 ▷ T.f23)
  | true, false, false, false, _, _ => T.α013
  | false, true, false, false, _, _ => T.α023
  | true, true, false, false, _, _ => (T.f01 ◁ T.α123) ≫ T.α013
  | false, _, true, _, h1, _ => False.elim (Bool.false_ne_true (h1 rfl))
  | _, false, _, true, _, h2 => False.elim (Bool.false_ne_true (h2 rfl))

private lemma ofTetMap₂03_id {C : Cat₂} (T : TetData C) (b1 b2 : Bool)
    (h1 : b1 = true → b1 = true) (h2 : b2 = true → b2 = true) :
    ofTetMap₂03 T b1 b2 b1 b2 h1 h2 = 𝟙 (ofTetMap03 T b1 b2) := by
  cases b1 <;> cases b2 <;> rfl

private lemma ofTetMap₂03_comp {C : Cat₂} (T : TetData C)
    (b1 b2 c1 c2 d1 d2 : Bool)
    (hbc1 : c1 = true → b1 = true) (hbc2 : c2 = true → b2 = true)
    (hcd1 : d1 = true → c1 = true) (hcd2 : d2 = true → c2 = true) :
    ofTetMap₂03 T b1 b2 d1 d2 (fun h => hbc1 (hcd1 h)) (fun h => hbc2 (hcd2 h)) =
      ofTetMap₂03 T b1 b2 c1 c2 hbc1 hbc2 ≫ ofTetMap₂03 T c1 c2 d1 d2 hcd1 hcd2 := by
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
    try (exfalso; first | exact Bool.false_ne_true (hbc1 rfl) | exact Bool.false_ne_true (hbc2 rfl) |
      exact Bool.false_ne_true (hcd1 rfl) | exact Bool.false_ne_true (hcd2 rfl))
  all_goals
    dsimp [ofTetMap₂03]
    try simp only [Category.id_comp, Category.comp_id]
    try rfl
  · rw [Category.assoc]
    exact T.coh

private def ofTetMap₂ {C : Cat₂} (T : TetData C) :
    ∀ {i j : Oriental 3} {S U : i ⟶ j}, (S ⟶ U) → (ofTetMap T S ⟶ ofTetMap T U)
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _, _, _ => 𝟙 (𝟙 T.a)
  | ⟨⟨1, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _ => 𝟙 (𝟙 T.b)
  | ⟨⟨2, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _ => 𝟙 (𝟙 T.c)
  | ⟨⟨3, _⟩⟩, ⟨⟨3, _⟩⟩, _, _, _ => 𝟙 (𝟙 T.d)
  | ⟨⟨0, _⟩⟩, ⟨⟨1, _⟩⟩, _, _, _ => 𝟙 T.f01
  | ⟨⟨1, _⟩⟩, ⟨⟨2, _⟩⟩, _, _, _ => 𝟙 T.f12
  | ⟨⟨2, _⟩⟩, ⟨⟨3, _⟩⟩, _, _, _ => 𝟙 T.f23
  | ⟨⟨0, _⟩⟩, ⟨⟨2, _⟩⟩, S, U, η =>
    if hS : (1 : Fin 4) ∈ S.val then
      if hU : (1 : Fin 4) ∈ U.val then
        eqToHom (by dsimp [ofTetMap]; rw [if_pos hS, if_pos hU])
      else
        eqToHom (by dsimp [ofTetMap]; rw [if_pos hS]) ≫ T.α012 ≫
          eqToHom (by dsimp [ofTetMap]; rw [if_neg hU])
    else
      have hU : (1 : Fin 4) ∉ U.val := fun hu => hS (η.down hu)
      eqToHom (by dsimp [ofTetMap]; rw [if_neg hS, if_neg hU])
  | ⟨⟨1, _⟩⟩, ⟨⟨3, _⟩⟩, S, U, η =>
    if hS : (2 : Fin 4) ∈ S.val then
      if hU : (2 : Fin 4) ∈ U.val then
        eqToHom (by dsimp [ofTetMap]; rw [if_pos hS, if_pos hU])
      else
        eqToHom (by dsimp [ofTetMap]; rw [if_pos hS]) ≫ T.α123 ≫
          eqToHom (by dsimp [ofTetMap]; rw [if_neg hU])
    else
      have hU : (2 : Fin 4) ∉ U.val := fun hu => hS (η.down hu)
      eqToHom (by dsimp [ofTetMap]; rw [if_neg hS, if_neg hU])
  | ⟨⟨0, _⟩⟩, ⟨⟨3, _⟩⟩, S, U, η =>
    ofTetMap₂03 T
      (decide ((1 : Fin 4) ∈ S.val)) (decide ((2 : Fin 4) ∈ S.val))
      (decide ((1 : Fin 4) ∈ U.val)) (decide ((2 : Fin 4) ∈ U.val))
      (fun h => decide_eq_true (η.down (of_decide_eq_true h)))
      (fun h => decide_eq_true (η.down (of_decide_eq_true h)))
  | ⟨⟨1, _⟩⟩, ⟨⟨0, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨0, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨2, _⟩⟩, ⟨⟨1, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨0, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨1, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)
  | ⟨⟨3, _⟩⟩, ⟨⟨2, _⟩⟩, S, _, _ => False.elim (by have := orientalHom_le S; dsimp at this; omega)

private lemma ofTetMap_id {C : Cat₂} (T : TetData C) (i : Oriental 3) :
    ofTetMap T (𝟙 i) = 𝟙 (ofTetObj T i) := by
  rcases i with ⟨⟨i, hi⟩⟩
  interval_cases i <;> rfl

private lemma ofTetMap_comp {C : Cat₂} (T : TetData C)
    {i j k : Oriental 3} (S : i ⟶ j) (U : j ⟶ k) :
    ofTetMap T (S ≫ U) = ofTetMap T S ≫ ofTetMap T U := by
  have hij := orientalHom_le S
  have hjk := orientalHom_le U
  rcases Nat.eq_or_lt_of_le hij with h1 | h1
  · have hEq : i = j := oriental_ext (Fin.ext h1)
    subst hEq
    rw [orientalHom_eq_id S, Bicategory.Strict.id_comp, ofTetMap_id, Bicategory.Strict.id_comp]
  · rcases Nat.eq_or_lt_of_le hjk with h2 | h2
    · have hEq : j = k := oriental_ext (Fin.ext h2)
      subst hEq
      rw [orientalHom_eq_id U, Bicategory.Strict.comp_id, ofTetMap_id, Bicategory.Strict.comp_id]
    · rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩; rcases k with ⟨⟨k, hk⟩⟩
      change i < j at h1; change j < k at h2
      interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
      · have hmem : (1 : Fin 4) ∈ (S ≫ U).val := Finset.mem_union_left U.val S.mem_right
        dsimp [ofTetMap]; rw [if_pos hmem]
      · have h1mem : (1 : Fin 4) ∈ (S ≫ U).val := Finset.mem_union_left U.val S.mem_right
        have hS2 : (2 : Fin 4) ∉ S.val := by
          intro h2m
          have hle : (2 : ℕ) ≤ 1 := (S.mem_range 2 h2m).2
          omega
        have h2iff : ((2 : Fin 4) ∈ (S ≫ U).val) ↔ (2 : Fin 4) ∈ U.val := by
          change (2 : Fin 4) ∈ S.val ∪ U.val ↔ _; simp [hS2]
        dsimp [ofTetMap]
        by_cases hU2 : (2 : Fin 4) ∈ U.val
        · rw [if_pos hU2, decide_eq_true h1mem, decide_eq_true (h2iff.mpr hU2)]
        · rw [if_neg hU2, decide_eq_true h1mem, decide_eq_false (mt h2iff.mp hU2)]
      · have h2mem : (2 : Fin 4) ∈ (S ≫ U).val := Finset.mem_union_left U.val S.mem_right
        have hU1 : (1 : Fin 4) ∉ U.val := by
          intro h1m
          have hle : (2 : ℕ) ≤ 1 := (U.mem_range 1 h1m).1
          omega
        have h1iff : ((1 : Fin 4) ∈ (S ≫ U).val) ↔ (1 : Fin 4) ∈ S.val := by
          change (1 : Fin 4) ∈ S.val ∪ U.val ↔ _; simp [hU1]
        dsimp [ofTetMap]
        by_cases hS1 : (1 : Fin 4) ∈ S.val
        · rw [if_pos hS1, decide_eq_true (h1iff.mpr hS1), decide_eq_true h2mem]
          exact (Bicategory.Strict.assoc T.f01 T.f12 T.f23).symm
        · rw [if_neg hS1, decide_eq_false (mt h1iff.mp hS1), decide_eq_true h2mem]
      · have hmem : (2 : Fin 4) ∈ (S ≫ U).val := Finset.mem_union_left U.val S.mem_right
        dsimp [ofTetMap]; rw [if_pos hmem]

private lemma ofTetMap₂_id {C : Cat₂} (T : TetData C)
    {i j : Oriental 3} (S : i ⟶ j) :
    ofTetMap₂ T (𝟙 S) = 𝟙 (ofTetMap T S) := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩
  have hij : i ≤ j := orientalHom_le S
  interval_cases i <;> interval_cases j <;> try omega
  · rfl
  · rfl
  · dsimp [ofTetMap₂]; split_ifs <;> simp
  · exact ofTetMap₂03_id T _ _ _ _
  · rfl
  · rfl
  · dsimp [ofTetMap₂]; split_ifs <;> simp
  · rfl
  · rfl
  · rfl

private lemma ofTetMap₂_comp {C : Cat₂} (T : TetData C)
    {i j : Oriental 3} {S U V : i ⟶ j} (η : S ⟶ U) (θ : U ⟶ V) :
    ofTetMap₂ T (η ≫ θ) = ofTetMap₂ T η ≫ ofTetMap₂ T θ := by
  rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩
  have hij : i ≤ j := orientalHom_le S
  interval_cases i <;> interval_cases j <;> try omega
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · dsimp [ofTetMap₂]
    by_cases hS : (1 : Fin 4) ∈ S.val <;>
    by_cases hU : (1 : Fin 4) ∈ U.val <;>
    by_cases hV : (1 : Fin 4) ∈ V.val
    · simp only [hS, hU, hV, dite_true]; exact (eqToHom_trans _ _).symm
    · simp only [hS, hU, hV, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_eqToHom_comp _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hU (θ.down hV))
    · simp only [hS, hU, hV, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_comp_eqToHom _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hS (η.down hU))
    · exact False.elim (hS (η.down hU))
    · exact False.elim (hS (η.down (θ.down hV)))
    · simp only [hS, hU, dite_false]; exact (eqToHom_trans _ _).symm
  · exact ofTetMap₂03_comp T _ _ _ _ _ _ _ _ _ _
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · dsimp [ofTetMap₂]
    by_cases hS : (2 : Fin 4) ∈ S.val <;>
    by_cases hU : (2 : Fin 4) ∈ U.val <;>
    by_cases hV : (2 : Fin 4) ∈ V.val
    · simp only [hS, hU, hV, dite_true]; exact (eqToHom_trans _ _).symm
    · simp only [hS, hU, hV, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_eqToHom_comp _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hU (θ.down hV))
    · simp only [hS, hU, hV, dite_true, dite_false]
      apply eq_of_heq
      exact (heq_eqToHom_comp_eqToHom _ _ _).trans
        ((heq_comp_eqToHom _ _).trans (heq_eqToHom_comp_eqToHom _ _ _)).symm
    · exact False.elim (hS (η.down hU))
    · exact False.elim (hS (η.down hU))
    · exact False.elim (hS (η.down (θ.down hV)))
    · simp only [hS, hU, dite_false]; exact (eqToHom_trans _ _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm

private lemma ofTetMap₂03_eval {C : Cat₂} (T : TetData C)
    {b1 b2 c1 c2 b1' b2' c1' c2' : Bool}
    (hb1 : b1 = b1') (hb2 : b2 = b2') (hc1 : c1 = c1') (hc2 : c2 = c2')
    (h1 : c1 = true → b1 = true) (h2 : c2 = true → b2 = true)
    (h1' : c1' = true → b1' = true) (h2' : c2' = true → b2' = true) :
    HEq (ofTetMap₂03 T b1 b2 c1 c2 h1 h2) (ofTetMap₂03 T b1' b2' c1' c2' h1' h2') := by
  subst hb1; subst hb2; subst hc1; subst hc2; rfl

/-- The strict 2-functor `O₃ ⟶ C` induced by a commuting tetrahedron `T : TetData C`. -/
def ofTet {C : Cat₂} (T : TetData C) : oriental 3 ⟶ C :=
  StrictPseudofunctor.mk''
    { obj := ofTetObj T
      map := ofTetMap T
      map_id := ofTetMap_id T
      map_comp := ofTetMap_comp T
      map₂ := ofTetMap₂ T
      map₂_id := ofTetMap₂_id T
      map₂_comp := ofTetMap₂_comp T
      map₂_whisker_left := fun {i j k} S {U₁ U₂} η => by
        have hij := orientalHom_le S
        have hjk := orientalHom_le U₁
        rcases Nat.eq_or_lt_of_le hij with h1 | h1
        · exact oriental_whiskerLeft_of_id _ _ _ (ofTetMap_id T) (ofTetMap_comp T)
            (ofTetMap₂_id T) (ofTetMap₂_comp T) (oriental_ext (Fin.ext h1)) S η
        · rcases Nat.eq_or_lt_of_le hjk with h2 | h2
          · have hU : U₁ = U₂ := by
              have hEq : j = k := oriental_ext (Fin.ext h2)
              subst hEq
              rw [orientalHom_eq_id U₁, orientalHom_eq_id U₂]
            exact oriental_whiskerLeft_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T) S hU η
          · rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩; rcases k with ⟨⟨k, hk⟩⟩
            change i < j at h1; change j < k at h2
            interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
            · exact oriental_whiskerLeft_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T) S
                (orientalHom_eq_of_succ rfl U₁ U₂) η
            · -- (0, 1, 3): nontrivial left whiskering
              have h1a : (1 : Fin 4) ∈ (S ≫ U₁).val := Finset.mem_union_left U₁.val S.mem_right
              have h1b : (1 : Fin 4) ∈ (S ≫ U₂).val := Finset.mem_union_left U₂.val S.mem_right
              have hS2 : (2 : Fin 4) ∉ S.val := by
                intro h2m; have hle : (2 : ℕ) ≤ 1 := (S.mem_range 2 h2m).2; omega
              have h2a : ((2 : Fin 4) ∈ (S ≫ U₁).val) ↔ (2 : Fin 4) ∈ U₁.val := by
                change (2 : Fin 4) ∈ S.val ∪ U₁.val ↔ _; simp [hS2]
              have h2b : ((2 : Fin 4) ∈ (S ≫ U₂).val) ↔ (2 : Fin 4) ∈ U₂.val := by
                change (2 : Fin 4) ∈ S.val ∪ U₂.val ↔ _; simp [hS2]
              apply eq_of_heq
              refine (?_ : HEq (ofTetMap₂ T (S ◁ η)) (ofTetMap T S ◁ ofTetMap₂ T η)).trans
                (heq_eqToHom_comp_eqToHom _ _ _).symm
              change HEq (ofTetMap₂03 T _ _ _ _ _ _) (T.f01 ◁ ofTetMap₂ T η)
              by_cases hu1 : (2 : Fin 4) ∈ U₁.val <;> by_cases hu2 : (2 : Fin 4) ∈ U₂.val
              · refine (ofTetMap₂03_eval T (decide_eq_true h1a) (decide_eq_true (h2a.mpr hu1))
                    (decide_eq_true h1b) (decide_eq_true (h2b.mpr hu2)) _ _ (fun _ => rfl) (fun _ => rfl)).trans ?_
                have hR : HEq (T.f01 ◁ ofTetMap₂ T η) (𝟙 (T.f01 ≫ (T.f12 ≫ T.f23))) := by
                  dsimp [ofTetMap₂]
                  simp only [hu1, hu2, dite_true, whiskerLeft_eqToHom]
                  exact (heq_eqToHom_id _).trans (heq_id₂ rfl rfl (by dsimp [ofTetMap]; rw [if_pos hu1]))
                exact hR.symm
              · refine (ofTetMap₂03_eval T (decide_eq_true h1a) (decide_eq_true (h2a.mpr hu1))
                    (decide_eq_true h1b) (decide_eq_false (mt h2b.mp hu2)) _ _
                    (fun _ => rfl) (fun h => False.elim (Bool.false_ne_true h))).trans ?_
                have hR : HEq (T.f01 ◁ ofTetMap₂ T η) (T.f01 ◁ T.α123) := by
                  dsimp [ofTetMap₂]
                  simp only [hu1, hu2, dite_true, dite_false]
                  exact heq_whiskerLeft rfl rfl rfl HEq.rfl
                    (by dsimp [ofTetMap]; rw [if_pos hu1])
                    (by dsimp [ofTetMap]; rw [if_neg hu2])
                    (heq_eqToHom_comp_eqToHom _ _ _)
                exact hR.symm
              · exact False.elim (hu1 (η.down hu2))
              · refine (ofTetMap₂03_eval T (decide_eq_true h1a) (decide_eq_false (mt h2a.mp hu1))
                    (decide_eq_true h1b) (decide_eq_false (mt h2b.mp hu2)) _ _
                    (fun _ => rfl) (fun h => h)).trans ?_
                have hR : HEq (T.f01 ◁ ofTetMap₂ T η) (𝟙 (T.f01 ≫ T.f13)) := by
                  dsimp [ofTetMap₂]
                  simp only [hu1, hu2, dite_false, whiskerLeft_eqToHom]
                  exact (heq_eqToHom_id _).trans (heq_id₂ rfl rfl (by dsimp [ofTetMap]; rw [if_neg hu1]))
                exact hR.symm
            · exact oriental_whiskerLeft_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T) S
                (orientalHom_eq_of_succ rfl U₁ U₂) η
            · exact oriental_whiskerLeft_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T) S
                (orientalHom_eq_of_succ rfl U₁ U₂) η
      map₂_whisker_right := fun {i j k} {S₁ S₂} η U => by
        have hij := orientalHom_le S₁
        have hjk := orientalHom_le U
        rcases Nat.eq_or_lt_of_le hjk with h2 | h2
        · exact oriental_whiskerRight_of_id _ _ _ (ofTetMap_id T) (ofTetMap_comp T)
            (ofTetMap₂_id T) (ofTetMap₂_comp T) (oriental_ext (Fin.ext h2)) η U
        · rcases Nat.eq_or_lt_of_le hij with h1 | h1
          · have hS : S₁ = S₂ := by
              have hEq : i = j := oriental_ext (Fin.ext h1)
              subst hEq
              rw [orientalHom_eq_id S₁, orientalHom_eq_id S₂]
            exact oriental_whiskerRight_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T) hS η U
          · rcases i with ⟨⟨i, hi⟩⟩; rcases j with ⟨⟨j, hj⟩⟩; rcases k with ⟨⟨k, hk⟩⟩
            change i < j at h1; change j < k at h2
            interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
            · exact oriental_whiskerRight_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T)
                (orientalHom_eq_of_succ rfl S₁ S₂) η U
            · exact oriental_whiskerRight_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T)
                (orientalHom_eq_of_succ rfl S₁ S₂) η U
            · -- (0, 2, 3): nontrivial right whiskering
              have h2a : (2 : Fin 4) ∈ (S₁ ≫ U).val := Finset.mem_union_left U.val S₁.mem_right
              have h2b : (2 : Fin 4) ∈ (S₂ ≫ U).val := Finset.mem_union_left U.val S₂.mem_right
              have hU1 : (1 : Fin 4) ∉ U.val := by
                intro h1m; have hle : (2 : ℕ) ≤ 1 := (U.mem_range 1 h1m).1; omega
              have h1a : ((1 : Fin 4) ∈ (S₁ ≫ U).val) ↔ (1 : Fin 4) ∈ S₁.val := by
                change (1 : Fin 4) ∈ S₁.val ∪ U.val ↔ _; simp [hU1]
              have h1b : ((1 : Fin 4) ∈ (S₂ ≫ U).val) ↔ (1 : Fin 4) ∈ S₂.val := by
                change (1 : Fin 4) ∈ S₂.val ∪ U.val ↔ _; simp [hU1]
              apply eq_of_heq
              refine (?_ : HEq (ofTetMap₂ T (η ▷ U)) (ofTetMap₂ T η ▷ ofTetMap T U)).trans
                (heq_eqToHom_comp_eqToHom _ _ _).symm
              change HEq (ofTetMap₂03 T _ _ _ _ _ _) (ofTetMap₂ T η ▷ T.f23)
              by_cases hs1 : (1 : Fin 4) ∈ S₁.val <;> by_cases hs2 : (1 : Fin 4) ∈ S₂.val
              · refine (ofTetMap₂03_eval T (decide_eq_true (h1a.mpr hs1)) (decide_eq_true h2a)
                    (decide_eq_true (h1b.mpr hs2)) (decide_eq_true h2b) _ _
                    (fun _ => rfl) (fun _ => rfl)).trans ?_
                have hR : HEq (ofTetMap₂ T η ▷ T.f23) (𝟙 (T.f01 ≫ (T.f12 ≫ T.f23))) := by
                  dsimp [ofTetMap₂]
                  simp only [hs1, hs2, dite_true, eqToHom_whiskerRight]
                  exact (heq_eqToHom_id _).trans
                    (heq_id₂ rfl rfl (by dsimp [ofTetMap]; rw [if_pos hs1, Bicategory.Strict.assoc]))
                exact hR.symm
              · refine (ofTetMap₂03_eval T (decide_eq_true (h1a.mpr hs1)) (decide_eq_true h2a)
                    (decide_eq_false (mt h1b.mp hs2)) (decide_eq_true h2b) _ _
                    (fun h => False.elim (Bool.false_ne_true h)) (fun _ => rfl)).trans ?_
                have hL2 : HEq (ofTetMap₂03 T true true false true
                    (fun h => False.elim (Bool.false_ne_true h)) (fun _ => rfl)) (T.α012 ▷ T.f23) :=
                  heq_eqToHom_comp _ _
                have hR : HEq (ofTetMap₂ T η ▷ T.f23) (T.α012 ▷ T.f23) := by
                  dsimp [ofTetMap₂]
                  simp only [hs1, hs2, dite_true, dite_false]
                  exact heq_whiskerRight rfl rfl rfl
                    (by dsimp [ofTetMap]; rw [if_pos hs1])
                    (by dsimp [ofTetMap]; rw [if_neg hs2])
                    HEq.rfl (heq_eqToHom_comp_eqToHom _ _ _)
                exact hL2.trans hR.symm
              · exact False.elim (hs1 (η.down hs2))
              · refine (ofTetMap₂03_eval T (decide_eq_false (mt h1a.mp hs1)) (decide_eq_true h2a)
                    (decide_eq_false (mt h1b.mp hs2)) (decide_eq_true h2b) _ _
                    (fun h => h) (fun _ => rfl)).trans ?_
                have hR : HEq (ofTetMap₂ T η ▷ T.f23) (𝟙 (T.f02 ≫ T.f23)) := by
                  dsimp [ofTetMap₂]
                  simp only [hs1, hs2, dite_false, eqToHom_whiskerRight]
                  exact (heq_eqToHom_id _).trans (heq_id₂ rfl rfl (by dsimp [ofTetMap]; rw [if_neg hs1]))
                exact hR.symm
            · exact oriental_whiskerRight_of_eq _ _ _ (ofTetMap_comp T) (ofTetMap₂_id T)
                (orientalHom_eq_of_succ rfl S₁ S₂) η U }

end Constructors

section Fullness

variable {C D : Cat₂} (η : refinedDuskinNerve.obj C ⟶ refinedDuskinNerve.obj D)

/-- Action on objects extracted from `η` at `O₀`. -/
def F0 (x : C) : D :=
  (η.app (op (objO 0)) (ofObj x)).obj ⟨0⟩

lemma ofObj_comp_eq {n : ℕ} (X : oriental n ⟶ C) (i : Oriental n) :
    ofObj i ≫ X = ofObj (X.obj i) := by
  apply strictPseudofunctor_ext
  · funext ⟨⟨k, hk⟩⟩; interval_cases k; rfl
  · intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ S
    interval_cases a; interval_cases b
    change HEq (X.map (𝟙 i)) (𝟙 (X.obj i))
    rw [X.map_id]
  · intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ S T θ
    interval_cases a; interval_cases b
    change HEq (X.map₂ (𝟙 (𝟙 i))) (𝟙 (𝟙 (X.obj i)))
    rw [X.map₂_id]
    exact heq_id₂ rfl rfl (by rw [X.map_id])

lemma nat_obj {n : ℕ} (X : oriental n ⟶ C) (i : Oriental n) :
    (η.app (op (objO n)) X).obj i = F0 η (X.obj i) := by
  have hnat := nat_app_eq η (ofObj i) X (ofObj (X.obj i)) (ofObj_comp_eq X i)
  exact (fun_eq_obj hnat ⟨0⟩).symm

/-- Action on 1-morphisms extracted from `η` at `O₁`. -/
def F1 {a b : C} (f : a ⟶ b) : F0 η a ⟶ F0 η b :=
  cast1 (nat_obj η (ofHom f) ⟨0⟩) (nat_obj η (ofHom f) ⟨1⟩)
    ((η.app (op (objO 1)) (ofHom f)).map e01)

lemma F1_heq {a b : C} (f : a ⟶ b) :
    HEq (F1 η f) ((η.app (op (objO 1)) (ofHom f)).map e01) :=
  cast1_heq _ _ _

lemma ofHom_comp_eq {n : ℕ} (X : oriental n ⟶ C) {i j : Oriental n} (S : i ⟶ j) :
    ofHom S ≫ X = ofHom (X.map S) := by
  have hobj : (ofHom S ≫ X).obj = (ofHom (X.map S)).obj := by
    funext ⟨⟨k, hk⟩⟩; interval_cases k <;> rfl
  have hmap : ∀ {a b : Oriental 1} (U : a ⟶ b),
      HEq ((ofHom S ≫ X).map U) ((ofHom (X.map S)).map U) := by
    intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ U
    have hab : a ≤ b := orientalHom_le U
    interval_cases a <;> interval_cases b <;> try omega
    · change HEq (X.map (𝟙 i)) (𝟙 (X.obj i)); rw [X.map_id]
    · rfl
    · change HEq (X.map (𝟙 j)) (𝟙 (X.obj j)); rw [X.map_id]
  apply strictPseudofunctor_ext hobj hmap
  intro a b U V θ
  have hL : HEq ((ofHom S ≫ X).map₂ θ) (𝟙 ((ofHom S ≫ X).map U)) := by
    change HEq (X.map₂ ((ofHom S).map₂ θ)) (𝟙 (X.map ((ofHom S).map U)))
    have h1 := map₂_heq_of_heq X rfl (ofHomMap_eq (C := oriental n) S U V).symm
      ((ofHom (C := oriental n) S).map₂ θ) (𝟙 ((ofHom (C := oriental n) S).map U))
      (ofHom_map₂_heq_id (C := oriental n) S θ)
    exact h1.trans (heq_of_eq (X.map₂_id _))
  have hM : HEq (𝟙 ((ofHom S ≫ X).map U)) (𝟙 ((ofHom (X.map S)).map U)) :=
    heq_id₂ (congrFun hobj a) (congrFun hobj b) (hmap U)
  exact hL.trans (hM.trans (ofHom_map₂_heq_id (X.map S) θ).symm)

lemma nat_map {n : ℕ} (X : oriental n ⟶ C) {i j : Oriental n} (S : i ⟶ j) :
    HEq ((η.app (op (objO n)) X).map S) (F1 η (X.map S)) := by
  have hnat := nat_app_eq η (ofHom S) X (ofHom (X.map S)) (ofHom_comp_eq X S)
  have h := fun_eq_map hnat e01
  exact h.symm.trans (F1_heq η (X.map S)).symm

/-- `F1` preserves identity 1-morphisms. -/
lemma F1_id (x : C) : F1 η (𝟙 x) = 𝟙 (F0 η x) := by
  let s0 : oriental 1 ⟶ oriental 0 := orientalMap ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  have hcomp : s0 ≫ ofObj x = ofHom (𝟙 x) := by
    have hobj : (s0 ≫ ofObj x).obj = (ofHom (𝟙 x)).obj := by
      funext ⟨⟨k, hk⟩⟩; interval_cases k <;> rfl
    have hmap : ∀ {a b : Oriental 1} (S : a ⟶ b),
        HEq ((s0 ≫ ofObj x).map S) ((ofHom (𝟙 x)).map S) := by
      intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ S
      have hab : a ≤ b := orientalHom_le S
      interval_cases a <;> interval_cases b <;> first | omega | rfl
    apply strictPseudofunctor_ext hobj hmap
    intro a b S T θ
    have hL : HEq ((s0 ≫ ofObj x).map₂ θ) (𝟙 ((s0 ≫ ofObj x).map S)) := HEq.rfl
    have hM : HEq (𝟙 ((s0 ≫ ofObj x).map S)) (𝟙 ((ofHom (𝟙 x)).map S)) :=
      heq_id₂ (congrFun hobj a) (congrFun hobj b) (hmap S)
    exact hL.trans (hM.trans (ofHom_map₂_heq_id (𝟙 x) θ).symm)
  have hnat := nat_app_eq η s0 (ofObj x) (ofHom (𝟙 x)) hcomp
  have hmap := fun_eq_map hnat e01
  have hs0 : s0.map e01 = 𝟙 (⟨0⟩ : Oriental 0) := orientalHom_eq_id _
  have hR : HEq ((s0 ≫ η.app (op (objO 0)) (ofObj x)).map e01) (𝟙 (F0 η x)) := by
    let H0 : oriental 0 ⟶ D := η.app (op (objO 0)) (ofObj x)
    change HEq (H0.map (s0.map e01)) (𝟙 (H0.obj ⟨0⟩))
    exact (heq_of_eq (congrArg H0.map hs0)).trans (heq_of_eq (H0.map_id ⟨0⟩))
  exact eq_of_heq ((F1_heq η (𝟙 x)).trans (hmap.trans hR))

/-- `F1` strictly preserves horizontal composition of 1-morphisms. -/
lemma F1_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    F1 η (f ≫ g) = F1 η f ≫ F1 η g := by
  let X : oriental 2 ⟶ C := ofTri f g (f ≫ g) (𝟙 (f ≫ g))
  let H : oriental 2 ⟶ D := η.app (op (objO 2)) X
  have h12 : X.map (d01 ≫ d12) = f ≫ g := by
    change ofTriMap f g (f ≫ g) (d01 ≫ d12) = f ≫ g
    have h1 : (1 : Fin 3) ∈ (d01 ≫ d12).val := Finset.mem_union_left d12.val d01.mem_right
    dsimp [ofTriMap]; rw [if_pos h1]
  have h01 : X.map d01 = f := rfl
  have h12' : X.map d12 = g := rfl
  have hL : HEq (F1 η (f ≫ g)) (H.map (d01 ≫ d12)) := by
    rw [← h12]
    exact (nat_map η X (d01 ≫ d12)).symm
  have hM : H.map (d01 ≫ d12) = H.map d01 ≫ H.map d12 := H.map_comp d01 d12
  have hR1 : HEq (H.map d01) (F1 η f) := by
    rw [← h01]; exact nat_map η X d01
  have hR2 : HEq (H.map d12) (F1 η g) := by
    rw [← h12']; exact nat_map η X d12
  have hR : HEq (H.map d01 ≫ H.map d12) (F1 η f ≫ F1 η g) :=
    heq_comp_hom (nat_obj η X ⟨0⟩) (nat_obj η X ⟨1⟩) (nat_obj η X ⟨2⟩) hR1 hR2
  exact eq_of_heq (hL.trans (by rw [hM]; exact hR))

/-- The triangle `G_α : O₂ ⟶ C` representing a 2-morphism `α : f ⟶ h`. -/
def triOf {a b : C} {f h : a ⟶ b} (α : f ⟶ h) : oriental 2 ⟶ C :=
  ofTri f (𝟙 b) h (eqToHom (Bicategory.Strict.comp_id f) ≫ α)

lemma triOf_map_d012 {a b : C} {f h : a ⟶ b} (α : f ⟶ h) :
    (triOf α).map (d01 ≫ d12) = f ≫ 𝟙 b := by
  change ofTriMap f (𝟙 b) h (d01 ≫ d12) = f ≫ 𝟙 b
  have h1 : (1 : Fin 3) ∈ (d01 ≫ d12).val := Finset.mem_union_left d12.val d01.mem_right
  dsimp [ofTriMap]; rw [if_pos h1]

lemma triOf_map_d02 {a b : C} {f h : a ⟶ b} (α : f ⟶ h) :
    (triOf α).map d02 = h := by
  change ofTriMap f (𝟙 b) h d02 = h
  have h1 : (1 : Fin 3) ∉ d02.val := by decide
  dsimp [ofTriMap]; rw [if_neg h1]

lemma triOf_map₂_cell2_heq {a b : C} {f h : a ⟶ b} (α : f ⟶ h) :
    HEq ((triOf α).map₂ cell2) α := by
  change HEq (ofTriMap₂ (eqToHom (Bicategory.Strict.comp_id f) ≫ α) cell2) α
  have h1 : (1 : Fin 3) ∈ (d01 ≫ d12).val := Finset.mem_union_left d12.val d01.mem_right
  have h2 : (1 : Fin 3) ∉ d02.val := by decide
  dsimp [ofTriMap₂]
  simp only [h1, h2, dite_true, dite_false]
  exact (heq_eqToHom_comp_eqToHom _ _ _).trans (heq_eqToHom_comp _ _)

/-- Action on 2-morphisms extracted from `η` at `O₂`. -/
def F2 {a b : C} {f h : a ⟶ b} (α : f ⟶ h) : F1 η f ⟶ F1 η h :=
  let H := η.app (op (objO 2)) (triOf α)
  have hdom : HEq (H.map (d01 ≫ d12)) (F1 η f) := by
    have h1 := nat_map η (triOf α) (d01 ≫ d12)
    rw [triOf_map_d012, Bicategory.Strict.comp_id] at h1
    exact h1
  have hcod : HEq (H.map d02) (F1 η h) := by
    have h1 := nat_map η (triOf α) d02
    rw [triOf_map_d02] at h1
    exact h1
  cast2 (nat_obj η (triOf α) ⟨0⟩) (nat_obj η (triOf α) ⟨2⟩) hdom hcod (H.map₂ cell2)

lemma F2_heq {a b : C} {f h : a ⟶ b} (α : f ⟶ h) :
    HEq (F2 η α) ((η.app (op (objO 2)) (triOf α)).map₂ cell2) :=
  cast2_heq _ _ _ _ _

/-- `F2` preserves identity 2-morphisms. -/
lemma F2_id {a b : C} (f : a ⟶ b) : F2 η (𝟙 f) = 𝟙 (F1 η f) := by
  let σ1Fun : Fin 3 →o Fin 2 :=
    ⟨fun i => if i.val = 0 then 0 else 1, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by revert hij; decide)⟩
  let σ1 : oriental 2 ⟶ oriental 1 := orientalMap σ1Fun
  have hcomp : σ1 ≫ ofHom f = triOf (𝟙 f) := by
    have hobj : (σ1 ≫ ofHom f).obj = (triOf (𝟙 f)).obj := by
      funext ⟨⟨k, hk⟩⟩; interval_cases k <;> rfl
    have hmap : ∀ {i j : Oriental 2} (S : i ⟶ j),
        HEq ((σ1 ≫ ofHom f).map S) ((triOf (𝟙 f)).map S) := by
      intro ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ S
      have hij : i ≤ j := orientalHom_le S
      interval_cases i <;> interval_cases j <;> try omega
      · rfl
      · rfl
      · change HEq f (ofTriMap f (𝟙 b) f S)
        dsimp [ofTriMap]
        by_cases h1 : (1 : Fin 3) ∈ S.val
        · rw [if_pos h1, Bicategory.Strict.comp_id]
        · rw [if_neg h1]
      · rfl
      · rfl
      · rfl
    apply strictPseudofunctor_ext hobj hmap
    intro ⟨⟨i, hi⟩⟩ ⟨⟨j, hj⟩⟩ S T θ
    have hij : i ≤ j := orientalHom_le S
    have hL : HEq ((σ1 ≫ ofHom f).map₂ θ) (𝟙 ((σ1 ≫ ofHom f).map S)) :=
      ofHom_map₂_heq_id f (σ1.map₂ θ)
    have hM : HEq (𝟙 ((σ1 ≫ ofHom f).map S)) (𝟙 ((triOf (𝟙 f)).map S)) :=
      heq_id₂ (congrFun hobj ⟨⟨i, hi⟩⟩) (congrFun hobj ⟨⟨j, hj⟩⟩) (hmap S)
    refine hL.trans (hM.trans ?_)
    interval_cases i <;> interval_cases j <;> try omega
    · rfl
    · rfl
    · change HEq (𝟙 (ofTriMap f (𝟙 b) f S)) (ofTriMap₂ (eqToHom (Bicategory.Strict.comp_id f) ≫ 𝟙 f) θ)
      dsimp [ofTriMap₂]
      by_cases hS : (1 : Fin 3) ∈ S.val <;> by_cases hT : (1 : Fin 3) ∈ T.val
      · simp only [hS, hT, dite_true]
        exact (heq_eqToHom_id _).symm
      · simp only [hS, hT, dite_true, dite_false]
        have h1 : HEq (𝟙 (ofTriMap f (𝟙 b) f S)) (𝟙 f) :=
          heq_id₂ rfl rfl (by dsimp [ofTriMap]; rw [if_pos hS, Bicategory.Strict.comp_id])
        exact h1.trans ((heq_eqToHom_comp_eqToHom _ _ _).trans (heq_eqToHom_comp _ _)).symm
      · exact False.elim (hS (θ.down hT))
      · simp only [hS, hT, dite_false]
        exact (heq_eqToHom_id _).symm
    · rfl
    · rfl
    · rfl
  have hnat := nat_app_eq η σ1 (ofHom f) (triOf (𝟙 f)) hcomp
  have hmap₂ := fun_eq_map₂ hnat cell2
  have hσ1 : σ1.map (d01 ≫ d12) = e01 := by
    apply orientalHom_ext; ext x; fin_cases x <;> decide
  have hσ2 : σ1.map d02 = e01 := by
    apply orientalHom_ext; ext x; fin_cases x <;> decide
  have hR : HEq ((σ1 ≫ η.app (op (objO 1)) (ofHom f)).map₂ cell2) (𝟙 (F1 η f)) := by
    let H1 : oriental 1 ⟶ D := η.app (op (objO 1)) (ofHom f)
    change HEq (H1.map₂ (σ1.map₂ cell2)) (𝟙 (F1 η f))
    have hcell : σ1.map₂ cell2 = eqToHom (hσ1.trans hσ2.symm) := oriental_hom₂_eq _ _
    have h1 : HEq (H1.map₂ (σ1.map₂ cell2)) (H1.map₂ (𝟙 e01)) :=
      map₂_heq_of_heq H1 hσ1 hσ2 (σ1.map₂ cell2) (𝟙 e01)
        (by rw [hcell]; exact (heq_eqToHom_id _).trans (heq_id₂ rfl rfl (heq_of_eq hσ1)))
    have h2 : HEq (H1.map₂ (𝟙 e01)) (𝟙 (F1 η f)) := by
      rw [H1.map₂_id]
      exact heq_id₂ (nat_obj η (ofHom f) ⟨0⟩) (nat_obj η (ofHom f) ⟨1⟩) (F1_heq η f).symm
    exact h1.trans h2
  exact eq_of_heq ((F2_heq η (𝟙 f)).trans (hmap₂.trans hR))

lemma triOf_comp_eq {n : ℕ} (X : oriental n ⟶ C)
    {i j : Oriental n} {S T : i ⟶ j} (θ : S ⟶ T) :
    triOf θ ≫ X = triOf (X.map₂ θ) := by
  apply strictPseudofunctor_ext
  · funext ⟨⟨k, hk⟩⟩; interval_cases k <;> rfl
  · intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ U
    have hab : a ≤ b := orientalHom_le U
    interval_cases a <;> interval_cases b <;> try omega
    · change HEq (X.map (𝟙 i)) (𝟙 (X.obj i)); rw [X.map_id]
    · rfl
    · change HEq (X.map (ofTriMap S (𝟙 j) T U)) (ofTriMap (X.map S) (𝟙 (X.obj j)) (X.map T) U)
      dsimp [ofTriMap]
      by_cases h1 : (1 : Fin 3) ∈ U.val
      · rw [if_pos h1, if_pos h1, X.map_comp, X.map_id]
      · rw [if_neg h1, if_neg h1]
    · change HEq (X.map (𝟙 j)) (𝟙 (X.obj j)); rw [X.map_id]
    · change HEq (X.map (𝟙 j)) (𝟙 (X.obj j)); rw [X.map_id]
    · change HEq (X.map (𝟙 j)) (𝟙 (X.obj j)); rw [X.map_id]
  · intro ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ U V ξ
    have hab : a ≤ b := orientalHom_le U
    interval_cases a <;> interval_cases b <;> try omega
    · change HEq (X.map₂ (𝟙 (𝟙 i))) (𝟙 (𝟙 (X.obj i)))
      rw [X.map₂_id]; exact heq_id₂ rfl rfl (by rw [X.map_id])
    · change HEq (X.map₂ (𝟙 S)) (𝟙 (X.map S))
      rw [X.map₂_id]
    · change HEq (X.map₂ (ofTriMap₂ (eqToHom (Bicategory.Strict.comp_id S) ≫ θ) ξ))
        (ofTriMap₂ (eqToHom (Bicategory.Strict.comp_id (X.map S)) ≫ X.map₂ θ) ξ)
      dsimp [ofTriMap₂]
      by_cases hU : (1 : Fin 3) ∈ U.val <;> by_cases hV : (1 : Fin 3) ∈ V.val
      · simp only [hU, hV, dite_true, PrelaxFunctor.map₂_eqToHom]
        exact (heq_eqToHom_id _).trans
          ((heq_id₂ rfl rfl (by dsimp [ofTriMap]; rw [if_pos hU, if_pos hU, X.map_comp, X.map_id])).trans
            (heq_eqToHom_id _).symm)
      · simp only [hU, hV, dite_true, dite_false]
        refine (map₂_heq_of_heq X (by dsimp [ofTriMap]; rw [if_pos hU, Bicategory.Strict.comp_id])
            (by dsimp [ofTriMap]; rw [if_neg hV]) _ θ
            ((heq_eqToHom_comp_eqToHom _ _ _).trans (heq_eqToHom_comp _ _))).trans ?_
        exact ((heq_eqToHom_comp_eqToHom _ _ _).trans (heq_eqToHom_comp _ _)).symm
      · exact False.elim (hU (ξ.down hV))
      · simp only [hU, hV, dite_false, PrelaxFunctor.map₂_eqToHom]
        exact (heq_eqToHom_id _).trans
          ((heq_id₂ rfl rfl (by dsimp [ofTriMap]; rw [if_neg hU, if_neg hU])).trans
            (heq_eqToHom_id _).symm)
    · change HEq (X.map₂ (𝟙 (𝟙 j))) (𝟙 (𝟙 (X.obj j)))
      rw [X.map₂_id]; exact heq_id₂ rfl rfl (by rw [X.map_id])
    · change HEq (X.map₂ (𝟙 (𝟙 j))) (𝟙 (𝟙 (X.obj j)))
      rw [X.map₂_id]; exact heq_id₂ rfl rfl (by rw [X.map_id])
    · change HEq (X.map₂ (𝟙 (𝟙 j))) (𝟙 (𝟙 (X.obj j)))
      rw [X.map₂_id]; exact heq_id₂ rfl rfl (by rw [X.map_id])

/-- For any `X : O_n ⟶ C` and any 2-morphism `θ : S ⟶ T` in `O_n`,
`(η(X)).map₂ θ` is `HEq` to `F2 (X.map₂ θ)`. -/
lemma nat_map₂ {n : ℕ} (X : oriental n ⟶ C)
    {i j : Oriental n} {S T : i ⟶ j} (θ : S ⟶ T) :
    HEq ((η.app (op (objO n)) X).map₂ θ) (F2 η (X.map₂ θ)) := by
  have hnat := nat_app_eq η (triOf θ) X (triOf (X.map₂ θ)) (triOf_comp_eq X θ)
  have h2 := fun_eq_map₂ hnat cell2
  let Hn : oriental n ⟶ D := η.app (op (objO n)) X
  have hL : HEq ((triOf θ ≫ Hn).map₂ cell2) (Hn.map₂ θ) := by
    change HEq (Hn.map₂ ((triOf θ).map₂ cell2)) (Hn.map₂ θ)
    exact map₂_heq_of_heq Hn
      (by rw [triOf_map_d012, Bicategory.Strict.comp_id]) (triOf_map_d02 θ) _ _
      (triOf_map₂_cell2_heq (C := oriental n) θ)
  exact hL.symm.trans (h2.symm.trans (F2_heq η (X.map₂ θ)).symm)

lemma F2_eqToHom_comp_heq {a b : C} {f f' g : a ⟶ b} (hf : f = f') (α : f' ⟶ g) :
    HEq (F2 η (eqToHom hf ≫ α)) (F2 η α) := by
  cases hf; simp

/-- Applying `η` to `ofTet T` transfers the `O₃` diamond identity into `D`. -/
lemma tet_diamond_heq (T : TetData C) :
    HEq ((F1 η T.f01 ◁ F2 η T.α123) ≫ eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013)
        ((F2 η T.α012 ▷ F1 η T.f23) ≫ eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023) := by
  let X : oriental 3 ⟶ C := ofTet T
  let H : oriental 3 ⟶ D := η.app (op (objO 3)) X
  have hX01 : X.map t01 = T.f01 := rfl
  have hX12 : X.map t12 = T.f12 := rfl
  have hX23 : X.map t23 = T.f23 := rfl
  have hX02 : X.map t02 = T.f02 := by
    change ofTetMap T t02 = T.f02
    have h1 : (1 : Fin 4) ∉ t02.val := by decide
    dsimp [ofTetMap]; rw [if_neg h1]
  have hX13 : X.map t13 = T.f13 := by
    change ofTetMap T t13 = T.f13
    have h2 : (2 : Fin 4) ∉ t13.val := by decide
    dsimp [ofTetMap]; rw [if_neg h2]
  have hX03 : X.map t03 = T.f03 := by
    change ofTetMap T t03 = T.f03
    have h1 : (1 : Fin 4) ∉ t03.val := by decide
    have h2 : (2 : Fin 4) ∉ t03.val := by decide
    dsimp [ofTetMap]; rw [decide_eq_false h1, decide_eq_false h2]
  have hX012 : X.map (t01 ≫ t12) = T.f01 ≫ T.f12 := by rw [X.map_comp, hX01, hX12]; rfl
  have hX123 : X.map (t12 ≫ t23) = T.f12 ≫ T.f23 := by rw [X.map_comp, hX12, hX23]; rfl
  have hX023 : X.map (t02 ≫ t23) = T.f02 ≫ T.f23 := by rw [X.map_comp, hX02, hX23]; rfl
  have hX013 : X.map (t01 ≫ t13) = T.f01 ≫ T.f13 := by rw [X.map_comp, hX01, hX13]; rfl
  have hX0123 : X.map (t01 ≫ t12 ≫ t23) = T.f01 ≫ T.f12 ≫ T.f23 := by
    rw [X.map_comp, hX01, hX123]; rfl
  have hα012 : HEq (X.map₂ face012) T.α012 := by
    change HEq (ofTetMap₂ T face012) T.α012
    have h1 : (1 : Fin 4) ∈ (t01 ≫ t12).val := Finset.mem_union_left t12.val t01.mem_right
    have h2 : (1 : Fin 4) ∉ t02.val := by decide
    dsimp [ofTetMap₂]; rw [dif_pos h1, dif_neg h2]
    exact heq_eqToHom_comp_eqToHom _ _ _
  have hα123 : HEq (X.map₂ face123) T.α123 := by
    change HEq (ofTetMap₂ T face123) T.α123
    have h1 : (2 : Fin 4) ∈ (t12 ≫ t23).val := Finset.mem_union_left t23.val t12.mem_right
    have h2 : (2 : Fin 4) ∉ t13.val := by decide
    dsimp [ofTetMap₂]; rw [dif_pos h1, dif_neg h2]
    exact heq_eqToHom_comp_eqToHom _ _ _
  have hα023 : HEq (X.map₂ face023) T.α023 := by
    dsimp [X, ofTet, ofTetMap₂]
    have h1 : (1 : Fin 4) ∉ (t02 ≫ t23).val := by decide
    have h2 : (2 : Fin 4) ∈ (t02 ≫ t23).val := Finset.mem_union_left t23.val t02.mem_right
    have h3 : (1 : Fin 4) ∉ t03.val := by decide
    have h4 : (2 : Fin 4) ∉ t03.val := by decide
    exact ofTetMap₂03_eval T (decide_eq_false h1) (decide_eq_true h2)
      (decide_eq_false h3) (decide_eq_false h4)
      (fun h => decide_eq_true (face023.down (of_decide_eq_true h)))
      (fun h => decide_eq_true (face023.down (of_decide_eq_true h)))
      (fun h => h) (fun h => False.elim (Bool.false_ne_true h))
  have hα013 : HEq (X.map₂ face013) T.α013 := by
    dsimp [X, ofTet, ofTetMap₂]
    have h1 : (1 : Fin 4) ∈ (t01 ≫ t13).val := Finset.mem_union_left t13.val t01.mem_right
    have h2 : (2 : Fin 4) ∉ (t01 ≫ t13).val := by decide
    have h3 : (1 : Fin 4) ∉ t03.val := by decide
    have h4 : (2 : Fin 4) ∉ t03.val := by decide
    exact ofTetMap₂03_eval T (decide_eq_true h1) (decide_eq_false h2)
      (decide_eq_false h3) (decide_eq_false h4)
      (fun h => decide_eq_true (face013.down (of_decide_eq_true h)))
      (fun h => decide_eq_true (face013.down (of_decide_eq_true h)))
      (fun h => False.elim (Bool.false_ne_true h)) (fun h => h)
  have hF2_eq : ∀ {u v : C} {p₁ p₂ q₁ q₂ : u ⟶ v} (hp : p₁ = p₂) (hq : q₁ = q₂)
      (α : p₁ ⟶ q₁) (β : p₂ ⟶ q₂), HEq α β → HEq (F2 η α) (F2 η β) := by
    intro u v p₁ p₂ q₁ q₂ hp hq α β h; cases hp; cases hq; cases eq_of_heq h; rfl
  have hH01 : HEq (H.map t01) (F1 η T.f01) := (nat_map η X t01).trans (heq_of_eq (congrArg (F1 η) hX01))
  have hH23 : HEq (H.map t23) (F1 η T.f23) := (nat_map η X t23).trans (heq_of_eq (congrArg (F1 η) hX23))
  have hH02 : HEq (H.map t02) (F1 η T.f02) := (nat_map η X t02).trans (heq_of_eq (congrArg (F1 η) hX02))
  have hH13 : HEq (H.map t13) (F1 η T.f13) := (nat_map η X t13).trans (heq_of_eq (congrArg (F1 η) hX13))
  have hH03 : HEq (H.map t03) (F1 η T.f03) := (nat_map η X t03).trans (heq_of_eq (congrArg (F1 η) hX03))
  have hH012 : HEq (H.map (t01 ≫ t12)) (F1 η (T.f01 ≫ T.f12)) :=
    (nat_map η X (t01 ≫ t12)).trans (heq_of_eq (congrArg (F1 η) hX012))
  have hH123 : HEq (H.map (t12 ≫ t23)) (F1 η (T.f12 ≫ T.f23)) :=
    (nat_map η X (t12 ≫ t23)).trans (heq_of_eq (congrArg (F1 η) hX123))
  have hH023 : HEq (H.map (t02 ≫ t23)) (F1 η T.f02 ≫ F1 η T.f23) :=
    (nat_map η X (t02 ≫ t23)).trans (heq_of_eq ((congrArg (F1 η) hX023).trans (F1_comp η T.f02 T.f23)))
  have hH013 : HEq (H.map (t01 ≫ t13)) (F1 η T.f01 ≫ F1 η T.f13) :=
    (nat_map η X (t01 ≫ t13)).trans (heq_of_eq ((congrArg (F1 η) hX013).trans (F1_comp η T.f01 T.f13)))
  have hH0123 : HEq (H.map (t01 ≫ t12 ≫ t23)) (F1 η T.f01 ≫ F1 η (T.f12 ≫ T.f23)) :=
    (nat_map η X (t01 ≫ t12 ≫ t23)).trans
      (heq_of_eq ((congrArg (F1 η) hX0123).trans (F1_comp η T.f01 (T.f12 ≫ T.f23))))
  have hH0123' : HEq (H.map ((t01 ≫ t12) ≫ t23)) (F1 η (T.f01 ≫ T.f12) ≫ F1 η T.f23) :=
    (nat_map η X ((t01 ≫ t12) ≫ t23)).trans
      (heq_of_eq ((congrArg (F1 η) (by
        rw [Bicategory.Strict.assoc, hX0123, ← Bicategory.Strict.assoc])).trans
        (F1_comp η (T.f01 ≫ T.f12) T.f23)))
  have hHα012 : HEq (H.map₂ face012) (F2 η T.α012) :=
    (nat_map₂ η X face012).trans (hF2_eq hX012 hX02 _ _ hα012)
  have hHα123 : HEq (H.map₂ face123) (F2 η T.α123) :=
    (nat_map₂ η X face123).trans (hF2_eq hX123 hX13 _ _ hα123)
  have hHα023 : HEq (H.map₂ face023) (F2 η T.α023) :=
    (nat_map₂ η X face023).trans (hF2_eq hX023 hX03 _ _ hα023)
  have hHα013 : HEq (H.map₂ face013) (F2 η T.α013) :=
    (nat_map₂ η X face013).trans (hF2_eq hX013 hX03 _ _ hα013)
  have hL1 : HEq (H.map₂ (t01 ◁ face123)) (F1 η T.f01 ◁ F2 η T.α123) := by
    rw [H.map₂_whisker_left, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv]
    refine (heq_eqToHom_comp_eqToHom _ _ _).trans ?_
    exact heq_whiskerLeft (nat_obj η X ⟨0⟩) (nat_obj η X ⟨1⟩) (nat_obj η X ⟨3⟩)
      hH01 hH123 hH13 hHα123
  have hL : HEq (H.map₂ ((t01 ◁ face123) ≫ face013))
      ((F1 η T.f01 ◁ F2 η T.α123) ≫ eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013) := by
    rw [H.map₂_comp]
    exact heq_vcomp (nat_obj η X ⟨0⟩) (nat_obj η X ⟨3⟩)
      hH0123 hH013 hH03 hL1 (hHα013.trans (heq_eqToHom_comp _ _).symm)
  have hR1 : HEq (H.map₂ (face012 ▷ t23)) (F2 η T.α012 ▷ F1 η T.f23) := by
    rw [H.map₂_whisker_right, H.mapComp_eq_eqToIso, H.mapComp_eq_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv]
    refine (heq_eqToHom_comp_eqToHom _ _ _).trans ?_
    exact heq_whiskerRight (nat_obj η X ⟨0⟩) (nat_obj η X ⟨2⟩) (nat_obj η X ⟨3⟩)
      hH012 hH02 hH23 hHα012
  have hR : HEq (H.map₂ (eqToHom (Bicategory.Strict.assoc t01 t12 t23).symm ≫ (face012 ▷ t23) ≫ face023))
      ((F2 η T.α012 ▷ F1 η T.f23) ≫ eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023) := by
    rw [H.map₂_comp, H.map₂_comp, PrelaxFunctor.map₂_eqToHom]
    refine (heq_eqToHom_comp _ _).trans ?_
    exact heq_vcomp (nat_obj η X ⟨0⟩) (nat_obj η X ⟨3⟩)
      hH0123' hH023 hH03 hR1 (hHα023.trans (heq_eqToHom_comp _ _).symm)
  have hEq := congrArg H.map₂ O3_diamond
  exact hL.symm.trans (by rw [hEq]; exact hR)

/-- `F2` preserves vertical composition of 2-morphisms. -/
lemma F2_comp {a b : C} {f g h : a ⟶ b} (α : f ⟶ g) (β : g ⟶ h) :
    F2 η (α ≫ β) = F2 η α ≫ F2 η β := by
  let T : TetData C :=
    { a := a, b := b, c := b, d := b
      f01 := f, f12 := 𝟙 b, f23 := 𝟙 b, f02 := g, f13 := 𝟙 b, f03 := h
      α012 := eqToHom (Bicategory.Strict.comp_id f) ≫ α
      α123 := eqToHom (Bicategory.Strict.comp_id (𝟙 b))
      α023 := eqToHom (Bicategory.Strict.comp_id g) ≫ β
      α013 := eqToHom (Bicategory.Strict.comp_id f) ≫ α ≫ β
      coh := by
        apply eq_of_heq
        have hL : HEq ((f ◁ eqToHom (Bicategory.Strict.comp_id (𝟙 b))) ≫
            (eqToHom (Bicategory.Strict.comp_id f) ≫ α ≫ β)) (α ≫ β) := by
          rw [whiskerLeft_eqToHom]
          exact (heq_eqToHom_comp _ _).trans (heq_eqToHom_comp _ _)
        have hR : HEq (eqToHom (Bicategory.Strict.assoc f (𝟙 b) (𝟙 b)).symm ≫
            ((eqToHom (Bicategory.Strict.comp_id f) ≫ α) ▷ 𝟙 b) ≫
            (eqToHom (Bicategory.Strict.comp_id g) ≫ β)) (α ≫ β) := by
          refine (heq_eqToHom_comp _ _).trans ?_
          have h1 : HEq ((eqToHom (Bicategory.Strict.comp_id f) ≫ α) ▷ 𝟙 b) α :=
            (heq_whiskerRight_id _).trans (heq_eqToHom_comp _ _)
          have h2 : HEq (eqToHom (Bicategory.Strict.comp_id g) ≫ β) β :=
            heq_eqToHom_comp _ _
          exact heq_vcomp rfl rfl (by simp) (by simp) HEq.rfl h1 h2
        exact hL.trans hR.symm }
  have hd := tet_diamond_heq η T
  have h123 : HEq (F2 η T.α123) (𝟙 (𝟙 (F0 η b))) := by
    have h0 : T.α123 = eqToHom (Bicategory.Strict.comp_id (𝟙 b)) ≫ 𝟙 (𝟙 b) := by simp [T]
    have h1 : HEq (F2 η T.α123) (F2 η (𝟙 (𝟙 b))) := by
      rw [h0]; exact F2_eqToHom_comp_heq η _ _
    rw [F2_id] at h1
    exact h1.trans (heq_id₂ rfl rfl (by rw [F1_id]))
  have hL : HEq ((F1 η T.f01 ◁ F2 η T.α123) ≫ eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013)
      (F2 η (α ≫ β)) := by
    have hw : HEq (F1 η T.f01 ◁ F2 η T.α123) (𝟙 (F1 η f)) := by
      have h1 : HEq (F1 η f ◁ F2 η T.α123) (F1 η f ◁ 𝟙 (𝟙 (F0 η b))) :=
        heq_whiskerLeft rfl rfl rfl HEq.rfl (by simp [T, F1_id])
          (by simp [T, F1_id]) h123
      rw [whiskerLeft_id] at h1
      exact h1.trans (heq_id₂ rfl rfl (by rw [Bicategory.Strict.comp_id]))
    have ha : HEq (eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013) (F2 η (α ≫ β)) :=
      (heq_eqToHom_comp _ _).trans (F2_eqToHom_comp_heq η _ _)
    have hc := heq_vcomp rfl rfl (by simp [T, F1_id]) (by simp [T, F1_id]) HEq.rfl hw ha
    exact hc.trans (heq_of_eq (Category.id_comp _))
  have hR : HEq ((F2 η T.α012 ▷ F1 η T.f23) ≫ eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023)
      (F2 η α ≫ F2 η β) := by
    have hw : HEq (F2 η T.α012 ▷ F1 η T.f23) (F2 η α) := by
      have h1 : HEq (F2 η T.α012 ▷ F1 η (𝟙 b)) (F2 η α ▷ 𝟙 (F0 η b)) :=
        heq_whiskerRight rfl rfl rfl (by simp [T]) HEq.rfl (by rw [F1_id])
          (F2_eqToHom_comp_heq η _ _)
      exact h1.trans (heq_whiskerRight_id _)
    have hb : HEq (eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023) (F2 η β) :=
      (heq_eqToHom_comp _ _).trans (F2_eqToHom_comp_heq η _ _)
    exact heq_vcomp rfl rfl (by simp [T, F1_id]) (by simp [T, F1_id]) HEq.rfl hw hb
  exact eq_of_heq (hL.symm.trans (hd.trans hR))

/-- `F2` preserves left whiskering. -/
lemma F2_whisker_left {a b c : C} (u : a ⟶ b) {f g : b ⟶ c} (α : f ⟶ g) :
    F2 η (u ◁ α) =
      eqToHom (F1_comp η u f) ≫ F1 η u ◁ F2 η α ≫ eqToHom (F1_comp η u g).symm := by
  let T : TetData C :=
    { a := a, b := b, c := c, d := c
      f01 := u, f12 := f, f23 := 𝟙 c, f02 := u ≫ f, f13 := g, f03 := u ≫ g
      α012 := 𝟙 (u ≫ f)
      α123 := eqToHom (Bicategory.Strict.comp_id f) ≫ α
      α023 := eqToHom (Bicategory.Strict.comp_id (u ≫ f)) ≫ (u ◁ α)
      α013 := 𝟙 (u ≫ g)
      coh := by
        apply eq_of_heq
        have hL : HEq ((u ◁ (eqToHom (Bicategory.Strict.comp_id f) ≫ α)) ≫ 𝟙 (u ≫ g)) (u ◁ α) := by
          have h1 : HEq (u ◁ (eqToHom (Bicategory.Strict.comp_id f) ≫ α)) (u ◁ α) :=
            heq_whiskerLeft rfl rfl rfl HEq.rfl (by simp) HEq.rfl (heq_eqToHom_comp _ _)
          exact (heq_vcomp rfl rfl (by simp) HEq.rfl HEq.rfl h1 HEq.rfl).trans
            (heq_of_eq (Category.comp_id _))
        have hR : HEq (eqToHom (Bicategory.Strict.assoc u f (𝟙 c)).symm ≫
            (𝟙 (u ≫ f) ▷ 𝟙 c) ≫ (eqToHom (Bicategory.Strict.comp_id (u ≫ f)) ≫ (u ◁ α))) (u ◁ α) := by
          refine (heq_eqToHom_comp _ _).trans ?_
          have h1 : HEq (𝟙 (u ≫ f) ▷ 𝟙 c) (𝟙 (u ≫ f)) := heq_whiskerRight_id _
          have h2 : HEq (eqToHom (Bicategory.Strict.comp_id (u ≫ f)) ≫ (u ◁ α)) (u ◁ α) :=
            heq_eqToHom_comp _ _
          exact (heq_vcomp rfl rfl (by simp) (by simp) HEq.rfl h1 h2).trans
            (heq_of_eq (Category.id_comp _))
        exact hL.trans hR.symm }
  have hd := tet_diamond_heq η T
  have hL : HEq ((F1 η T.f01 ◁ F2 η T.α123) ≫ eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013)
      (F1 η u ◁ F2 η α) := by
    have h1 : HEq (F1 η u ◁ F2 η T.α123) (F1 η u ◁ F2 η α) :=
      heq_whiskerLeft rfl rfl rfl HEq.rfl (by simp [T]) HEq.rfl (F2_eqToHom_comp_heq η _ _)
    have h2 : HEq (eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013) (𝟙 (F1 η u ≫ F1 η g)) := by
      refine (heq_eqToHom_comp _ _).trans ?_
      dsimp [T]; rw [F2_id]; exact heq_id₂ rfl rfl (by rw [F1_comp])
    have hc := heq_vcomp rfl rfl (by simp [T]) HEq.rfl (by simp [T, F1_comp]) h1 h2
    exact hc.trans (heq_of_eq (Category.comp_id _))
  have hR : HEq ((F2 η T.α012 ▷ F1 η T.f23) ≫ eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023)
      (F2 η (u ◁ α)) := by
    have h1 : HEq (F2 η T.α012 ▷ F1 η T.f23) (𝟙 (F1 η (u ≫ f))) := by
      have ha : HEq (F2 η T.α012 ▷ F1 η (𝟙 c)) (𝟙 (F1 η (u ≫ f)) ▷ 𝟙 (F0 η c)) :=
        heq_whiskerRight rfl rfl rfl (by simp [T]) (by simp [T])
          (by rw [F1_id]) (by dsimp [T]; rw [F2_id])
      exact ha.trans (heq_whiskerRight_id _)
    have h2 : HEq (eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023) (F2 η (u ◁ α)) :=
      (heq_eqToHom_comp _ _).trans (F2_eqToHom_comp_heq η _ _)
    have hc := heq_vcomp rfl rfl (by simp [T, F1_id]) (by simp [T, F1_id]) HEq.rfl h1 h2
    exact hc.trans (heq_of_eq (Category.id_comp _))
  exact eq_of_heq ((hR.symm.trans (hd.symm.trans hL)).trans (heq_eqToHom_comp_eqToHom _ _ _).symm)

/-- `F2` preserves right whiskering. -/
lemma F2_whisker_right {a b c : C} {f g : a ⟶ b} (α : f ⟶ g) (v : b ⟶ c) :
    F2 η (α ▷ v) =
      eqToHom (F1_comp η f v) ≫ F2 η α ▷ F1 η v ≫ eqToHom (F1_comp η g v).symm := by
  let T : TetData C :=
    { a := a, b := b, c := b, d := c
      f01 := f, f12 := 𝟙 b, f23 := v, f02 := g, f13 := v, f03 := g ≫ v
      α012 := eqToHom (Bicategory.Strict.comp_id f) ≫ α
      α123 := eqToHom (Bicategory.Strict.id_comp v)
      α023 := 𝟙 (g ≫ v)
      α013 := α ▷ v
      coh := by
        apply eq_of_heq
        have hL : HEq ((f ◁ eqToHom (Bicategory.Strict.id_comp v)) ≫ (α ▷ v)) (α ▷ v) := by
          rw [whiskerLeft_eqToHom]
          exact heq_eqToHom_comp _ _
        have hR : HEq (eqToHom (Bicategory.Strict.assoc f (𝟙 b) v).symm ≫
            ((eqToHom (Bicategory.Strict.comp_id f) ≫ α) ▷ v) ≫ 𝟙 (g ≫ v)) (α ▷ v) := by
          refine (heq_eqToHom_comp _ _).trans ?_
          have h1 : HEq ((eqToHom (Bicategory.Strict.comp_id f) ≫ α) ▷ v) (α ▷ v) :=
            heq_whiskerRight rfl rfl rfl (by simp) HEq.rfl HEq.rfl (heq_eqToHom_comp _ _)
          exact (heq_vcomp rfl rfl (by simp) HEq.rfl HEq.rfl h1 HEq.rfl).trans
            (heq_of_eq (Category.comp_id _))
        exact hL.trans hR.symm }
  have hd := tet_diamond_heq η T
  have hL : HEq ((F1 η T.f01 ◁ F2 η T.α123) ≫ eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013)
      (F2 η (α ▷ v)) := by
    have h123 : HEq (F2 η T.α123) (𝟙 (F1 η v)) := by
      have h0 : T.α123 = eqToHom (Bicategory.Strict.id_comp v) ≫ 𝟙 v := by simp [T]
      have h1 : HEq (F2 η T.α123) (F2 η (𝟙 v)) := by rw [h0]; exact F2_eqToHom_comp_heq η _ _
      rw [F2_id] at h1; exact h1
    have hw : HEq (F1 η T.f01 ◁ F2 η T.α123) (𝟙 (F1 η (f ≫ v))) := by
      have h1 : HEq (F1 η f ◁ F2 η T.α123) (F1 η f ◁ 𝟙 (F1 η v)) :=
        heq_whiskerLeft rfl rfl rfl HEq.rfl (by simp [T]) HEq.rfl h123
      rw [whiskerLeft_id] at h1
      exact h1.trans (heq_id₂ rfl rfl (by rw [F1_comp]))
    have ha : HEq (eqToHom (F1_comp η T.f01 T.f13).symm ≫ F2 η T.α013) (F2 η (α ▷ v)) :=
      heq_eqToHom_comp _ _
    have hc := heq_vcomp rfl rfl (by simp [T, F1_comp]) (by simp [T, F1_comp]) HEq.rfl hw ha
    exact hc.trans (heq_of_eq (Category.id_comp _))
  have hR : HEq ((F2 η T.α012 ▷ F1 η T.f23) ≫ eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023)
      (F2 η α ▷ F1 η v) := by
    have h1 : HEq (F2 η T.α012 ▷ F1 η T.f23) (F2 η α ▷ F1 η v) :=
      heq_whiskerRight rfl rfl rfl (by simp [T]) HEq.rfl HEq.rfl (F2_eqToHom_comp_heq η _ _)
    have h2 : HEq (eqToHom (F1_comp η T.f02 T.f23).symm ≫ F2 η T.α023) (𝟙 (F1 η g ≫ F1 η v)) := by
      refine (heq_eqToHom_comp _ _).trans ?_
      dsimp [T]; rw [F2_id]; exact heq_id₂ rfl rfl (by rw [F1_comp])
    have hc := heq_vcomp rfl rfl (by simp [T]) HEq.rfl (by simp [T, F1_comp]) h1 h2
    exact hc.trans (heq_of_eq (Category.comp_id _))
  exact eq_of_heq ((hL.symm.trans (hd.trans hR)).trans (heq_eqToHom_comp_eqToHom _ _ _).symm)

/-- The reconstructed strict 2-functor `C ⟶ D` from `η`. -/
def preimageFun : C ⟶ D :=
  StrictPseudofunctor.mk''
    { obj := F0 η
      map := F1 η
      map_id := F1_id η
      map_comp := F1_comp η
      map₂ := F2 η
      map₂_id := F2_id η
      map₂_comp := F2_comp η
      map₂_whisker_left := F2_whisker_left η
      map₂_whisker_right := F2_whisker_right η }

lemma refinedDuskinNerve_map_preimage :
    refinedDuskinNerve.map (preimageFun η) = η := by
  ext K X
  rcases K with ⟨⟨Kobj, n, rfl⟩⟩
  change X ≫ preimageFun η = η.app (op (objO n)) X
  apply strictPseudofunctor_ext
  · funext i
    exact (nat_obj η X i).symm
  · intro i j S
    exact (nat_map η X S).symm
  · intro i j S T θ
    exact (nat_map₂ η X θ).symm

end Fullness

lemma refinedDuskinNerve_full : refinedDuskinNerve.Full where
  map_surjective η := ⟨preimageFun η, refinedDuskinNerve_map_preimage η⟩

lemma refinedDuskinNerve_faithful : refinedDuskinNerve.Faithful where
  map_injective {C D} F G h := by
    have happ : ∀ (n : ℕ) (X : oriental n ⟶ C), X ≫ F = X ≫ G := fun n X =>
      congrArg (fun τ : refinedDuskinNerve.obj C ⟶ refinedDuskinNerve.obj D =>
        τ.app (op (objO n)) X) h
    apply strictPseudofunctor_ext
    · funext x
      exact fun_eq_obj (happ 0 (ofObj x)) ⟨0⟩
    · intro a b f
      exact fun_eq_map (happ 1 (ofHom f)) e01
    · intro a b f g α
      have h2 := fun_eq_map₂ (happ 2 (triOf α)) cell2
      have hF : HEq ((triOf α ≫ F).map₂ cell2) (F.map₂ α) := by
        change HEq (F.map₂ ((triOf α).map₂ cell2)) (F.map₂ α)
        exact map₂_heq_of_heq F (by rw [triOf_map_d012, Bicategory.Strict.comp_id])
          (triOf_map_d02 α) _ _ (triOf_map₂_cell2_heq α)
      have hG : HEq ((triOf α ≫ G).map₂ cell2) (G.map₂ α) := by
        change HEq (G.map₂ ((triOf α).map₂ cell2)) (G.map₂ α)
        exact map₂_heq_of_heq G (by rw [triOf_map_d012, Bicategory.Strict.comp_id])
          (triOf_map_d02 α) _ _ (triOf_map₂_cell2_heq α)
      exact hF.symm.trans (h2.trans hG)

end OMA.P_mo_450893

theorem OMA.solution : type_of% @OMA.S_mo_450893.main :=
  ⟨OMA.P_mo_450893.refinedDuskinNerve_full, OMA.P_mo_450893.refinedDuskinNerve_faithful⟩
