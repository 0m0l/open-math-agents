import OMAStatements.S_mo_308404
import Mathlib

open CategoryTheory Simplicial Opposite

namespace MO308404

/-- value of a simplicial operator at a natural number (clipped) -/
def vl {a b : SimplexCategory} (f : a ⟶ b) (i : ℕ) : ℕ :=
  (f.toOrderHom ⟨min i a.len, by omega⟩ : Fin (b.len + 1)).val

lemma vl_le {a b : SimplexCategory} (f : a ⟶ b) (i : ℕ) : vl f i ≤ b.len := by
  unfold vl; omega

lemma vl_mono {a b : SimplexCategory} (f : a ⟶ b) {i j : ℕ} (h : i ≤ j) : vl f i ≤ vl f j := by
  unfold vl
  exact f.toOrderHom.monotone (by
    show min i a.len ≤ min j a.len
    omega)

lemma vl_ext {a b : SimplexCategory} {f g : a ⟶ b} (h : ∀ i, i ≤ a.len → vl f i = vl g i) :
    f = g := by
  apply SimplexCategory.Hom.ext
  ext i
  have h1 := h i.val (by omega)
  unfold vl at h1
  have h2 : (⟨min i.val a.len, by omega⟩ : Fin (a.len + 1)) = i := by
    ext; show min i.val a.len = i.val; omega
  rw [h2] at h1
  exact h1

lemma vl_coe {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1)) :
    vl f i.val = (f.toOrderHom i).val := by
  unfold vl
  congr 2
  ext; show min i.val a.len = i.val; omega

lemma vl_id (a : SimplexCategory) {i : ℕ} (h : i ≤ a.len) : vl (𝟙 a) i = i := by
  unfold vl
  show min i a.len = i
  omega

lemma vl_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (i : ℕ) :
    vl (f ≫ g) i = vl g (vl f i) := by
  have h := vl_coe g (f.toOrderHom ⟨min i a.len, by omega⟩)
  unfold vl at h ⊢
  rw [h]
  rfl

/-- operator with prescribed values -/
def mkv {a b : SimplexCategory} (f : ℕ → ℕ) (hf : Monotone f)
    (h : ∀ i, i ≤ a.len → f i ≤ b.len) : a ⟶ b :=
  SimplexCategory.Hom.mk
    ⟨fun i => ⟨f i.val, by have := h i.val (by omega); omega⟩, fun i j hij => hf hij⟩

lemma vl_mkv {a b : SimplexCategory} (f : ℕ → ℕ) (hf : Monotone f)
    (h : ∀ i, i ≤ a.len → f i ≤ b.len) {i : ℕ} (hi : i ≤ a.len) :
    vl (mkv (a := a) (b := b) f hf h) i = f i := by
  show f (min i a.len) = f i
  congr 1; omega

/-- horn indices -/
structure J where
  n : ℕ
  k : ℕ
  h0 : 0 < k
  hn : k < n

/-- a simplex of the standard simplex which is not in the horn -/
def good (j : J) {m : SimplexCategory} (s : m ⟶ ⦋j.n⦌) : Prop :=
  ∀ i, i ≤ j.n → i ≠ j.k → ∃ a, a ≤ m.len ∧ vl s a = i

lemma good_zero {j : J} {m : SimplexCategory} {s : m ⟶ ⦋j.n⦌} (h : good j s) : vl s 0 = 0 := by
  obtain ⟨a, _, ha⟩ := h 0 (by omega) (by have := j.h0; omega)
  have := vl_mono s (Nat.zero_le a)
  omega

lemma good_last {j : J} {m : SimplexCategory} {s : m ⟶ ⦋j.n⦌} (h : good j s) :
    vl s m.len = j.n := by
  obtain ⟨a, h1, ha⟩ := h j.n le_rfl (by have := j.hn; omega)
  have := vl_mono s h1
  have h3 := vl_le s m.len
  have h4 : (⦋j.n⦌ : SimplexCategory).len = j.n := rfl
  omega

lemma good_of_comp {j : J} {p m : SimplexCategory} {f : p ⟶ m} {s : m ⟶ ⦋j.n⦌}
    (h : good j (f ≫ s)) : good j s := by
  intro i hi hk
  obtain ⟨a, h1, h2⟩ := h i hi hk
  exact ⟨vl f a, vl_le f a, by rw [← vl_comp]; exact h2⟩

lemma good_comp_of_surj {j : J} {p m : SimplexCategory} {f : p ⟶ m} {s : m ⟶ ⦋j.n⦌}
    (h : good j s) (hf : ∀ i, i ≤ m.len → ∃ a, a ≤ p.len ∧ vl f a = i) : good j (f ≫ s) := by
  intro i hi hk
  obtain ⟨a, h1, h2⟩ := h i hi hk
  obtain ⟨c, h3, h4⟩ := hf a h1
  exact ⟨c, h3, by rw [vl_comp, h4, h2]⟩

/-- the modified composite -/
def sh (j : J) {p m : SimplexCategory} (α β : p ⟶ m) (s : m ⟶ ⦋j.n⦌) : p ⟶ ⦋j.n⦌ :=
  mkv (fun i => max (vl s (vl α i)) (min (vl s (vl β i)) j.k))
    (fun i i' h => by
      have h1 := vl_mono s (vl_mono α h)
      have h2 := vl_mono s (vl_mono β h)
      show max _ _ ≤ max _ _
      omega)
    (fun i _ => by
      have h1 := vl_le s (vl α i)
      have h2 := vl_le s (vl β i)
      omega)

lemma vl_sh (j : J) {p m : SimplexCategory} (α β : p ⟶ m) (s : m ⟶ ⦋j.n⦌) {i : ℕ}
    (hi : i ≤ p.len) :
    vl (sh j α β s) i = max (vl s (vl α i)) (min (vl s (vl β i)) j.k) :=
  vl_mkv _ _ _ hi

lemma sh_self (j : J) {p m : SimplexCategory} (θ : p ⟶ m) (s : m ⟶ ⦋j.n⦌) :
    sh j θ θ s = θ ≫ s := by
  apply vl_ext
  intro i hi
  rw [vl_sh j _ _ _ hi, vl_comp]
  omega

lemma comp_sh (j : J) {q p m : SimplexCategory} (θ : q ⟶ p) (α β : p ⟶ m) (s : m ⟶ ⦋j.n⦌) :
    θ ≫ sh j α β s = sh j (θ ≫ α) (θ ≫ β) s := by
  apply vl_ext
  intro i hi
  rw [vl_sh j _ _ _ hi, vl_comp, vl_sh j _ _ _ (vl_le θ i), vl_comp, vl_comp]

lemma sh_comp (j : J) {p m m' : SimplexCategory} (α β : p ⟶ m) (θ : m ⟶ m') (s : m' ⟶ ⦋j.n⦌) :
    sh j α β (θ ≫ s) = sh j (α ≫ θ) (β ≫ θ) s := by
  apply vl_ext
  intro i hi
  rw [vl_sh j _ _ _ hi, vl_sh j _ _ _ hi, vl_comp, vl_comp, vl_comp, vl_comp]

lemma sh_sh (j : J) {q p m : SimplexCategory} (α' β' : q ⟶ p) (α β : p ⟶ m) (s : m ⟶ ⦋j.n⦌)
    (h : ∀ i, vl α i ≤ vl β i) (h' : ∀ i, vl α' i ≤ vl β' i) :
    sh j α' β' (sh j α β s) = sh j (α' ≫ α) (β' ≫ β) s := by
  apply vl_ext
  intro i hi
  rw [vl_sh j _ _ _ hi, vl_sh j _ _ _ hi, vl_sh j _ _ _ (vl_le _ _), vl_sh j _ _ _ (vl_le _ _),
    vl_comp, vl_comp]
  have h1 := vl_mono s (h (vl β' i))
  have h2 := vl_mono s (vl_mono β (h' i))
  have h3 := vl_mono s (vl_mono α (h' i))
  have h4 := vl_mono s (h (vl α' i))
  omega

lemma good_of_sh {j : J} {p m : SimplexCategory} {α β : p ⟶ m} {s : m ⟶ ⦋j.n⦌}
    (h : good j (sh j α β s)) : good j s := by
  intro i hi hk
  obtain ⟨a, h1, h2⟩ := h i hi hk
  rw [vl_sh j _ _ _ h1] at h2
  by_cases h3 : vl s (vl α a) = i
  · exact ⟨_, vl_le _ _, h3⟩
  · exact ⟨vl β a, vl_le _ _, by omega⟩

end MO308404

open CategoryTheory Simplicial Opposite

namespace MO308404

noncomputable section

lemma tyext {A B : Type} {f g : A ⟶ B} (h : ∀ a, f a = g a) : f = g := by
  ext a
  exact h a

/-- simplices of the parameter object -/
structure DS (m p : SimplexCategory) : Type where
  x : p ⟶ m
  y : ∀ j : J, (m ⟶ ⦋j.n⦌) → (p ⟶ ⦋j.n⦌)
  hy : ∀ j s, ¬ good j (y j s)
  hy' : ∀ j s, ¬ good j s → y j s = x ≫ s

lemma DS.ext' {m p : SimplexCategory} {d d' : DS m p} (hx : d.x = d'.x)
    (hy : ∀ j s, good j s → d.y j s = d'.y j s) : d = d' := by
  have h : d.y = d'.y := by
    funext j s
    by_cases h : good j s
    · exact hy j s h
    · rw [d.hy' j s h, d'.hy' j s h, hx]
  cases d; cases d'
  cases hx; cases h
  rfl

/-- restriction in the simplicial direction -/
def DS.pre {m p q : SimplexCategory} (f : q ⟶ p) (d : DS m p) : DS m q where
  x := f ≫ d.x
  y j s := f ≫ d.y j s
  hy j s h := d.hy j s (good_of_comp' h)
  hy' j s h := by rw [d.hy' j s h, Category.assoc]
where
  good_of_comp' {j : J} {s} (h : good j (f ≫ d.y j s)) : good j (d.y j s) := by
    intro i hi hk
    obtain ⟨a, h1, h2⟩ := h i hi hk
    exact ⟨vl f a, vl_le f a, by rw [← vl_comp]; exact h2⟩

/-- the parameter object -/
def DObj (m : SimplexCategory) : SSet.{0} where
  obj p := DS m p.unop
  map f := ↾ fun d => DS.pre f.unop d
  map_id p := by
    ext d
    exact DS.ext' (Category.id_comp _) (fun j s _ => Category.id_comp _)
  map_comp f g := by
    ext d
    exact DS.ext' (Category.assoc _ _ _) (fun j s _ => Category.assoc _ _ _)

/-- the general operator -/
def DS.op {m p r : SimplexCategory} (α β : p ⟶ m) (d : DS p r) : DS m r where
  x := d.x ≫ β
  y j s := by
    classical
    exact if good j s then d.y j (sh j α β s) else d.y j (β ≫ s)
  hy j s := by
    split_ifs
    · exact d.hy _ _
    · exact d.hy _ _
  hy' j s h := by
    rw [if_neg h, d.hy' _ _ (fun h' => h (good_of_comp h')), Category.assoc]

lemma DS.op_x {m p r : SimplexCategory} (α β : p ⟶ m) (d : DS p r) :
    (d.op α β).x = d.x ≫ β := rfl

lemma DS.op_y {m p r : SimplexCategory} (α β : p ⟶ m) (d : DS p r) {j : J} {s : m ⟶ ⦋j.n⦌}
    (h : good j s) : (d.op α β).y j s = d.y j (sh j α β s) := by
  classical
  exact if_pos h

lemma DS.op_y' {m p r : SimplexCategory} (α β : p ⟶ m) (d : DS p r) {j : J} {s : m ⟶ ⦋j.n⦌}
    (h : ¬ good j s) : (d.op α β).y j s = d.y j (β ≫ s) := by
  classical
  exact if_neg h

lemma DS.op_self_y {m p r : SimplexCategory} (θ : p ⟶ m) (d : DS p r) {j : J} (s : m ⟶ ⦋j.n⦌) :
    (d.op θ θ).y j s = d.y j (θ ≫ s) := by
  by_cases h : good j s
  · rw [DS.op_y _ _ _ h, sh_self]
  · rw [DS.op_y' _ _ _ h]

/-- the operator as a morphism -/
def Phi {m p : SimplexCategory} (α β : p ⟶ m) : DObj p ⟶ DObj m where
  app r := ↾ fun d => DS.op α β d
  naturality r r' f := by
    ext d
    refine DS.ext' (Category.assoc _ _ _) (fun j s h => ?_)
    refine (DS.op_y α β (DS.pre (m := p) (p := r.unop) f.unop d) h).trans ?_
    exact congrArg (fun z => f.unop ≫ z) (DS.op_y (r := r.unop) α β d h).symm

/-- evaluation -/
def ev {X : SSet.{0}} {m p : SimplexCategory} (τ : DObj m ⟶ X) (d : DS m p) : X.obj (op p) :=
  τ.app (op p) d

lemma ev_ext {X : SSet.{0}} {m : SimplexCategory} {τ τ' : DObj m ⟶ X}
    (h : ∀ p (d : DS m p), ev τ d = ev τ' d) : τ = τ' := by
  ext p d
  exact h p.unop d

lemma ev_pre {X : SSet.{0}} {m p q : SimplexCategory} (τ : DObj m ⟶ X) (f : q ⟶ p)
    (d : DS m p) : ev τ (d.pre f) = X.map f.op (ev τ d) :=
  NatTrans.naturality_apply τ f.op d

lemma ev_Phi {X : SSet.{0}} {m p r : SimplexCategory} (α β : p ⟶ m) (τ : DObj m ⟶ X)
    (d : DS p r) : ev (Phi α β ≫ τ) d = ev τ (d.op α β) := rfl

lemma ev_comp {X Y : SSet.{0}} {m r : SimplexCategory} (τ : DObj m ⟶ X) (g : X ⟶ Y)
    (d : DS m r) : ev (τ ≫ g) d = g.app _ (ev τ d) := rfl

lemma Phi_id (m : SimplexCategory) : Phi (𝟙 m) (𝟙 m) = 𝟙 (DObj m) := by
  apply ev_ext
  intro p d
  refine DS.ext' (Category.comp_id _) (fun j s _ => ?_)
  show (DS.op (𝟙 m) (𝟙 m) d).y j s = d.y j s
  rw [DS.op_self_y, Category.id_comp]

/-- first composition rule -/
lemma Phi_comp {q p m : SimplexCategory} (θ : q ⟶ p) (α β : p ⟶ m) :
    Phi θ θ ≫ Phi α β = Phi (θ ≫ α) (θ ≫ β) := by
  apply ev_ext
  intro r d
  refine DS.ext' (Category.assoc _ _ _) (fun j s h => ?_)
  show (DS.op α β (DS.op θ θ d)).y j s = (DS.op (θ ≫ α) (θ ≫ β) d).y j s
  rw [DS.op_y _ _ _ h, DS.op_y _ _ _ h, DS.op_self_y, comp_sh]

/-- the functor -/
def TObj (X : SSet.{0}) : SSet.{0} where
  obj m := DObj m.unop ⟶ X
  map f := ↾ fun τ => Phi f.unop f.unop ≫ τ
  map_id m := by
    refine tyext fun τ => ?_
    show Phi (𝟙 _) (𝟙 _) ≫ τ = τ
    rw [Phi_id, Category.id_comp]
  map_comp f g := by
    refine tyext fun τ => ?_
    show Phi (g.unop ≫ f.unop) (g.unop ≫ f.unop) ≫ τ = Phi g.unop g.unop ≫ Phi f.unop f.unop ≫ τ
    rw [← Category.assoc, Phi_comp]

/-- the functor -/
def T : SSet.{0} ⥤ SSet.{0} where
  obj := TObj
  map g :=
    { app := fun m => ↾ fun τ => τ ≫ g
      naturality := fun m m' f => by
        refine tyext fun τ => ?_
        exact Category.assoc (Phi f.unop f.unop) (show DObj m.unop ⟶ _ from τ) g }
  map_id X := by
    ext m τ
    exact Category.comp_id _
  map_comp f g := by
    ext m τ
    exact (Category.assoc _ _ _).symm

/-- the projection to the simplex -/
def iotaApp {X : SSet.{0}} {m : SimplexCategory} (x : X.obj (op m)) : DObj m ⟶ X where
  app p := ↾ fun d : DS m p.unop => X.map d.x.op x
  naturality p q f := by
    ext d
    show X.map (f.unop ≫ d.x).op x = X.map f (X.map d.x.op x)
    rw [op_comp, X.map_comp]
    rfl

lemma ev_iota {X : SSet.{0}} {m p : SimplexCategory} (x : X.obj (op m)) (d : DS m p) :
    ev (iotaApp x) d = X.map d.x.op x := rfl

/-- the unit -/
def iota : 𝟭 SSet.{0} ⟶ T where
  app X :=
    { app := fun m => ↾ fun x => iotaApp x
      naturality := fun m m' f => by
        ext x
        apply ev_ext
        intro p d
        show X.map d.x.op (X.map f x) = X.map (d.x ≫ f.unop).op x
        rw [op_comp, X.map_comp]
        rfl }
  naturality X Y g := by
    ext m x
    apply ev_ext
    intro p d
    show Y.map d.x.op (g.app m x) = g.app _ (X.map d.x.op x)
    exact (NatTrans.naturality_apply g d.x.op x).symm

/-- the constant map to the first vertex is not good -/
lemma not_good_const {j : J} {p : SimplexCategory} (s : p ⟶ ⦋j.n⦌) (h : ∀ a, vl s a = 0) :
    ¬ good j s := by
  intro hg
  obtain ⟨a, _, h2⟩ := hg j.n le_rfl (by have := j.hn; omega)
  have := h a
  have := j.hn
  omega

/-- the zero operator -/
def zr (p : SimplexCategory) (n : ℕ) : p ⟶ ⦋n⦌ :=
  mkv (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ _ => Nat.zero_le _)

lemma vl_zr (p : SimplexCategory) (n a : ℕ) : vl (zr p n) a = 0 := rfl

/-- a canonical simplex over a given one -/
def DS.sec {m p : SimplexCategory} (x : p ⟶ m) : DS m p where
  x := x
  y j s := by
    classical
    exact if good j s then zr p j.n else x ≫ s
  hy j s := by
    split_ifs with h
    · exact not_good_const _ (vl_zr p j.n)
    · exact fun h' => h (good_of_comp h')
  hy' j s h := if_neg h

lemma DS.pre_sec {m p q : SimplexCategory} (f : q ⟶ p) (x : p ⟶ m) :
    (DS.sec x).pre f = DS.sec (f ≫ x) := by
  classical
  refine DS.ext' rfl (fun j s h => ?_)
  show f ≫ (if good j s then zr p j.n else x ≫ s) = if good j s then zr q j.n else _
  rw [if_pos h, if_pos h]
  apply vl_ext
  intro i _
  rw [vl_comp, vl_zr, vl_zr]

lemma ev_iota_sec {X : SSet.{0}} {m : SimplexCategory} (x : X.obj (op m)) :
    ev (iotaApp x) (DS.sec (𝟙 m)) = x := by
  rw [ev_iota]
  show X.map (𝟙 m).op x = x
  rw [op_id, X.map_id]
  rfl

instance (X : SSet.{0}) : Mono (iota.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  intro x x' h
  have h' : iotaApp (m := m.unop) x = iotaApp (m := m.unop) x' := h
  rw [← ev_iota_sec (m := m.unop) x, ← ev_iota_sec (m := m.unop) x', h']

end

end MO308404

open CategoryTheory Simplicial Opposite

namespace MO308404

noncomputable section

/-- coordinates -/
abbrev Ix (m : SimplexCategory) : Type := Σ j : J, (m ⟶ ⦋j.n⦌)

/-- good coordinates -/
def gd {m : SimplexCategory} (i : Ix m) : Prop := good i.1 i.2

/-- the coordinates on which a map depends -/
def supp {X : SSet.{0}} {m : SimplexCategory} (τ : DObj m ⟶ X) : Set (Ix m) :=
  {i | gd i ∧ ∃ (p : SimplexCategory) (d d' : DS m p), d.x = d'.x ∧
    (∀ i' : Ix m, i' ≠ i → d.y i'.1 i'.2 = d'.y i'.1 i'.2) ∧ ev τ d ≠ ev τ d'}

lemma good_bound {j : J} {m : SimplexCategory} {s : m ⟶ ⦋j.n⦌} (h : good j s) :
    j.n ≤ m.len + 1 := by
  classical
  have h1 : (Finset.range (j.n + 1)).erase j.k ⊆ (Finset.range (m.len + 1)).image (vl s) := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    obtain ⟨a, ha, h2⟩ := h i (by omega) hi.1
    exact Finset.mem_image.2 ⟨a, Finset.mem_range.2 (by omega), h2⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by have := j.hn; omega)),
    Finset.card_range, Finset.card_range] at h2
  omega

lemma finite_J (N : ℕ) : Finite {j : J // j.n ≤ N} := by
  refine Finite.of_injective
    (β := Fin (N + 1) × Fin (N + 1))
    (fun j => (⟨j.1.n, by have := j.2; omega⟩, ⟨j.1.k, by have := j.2; have := j.1.hn; omega⟩)) ?_
  rintro ⟨⟨n, k, _, _⟩, _⟩ ⟨⟨n', k', _, _⟩, _⟩ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

lemma finite_hom (m p : SimplexCategory) : Finite (m ⟶ p) := by
  refine Finite.of_injective (β := Fin (m.len + 1) → Fin (p.len + 1))
    (fun f => fun i => f.toOrderHom i) ?_
  intro f g h
  apply vl_ext
  intro i hi
  have h1 := vl_coe f ⟨i, by omega⟩
  have h2 := vl_coe g ⟨i, by omega⟩
  have h3 := congrFun h ⟨i, by omega⟩
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

lemma finite_gd (m : SimplexCategory) : (Set.ofPred (fun i : Ix m => gd i)).Finite := by
  have := finite_J (m.len + 1)
  have := fun p => finite_hom m p
  let f : (Σ j : {j : J // j.n ≤ m.len + 1}, (m ⟶ ⦋j.1.n⦌)) → Ix m := fun i => ⟨i.1.1, i.2⟩
  refine (Set.finite_range f).subset ?_
  rintro ⟨j, s⟩ h
  exact ⟨⟨⟨j, good_bound h⟩, s⟩, rfl⟩

lemma supp_gd {X : SSet.{0}} {m : SimplexCategory} {τ : DObj m ⟶ X} {i : Ix m}
    (h : i ∈ supp τ) : gd i := h.1

lemma supp_finite {X : SSet.{0}} {m : SimplexCategory} (τ : DObj m ⟶ X) : (supp τ).Finite :=
  (finite_gd m).subset fun _ h => h.1

/-- change of one coordinate -/
def DS.upd {m p : SimplexCategory} (d d' : DS m p) (i : Ix m) (hi : gd i) : DS m p where
  x := d'.x
  y j s := by
    classical
    exact if (⟨j, s⟩ : Ix m) = i then d.y j s else d'.y j s
  hy j s := by
    split_ifs
    · exact d.hy _ _
    · exact d'.hy _ _
  hy' j s h := by
    rw [if_neg, d'.hy' _ _ h]
    rintro rfl
    exact h hi

lemma DS.upd_pos {m p : SimplexCategory} (d d' : DS m p) (i : Ix m) (hi : gd i) :
    (d.upd d' i hi).y i.1 i.2 = d.y i.1 i.2 := by
  classical
  exact if_pos rfl

lemma DS.upd_neg {m p : SimplexCategory} (d d' : DS m p) (i : Ix m) (hi : gd i) (i' : Ix m)
    (h : i' ≠ i) : (d.upd d' i hi).y i'.1 i'.2 = d'.y i'.1 i'.2 := by
  classical
  exact if_neg h

lemma ev_eq_aux {X : SSet.{0}} {m : SimplexCategory} (τ : DObj m ⟶ X) {p : SimplexCategory}
    (d : DS m p) (F : Finset (Ix m)) (hF : ∀ i ∈ F, gd i) :
    ∀ d' : DS m p, d.x = d'.x → (∀ i ∈ supp τ, d.y i.1 i.2 = d'.y i.1 i.2) →
      (∀ i, i ∉ F → d.y i.1 i.2 = d'.y i.1 i.2) → ev τ d = ev τ d' := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro d' hx _ h
    rw [DS.ext' hx (fun j s _ => h ⟨j, s⟩ (Finset.notMem_empty _))]
  | insert a F ha ih =>
    intro d' hx hs h
    have hga : gd a := hF a (Finset.mem_insert_self _ _)
    have h1 : ev τ d = ev τ (d.upd d' a hga) := by
      refine ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) _ hx ?_ ?_
      · intro i hi
        by_cases hia : i = a
        · subst hia
          rw [DS.upd_pos]
        · rw [DS.upd_neg _ _ _ _ _ hia, hs i hi]
      · intro i hi
        by_cases hia : i = a
        · subst hia
          rw [DS.upd_pos]
        · rw [DS.upd_neg _ _ _ _ _ hia]
          exact h i (by simp [hia, hi])
    rw [h1]
    by_cases has : a ∈ supp τ
    · congr 1
      refine DS.ext' rfl (fun j s _ => ?_)
      by_cases hia : (⟨j, s⟩ : Ix m) = a
      · subst hia
        rw [DS.upd_pos d d' ⟨j, s⟩ hga]
        exact hs _ has
      · exact DS.upd_neg d d' a hga ⟨j, s⟩ hia
    · by_contra hne
      exact has ⟨hga, p, d.upd d' a hga, d', rfl,
        fun i' hi' => DS.upd_neg _ _ _ _ _ hi', hne⟩

/-- a map depends only on its support -/
lemma ev_eq {X : SSet.{0}} {m : SimplexCategory} (τ : DObj m ⟶ X) {p : SimplexCategory}
    {d d' : DS m p} (hx : d.x = d'.x) (h : ∀ i ∈ supp τ, d.y i.1 i.2 = d'.y i.1 i.2) :
    ev τ d = ev τ d' := by
  refine ev_eq_aux τ d (finite_gd m).toFinset (fun i hi => (finite_gd m).mem_toFinset.1 hi) d' hx h ?_
  intro i hi
  have hi' : ¬ good i.1 i.2 := fun h' => hi ((finite_gd m).mem_toFinset.2 h')
  rw [d.hy' _ _ hi', d'.hy' _ _ hi', hx]

/-- the shift of coordinates -/
def shi {p m : SimplexCategory} (α β : p ⟶ m) (i : Ix m) : Ix p := ⟨i.1, sh i.1 α β i.2⟩

lemma supp_Phi {X : SSet.{0}} {p m : SimplexCategory} (α β : p ⟶ m) (τ : DObj m ⟶ X) :
    supp (Phi α β ≫ τ) ⊆ shi α β '' supp τ := by
  rintro i ⟨hi, r, d, d', hx, hy, hne⟩
  by_contra hc
  apply hne
  rw [ev_Phi, ev_Phi]
  refine ev_eq τ (by rw [DS.op_x, DS.op_x, hx]) ?_
  rintro ⟨j, s⟩ hs
  have hg : good j s := hs.1
  show (d.op α β).y j s = (d'.op α β).y j s
  rw [DS.op_y _ _ _ hg, DS.op_y _ _ _ hg]
  exact hy ⟨j, sh j α β s⟩ (fun h => hc ⟨⟨j, s⟩, hs, h⟩)

lemma supp_Phi_ncard {X : SSet.{0}} {p m : SimplexCategory} (α β : p ⟶ m) (τ : DObj m ⟶ X) :
    (supp (Phi α β ≫ τ)).ncard ≤ (supp τ).ncard :=
  (Set.ncard_le_ncard (supp_Phi α β τ) ((supp_finite τ).image _)).trans
    (Set.ncard_image_le (supp_finite τ))

lemma supp_iota {X : SSet.{0}} {m : SimplexCategory} (x : X.obj (op m)) :
    supp (iotaApp x) = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, p, d, d', hx, _, h⟩
  exact h (by rw [ev_iota, ev_iota, hx])

lemma eq_iota {X : SSet.{0}} {m : SimplexCategory} {τ : DObj m ⟶ X} (h : supp τ = ∅) :
    τ = iotaApp (ev τ (DS.sec (𝟙 m))) := by
  apply ev_ext
  intro p d
  rw [ev_iota, ← ev_pre, DS.pre_sec, Category.comp_id]
  refine ev_eq τ rfl ?_
  intro i hi
  rw [h] at hi
  exact hi.elim

/-- congruence for operators -/
lemma Phi_congr {X : SSet.{0}} {p q m : SimplexCategory} (α' β' : q ⟶ p) (α β : p ⟶ m)
    (τ : DObj m ⟶ X) (hα : ∀ i, vl α i ≤ vl β i) (hα' : ∀ i, vl α' i ≤ vl β' i)
    (h : ∀ i ∈ supp τ, good i.1 (sh i.1 α β i.2)) :
    Phi α' β' ≫ Phi α β ≫ τ = Phi (α' ≫ α) (β' ≫ β) ≫ τ := by
  apply ev_ext
  intro r d
  rw [ev_Phi, ev_Phi, ev_Phi]
  refine ev_eq τ ?_ ?_
  · rw [DS.op_x, DS.op_x, DS.op_x, Category.assoc]
  · intro i hi
    rw [DS.op_y _ _ _ hi.1, DS.op_y _ _ _ (h i hi), DS.op_y _ _ _ hi.1, sh_sh]
    · assumption
    · assumption

/-- congruence for operators -/
lemma Phi_congr' {X : SSet.{0}} {p q m : SimplexCategory} (α' β' : q ⟶ p) (θ : p ⟶ m)
    (τ : DObj m ⟶ X) (h : ∀ i ∈ supp τ, good i.1 (θ ≫ i.2)) :
    Phi α' β' ≫ Phi θ θ ≫ τ = Phi (α' ≫ θ) (β' ≫ θ) ≫ τ := by
  apply ev_ext
  intro r d
  rw [ev_Phi, ev_Phi, ev_Phi]
  refine ev_eq τ ?_ ?_
  · rw [DS.op_x, DS.op_x, DS.op_x, Category.assoc]
  · intro i hi
    rw [DS.op_self_y, DS.op_y _ _ _ (h i hi), DS.op_y _ _ _ hi.1, sh_comp]

/-- change of operators -/
lemma Phi_congr₂ {X : SSet.{0}} {p m : SimplexCategory} {α β α' β' : p ⟶ m}
    (τ : DObj m ⟶ X) (hβ : β = β') (h : ∀ i ∈ supp τ, sh i.1 α β i.2 = sh i.1 α' β' i.2) :
    Phi α β ≫ τ = Phi α' β' ≫ τ := by
  apply ev_ext
  intro r d
  rw [ev_Phi, ev_Phi]
  refine ev_eq τ (by rw [DS.op_x, DS.op_x, hβ]) ?_
  intro i hi
  rw [DS.op_y _ _ _ hi.1, DS.op_y _ _ _ hi.1, h i hi]

end

end MO308404

open CategoryTheory Simplicial Opposite

namespace MO308404

noncomputable section

/-- degeneracy -/
def sg (m b : ℕ) : ⦋m + 1⦌ ⟶ ⦋m⦌ :=
  mkv (fun i => min m (if i ≤ b then i else i - 1))
    (fun i j h => by
      show min m _ ≤ min m _
      split_ifs <;> omega)
    (fun i _ => Nat.min_le_left _ _)

/-- face -/
def dl (m b : ℕ) : ⦋m⦌ ⟶ ⦋m + 1⦌ :=
  mkv (fun i => if i < b then i else i + 1)
    (fun i j h => by
      show (if i < b then i else i + 1) ≤ (if j < b then j else j + 1)
      split_ifs <;> omega)
    (fun i hi => by
      have hi : i ≤ m := hi
      show (if i < b then i else i + 1) ≤ m + 1
      split_ifs <;> omega)

lemma vl_sg {m b i : ℕ} (hb : b ≤ m) (hi : i ≤ m + 1) :
    vl (sg m b) i = if i ≤ b then i else i - 1 := by
  refine (vl_mkv (a := ⦋m + 1⦌) _ _ _ hi).trans ?_
  show min m _ = _
  split_ifs <;> omega

lemma vl_dl {m b i : ℕ} (hi : i ≤ m) :
    vl (dl m b) i = if i < b then i else i + 1 := by
  exact vl_mkv (a := ⦋m⦌) _ _ _ hi

lemma hext {m n : ℕ} {f g : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (h : ∀ i, i ≤ m → vl f i = vl g i) : f = g := vl_ext h

lemma vl_le' {m n : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (i : ℕ) : vl f i ≤ n := vl_le f i

lemma dl_sg {m b : ℕ} (h : b ≤ m) : dl m b ≫ sg m b = 𝟙 _ := by
  apply hext
  intro i hi
  rw [vl_comp, vl_sg h (vl_le' _ _), vl_dl hi, vl_id _ hi]
  split_ifs <;> omega

lemma dl_sg' {m b : ℕ} (h : b ≤ m) (hb : 1 ≤ b) : dl m b ≫ sg m (b - 1) = 𝟙 _ := by
  apply hext
  intro i hi
  rw [vl_comp, vl_sg (by omega) (vl_le' _ _), vl_dl hi, vl_id _ hi]
  split_ifs <;> omega

variable {X : SSet.{0}}

/-- the cut of a map -/
def IsCut {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (b : ℕ) : Prop :=
  (∃ i ∈ supp τ, i.1.k < vl i.2 b) ∧ ∀ i ∈ supp τ, ∀ a, a < b → vl i.2 a ≤ i.1.k

lemma IsCut.pos {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) : 1 ≤ b := by
  obtain ⟨⟨i, hi, h1⟩, _⟩ := h
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [good_zero hi.1] at h1
    omega
  · exact hb

lemma IsCut.le {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) : b ≤ m := by
  obtain ⟨⟨i, hi, h1⟩, h2⟩ := h
  by_contra hb
  have h3 := h2 i hi m (by omega)
  have h4 : vl i.2 m = i.1.n := good_last hi.1
  have := i.1.hn
  omega

lemma IsCut.unique {m b b' : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (h' : IsCut τ b') :
    b = b' := by
  obtain ⟨⟨i, hi, h1⟩, h2⟩ := h
  obtain ⟨⟨i', hi', h1'⟩, h2'⟩ := h'
  rcases lt_trichotomy b b' with hb | hb | hb
  · have := h2' i hi b hb
    omega
  · exact hb
  · have := h2 i' hi' b' hb
    omega

lemma exists_isCut {m : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : (supp τ).Nonempty) : ∃ b, IsCut τ b := by
  classical
  have h1 : ∃ b, ∃ i ∈ supp τ, i.1.k < vl i.2 b := by
    obtain ⟨i, hi⟩ := h
    refine ⟨m, i, hi, ?_⟩
    have h4 : vl i.2 m = i.1.n := good_last hi.1
    have := i.1.hn
    omega
  refine ⟨Nat.find h1, Nat.find_spec h1, ?_⟩
  intro i hi a ha
  by_contra hc
  exact Nat.find_min h1 ha ⟨i, hi, by omega⟩

/-- the filler -/
def up {m : ℕ} (b : ℕ) (τ : DObj ⦋m⦌ ⟶ X) : DObj ⦋m + 1⦌ ⟶ X :=
  Phi (sg m (b - 1)) (sg m b) ≫ τ

lemma Phi_comp' {q p m : SimplexCategory} (θ : q ⟶ p) (α β : p ⟶ m) (τ : DObj m ⟶ X) :
    Phi θ θ ≫ Phi α β ≫ τ = Phi (θ ≫ α) (θ ≫ β) ≫ τ := by
  rw [← Category.assoc, Phi_comp]

lemma Phi_id' {m : SimplexCategory} (τ : DObj m ⟶ X) : Phi (𝟙 m) (𝟙 m) ≫ τ = τ := by
  rw [Phi_id, Category.id_comp]

lemma dl_up {m b : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (hb : 1 ≤ b) (hm : b ≤ m) :
    Phi (dl m b) (dl m b) ≫ up b τ = τ := by
  unfold up
  rw [Phi_comp', dl_sg hm, dl_sg' hm hb, Phi_id']

lemma supp_up {m b : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (hb : 1 ≤ b) (hm : b ≤ m) :
    supp (up b τ) = shi (sg m (b - 1)) (sg m b) '' supp τ := by
  refine Set.eq_of_subset_of_ncard_le (supp_Phi _ _ τ) ?_ ((supp_finite τ).image _)
  refine (Set.ncard_image_le (supp_finite τ)).trans ?_
  have h := supp_Phi_ncard (dl m b) (dl m b) (up b τ)
  rwa [dl_up τ hb hm] at h

lemma ncard_up {m b : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (hb : 1 ≤ b) (hm : b ≤ m) :
    (supp (up b τ)).ncard = (supp τ).ncard := by
  refine le_antisymm (supp_Phi_ncard _ _ τ) ?_
  have h := supp_Phi_ncard (dl m b) (dl m b) (up b τ)
  rwa [dl_up τ hb hm] at h

lemma sg_le {m b : ℕ} (_ : b ≤ m) (i : ℕ) : vl (sg m (b - 1)) i ≤ vl (sg m b) i := by
  show min m _ ≤ min m _
  split_ifs <;> omega

lemma IsCut.up {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) : IsCut (up b τ) (b + 1) := by
  have hb := h.pos
  have hm := h.le
  obtain ⟨⟨i, hi, h1⟩, h2⟩ := h
  rw [IsCut, supp_up τ hb hm]
  refine ⟨⟨_, ⟨i, hi, rfl⟩, ?_⟩, ?_⟩
  · show i.1.k < vl (sh _ _ _ _) (b + 1)
    rw [vl_sh _ _ _ _ (show b + 1 ≤ m + 1 by omega), vl_sg (by omega) (by omega),
      vl_sg (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
    exact lt_max_of_lt_left h1
  · rintro _ ⟨t, ht, rfl⟩ a ha
    show vl (sh _ _ _ _) a ≤ t.1.k
    rw [vl_sh _ _ _ _ (show a ≤ m + 1 by omega), vl_sg (by omega) (by omega)]
    refine max_le (h2 t ht _ ?_) (min_le_right _ _)
    split_ifs <;> omega

/-- the fillers -/
inductive TypeI' : (m : ℕ) → (DObj ⦋m⦌ ⟶ X) → Prop where
  | mk {m b : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (h : IsCut τ b) : TypeI' (m + 1) (up b τ)

/-- the fillers -/
abbrev TypeI {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) : Prop := TypeI' m τ

/-- key lemma C -/
lemma typeI_of_face {m b j : ℕ} {y : DObj ⦋m⦌ ⟶ X} (hy : IsCut y b) (hj : j < b)
    (hc : (supp y).ncard ≤ (supp (Phi (dl m j) (dl m j) ≫ up b y)).ncard) :
    TypeI (Phi (dl m j) (dl m j) ≫ up b y) := by
  have hb := hy.pos
  have hm := hy.le
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hx : Phi (dl (m + 1) j) (dl (m + 1) j) ≫ up b y =
      Phi (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) ≫ y := by
    unfold up
    rw [Phi_comp']
  have hs : supp (Phi (dl (m + 1) j) (dl (m + 1) j) ≫ up b y) =
      shi (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) '' supp y := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ((supp_finite y).image _)
    · rw [hx]
      exact supp_Phi _ _ y
    · exact (Set.ncard_image_le (supp_finite y)).trans hc
  have hg : ∀ t ∈ supp y,
      good t.1 (sh t.1 (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) t.2) := by
    intro t ht
    have : shi (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) t ∈
        supp (Phi (dl (m + 1) j) (dl (m + 1) j) ≫ up b y) := by
      rw [hs]
      exact ⟨t, ht, rfl⟩
    exact this.1
  have va : ∀ i, i ≤ m + 1 → vl (dl (m + 1) j ≫ sg (m + 1) (b - 1)) i =
      if i < j then i else if i + 1 ≤ b - 1 then i + 1 else i := by
    intro i hi
    rw [vl_comp, vl_sg (by omega) (vl_le' _ _), vl_dl hi]
    split_ifs <;> omega
  have ve : ∀ i, i ≤ m + 1 → vl (dl (m + 1) j ≫ sg (m + 1) b) i =
      if i < j then i else if i + 1 ≤ b then i + 1 else i := by
    intro i hi
    rw [vl_comp, vl_sg (by omega) (vl_le' _ _), vl_dl hi]
    split_ifs <;> omega
  obtain ⟨⟨t, ht, h1⟩, h2⟩ := hy
  by_cases hb2 : b = 1
  · exfalso
    subst hb2
    obtain rfl : j = 0 := by omega
    have h3 := good_zero (hg t ht)
    rw [vl_sh _ _ _ _ (Nat.zero_le _), ve 0 (by omega), if_neg (by omega), if_pos (by omega)] at h3
    have := t.1.h0
    have h4 : vl t.2 (0 + 1) = vl t.2 1 := rfl
    omega
  · have hsh : ∀ t ∈ supp y,
        sh t.1 (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) t.2 =
        sh t.1 (sg m (b - 1 - 1) ≫ dl m j) (sg m (b - 1) ≫ dl m j) t.2 := by
      intro t ht
      apply hext
      intro i hi
      rw [vl_sh _ _ _ _ hi, vl_sh _ _ _ _ hi, va i hi, ve i hi, vl_comp, vl_comp,
        vl_dl (vl_le' _ _), vl_dl (vl_le' _ _), vl_sg (by omega) hi, vl_sg (by omega) hi]
      by_cases hij : i = b - 1 ∧ j = b - 1
      · obtain ⟨rfl, rfl⟩ := hij
        have key : ∀ A B C D, A = b - 1 → B = b → C = b - 1 - 1 → D = b →
            max (vl t.2 A) (min (vl t.2 B) t.1.k) = max (vl t.2 C) (min (vl t.2 D) t.1.k) := by
          intro A B C D hA hB hC hD
          rw [hA, hB, hC, hD]
          have h5 := h2 t ht (b - 1) (by omega)
          have h6 := vl_mono t.2 (show b - 1 - 1 ≤ b - 1 by omega)
          have h7 := vl_mono t.2 (show b - 1 ≤ b by omega)
          omega
        apply key <;> split_ifs <;> omega
      · congr 2
        · split_ifs <;> omega
        · congr 1
          split_ifs <;> omega
    have hsg : dl (m + 1) j ≫ sg (m + 1) b = sg m (b - 1) ≫ dl m j := by
      apply hext
      intro i hi
      rw [ve i hi, vl_comp, vl_dl (vl_le' _ _), vl_sg (by omega) hi]
      split_ifs <;> omega
    have hxx : Phi (dl (m + 1) j) (dl (m + 1) j) ≫ up b y =
        up (b - 1) (Phi (dl m j) (dl m j) ≫ y) := by
      unfold up
      rw [Phi_comp', Phi_congr' _ _ (dl m j) y]
      · exact Phi_congr₂ y hsg hsh
      · intro t ht
        have h3 := hg t ht
        rw [hsh t ht, ← sh_comp] at h3
        exact good_of_sh h3
    have hcut : IsCut (Phi (dl m j) (dl m j) ≫ y) (b - 1) := by
      constructor
      · have h3 : shi (dl (m + 1) j ≫ sg (m + 1) (b - 1)) (dl (m + 1) j ≫ sg (m + 1) b) t ∈
            supp (Phi (dl (m + 1) j) (dl (m + 1) j) ≫ up b y) := by
          rw [hs]
          exact ⟨t, ht, rfl⟩
        rw [hxx] at h3
        obtain ⟨u, hu, h4⟩ := supp_Phi _ _ _ h3
        obtain ⟨j', u⟩ := u
        obtain ⟨j'', t⟩ := t
        obtain rfl : j' = j'' := congrArg Sigma.fst h4
        have h5 := eq_of_heq (Sigma.mk.inj h4).2
        refine ⟨_, hu, ?_⟩
        have h6 := congrArg (fun z => vl z b) h5
        dsimp only at h6 h1 ⊢
        rw [vl_sh _ _ _ _ (show b ≤ m + 1 by omega), vl_sh _ _ _ _ (show b ≤ m + 1 by omega),
          va b (by omega), ve b (by omega), vl_sg (by omega) (by omega),
          vl_sg (by omega) (by omega)] at h6
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega)] at h6
        omega
      · intro u hu a ha
        obtain ⟨t', ht', rfl⟩ := supp_Phi _ _ _ hu
        show vl (sh _ _ _ _) a ≤ t'.1.k
        rw [sh_self, vl_comp, vl_dl (by omega)]
        refine h2 t' ht' _ ?_
        split_ifs <;> omega
    rw [hxx]
    exact TypeI'.mk _ hcut

/-- degenerate maps -/
def Deg {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) : Prop :=
  ∃ (m' : ℕ) (_ : m' < m) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋m'⦌) (ρ : DObj ⦋m'⦌ ⟶ X),
    τ = Phi θ θ ≫ ρ

lemma supp_face {q p : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋p⦌) (τ : DObj ⦋p⦌ ⟶ X) {v : Ix ⦋q⦌}
    (hv : v ∈ supp (Phi θ θ ≫ τ)) : ∃ u ∈ supp τ, v = ⟨u.1, θ ≫ u.2⟩ := by
  obtain ⟨u, hu, rfl⟩ := supp_Phi _ _ _ hv
  refine ⟨u, hu, ?_⟩
  unfold shi
  rw [sh_self]

lemma typeI_of_face_eq {m b j : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (hy : IsCut τ b) (hj : j < b)
    (h : Phi (dl m j) (dl m j) ≫ up b τ = τ) : TypeI τ := by
  have := typeI_of_face hy hj (by rw [h])
  rwa [h] at this

/-- L4 -/
lemma up_nondeg {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (hd : ¬ Deg τ) (hI : ¬ TypeI τ)
    {j : ℕ} (hj : j ≤ m) (ρ : DObj ⦋m⦌ ⟶ X) : up b τ ≠ Phi (sg m j) (sg m j) ≫ ρ := by
  intro he
  have hb := h.pos
  have hm := h.le
  have h1 : τ = Phi (dl m b ≫ sg m j) (dl m b ≫ sg m j) ≫ ρ := by
    rw [← Phi_comp', ← he, dl_up τ hb hm]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases lt_trichotomy j b with hjb | rfl | hjb
  · by_cases hj' : j = b - 1
    · subst hj'
      apply hI
      refine typeI_of_face_eq (j := b - 1) h (by omega) ?_
      rw [he, Phi_comp', dl_sg (by omega), Phi_id']
      rw [dl_sg' hm hb, Phi_id'] at h1
      exact h1.symm
    · apply hd
      refine ⟨m, by omega, sg m j, Phi (dl m (b - 1)) (dl m (b - 1)) ≫ ρ, ?_⟩
      rw [Phi_comp', h1]
      have : dl (m + 1) b ≫ sg (m + 1) j = sg m j ≫ dl m (b - 1) := by
        apply hext
        intro i hi
        rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_dl hi, vl_dl (vl_le' _ _),
          vl_sg (by omega) hi]
        split_ifs <;> omega
      rw [this]
  · obtain ⟨⟨v, hv, h2⟩, h3⟩ := h.up
    have h4 := h3 v hv j (by omega)
    rw [he] at hv
    obtain ⟨u, hu, rfl⟩ := supp_face _ _ hv
    dsimp only at h2 h4
    rw [vl_comp, vl_sg (by omega) (by omega)] at h2 h4
    rw [if_pos (by omega)] at h4
    rw [if_neg (by omega)] at h2
    have : j + 1 - 1 = j := by omega
    rw [this] at h2
    omega
  · apply hd
    refine ⟨m, by omega, sg m (j - 1), Phi (dl m b) (dl m b) ≫ ρ, ?_⟩
    rw [Phi_comp', h1]
    have : dl (m + 1) b ≫ sg (m + 1) j = sg m (j - 1) ≫ dl m b := by
      apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_dl hi, vl_dl (vl_le' _ _),
        vl_sg (by omega) hi]
      split_ifs <;> omega
    rw [this]

/-- L5 -/
lemma up_deg_of_typeI {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (hI : TypeI τ) :
    Deg (up b τ) := by
  cases hI with
  | @mk m c ρ hρ =>
    have hb := hρ.pos
    have hm := hρ.le
    obtain rfl := h.unique hρ.up
    refine ⟨m + 1, by omega, sg (m + 1) c, up c ρ, ?_⟩
    have h1 : up (c + 1) (up c ρ) = Phi (sg (m + 1) c ≫ sg m (c - 1)) (sg (m + 1) (c + 1) ≫ sg m c)
        ≫ ρ := by
      refine Phi_congr _ _ _ _ ρ (fun i => sg_le hm i)
        (fun i => sg_le (b := c + 1) (by omega) i) ?_
      intro i hi
      have : shi (sg m (c - 1)) (sg m c) i ∈ supp (up c ρ) := by
        rw [supp_up ρ hb hm]
        exact ⟨i, hi, rfl⟩
      exact this.1
    have h2 : sg (m + 1) (c + 1) ≫ sg m c = sg (m + 1) c ≫ sg m c := by
      apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_sg (by omega) (vl_le' _ _),
        vl_sg (by omega) hi, vl_sg (by omega) hi]
      split_ifs <;> omega
    rw [h1, h2, ← Phi_comp']
    rfl

lemma sg_surj {m b : ℕ} (hb : b ≤ m) : ∀ i, i ≤ (⦋m⦌ : SimplexCategory).len →
    ∃ a, a ≤ (⦋m + 1⦌ : SimplexCategory).len ∧ vl (sg m b) a = i := by
  intro i hi
  have hi : i ≤ m := hi
  by_cases h : i ≤ b
  · refine ⟨i, show i ≤ m + 1 by omega, ?_⟩
    rw [vl_sg hb (by omega), if_pos h]
  · refine ⟨i + 1, show i + 1 ≤ m + 1 by omega, ?_⟩
    rw [vl_sg hb (by omega), if_neg (by omega)]
    omega

/-- L6 -/
lemma up_deg_of_deg {m b j : ℕ} {ρ : DObj ⦋m⦌ ⟶ X} (hj : j ≤ m)
    (h : IsCut (Phi (sg m j) (sg m j) ≫ ρ) b) :
    Deg (up b (Phi (sg m j) (sg m j) ≫ ρ)) := by
  have hb := h.pos
  have hm := h.le
  have hjb : j ≠ b - 1 := by
    rintro rfl
    obtain ⟨⟨v, hv, h2⟩, h3⟩ := h
    have h4 := h3 v hv (b - 1) (by omega)
    obtain ⟨u, hu, rfl⟩ := supp_face _ _ hv
    dsimp only at h2 h4
    rw [vl_comp, vl_sg (by omega) (by omega)] at h2 h4
    rw [if_pos (by omega)] at h4
    rw [if_neg (by omega)] at h2
    omega
  have h1 : up b (Phi (sg m j) (sg m j) ≫ ρ) =
      Phi (sg (m + 1) (b - 1) ≫ sg m j) (sg (m + 1) b ≫ sg m j) ≫ ρ :=
    Phi_congr' _ _ _ _ (fun i hi => good_comp_of_surj hi.1 (sg_surj hj))
  rw [h1]
  by_cases hbj : b ≤ j
  · refine ⟨m + 1, by omega, sg (m + 1) (j + 1), Phi (sg m (b - 1)) (sg m b) ≫ ρ, ?_⟩
    rw [Phi_comp']
    congr 2
    · apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_sg (by omega) (vl_le' _ _),
        vl_sg (by omega) hi, vl_sg (by omega) hi]
      split_ifs <;> omega
    · apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_sg (by omega) (vl_le' _ _),
        vl_sg (by omega) hi, vl_sg (by omega) hi]
      split_ifs <;> omega
  · refine ⟨m + 1, by omega, sg (m + 1) j, Phi (sg m (b - 1 - 1)) (sg m (b - 1)) ≫ ρ, ?_⟩
    rw [Phi_comp']
    congr 2
    · apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_sg (by omega) (vl_le' _ _),
        vl_sg (by omega) hi, vl_sg (by omega) hi]
      split_ifs <;> omega
    · apply hext
      intro i hi
      rw [vl_comp, vl_comp, vl_sg (by omega) (vl_le' _ _), vl_sg (by omega) (vl_le' _ _),
        vl_sg (by omega) hi, vl_sg (by omega) hi]
      split_ifs <;> omega

/-- L7 -/
lemma up_inj {m b b' : ℕ} {τ τ' : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (h' : IsCut τ' b')
    (he : up b τ = up b' τ') : τ = τ' := by
  have h1 := h.up
  rw [he] at h1
  have h2 := h1.unique h'.up
  obtain rfl : b = b' := by omega
  rw [← dl_up τ h.pos h.le, he, dl_up τ' h'.pos h'.le]

/-- L9, second part -/
lemma cut_face {m b c j : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (hj : b < j)
    (hc : IsCut (Phi (dl m j) (dl m j) ≫ up b τ) c) : b < c := by
  have hm := h.le
  obtain ⟨⟨v, hv, h2⟩, _⟩ := hc
  obtain ⟨u, hu, rfl⟩ := supp_face _ _ hv
  have h3 := h.up.2 u hu b (by omega)
  by_contra hcb
  dsimp only at h2
  rw [vl_comp, vl_dl (by omega), if_pos (by omega)] at h2
  have := vl_mono u.2 (show c ≤ b by omega)
  omega

/-- L8 -/
lemma face_unique {m b j : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (hI : ¬ TypeI τ)
    (he : Phi (dl m j) (dl m j) ≫ up b τ = τ) : j = b := by
  rcases lt_trichotomy j b with hj | hj | hj
  · exact (hI (typeI_of_face_eq h hj he)).elim
  · exact hj
  · have := cut_face (c := b) h hj (by rwa [he])
    omega

end

end MO308404

open CategoryTheory Simplicial Opposite

namespace MO308404

noncomputable section

variable {X : SSet.{0}}

lemma delta_eq (m : ℕ) (i : Fin (m + 2)) : SimplexCategory.δ i = dl m i.val := by
  apply hext
  intro a ha
  rw [vl_dl ha]
  have h := vl_coe (SimplexCategory.δ i) ⟨a, by show a < m + 1; omega⟩
  dsimp only at h
  rw [h]
  show (Fin.succAbove i ⟨a, _⟩).val = _
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

lemma sigma_eq (m : ℕ) (i : Fin (m + 1)) : SimplexCategory.σ i = sg m i.val := by
  apply hext
  intro a ha
  rw [vl_sg (by omega) ha]
  have h := vl_coe (SimplexCategory.σ i) ⟨a, by show a < m + 1 + 1; omega⟩
  dsimp only at h
  rw [h]
  show (Fin.predAbove i ⟨a, _⟩).val = _
  unfold Fin.predAbove
  by_cases hc : a ≤ i.val
  · rw [dif_neg (by simp only [Fin.lt_def, Fin.val_castSucc]; omega), if_pos hc]
    rfl
  · rw [dif_pos (by simp only [Fin.lt_def, Fin.val_castSucc]; omega), if_neg hc]
    rfl

lemma deg_iff {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) :
    (show (T.obj X) _⦋m⦌ from τ) ∈ (T.obj X).degenerate m ↔ Deg τ := by
  constructor
  · rintro ⟨m', h, f, ρ, hρ⟩
    exact ⟨m', h, f, ρ, hρ.symm⟩
  · rintro ⟨m', h, f, ρ, hρ⟩
    exact ⟨m', h, f, ρ, hρ.symm⟩

lemma deg_succ {m : ℕ} {τ : DObj ⦋m + 1⦌ ⟶ X} (h : Deg τ) :
    ∃ j, j ≤ m ∧ ∃ ρ : DObj ⦋m⦌ ⟶ X, τ = Phi (sg m j) (sg m j) ≫ ρ := by
  have h1 := (deg_iff τ).2 h
  rw [SSet.degenerate_eq_iUnion_range_σ] at h1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
  obtain ⟨ρ, hρ⟩ := hi
  refine ⟨i.val, by omega, ρ, ?_⟩
  rw [← sigma_eq]
  exact hρ.symm

/-- the index type of the pairing -/
structure PI (X : SSet.{0}) : Type where
  m : ℕ
  b : ℕ
  τ : DObj ⦋m⦌ ⟶ X
  cut : IsCut τ b
  nd : ¬ Deg τ
  nI : ¬ TypeI τ

lemma PI.ext' {s t : PI X} (hm : s.m = t.m) (h : HEq s.τ t.τ) : s = t := by
  obtain ⟨m, b, τ, h1, _, _⟩ := s
  obtain ⟨m', b', τ', h2, _, _⟩ := t
  dsimp only at hm h
  subst hm
  have h := eq_of_heq h
  subst h
  have h := h1.unique h2
  subst h
  rfl

/-- the filler -/
def PI.simplex (s : PI X) : (T.obj X) _⦋s.m + 1⦌ := up s.b s.τ

/-- the index -/
def PI.index (s : PI X) : Fin (s.m + 2) := ⟨s.b, by have := s.cut.le; omega⟩

lemma PI.face (s : PI X) : (T.obj X).δ s.index s.simplex = s.τ := by
  show Phi (SimplexCategory.δ s.index) (SimplexCategory.δ s.index) ≫ up s.b s.τ = s.τ
  rw [delta_eq]
  exact dl_up s.τ s.cut.pos s.cut.le

lemma up_not_deg (s : PI X) : ¬ Deg (up s.b s.τ) := by
  intro h
  obtain ⟨j, hj, ρ, hρ⟩ := deg_succ h
  exact up_nondeg s.cut s.nd s.nI hj ρ hρ

/-- the image of the unit -/
abbrev AA (X : SSet.{0}) : (T.obj X).Subcomplex := SSet.Subcomplex.range (iota.app X)

lemma mem_AA {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) :
    (show (T.obj X) _⦋m⦌ from τ) ∈ (AA X).obj _ ↔ supp τ = ∅ := by
  constructor
  · rintro ⟨x, hx⟩
    have : iotaApp x = τ := hx
    rw [← this, supp_iota]
  · intro h
    exact ⟨_, (eq_iota h).symm⟩

lemma supp_nonempty {m b : ℕ} {τ : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) : supp τ ≠ ∅ := by
  obtain ⟨⟨i, hi, _⟩, _⟩ := h
  exact Set.nonempty_iff_ne_empty.1 ⟨i, hi⟩

lemma mk_inj {Y : SSet.{0}} {m m' : ℕ} {x : Y _⦋m⦌} {x' : Y _⦋m'⦌}
    (h : SSet.S.mk x = SSet.S.mk x') : m = m' ∧ HEq x x' := by
  injection h with h1 h2
  exact ⟨h1, h2⟩

lemma surj_aux {m : ℕ} (τ : DObj ⦋m⦌ ⟶ X) (hd : ¬ Deg τ) (hs : supp τ ≠ ∅) :
    ∃ s : PI X, (SSet.S.mk (X := T.obj X) (dim := m) τ) = SSet.S.mk s.simplex ∨
      (SSet.S.mk (X := T.obj X) (dim := m) τ) = SSet.S.mk ((T.obj X).δ s.index s.simplex) := by
  by_cases hI : TypeI τ
  · cases hI with
    | @mk m b ρ hρ =>
      refine ⟨⟨m, b, ρ, hρ, ?_, ?_⟩, Or.inl rfl⟩
      · intro h
        have hm := hρ.pos
        have hm' := hρ.le
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨j, hj, ρ', rfl⟩ := deg_succ h
        exact hd (up_deg_of_deg hj hρ)
      · intro h
        exact hd (up_deg_of_typeI hρ h)
  · obtain ⟨b, hb⟩ := exists_isCut (Set.nonempty_iff_ne_empty.2 hs)
    refine ⟨⟨m, b, τ, hb, hd, hI⟩, Or.inr ?_⟩
    rw [PI.face]

/-- the pairing -/
def core (X : SSet.{0}) : (AA X).PairingCore where
  ι := PI X
  dim s := s.m
  simplex s := s.simplex
  index s := s.index
  nonDegenerate₁ s := fun h => up_not_deg s ((deg_iff _).1 h)
  nonDegenerate₂ s := by
    rw [PI.face]
    exact fun h => s.nd ((deg_iff _).1 h)
  notMem₁ s := fun h => supp_nonempty s.cut.up ((mem_AA _).1 h)
  notMem₂ s := by
    rw [PI.face]
    exact fun h => supp_nonempty s.cut ((mem_AA _).1 h)
  injective_type₁' {s t} h := by
    obtain ⟨h1, h2⟩ := mk_inj h
    have h1 : s.m = t.m := by omega
    refine PI.ext' h1 ?_
    obtain ⟨m, b, τ, hc, _, _⟩ := s
    obtain ⟨m', b', τ', hc', _, _⟩ := t
    dsimp only at h1 h2
    subst h1
    have h3 : up b τ = up b' τ' := eq_of_heq h2
    exact heq_of_eq (up_inj hc hc' h3)
  injective_type₂' {s t} h := by
    rw [PI.face, PI.face] at h
    obtain ⟨h1, h2⟩ := mk_inj h
    exact PI.ext' h1 h2
  type₁_ne_type₂' s t h := by
    rw [PI.face] at h
    obtain ⟨h1, h2⟩ := mk_inj h
    obtain ⟨m, b, τ, hc, _, _⟩ := s
    obtain ⟨m', b', τ', hc', _, nI⟩ := t
    dsimp only at h1 h2
    subst h1
    have h3 : up b τ = τ' := eq_of_heq h2
    apply nI
    rw [← h3]
    exact TypeI'.mk _ hc
  surjective' x := by
    refine surj_aux (m := x.dim) x.simplex ?_ ?_
    · exact fun h => x.nonDegenerate ((deg_iff _).2 h)
    · exact fun h => x.notMem ((mem_AA _).2 h)

instance : (core X).IsProper where
  isUniquelyCodimOneFace := fun (s : PI X) => by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.index, rfl, ?_⟩
    intro j hj
    have h1 : (T.obj X).δ j s.simplex = (T.obj X).δ s.index s.simplex := hj
    rw [PI.face] at h1
    have h2 : Phi (SimplexCategory.δ j) (SimplexCategory.δ j) ≫ up s.b s.τ = s.τ := h1
    rw [delta_eq] at h2
    exact Fin.ext (face_unique s.cut s.nI h2)

instance : (core X).IsInner where
  ne_zero s h := by
    have h1 : s.b = 0 := congrArg Fin.val h
    have := s.cut.pos
    omega
  ne_last s h := by
    have h1 : s.b = s.m + 1 := congrArg Fin.val h
    have := s.cut.le
    omega

lemma rank_aux {m b b' : ℕ} {τ τ' : DObj ⦋m⦌ ⟶ X} (h : IsCut τ b) (h' : IsCut τ' b')
    (hd : ¬ Deg τ) (hI : ¬ TypeI τ) (hne : τ ≠ τ')
    (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + 1⦌) (hf : Phi f f ≫ up b' τ' = τ) :
    (supp τ).ncard * (m + 1) + (m - b) < (supp τ').ncard * (m + 1) + (m - b') := by
  have hmono : Mono f :=
    SSet.mono_of_nonDegenerate (X := T.obj X) ⟨τ, fun h => hd ((deg_iff _).1 h)⟩ f (up b' τ') hf
  obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono f
  rw [delta_eq] at hf
  generalize j.val = j at hf
  have hle : (supp τ).ncard ≤ (supp τ').ncard := by
    rw [← hf, ← ncard_up τ' h'.pos h'.le]
    exact supp_Phi_ncard _ _ _
  have h1 := h.le
  have h2 := h'.le
  rcases Nat.lt_or_ge (supp τ).ncard (supp τ').ncard with hlt | hge
  · have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  · have he : (supp τ).ncard = (supp τ').ncard := le_antisymm hle hge
    rw [he]
    rcases lt_trichotomy j b' with hj | rfl | hj
    · exfalso
      apply hI
      rw [← hf]
      exact typeI_of_face h' hj (by rw [hf]; exact hge)
    · exact (hne (by rw [← hf, dl_up τ' h'.pos h'.le])).elim
    · have := cut_face (c := b) h' hj (by rwa [hf])
      omega

/-- the rank -/
def rk (X : SSet.{0}) : (core X).WeakRankFunction ℕ where
  rank s := (supp s.τ).ncard * (s.m + 1) + (s.m - s.b)
  lt := @fun (s t : PI X) h hdim => by
    obtain ⟨hne, hlt⟩ := h
    have hle : (SSet.S.mk ((T.obj X).δ s.index s.simplex)) ≤ (SSet.S.mk t.simplex) := hlt.le
    rw [PI.face, SSet.S.le_iff] at hle
    obtain ⟨f, hf⟩ := hle
    have hdim : s.m = t.m := hdim
    obtain ⟨m, b, τ, hc, nd, nI⟩ := s
    obtain ⟨m', b', τ', hc', nd', nI'⟩ := t
    dsimp only at hdim
    subst hdim
    refine rank_aux hc hc' nd nI ?_ f hf
    rintro rfl
    exact hne (PI.ext' rfl HEq.rfl)

instance : (core X).IsRegular := (rk X).isRegular

lemma iota_strong (X : SSet.{0}) : SSet.strongInnerAnodyneExtensions (iota.app X) :=
  ⟨inferInstance, (core X).pairing, inferInstance, inferInstance⟩

lemma iota_inner (X : SSet.{0}) : SSet.innerAnodyneExtensions (iota.app X) :=
  SSet.strongInnerAnodyneExtensions_le_innerAnodyneExtensions _ (iota_strong X)

end

end MO308404

open CategoryTheory Simplicial Opposite

namespace MO308404

noncomputable section

lemma mem_horn {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    {p : SimplexCategory} (s : p ⟶ ⦋n + 2⦌)
    (h : ¬ good ⟨n + 2, i.val, h0, hn⟩ s) :
    (SSet.stdSimplex.objEquiv.{0} (n := ⦋n + 2⦌) (m := op p)).symm s ∈
      (SSet.horn.{0} (n + 2) i).obj (op p) := by
  unfold good at h
  push Not at h
  obtain ⟨l, hl, hli, h2⟩ := h
  dsimp only at hl hli
  induction p using SimplexCategory.rec with
  | _ p =>
    refine (SSet.mem_horn_iff_notMem_range _ _).2 ⟨⟨l, by omega⟩, ?_, ?_⟩
    · exact fun h => hli (congrArg Fin.val h)
    · rintro ⟨a, ha⟩
      refine h2 a.val (by have := a.2; show a.val ≤ p; omega) ?_
      rw [vl_coe]
      exact congrArg Fin.val ha

/-- filler of a horn -/
def fill {Y : SSet.{0}} {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (σ₀ : (SSet.horn.{0} (n + 2) i : SSet.{0}) ⟶ Y) : DObj ⦋n + 2⦌ ⟶ Y where
  app p := ↾ fun d : DS ⦋n + 2⦌ p.unop =>
    σ₀.app p ⟨_, mem_horn i h0 hn _ (d.hy ⟨n + 2, i.val, h0, hn⟩ (𝟙 _))⟩
  naturality p q f := by
    refine tyext fun d => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply σ₀ f
      ⟨_, mem_horn i h0 hn _ (DS.hy (p := p.unop) d ⟨n + 2, i.val, h0, hn⟩ (𝟙 _))⟩)
    exact congrArg (σ₀.app q) (Subtype.ext rfl)

lemma delta_not_good {n : ℕ} (i j : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (h : j ≠ i) : ¬ good ⟨n + 2, i.val, h0, hn⟩ (SimplexCategory.δ j) := by
  intro hg
  obtain ⟨a, h1, h2⟩ := hg j.val (by show j.val ≤ n + 2; omega) (fun h' => h (Fin.ext h'))
  rw [delta_eq, vl_dl h1] at h2
  split_ifs at h2 <;> omega

lemma fill_face {Y : SSet.{0}} {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) (σ₀ : (SSet.horn.{0} (n + 2) i : SSet.{0}) ⟶ Y)
    (j : Fin (n + 3)) (h : j ≠ i) :
    (T.obj Y).δ j (fill i h0 hn σ₀) = (iota.app Y).app _ (σ₀.app _ (SSet.horn.face i j h)) := by
  apply ev_ext
  intro p d
  have h1 : (d.op (SimplexCategory.δ j) (SimplexCategory.δ j)).y ⟨n + 2, i.val, h0, hn⟩ (𝟙 _) =
      d.x ≫ SimplexCategory.δ j := by
    rw [DS.op_self_y, Category.comp_id, d.hy' _ _ (delta_not_good i j h0 hn h)]
  have h2 : Y.map d.x.op (σ₀.app _ (SSet.horn.face i j h)) =
      σ₀.app _ ((SSet.horn.{0} (n + 2) i : SSet.{0}).map d.x.op (SSet.horn.face i j h)) :=
    (NatTrans.naturality_apply σ₀ d.x.op _).symm
  refine Eq.trans ?_ h2.symm
  refine congrArg (σ₀.app (op p)) (Subtype.ext ?_)
  exact congrArg (SSet.stdSimplex.objEquiv.{0} (n := ⦋n + 2⦌) (m := op p)).symm h1

end

end MO308404

open CategoryTheory Simplicial Opposite CategoryTheory.Limits

namespace MO308404

noncomputable section

instance T_preserves {K : Type} [SmallCategory K] : PreservesLimitsOfShape K T := by
  refine preservesLimitsOfShape_of_evaluation (K := SimplexCategoryᵒᵖ) (C := Type) T K (fun m => ?_)
  let e : coyoneda.obj (op (DObj m.unop)) ≅ T ⋙ (evaluation SimplexCategoryᵒᵖ Type).obj m :=
    NatIso.ofComponents (fun X => Iso.refl _) (fun f => rfl)
  exact preservesLimitsOfShape_of_natIso e

/-- the iterates -/
def Fn (n : ℕ) : SSet.{0} ⥤ SSet.{0} :=
  Nat.rec (motive := fun _ => SSet.{0} ⥤ SSet.{0}) (𝟭 _) (fun _ G => G ⋙ T) n

/-- the transition maps -/
def Fs (n : ℕ) : Fn n ⟶ Fn (n + 1) where
  app X := iota.app ((Fn n).obj X)
  naturality _ _ f := iota.naturality ((Fn n).map f)

lemma Fn_preserves {K : Type} [SmallCategory K] (n : ℕ) : PreservesLimitsOfShape K (Fn n) := by
  induction n with
  | zero => exact inferInstanceAs (PreservesLimitsOfShape K (𝟭 SSet.{0}))
  | succ n ih => exact inferInstanceAs (PreservesLimitsOfShape K (Fn n ⋙ T))

/-- the chain -/
def Fc : ℕ ⥤ (SSet.{0} ⥤ SSet.{0}) := Functor.ofSequence Fs

/-- the fibrant replacement -/
def R : SSet.{0} ⥤ SSet.{0} := colimit Fc

/-- the unit -/
def eta : 𝟭 SSet.{0} ⟶ R := colimit.ι Fc 0

instance (K : Type) [Fintype K] : PreservesLimitsOfShape (Discrete K)
    (colim (J := ℕ) (C := SSet.{0})) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete K)
    (colim (J := ℕ) (C := SimplexCategoryᵒᵖ ⥤ Type)))

instance R_preserves : PreservesFiniteProducts R where
  preserves n :=
    ObjectProperty.prop_of_isColimit (P := ObjectProperty.preservesLimitsOfShape (Discrete (Fin n)))
      (colimit.isColimit Fc) (fun k => Fn_preserves k)

/-- the pointwise colimit -/
def Rcolim (X : SSet.{0}) :
    IsColimit (((evaluation SSet.{0} SSet.{0}).obj X).mapCocone (colimit.cocone Fc)) :=
  isColimitOfPreserves _ (colimit.isColimit Fc)

/-- the map from a stage -/
def Ri (n : ℕ) (X : SSet.{0}) : (Fn n).obj X ⟶ R.obj X := (colimit.ι Fc n).app X

lemma Ri_succ (n : ℕ) (X : SSet.{0}) :
    iota.app ((Fn n).obj X) ≫ Ri (n + 1) X = Ri n X := by
  have h := colimit.w Fc (homOfLE (Nat.le_add_right n 1))
  have h2 : Fc.map (homOfLE (Nat.le_add_right n 1)) = Fs n :=
    Functor.ofSequence_map_homOfLE_succ Fs n
  rw [h2] at h
  exact congrArg (fun z => z.app X) h

lemma R_quasi (X : SSet.{0}) : SSet.Quasicategory (R.obj X) := by
  refine SSet.quasicategory_of_filler _ ?_
  intro n i σ₀ h0 hn
  obtain ⟨k, g, hg⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (Rcolim X) σ₀
  let g' : (SSet.horn.{0} (n + 2) i : SSet.{0}) ⟶ (Fn k).obj X := g
  have hg : g' ≫ Ri k X = σ₀ := hg
  refine ⟨(Ri (k + 1) X).app _ (fill i h0 hn g'), ?_⟩
  intro j hj
  have h1 := NatTrans.naturality_apply (Ri (k + 1) X) (SimplexCategory.δ j).op
    (fill i h0 hn g')
  refine h1.symm.trans ?_
  refine (congrArg ((Ri (k + 1) X).app _) (fill_face i h0 hn g' j hj)).trans ?_
  rw [← hg]
  have h2 := congrArg (fun z => z.app (op ⦋n + 1⦌)) (Ri_succ k X)
  exact ConcreteCategory.congr_hom h2 (g'.app _ (SSet.horn.face i j hj))

lemma eta_of (W : MorphismProperty SSet.{0}) [hW : W.IsStableUnderTransfiniteCompositionOfShape ℕ]
    (hi : ∀ X, W (iota.app X)) (X : SSet.{0}) : W (eta.app X) := by
  refine hW.le _ ⟨?_⟩
  exact
    { F := Fc ⋙ (evaluation SSet.{0} SSet.{0}).obj X
      isoBot := Iso.refl _
      isWellOrderContinuous := inferInstance
      incl := (((evaluation SSet.{0} SSet.{0}).obj X).mapCocone (colimit.cocone Fc)).ι
      isColimit := Rcolim X
      fac := Category.id_comp _
      map_mem := by
        intro n _
        have h2 : Fc.map (homOfLE (Nat.le_add_right n 1)) = Fs n :=
          Functor.ofSequence_map_homOfLE_succ Fs n
        have h3 : (Fc.map (homOfLE (Nat.le_add_right n 1))).app X =
          iota.app ((Fn n).obj X) := congrArg (fun z => z.app X) h2
        have h4 := hi ((Fn n).obj X)
        rw [← h3] at h4
        exact h4 }

lemma eta_inner (X : SSet.{0}) : SSet.innerAnodyneExtensions (eta.app X) :=
  eta_of SSet.innerAnodyneExtensions.{0} iota_inner X

instance eta_mono (X : SSet.{0}) : Mono (eta.app X) :=
  eta_of (MorphismProperty.monomorphisms SSet.{0})
    (fun X => (inferInstance : Mono (iota.app X))) X

end

end MO308404

open CategoryTheory Simplicial Opposite CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

namespace MO308404

noncomputable section

open OMA.S_mo_308404

/-- two points -/
def Two : SSet.{0} where
  obj _ := Bool
  map _ := 𝟙 _

/-- the endpoints -/
def wb (b : Bool) : WalkingIso.{0} := if b then WalkingIso.one else WalkingIso.zero

/-- the inclusion of the endpoints -/
def ti : Two ⟶ nerve WalkingIso.{0} where
  app n := ↾ fun b => (endpoint (X := Two) (wb b)).app n b
  naturality n m f := by
    refine tyext fun b => ?_
    exact NatTrans.naturality_apply (endpoint (X := Two) (wb b)) f b

lemma wb_inj : Function.Injective wb := by
  intro a b h
  have h01 : WalkingIso.zero.{0} ≠ WalkingIso.one.{0} := by
    intro h
    have := congrArg (fun z => z.as.down) h
    exact absurd this (by decide)
  cases a <;> cases b
  · rfl
  · exact (h01 h).elim
  · exact (h01 h.symm).elim
  · rfl

instance : Mono ti := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  apply wb_inj
  exact congrArg (fun F : ComposableArrows WalkingIso.{0} m.unop.len => F.obj 0) h

/-- the constant map -/
def tc {X : SSet.{0}} (b : Bool) : X ⟶ Two where
  app _ := ↾ fun _ => b
  naturality _ _ _ := rfl

lemma tc_ti {X : SSet.{0}} (b : Bool) : tc (X := X) b ≫ ti = endpoint (wb b) := rfl

/-- maps out of the two copies -/
def tk {Y Z : SSet.{0}} (g : Bool → (Y ⟶ Z)) : Two ⊗ Y ⟶ Z where
  app n := ↾ fun p : Bool × Y.obj n => (g p.1).app n p.2
  naturality n m f := by
    refine tyext fun p => ?_
    exact NatTrans.naturality_apply (g p.1) f p.2

lemma tk_lift {Y Z : SSet.{0}} (g : Bool → (Y ⟶ Z)) (b : Bool) :
    lift (tc b) (𝟙 Y) ≫ tk g = g b := rfl

lemma two_ext {Y Z : SSet.{0}} {κ κ' : Two ⊗ Y ⟶ Z}
    (h : ∀ b, lift (tc b) (𝟙 Y) ≫ κ = lift (tc b) (𝟙 Y) ≫ κ') : κ = κ' := by
  apply NatTrans.ext
  funext n
  refine tyext fun p => ?_
  obtain ⟨b, y⟩ := p
  have h2 : (lift (tc b) (𝟙 Y) ≫ κ).app n y = (lift (tc b) (𝟙 Y) ≫ κ').app n y :=
    congrArg (fun z : Y ⟶ Z => z.app n y) (h b)
  exact h2

/-- comparison of products -/
def cmp (Y : SSet.{0}) : Y ⨯ nerve WalkingIso.{0} ⟶ nerve WalkingIso.{0} ⊗ Y :=
  lift prod.snd prod.fst

/-- comparison of products -/
def cmp' (Y : SSet.{0}) : nerve WalkingIso.{0} ⊗ Y ⟶ Y ⨯ nerve WalkingIso.{0} :=
  prod.lift (snd _ _) (fst _ _)

lemma lift_cmp (Y : SSet.{0}) (b : Bool) :
    prod.lift (𝟙 Y) (endpoint (wb b)) ≫ cmp Y = lift (tc b) (𝟙 Y) ≫ (ti ▷ Y) := by
  rw [lift_whiskerRight, tc_ti]
  unfold cmp
  rw [comp_lift, prod.lift_snd, prod.lift_fst]

lemma lift_cmp' (Y : SSet.{0}) (b : Bool) :
    lift (tc b) (𝟙 Y) ≫ (ti ▷ Y) ≫ cmp' Y = prod.lift (𝟙 Y) (endpoint (wb b)) := by
  rw [lift_whiskerRight_assoc, tc_ti]
  unfold cmp'
  rw [prod.comp_lift, lift_snd, lift_fst]

lemma joyal_of_inner {X Y : SSet.{0}} (u : X ⟶ Y) (hu : SSet.innerAnodyneExtensions u) :
    JoyalEquivalence u := by
  intro Z hZ
  constructor
  · intro f
    have hl : HasLiftingProperty u (terminal.from Z) :=
      hu _ (SSet.mem_innerFibrations (terminal.from Z))
    have sq : CommSq f u (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
    refine ⟨sq.lift, prod.fst ≫ f, ?_, ?_⟩
    · rw [prod.lift_fst_assoc, Category.id_comp, sq.fac_left]
    · rw [prod.lift_fst_assoc, Category.id_comp]
  · rintro g h ⟨H, H0, H1⟩
    let gh : Bool → (Y ⟶ Z) := fun b => if b then h else g
    have hH : ∀ b, prod.lift (𝟙 X) (endpoint (wb b)) ≫ H = u ≫ gh b := by
      intro b
      cases b
      · exact H0
      · exact H1
    have hl : HasLiftingProperty u ((MonoidalClosed.pre ti).app Z) :=
      hu _ (SSet.mem_innerFibrations ((MonoidalClosed.pre ti).app Z))
    have sq : CommSq (MonoidalClosed.curry (cmp' X ≫ H)) u ((MonoidalClosed.pre ti).app Z)
        (MonoidalClosed.curry (tk gh)) := by
      constructor
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      apply two_ext
      intro b
      have h1 := lift_cmp' X b
      rw [← Category.assoc] at h1
      rw [← Category.assoc, ← Category.assoc, h1, hH]
      rfl
    have hr : ti ▷ Y ≫ MonoidalClosed.uncurry sq.lift = tk gh := by
      rw [← MonoidalClosed.uncurry_pre_app, sq.fac_right, MonoidalClosed.uncurry_curry]
    have hf : ∀ b, prod.lift (𝟙 Y) (endpoint (wb b)) ≫ cmp Y ≫ MonoidalClosed.uncurry sq.lift =
        gh b := by
      intro b
      rw [← Category.assoc, lift_cmp, Category.assoc, hr, tk_lift]
    exact ⟨cmp Y ≫ MonoidalClosed.uncurry sq.lift, hf false, hf true⟩

end

end MO308404

theorem OMA.solution : type_of% @OMA.S_mo_308404.main := by
  exact ⟨MO308404.R, MO308404.eta, MO308404.R_preserves, fun X =>
    ⟨MO308404.R_quasi X, MO308404.eta_mono X,
      MO308404.joyal_of_inner _ (MO308404.eta_inner X)⟩⟩
