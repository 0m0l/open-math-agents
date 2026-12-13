import Mathlib.Logic.Equiv.Defs

/-!
# Detecting Product-Preserving Functors in the Grothendieck Construction (MO 427318)

Given an ordinary category $C$ with finite products and a functor $F : C \to \mathrm{Set}$ or
$F : C \to \mathrm{Cat}$, we characterize finite-product preservation of $F$ entirely in terms
of the Grothendieck opfibration $p : \int F \to C$:

1. **Discrete opfibrations ($F : C \to \mathrm{Set}$)**: $F$ preserves finite products if and
   only if the total category $\int F$ has finite products (terminal object and binary products)
   preserved by $p : \int F \to C$.
2. **Grothendieck opfibrations ($F : C \to \mathrm{Cat}$)**:
   - A morphism $(f, \alpha)$ in $\int F$ is $p$-cocartesian if and only if its fiber component
     $\alpha$ is an isomorphism.
   - $F$ preserves finite products (up to equivalence of categories, i.e., $F(1) \simeq \mathbf{1}$
     and $\langle F(\pi_1), F(\pi_2) \rangle : F(c \times d) \to F(c) \times F(d)$ is fully
     faithful and essentially surjective) if and only if:
     (a) the fiber over $1$ is nonempty and every object in it is terminal in $\int F$;
     (b) every pair of objects $(c, x), (d, y)$ admits a lift $z \in F(c \times d)$ with
         $p$-cocartesian projections to $(c, x)$ and $(d, y)$; and
     (c) every $p$-cocartesian lift of a binary product cone in $C$ is a binary product cone
         in $\int F$.
3. **Non-degenerate positive and negative witnesses** (including the Lawvere-theory syntactic
   category $\mathrm{FinSet}^{\mathrm{op}}$):
   - Positive `Set`-valued Lawvere model $F(n) = (\mathrm{Fin}\ n \to \mathrm{Bool})$;
   - Positive non-discrete `Cat`-valued Lawvere model $F(n) = (\mathrm{Fin}\ n \to \mathbf{2})$;
   - Negative `Set`-valued witnesses failing terminal preservation ($F(n) = \mathrm{Bool}$) and
     preserving terminal while failing binary products ($F(0) = \mathrm{Unit}, F(n+1) = \mathrm{Bool}$);
   - Negative `Cat`-valued witness ($C = \mathbf{1}$, $F(*) = \mathbf{2}$) where $\int F$ has
     all finite products preserved by $p$, yet $F$ fails to preserve finite products because the
     product projections are not $p$-cocartesian.
-/

namespace OMA.S_mo_427318

/-! ## 1. Categories, Functors, and Finite Products -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Transport a morphism along equalities of its endpoints. -/
def castHom {D : SmallCat} {a a' b b' : D.Obj} (ha : a = a') (hb : b = b')
    (α : D.Hom a b) : D.Hom a' b' :=
  ha ▸ hb ▸ α

/-- Isomorphism predicate in a small category. -/
def IsIso (D : SmallCat) {a b : D.Obj} (f : D.Hom a b) : Prop :=
  ∃ g : D.Hom b a, D.comp g f = D.id a ∧ D.comp f g = D.id b

/-- Terminal object predicate in a small category. -/
def IsTerminal (D : SmallCat) (t : D.Obj) : Prop :=
  ∀ X : D.Obj, ∃! _ : D.Hom X t, True

/-- Binary product cone predicate in a small category. -/
def IsBinaryProduct (D : SmallCat) {X Y P : D.Obj}
    (p₁ : D.Hom P X) (p₂ : D.Hom P Y) : Prop :=
  ∀ {W : D.Obj} (f : D.Hom W X) (g : D.Hom W Y),
    ∃! h : D.Hom W P, D.comp p₁ h = f ∧ D.comp p₂ h = g

/-- Chosen finite products (terminal object and binary products) in a small category. -/
structure FinProdData (C : SmallCat) where
  term : C.Obj
  toTerm : ∀ X, C.Hom X term
  toTerm_uniq : ∀ {X} (f : C.Hom X term), f = toTerm X
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ X Y, C.Hom (prod X Y) X
  snd : ∀ X Y, C.Hom (prod X Y) Y
  pair : ∀ {W X Y}, C.Hom W X → C.Hom W Y → C.Hom W (prod X Y)
  fst_pair : ∀ {W X Y} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (fst X Y) (pair f g) = f
  snd_pair : ∀ {W X Y} (f : C.Hom W X) (g : C.Hom W Y),
    C.comp (snd X Y) (pair f g) = g
  pair_uniq : ∀ {W X Y} {f : C.Hom W X} {g : C.Hom W Y} (h : C.Hom W (prod X Y)),
    C.comp (fst X Y) h = f → C.comp (snd X Y) h = g → h = pair f g

/-! ## 2. Set-Valued Functors and Discrete Opfibrations -/

/-- A functor $F : C \to \mathrm{Set}$. -/
structure SetFunctor (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {X Y}, C.Hom X Y → obj X → obj Y
  map_id : ∀ {X} (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) (x : obj X),
    map (C.comp g f) x = map g (map f x)

/-- Finite-product preservation for $F : C \to \mathrm{Set}$. -/
def PreservesFinProdSet {C : SmallCat} (P : FinProdData C) (F : SetFunctor C) : Prop :=
  (Nonempty (F.obj P.term) ∧ ∀ x y : F.obj P.term, x = y) ∧
  (∀ X Y : C.Obj,
    Function.Bijective (fun z : F.obj (P.prod X Y) =>
      (F.map (P.fst X Y) z, F.map (P.snd X Y) z)))

/-- Grothendieck construction (category of elements) $\int F$ for $F : C \to \mathrm{Set}$. -/
def grothSetCat (C : SmallCat) (F : SetFunctor C) : SmallCat where
  Obj := Σ c : C.Obj, F.obj c
  Hom p q := { f : C.Hom p.1 q.1 // F.map f p.2 = q.2 }
  id p := ⟨C.id p.1, F.map_id p.2⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [F.map_comp, f.2, g.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  comp_assoc h g f := Subtype.ext (C.comp_assoc h.1 g.1 f.1)

/-- The discrete opfibration $p : \int F \to C$ has finite products preserved by $p$. -/
def HasPreservedFinProdSet (C : SmallCat) (F : SetFunctor C) : Prop :=
  (∃ t : (grothSetCat C F).Obj,
    IsTerminal (grothSetCat C F) t ∧ IsTerminal C t.1) ∧
  (∀ x y : (grothSetCat C F).Obj,
    ∃ (z : (grothSetCat C F).Obj)
      (q₁ : (grothSetCat C F).Hom z x)
      (q₂ : (grothSetCat C F).Hom z y),
      IsBinaryProduct (grothSetCat C F) q₁ q₂ ∧
      IsBinaryProduct C q₁.1 q₂.1)

/-! ## 3. Cat-Valued Functors and Grothendieck Opfibrations -/

/-- A strict functor $F : C \to \mathrm{Cat}$. -/
structure CatFunctor (C : SmallCat) where
  obj : C.Obj → SmallCat
  mapObj : ∀ {X Y}, C.Hom X Y → (obj X).Obj → (obj Y).Obj
  mapHom : ∀ {X Y} (f : C.Hom X Y) {a b : (obj X).Obj},
    (obj X).Hom a b → (obj Y).Hom (mapObj f a) (mapObj f b)
  mapHom_id : ∀ {X Y} (f : C.Hom X Y) (a : (obj X).Obj),
    mapHom f ((obj X).id a) = (obj Y).id (mapObj f a)
  mapHom_comp : ∀ {X Y} (f : C.Hom X Y) {a b c : (obj X).Obj}
    (β : (obj X).Hom b c) (α : (obj X).Hom a b),
    mapHom f ((obj X).comp β α) = (obj Y).comp (mapHom f β) (mapHom f α)
  mapObj_id : ∀ {X} (a : (obj X).Obj), mapObj (C.id X) a = a
  mapObj_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y) (a : (obj X).Obj),
    mapObj (C.comp g f) a = mapObj g (mapObj f a)
  mapHom_id_base : ∀ {X} {a b : (obj X).Obj} (α : (obj X).Hom a b),
    castHom (mapObj_id a) (mapObj_id b) (mapHom (C.id X) α) = α
  mapHom_comp_base : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y)
    {a b : (obj X).Obj} (α : (obj X).Hom a b),
    castHom (mapObj_comp g f a) (mapObj_comp g f b) (mapHom (C.comp g f) α) =
      mapHom g (mapHom f α)

/-- Grothendieck construction $\int F$ for a functor $F : C \to \mathrm{Cat}$. -/
def grothCat (C : SmallCat) (F : CatFunctor C) : SmallCat where
  Obj := Σ c : C.Obj, (F.obj c).Obj
  Hom p q := Σ f : C.Hom p.1 q.1, (F.obj q.1).Hom (F.mapObj f p.2) q.2
  id p := ⟨C.id p.1, castHom (F.mapObj_id p.2).symm rfl ((F.obj p.1).id p.2)⟩
  comp g f :=
    ⟨C.comp g.1 f.1,
      (F.obj _).comp g.2 (castHom (F.mapObj_comp g.1 f.1 _).symm rfl (F.mapHom g.1 f.2))⟩
  id_comp {p q} f := by
    cases f with
    | mk f₀ α =>
        have hbase : C.comp (C.id q.1) f₀ = f₀ := C.id_comp f₀
        refine Sigma.ext hbase ?_
        have hcast : ∀ {g₀ : C.Hom p.1 q.1} (hg : g₀ = f₀)
            (β : (F.obj q.1).Hom (F.mapObj g₀ p.2) q.2),
            castHom (congrArg (fun u => F.mapObj u p.2) hg) rfl β = α →
            HEq β α := by
          intro g₀ hg β hβ; subst hg; exact heq_of_eq hβ
        have htrans : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : (F.obj q.1).Obj}
            (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
            (m : (F.obj q.1).Hom a₁ b₁),
            castHom ha₂ hb₂ (castHom ha₁ hb₁ m) = castHom (ha₁.trans ha₂) (hb₁.trans hb₂) m := by
          intro _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂ m; subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl
        have hleft : ∀ {a b b' : (F.obj q.1).Obj} (hb : b = b') (m : (F.obj q.1).Hom a b'),
            (F.obj q.1).comp (castHom hb rfl ((F.obj q.1).id b)) m = castHom rfl hb.symm m := by
          intro _ _ _ hb m; subst hb; exact (F.obj q.1).id_comp m
        apply hcast hbase; dsimp only
        rw [hleft, htrans, htrans]
        have hcomp' : F.mapHom (C.id q.1) α =
            castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
          calc F.mapHom (C.id q.1) α
              = castHom rfl rfl (F.mapHom (C.id q.1) α) := rfl
            _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm
                  (castHom (F.mapObj_id _) (F.mapObj_id _) (F.mapHom (C.id q.1) α)) :=
                (htrans _ _ _ _ _).symm
            _ = castHom (F.mapObj_id _).symm (F.mapObj_id _).symm α := by
                rw [F.mapHom_id_base]
        rw [hcomp', htrans]; rfl
  comp_id {p q} f := by
    cases f with
    | mk f₀ α =>
        have hbase : C.comp f₀ (C.id p.1) = f₀ := C.comp_id f₀
        refine Sigma.ext hbase ?_
        have hcast : ∀ {g₀ : C.Hom p.1 q.1} (hg : g₀ = f₀)
            (β : (F.obj q.1).Hom (F.mapObj g₀ p.2) q.2),
            castHom (congrArg (fun u => F.mapObj u p.2) hg) rfl β = α →
            HEq β α := by
          intro g₀ hg β hβ; subst hg; exact heq_of_eq hβ
        have htrans : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : (F.obj q.1).Obj}
            (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
            (m : (F.obj q.1).Hom a₁ b₁),
            castHom ha₂ hb₂ (castHom ha₁ hb₁ m) = castHom (ha₁.trans ha₂) (hb₁.trans hb₂) m := by
          intro _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂ m; subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl
        have hmap : ∀ {a a' b b' : (F.obj p.1).Obj} (ha : a = a') (hb : b = b')
            (m : (F.obj p.1).Hom a b),
            F.mapHom f₀ (castHom ha hb m) =
              castHom (congrArg (F.mapObj f₀) ha) (congrArg (F.mapObj f₀) hb) (F.mapHom f₀ m) := by
          intro _ _ _ _ ha hb m; subst ha; subst hb; rfl
        have hright : ∀ {a a' b : (F.obj q.1).Obj} (ha : a = a') (m : (F.obj q.1).Hom a b),
            (F.obj q.1).comp m (castHom ha rfl ((F.obj q.1).id a)) = castHom ha rfl m := by
          intro _ _ _ ha m; subst ha; exact (F.obj q.1).comp_id m
        apply hcast hbase; dsimp only
        rw [hmap, F.mapHom_id, htrans, hright, htrans]; rfl
  comp_assoc {w x y z} h g f := by
    cases h with | mk h₀ γ =>
    cases g with | mk g₀ β =>
    cases f with | mk f₀ α =>
    have hbase : C.comp (C.comp h₀ g₀) f₀ = C.comp h₀ (C.comp g₀ f₀) :=
      C.comp_assoc h₀ g₀ f₀
    refine Sigma.ext hbase ?_
    have hcast : ∀ {u₀ v₀ : C.Hom w.1 z.1} (huv : u₀ = v₀)
        (δ₁ : (F.obj z.1).Hom (F.mapObj u₀ w.2) z.2)
        (δ₂ : (F.obj z.1).Hom (F.mapObj v₀ w.2) z.2),
        castHom (congrArg (fun u => F.mapObj u w.2) huv) rfl δ₁ = δ₂ →
        HEq δ₁ δ₂ := by
      intro u₀ v₀ huv δ₁ δ₂ hδ; subst huv; exact heq_of_eq hδ
    have htrans : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : (F.obj z.1).Obj}
        (ha₁ : a₁ = a₂) (ha₂ : a₂ = a₃) (hb₁ : b₁ = b₂) (hb₂ : b₂ = b₃)
        (m : (F.obj z.1).Hom a₁ b₁),
        castHom ha₂ hb₂ (castHom ha₁ hb₁ m) = castHom (ha₁.trans ha₂) (hb₁.trans hb₂) m := by
      intro _ _ _ _ _ _ ha₁ ha₂ hb₁ hb₂ m; subst ha₁; subst ha₂; subst hb₁; subst hb₂; rfl
    have hmap : ∀ {a a' b b' : (F.obj y.1).Obj} (ha : a = a') (hb : b = b')
        (m : (F.obj y.1).Hom a b),
        F.mapHom h₀ (castHom ha hb m) =
          castHom (congrArg (F.mapObj h₀) ha) (congrArg (F.mapObj h₀) hb) (F.mapHom h₀ m) := by
      intro _ _ _ _ ha hb m; subst ha; subst hb; rfl
    have hcomp : ∀ {a a' b b' c c' : (F.obj z.1).Obj}
        (ha : a = a') (hb : b = b') (hc : c = c')
        (m₁ : (F.obj z.1).Hom b c) (m₂ : (F.obj z.1).Hom a b),
        (F.obj z.1).comp (castHom hb hc m₁) (castHom ha hb m₂) =
          castHom ha hc ((F.obj z.1).comp m₁ m₂) := by
      intro _ _ _ _ _ _ ha hb hc m₁ m₂; subst ha; subst hb; subst hc; rfl
    have h1 : ∀ {a₁ a₂ b c : (F.obj z.1).Obj} (ha : a₁ = a₂)
        (m₁ : (F.obj z.1).Hom b c) (m₂ : (F.obj z.1).Hom a₁ b),
        castHom ha rfl ((F.obj z.1).comp m₁ m₂) =
          (F.obj z.1).comp m₁ (castHom ha rfl m₂) := by
      intro a₁ a₂ b c ha m₁ m₂; subst ha; rfl
    apply hcast hbase; dsimp only
    have hmid : ∀ {a₀ a₁ a₁' a₂ b₁ b₂ b₃ c : (F.obj z.1).Obj}
        (h₀₁ : a₀ = a₁) (h₁₂ : a₁ = a₂) (h₀₁' : a₀ = a₁') (h₁₂' : a₁' = a₂)
        (hb₁₂ : b₁ = b₂) (hb₃₂ : b₃ = b₂) (hb₃₁ : b₃ = b₁)
        (m₁ : (F.obj z.1).Hom b₁ c) (m₂ : (F.obj z.1).Hom a₀ b₃),
        castHom h₁₂ rfl ((F.obj z.1).comp (castHom hb₁₂ rfl m₁) (castHom h₀₁ hb₃₂ m₂)) =
          castHom h₁₂' rfl ((F.obj z.1).comp m₁ (castHom h₀₁' hb₃₁ m₂)) := by
      intro _ _ _ _ _ _ _ _ h₀₁ h₁₂ h₀₁' h₁₂' hb₁₂ hb₃₂ hb₃₁ m₁ m₂
      subst h₀₁; subst h₁₂; subst h₀₁'; subst hb₁₂; subst hb₃₂; rfl
    rw [F.mapHom_comp, hmap, (F.obj z.1).comp_assoc,
        ← F.mapHom_comp_base h₀ g₀ α, htrans, h1]
    congr 1
    exact hmid _ _ _ _ _ _ _ _ _

/-- A morphism $\varphi : p \to q$ in $\int F$ is $p$-cocartesian. -/
def IsCocartesian (C : SmallCat) (F : CatFunctor C)
    {p q : (grothCat C F).Obj} (φ : (grothCat C F).Hom p q) : Prop :=
  ∀ (r : (grothCat C F).Obj) (ψ : (grothCat C F).Hom p r) (h : C.Hom q.1 r.1),
    C.comp h φ.1 = ψ.1 →
    ∃! χ : (grothCat C F).Hom q r, χ.1 = h ∧ (grothCat C F).comp χ φ = ψ

/-- Finite-product preservation (up to equivalence of categories) for $F : C \to \mathrm{Cat}$. -/
def PreservesFinProdCat {C : SmallCat} (P : FinProdData C) (F : CatFunctor C) : Prop :=
  -- (a) F(1) ≃ 1 (nonempty contractible category)
  (Nonempty (F.obj P.term).Obj ∧
    ∀ a b : (F.obj P.term).Obj, ∃! _ : (F.obj P.term).Hom a b, True) ∧
  -- (b) ⟨F(π₁), F(π₂)⟩ : F(X × Y) → F(X) × F(Y) is essentially surjective and fully faithful
  (∀ X Y : C.Obj,
    (∀ (x : (F.obj X).Obj) (y : (F.obj Y).Obj),
      ∃ (z : (F.obj (P.prod X Y)).Obj)
        (α₁ : (F.obj X).Hom (F.mapObj (P.fst X Y) z) x)
        (α₂ : (F.obj Y).Hom (F.mapObj (P.snd X Y) z) y),
        IsIso (F.obj X) α₁ ∧ IsIso (F.obj Y) α₂) ∧
    (∀ (z₁ z₂ : (F.obj (P.prod X Y)).Obj)
       (β₁ : (F.obj X).Hom (F.mapObj (P.fst X Y) z₁) (F.mapObj (P.fst X Y) z₂))
       (β₂ : (F.obj Y).Hom (F.mapObj (P.snd X Y) z₁) (F.mapObj (P.snd X Y) z₂)),
      ∃! γ : (F.obj (P.prod X Y)).Hom z₁ z₂,
        F.mapHom (P.fst X Y) γ = β₁ ∧ F.mapHom (P.snd X Y) γ = β₂))

/-- The exact cocartesian-product fibration condition on $p : \int F \to C$. -/
def CocartesianFinProdCond {C : SmallCat} (P : FinProdData C) (F : CatFunctor C) : Prop :=
  -- (a) Fiber over 1 is nonempty and every object in it is terminal in ∫ F
  (Nonempty (F.obj P.term).Obj ∧
    ∀ x : (F.obj P.term).Obj, IsTerminal (grothCat C F) ⟨P.term, x⟩) ∧
  -- (b) Every pair (X, x), (Y, y) admits a lift z ∈ F(X × Y) with cocartesian projections
  (∀ (X Y : C.Obj) (x : (F.obj X).Obj) (y : (F.obj Y).Obj),
    ∃ (z : (F.obj (P.prod X Y)).Obj)
      (q₁ : (grothCat C F).Hom ⟨P.prod X Y, z⟩ ⟨X, x⟩)
      (q₂ : (grothCat C F).Hom ⟨P.prod X Y, z⟩ ⟨Y, y⟩),
      q₁.1 = P.fst X Y ∧ q₂.1 = P.snd X Y ∧
      IsCocartesian C F q₁ ∧ IsCocartesian C F q₂) ∧
  -- (c) Every cocartesian lift of a product cone in C is a binary product cone in ∫ F
  (∀ (X Y : C.Obj) (z : (F.obj (P.prod X Y)).Obj),
    let q₁ : (grothCat C F).Hom ⟨P.prod X Y, z⟩ ⟨X, F.mapObj (P.fst X Y) z⟩ :=
      ⟨P.fst X Y, (F.obj X).id _⟩
    let q₂ : (grothCat C F).Hom ⟨P.prod X Y, z⟩ ⟨Y, F.mapObj (P.snd X Y) z⟩ :=
      ⟨P.snd X Y, (F.obj Y).id _⟩
    IsBinaryProduct (grothCat C F) q₁ q₂)

/-- Merely having finite products in $\int F$ preserved by $p : \int F \to C$ (without
requiring cocartesian projections). -/
def HasPreservedFinProdCat (C : SmallCat) (F : CatFunctor C) : Prop :=
  (∃ t : (grothCat C F).Obj,
    IsTerminal (grothCat C F) t ∧ IsTerminal C t.1) ∧
  (∀ x y : (grothCat C F).Obj,
    ∃ (z : (grothCat C F).Obj)
      (q₁ : (grothCat C F).Hom z x)
      (q₂ : (grothCat C F).Hom z y),
      IsBinaryProduct (grothCat C F) q₁ q₂ ∧
      IsBinaryProduct C q₁.1 q₂.1)

/-! ## 4. Concrete Categories for Positive and Negative Witnesses -/

/-- The Lawvere syntactic category of sets $\mathrm{FinSet}^{\mathrm{op}}$:
objects are $n \in \mathbb{N}$ (representing $X^n$), morphisms $m \to n$ are
functions $\mathrm{Fin}\ n \to \mathrm{Fin}\ m$. -/
abbrev lawvereSetCat : SmallCat where
  Obj := Nat
  Hom m n := Fin n → Fin m
  id _ := fun i => i
  comp g f := fun i => f (g i)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Finite products in $\mathrm{FinSet}^{\mathrm{op}}$: terminal $0$, binary product $m + n$. -/
def lawvereSetProd : FinProdData lawvereSetCat where
  term := 0
  toTerm _ := Fin.elim0
  toTerm_uniq _ := funext (fun i => Fin.elim0 i)
  prod m n := m + n
  fst m n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩
  snd m n := fun j => ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩
  pair {w m n} f g := fun k =>
    if h : k.val < m then f ⟨k.val, h⟩
    else g ⟨k.val - m, by omega⟩
  fst_pair {w m n} f g := by
    funext i
    simp [i.isLt]
  snd_pair {w m n} f g := by
    funext j
    have hnot : ¬ (m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right m j.val)
    simp [hnot]
  pair_uniq {w m n} f g h hf hg := by
    funext k
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceDIte]
      exact congrFun hf ⟨k.val, hk⟩
    · simp only [hk, ↓reduceDIte]
      have hklt : k.val < m + n := k.isLt
      have hle : m ≤ k.val := Nat.le_of_not_lt hk
      have hsub : m + (k.val - m) = k.val := Nat.add_sub_of_le hle
      have hfin : (⟨m + (k.val - m), hsub.symm ▸ hklt⟩ : Fin (m + n)) = k := Fin.ext hsub
      have hgk := congrFun hg ⟨k.val - m, Nat.sub_lt_left_of_lt_add hle hklt⟩
      dsimp [lawvereSetCat] at hgk
      rw [hfin] at hgk
      exact hgk

/-- The terminal category $\mathbf{1}$. -/
abbrev unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Finite products in $\mathbf{1}$. -/
def unitCatProd : FinProdData unitCat where
  term := ()
  toTerm _ := ()
  toTerm_uniq _ := rfl
  prod _ _ := ()
  fst _ _ := ()
  snd _ _ := ()
  pair _ _ := ()
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_uniq _ _ _ := rfl

/-- The walking arrow category $\mathbf{2}$ ($0 \le 1$, i.e., `false ≤ true`). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by cases f with | up hf => cases g with | up hg => cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Main theorem for MO 427318:
1. Exact IFF characterization for `Set`-valued functors (discrete opfibrations).
2. Cocartesian morphism characterization in $\int F$ for `Cat`-valued functors.
3. Exact IFF characterization for `Cat`-valued functors (Grothendieck opfibrations).
4. Concrete non-degenerate positive witnesses on the Lawvere syntactic category
   $\mathrm{FinSet}^{\mathrm{op}}$ (both `Set`-valued and non-discrete `Cat`-valued).
5. Concrete non-degenerate negative witnesses showing failure of terminal preservation,
   failure of binary product preservation (while preserving terminal), and the strict
   necessity of cocartesian product projections for `Cat`-valued functors. -/
theorem main :
    -- (1) Exact IFF for Set-valued functors (discrete opfibrations)
    (∀ (C : SmallCat) (P : FinProdData C) (F : SetFunctor C),
      PreservesFinProdSet P F ↔ HasPreservedFinProdSet C F) ∧
    -- (2) Characterization of p-cocartesian morphisms in ∫ F
    (∀ (C : SmallCat) (F : CatFunctor C)
       {p q : (grothCat C F).Obj} (φ : (grothCat C F).Hom p q),
      IsCocartesian C F φ ↔ IsIso (F.obj q.1) φ.2) ∧
    -- (3) Exact IFF for Cat-valued functors (Grothendieck opfibrations)
    (∀ (C : SmallCat) (P : FinProdData C) (F : CatFunctor C),
      PreservesFinProdCat P F ↔ CocartesianFinProdCond P F) ∧
    -- (4a) Positive Set-valued witness: Lawvere model F(n) = (Fin n → Bool)
    (∃ F : SetFunctor lawvereSetCat,
      (∀ n, F.obj n = (Fin n → Bool)) ∧
      PreservesFinProdSet lawvereSetProd F ∧
      HasPreservedFinProdSet lawvereSetCat F) ∧
    -- (4b) Positive non-discrete Cat-valued witness: Lawvere 2-model F(n) = (Fin n → 2)
    (∃ F : CatFunctor lawvereSetCat,
      (∀ n, (F.obj n).Obj = (Fin n → Bool)) ∧
      (∃ (a b : (F.obj 1).Obj) (α : (F.obj 1).Hom a b), ¬ IsIso (F.obj 1) α) ∧
      PreservesFinProdCat lawvereSetProd F ∧
      CocartesianFinProdCond lawvereSetProd F) ∧
    -- (5a) Negative Set-valued witness: fails terminal preservation
    (∃ F : SetFunctor lawvereSetCat,
      (∀ n, F.obj n = Bool) ∧
      ¬ PreservesFinProdSet lawvereSetProd F ∧
      ¬ HasPreservedFinProdSet lawvereSetCat F) ∧
    -- (5b) Negative Set-valued witness: preserves terminal, fails binary products
    (∃ F : SetFunctor lawvereSetCat,
      (Nonempty (F.obj lawvereSetProd.term) ∧
        ∀ x y : F.obj lawvereSetProd.term, x = y) ∧
      ¬ PreservesFinProdSet lawvereSetProd F ∧
      ¬ HasPreservedFinProdSet lawvereSetCat F) ∧
    -- (5c) Negative Cat-valued witness: ∫ F has p-preserved finite products,
    --      yet F does NOT preserve finite products (projections fail to be cocartesian)
    (∃ F : CatFunctor unitCat,
      F.obj () = arrowCat ∧
      HasPreservedFinProdCat unitCat F ∧
      ¬ PreservesFinProdCat unitCatProd F ∧
      ¬ CocartesianFinProdCond unitCatProd F) := by
  sorry

end OMA.S_mo_427318
