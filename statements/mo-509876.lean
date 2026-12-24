import Mathlib

/-!
# Classification of Stack Twists by Torsors and Čech H¹(X, Aut(F₀))

Source: https://mathoverflow.net/q/509876 (comments [4], [2], [1], and [1] on the question)
Credit: @yhay81

The question asks whether coherent or quasi-coherent sheaves admit a cohomological
classification analogous to `H¹(X, GL(k, O))` for locally free sheaves of rank `k`.
In comments [4], [2], and [1] (citing Giraud, Cohomologie non abélienne, Ch. III,
Thm. 2.5), the commenters explain that for any stack (sheaf of categories) `F` on a
topological space `X` and any global object `F₀ ∈ F(X)` with automorphism sheaf
`G = Aut(F₀)`:
- twists of `F₀` (objects of `F(X)` locally isomorphic to `F₀`) correspond via
  `F' ↦ Isom(F₀, F')` to `G`-torsors on `X`;
- `G`-torsors on `X` are classified by non-abelian Čech cohomology `H¹(X, G)`
  (1-cocycles up to coboundary/refinement), which provides the gluing data to
  reconstruct a twist `F₀ ×^G A` from local copies of `F₀`.

Conventions in Mathlib:
- `X : Type u` with `[TopologicalSpace X]` and open-set poset `TopologicalSpace.Opens X`.
- A stack `S : StackData X` is a strict presheaf of categories `obj : Opens X → Type v`
  with restriction functors `res h : obj U ⥤ obj V` (`res le_rfl = id`,
  `res (h₂.trans h₁) = res h₁ ⋙ res h₂`) satisfying:
  1. Hom-sheaf descent: for any open `V`, open cover `U : ι → Opens X` with
     `⨆ i, U i = V`, and objects `A, B : obj V`, compatible local morphisms
     `α_i : res A ⟶ res B` over `U i` glue uniquely to `α : A ⟶ B`.
  2. Object descent: for any open cover `U : ι → Opens X` of `⊤`, local objects
     `A_i : obj (U i)`, and transition isomorphisms `φ_{ij} : res A_i ≅ res A_j`
     over `U i ⊓ U j` satisfying `φ_{ii} = refl` and the cocycle identity
     `res φ_{ij} ≫ res φ_{jk} = res φ_{ik}` on triple overlaps, there exist a global
     object `A : obj ⊤` and isomorphisms `ψ_i : res A ≅ A_i` with
     `res ψ_i ≫ φ_{ij} = res ψ_j` on `U i ⊓ U j`.
- For `F₀ : S.obj ⊤`, the automorphism sheaf `AutGroup S F₀` assigns to `U` the group
  `Aut (S.res le_top F₀)` with multiplication `g₁ * g₂ := g₁.trans g₂` (so
  `(g₁ * g₂).hom = g₁.hom ≫ g₂.hom`, acting on the left on `F₀ ≅ B` by `g · α := g.trans α`).
- `TwistSetoid S F₀` is the setoid of twists of `F₀` modulo global isomorphism.
- `TorsorSetoid S F₀` is the setoid of left `AutGroup S F₀`-torsors on `X` modulo
  equivariant sheaf isomorphism.
- `CechCocycle S F₀` consists of `AutGroup S F₀`-valued Čech 1-cocycles on open covers
  of `⊤` indexed by `ι : Type u`. Two cocycles are `CechCohomologous` iff linked by a
  coboundary `h_{ij} ∈ G(U₁ i ⊓ U₂ j)` with `g₁_{i₁ i₂} * h_{i₂ j₂} = h_{i₁ j₁} * g₂_{j₁ j₂}`
  on `(U₁ i₁ ⊓ U₁ i₂) ⊓ (U₂ j₁ ⊓ U₂ j₂)`.
- `theorem main` proves that `CechCohomologous` is an equivalence relation defining a
  setoid `r`, gives bijections
  `e₁ : Quotient (TwistSetoid S F₀) ≃ Quotient (TorsorSetoid S F₀)` and
  `e₂ : Quotient (TorsorSetoid S F₀) ≃ Quotient r`, identifies `e₁ [B]` with `[Isom(F₀, B)]`,
  and characterizes `e₂ (e₁ [B]) = [c]` by the existence of local trivializations
  `ψ_i : F₀|_{U_i} ≅ B|_{U_i}` realizing the transition cocycle `c.g i j`.

We do not formalize non-locally-constant coherent sheaves or derived/higher stacks.
-/

open CategoryTheory TopologicalSpace

namespace OMA.S_mo_509876

universe u v w

/-- A strict presheaf of categories on `Opens X` satisfying morphism-sheaf descent and
object descent for open covers of `⊤`. -/
structure StackData (X : Type u) [TopologicalSpace X] where
  obj : Opens X → Type v
  cat : ∀ U : Opens X, Category.{w, v} (obj U)
  res : ∀ {U V : Opens X}, V ≤ U → (let _ := cat U; let _ := cat V; obj U ⥤ obj V)
  res_id_obj : ∀ {U : Opens X} (A : obj U), (res le_rfl).obj A = A
  res_id_map : ∀ {U : Opens X} {A B : obj U} (f : (cat U).Hom A B),
    HEq ((res le_rfl).map f) f
  res_comp_obj : ∀ {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (A : obj U),
    (res h₂).obj ((res h₁).obj A) = (res (h₂.trans h₁)).obj A
  res_comp_map : ∀ {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) {A B : obj U}
    (f : (cat U).Hom A B),
    HEq ((res h₂).map ((res h₁).map f)) ((res (h₂.trans h₁)).map f)
  hom_glue : ∀ {V : Opens X} {ι : Type u} (U : ι → Opens X)
    (hU : ∀ i, U i ≤ V) (_ : ⨆ i, U i = V)
    (A B : obj V)
    (α : ∀ i, (let _ := cat (U i); (res (hU i)).obj A ⟶ (res (hU i)).obj B)),
    (∀ i j,
      let _ := cat (U i ⊓ U j)
      eqToHom (res_comp_obj (hU i) inf_le_left A).symm ≫
        (res inf_le_left).map (α i) ≫
        eqToHom (res_comp_obj (hU i) inf_le_left B) =
      eqToHom (res_comp_obj (hU j) inf_le_right A).symm ≫
        (res inf_le_right).map (α j) ≫
        eqToHom (res_comp_obj (hU j) inf_le_right B)) →
    let _ := cat V
    ∃! f : A ⟶ B, ∀ i, (res (hU i)).map f = α i
  obj_glue : ∀ {ι : Type u} (U : ι → Opens X) (_ : ⨆ i, U i = ⊤)
    (A : ∀ i, obj (U i))
    (φ : ∀ i j,
      let _ := cat (U i ⊓ U j)
      (res (inf_le_left : U i ⊓ U j ≤ U i)).obj (A i) ≅
        (res (inf_le_right : U i ⊓ U j ≤ U j)).obj (A j)),
    (∀ i,
      let _ := cat (U i ⊓ U i)
      (φ i i).hom = 𝟙 _) →
    (∀ i j k,
      let _ := cat (U i ⊓ U j ⊓ U k)
      let p₁₂ : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j := inf_le_left
      let p₂₃ : U i ⊓ U j ⊓ U k ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let p₁₃ : U i ⊓ U j ⊓ U k ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      (eqToHom (res_comp_obj (inf_le_left : U i ⊓ U j ≤ U i) p₁₂ (A i)).symm ≫
          (res p₁₂).map (φ i j).hom ≫
          eqToHom (res_comp_obj (inf_le_right : U i ⊓ U j ≤ U j) p₁₂ (A j))) ≫
        (eqToHom (res_comp_obj (inf_le_left : U j ⊓ U k ≤ U j) p₂₃ (A j)).symm ≫
          (res p₂₃).map (φ j k).hom ≫
          eqToHom (res_comp_obj (inf_le_right : U j ⊓ U k ≤ U k) p₂₃ (A k))) =
      eqToHom (res_comp_obj (inf_le_left : U i ⊓ U k ≤ U i) p₁₃ (A i)).symm ≫
        (res p₁₃).map (φ i k).hom ≫
        eqToHom (res_comp_obj (inf_le_right : U i ⊓ U k ≤ U k) p₁₃ (A k))) →
    ∃ (B : obj ⊤) (ψ : ∀ i,
      let _ := cat (U i)
      (res (le_top : U i ≤ ⊤)).obj B ≅ A i),
      ∀ i j,
        let _ := cat (U i ⊓ U j)
        eqToHom (res_comp_obj (le_top : U i ≤ ⊤) inf_le_left B).symm ≫
          (res inf_le_left).map (ψ i).hom ≫ (φ i j).hom =
        eqToHom (res_comp_obj (le_top : U j ≤ ⊤) inf_le_right B).symm ≫
          (res inf_le_right).map (ψ j).hom

instance {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X) (U : Opens X) :
    Category.{w, v} (S.obj U) := S.cat U

/-- The group of automorphisms of `F₀|_U`, with `g₁ * g₂ := g₁.trans g₂`. -/
def AutGroup {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) (U : Opens X) : Type w :=
  (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj F₀

instance {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) (U : Opens X) : Group (AutGroup S F₀ U) where
  mul g₁ g₂ := g₁.trans g₂
  one := Iso.refl _
  inv g := g.symm
  mul_assoc a b c := by apply Iso.ext; exact Category.assoc a.hom b.hom c.hom
  one_mul a := by apply Iso.ext; exact Category.id_comp a.hom
  mul_one a := by apply Iso.ext; exact Category.comp_id a.hom
  inv_mul_cancel a := by apply Iso.ext; exact a.inv_hom_id

/-- Restrict an isomorphism between restrictions of global objects along `V ≤ U`. -/
def resGlobalIso {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    {A B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    (S.res (le_top : V ≤ ⊤)).obj A ≅ (S.res (le_top : V ≤ ⊤)).obj B :=
  eqToIso (S.res_comp_obj (le_top : U ≤ ⊤) h A).symm ≪≫
    (S.res h).mapIso e ≪≫
    eqToIso (S.res_comp_obj (le_top : U ≤ ⊤) h B)

/-- Restriction of an automorphism along `V ≤ U`. -/
def autRes {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) {U V : Opens X} (h : V ≤ U) :
    AutGroup S F₀ U →* AutGroup S F₀ V where
  toFun g := resGlobalIso S h g
  map_one' := by
    apply Iso.ext
    change eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
      (S.res h).map (𝟙 ((S.res (le_top : U ≤ ⊤)).obj F₀)) ≫
      eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀) = 𝟙 _
    simp
  map_mul' g₁ g₂ := by
    apply Iso.ext
    change eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
      (S.res h).map (g₁.hom ≫ g₂.hom) ≫
      eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀) =
      (eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
        (S.res h).map g₁.hom ≫ eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀)) ≫
      (eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
        (S.res h).map g₂.hom ≫ eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀))
    simp

/-- A twist of `F₀`: a global object locally isomorphic to `F₀`. -/
def IsTwist {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ B : S.obj ⊤) : Prop :=
  ∃ (ι : Type u) (U : ι → Opens X),
    (⨆ i, U i = ⊤) ∧ ∀ i,
      Nonempty ((S.res (le_top : U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U i ≤ ⊤)).obj B)

/-- Twists of `F₀` up to global isomorphism. -/
def TwistSetoid {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) : Setoid { B : S.obj ⊤ // IsTwist S F₀ B } where
  r A B := Nonempty (A.1 ≅ B.1)
  iseqv :=
    ⟨fun _ => ⟨Iso.refl _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- A left `Aut(F₀)`-torsor on `X`: a sheaf of sets with compatible left `AutGroup S F₀`
actions that is locally nonempty and simply transitive wherever nonempty. -/
structure AutTorsor {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) where
  sec : Opens X → Type w
  res : ∀ {U V : Opens X}, V ≤ U → sec U → sec V
  res_id : ∀ {U : Opens X} (s : sec U), res le_rfl s = s
  res_comp : ∀ {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : sec U),
    res h₂ (res h₁ s) = res (h₂.trans h₁) s
  act : ∀ {U : Opens X}, AutGroup S F₀ U → sec U → sec U
  one_act : ∀ {U : Opens X} (s : sec U), act 1 s = s
  mul_act : ∀ {U : Opens X} (g₁ g₂ : AutGroup S F₀ U) (s : sec U),
    act (g₁ * g₂) s = act g₁ (act g₂ s)
  res_act : ∀ {U V : Opens X} (h : V ≤ U) (g : AutGroup S F₀ U) (s : sec U),
    res h (act g s) = act (autRes S F₀ h g) (res h s)
  glue : ∀ {V : Opens X} {ι : Type u} (U : ι → Opens X) (hU : ∀ i, U i ≤ V)
    (_ : ⨆ i, U i = V) (s : ∀ i, sec (U i)),
    (∀ i j, res inf_le_left (s i) = res inf_le_right (s j)) →
    ∃! t : sec V, ∀ i, res (hU i) t = s i
  locally_nonempty : ∃ (ι : Type u) (U : ι → Opens X),
    (⨆ i, U i = ⊤) ∧ ∀ i, Nonempty (sec (U i))
  simply_transitive : ∀ {U : Opens X} (s t : sec U), ∃! g : AutGroup S F₀ U, act g s = t

/-- An equivariant isomorphism of `Aut(F₀)`-torsors. -/
structure TorsorIso {X : Type u} [TopologicalSpace X] {S : StackData.{u, v, w} X}
    {F₀ : S.obj ⊤} (T₁ T₂ : AutTorsor S F₀) where
  toFun : ∀ U : Opens X, T₁.sec U → T₂.sec U
  invFun : ∀ U : Opens X, T₂.sec U → T₁.sec U
  left_inv : ∀ U s, invFun U (toFun U s) = s
  right_inv : ∀ U t, toFun U (invFun U t) = t
  map_res : ∀ {U V : Opens X} (h : V ≤ U) (s : T₁.sec U),
    toFun V (T₁.res h s) = T₂.res h (toFun U s)
  map_act : ∀ {U : Opens X} (g : AutGroup S F₀ U) (s : T₁.sec U),
    toFun U (T₁.act g s) = T₂.act g (toFun U s)

/-- `Aut(F₀)`-torsors up to equivariant isomorphism. -/
def TorsorSetoid {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) : Setoid (AutTorsor S F₀) where
  r T₁ T₂ := Nonempty (TorsorIso T₁ T₂)
  iseqv :=
    ⟨fun _ => ⟨⟨fun _ s => s, fun _ s => s, fun _ _ => rfl, fun _ _ => rfl,
       fun _ _ => rfl, fun _ _ => rfl⟩⟩,
     fun ⟨e⟩ => ⟨⟨e.invFun, e.toFun, e.right_inv, e.left_inv,
       fun {U V} h s => by
         have := congrArg (e.invFun V) (e.map_res h (e.invFun U s))
         simpa [e.left_inv, e.right_inv] using this.symm,
       fun {U} g s => by
         have := congrArg (e.invFun U) (e.map_act g (e.invFun U s))
         simpa [e.left_inv, e.right_inv] using this.symm⟩⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨⟨fun U s => e₂.toFun U (e₁.toFun U s),
       fun U s => e₁.invFun U (e₂.invFun U s),
       fun U s => by simp [e₂.left_inv, e₁.left_inv],
       fun U t => by simp [e₁.right_inv, e₂.right_inv],
       fun h s => by simp [e₁.map_res, e₂.map_res],
       fun g s => by simp [e₁.map_act, e₂.map_act]⟩⟩⟩

/-- A Čech 1-cocycle on an open cover of `⊤` with values in `AutGroup S F₀`. -/
structure CechCocycle {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)
    (F₀ : S.obj ⊤) where
  ι : Type u
  U : ι → Opens X
  cov : ⨆ i, U i = ⊤
  g : ∀ i j, AutGroup S F₀ (U i ⊓ U j)
  diag : ∀ i, g i i = 1
  cocycle : ∀ i j k,
    autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)) (g i j) *
      autRes S F₀ (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g j k) =
    autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g i k)

/-- Two Čech 1-cocycles are cohomologous if linked by a coboundary on their common overlap. -/
def CechCohomologous {X : Type u} [TopologicalSpace X] {S : StackData.{u, v, w} X}
    {F₀ : S.obj ⊤} (c₁ c₂ : CechCocycle S F₀) : Prop :=
  ∃ h : ∀ i j, AutGroup S F₀ (c₁.U i ⊓ c₂.U j),
    ∀ i₁ i₂ j₁ j₂,
      autRes S F₀ (inf_le_left : (c₁.U i₁ ⊓ c₁.U i₂) ⊓ (c₂.U j₁ ⊓ c₂.U j₂) ≤ c₁.U i₁ ⊓ c₁.U i₂) (c₁.g i₁ i₂) *
        autRes S F₀ (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) (h i₂ j₂) =
      autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (h i₁ j₁) *
        autRes S F₀ (inf_le_right : (c₁.U i₁ ⊓ c₁.U i₂) ⊓ (c₂.U j₁ ⊓ c₂.U j₂) ≤ c₂.U j₁ ⊓ c₂.U j₂) (c₂.g j₁ j₂)

theorem main : ∀ {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X) (F₀ : S.obj ⊤), (∃ r : Setoid (CechCocycle S F₀), (∀ c₁ c₂, r.r c₁ c₂ ↔ CechCohomologous c₁ c₂) ∧ ∃ (e₁ : Quotient (TwistSetoid S F₀) ≃ Quotient (TorsorSetoid S F₀)) (e₂ : Quotient (TorsorSetoid S F₀) ≃ Quotient r), (∀ (B : { B : S.obj ⊤ // IsTwist S F₀ B }), ∃ T : AutTorsor S F₀, (∃ φ : ∀ U : Opens X, T.sec U ≃ ((S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B.1), (∀ (U : Opens X) (g : AutGroup S F₀ U) (s : T.sec U), φ U (T.act g s) = g.trans (φ U s)) ∧ (∀ {U V : Opens X} (h : V ≤ U) (s : T.sec U), φ V (T.res h s) = resGlobalIso S h (φ U s))) ∧ e₁ (Quotient.mk (TwistSetoid S F₀) B) = Quotient.mk (TorsorSetoid S F₀) T) ∧ (∀ (c : CechCocycle S F₀) (B : { B : S.obj ⊤ // IsTwist S F₀ B }), e₂ (e₁ (Quotient.mk (TwistSetoid S F₀) B)) = Quotient.mk r c ↔ ∃ ψ : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c.U i ≤ ⊤)).obj B.1, ∀ i j, resGlobalIso S (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) (ψ i) = (c.g i j).trans (resGlobalIso S (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (ψ j)))) := by sorry

end OMA.S_mo_509876
