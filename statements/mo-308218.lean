import Mathlib

/-!
# On the Number of Parallel Automorphism Lines

Source: https://mathoverflow.net/questions/308218

Given a group `G`, the transfinite automorphism tower (or automorphism line) of `G` is the
transfinite directed system of groups `(G_α, τ_{α, β})` indexed by ordinals `α ≤ β`, defined by:
- `G_0 = G`,
- `G_{α + 1} = Aut(G_α)` with transition map `τ_{α, α + 1} : G_α →* Aut(G_α)` given by the
  conjugation (inner automorphism) homomorphism `MulAut.conj`, and
- at every limit ordinal `λ`, `G_λ = varinjlim_{β < λ} G_β` is the direct limit of the directed
  system `(G_β, τ_{β, γ})_{β ≤ γ < λ}`, with canonical transition maps `τ_{β, λ} : G_β →* G_λ`.

Two groups `G` and `H` have *convergent* automorphism lines (`G ~ H`) if there exist ordinals
`α, β` such that `G_α ≃* H_β`; otherwise their automorphism lines are *parallel*.

For any infinite cardinal `κ` (represented by an infinite carrier type `X : Type u` with `#X = κ`),
let `𝒞_κ` be the collection of all group structures on `X` (representing all isomorphism classes
of groups of cardinality `κ`). MathOverflow 308218 asks for the cardinality of `𝒞_κ / ~`, the
number of distinct parallel automorphism lines of groups of cardinality `κ`.

`theorem main` states the exact answer in ZFC for every infinite cardinal `κ`:
`#(𝒞_κ / ~) = 2 ^ κ`.
-/

namespace OMA.S_mo_308218

universe u

noncomputable section

/-- A bundled group whose carrier lives in `Type u`. -/
structure SmallGroup : Type (u + 1) where
  carrier : Type u
  [group : Group carrier]

instance smallGroupInst (G : SmallGroup.{u}) : Group G.carrier := G.group

/-- The canonical isomorphism induced by an equality of `SmallGroup`s. -/
def SmallGroup.castEquiv {A B : SmallGroup.{u}} (h : A = B) : A.carrier ≃* B.carrier :=
  h ▸ MulEquiv.refl A.carrier

/-- A directed system of groups in `Type u` indexed by ordinals strictly below `o`. -/
structure DirectedGrpSys (o : Ordinal.{u}) : Type (u + 1) where
  obj : Set.Iio o → SmallGroup.{u}
  map : ∀ {x y : Set.Iio o}, x ≤ y → (obj x).carrier →* (obj y).carrier
  map_id : ∀ x, map (le_refl x) = MonoidHom.id _
  map_comp : ∀ {x y z} (h₁ : x ≤ y) (h₂ : y ≤ z), map (h₁.trans h₂) = (map h₂).comp (map h₁)

/-- The carrier family on `o.ToType` associated to a directed system `S` below `o`. -/
def limitCarrier (o : Ordinal.{u}) (S : DirectedGrpSys o) (i : o.ToType) : Type u :=
  (S.obj (Ordinal.ToType.mk.symm i)).carrier

instance limitCarrierGroup (o : Ordinal.{u}) (S : DirectedGrpSys o) (i : o.ToType) :
    Group (limitCarrier o S i) :=
  (S.obj (Ordinal.ToType.mk.symm i)).group

/-- Transition homomorphisms along `o.ToType`. -/
def limitSysMap (o : Ordinal.{u}) (S : DirectedGrpSys o) (i j : o.ToType) (hij : i ≤ j) :
    limitCarrier o S i →* limitCarrier o S j :=
  S.map (Ordinal.ToType.mk.symm.monotone hij)

/-- The `DirectedSystem` structure on `(limitCarrier o S, limitSysMap o S)`. -/
instance limitDirectedSystem (o : Ordinal.{u}) (S : DirectedGrpSys o) :
    DirectedSystem (limitCarrier o S) (fun i j h => limitSysMap o S i j h) where
  map_self i x := by
    change S.map (Ordinal.ToType.mk.symm.monotone (le_refl i)) x = x
    rw [S.map_id]
    rfl
  map_map i j k hij hjk x := by
    change S.map _ (S.map _ x) = S.map _ x
    have hcomp := S.map_comp (Ordinal.ToType.mk.symm.monotone hij)
      (Ordinal.ToType.mk.symm.monotone hjk)
    exact (congrFun (congrArg DFunLike.coe hcomp) x).symm

/-- The direct limit group at a limit ordinal `o`. -/
def limitGroup (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o) :
    SmallGroup.{u} :=
  have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
  ⟨DirectLimit (limitCarrier o S) (fun i j h => limitSysMap o S i j h)⟩

/-- Transport from stage `x < o` into the corresponding `limitCarrier` fiber. -/
def toLimitCarrier (o : Ordinal.{u}) (S : DirectedGrpSys o) (x : Set.Iio o) :
    (S.obj x).carrier ≃* limitCarrier o S (Ordinal.ToType.mk x) :=
  SmallGroup.castEquiv (congrArg S.obj (Ordinal.ToType.mk.symm_apply_apply x).symm)

/-- The canonical homomorphism from stage `x < o` into the direct limit group at `o`. -/
def limitMap (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o)
    (x : Set.Iio o) : (S.obj x).carrier →* (limitGroup o ho S).carrier :=
  have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
  { toFun := fun a =>
      @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h))
        ⟨Ordinal.ToType.mk x, toLimitCarrier o S x a⟩
    map_one' := by
      rw [map_one]
      exact (DirectLimit.one_def (Ordinal.ToType.mk x)).symm
    map_mul' := fun a b => by
      rw [map_mul]
      exact (DirectLimit.mul_def (Ordinal.ToType.mk x) _ _).symm }

/-- A partial transfinite automorphism tower of `G` defined on all ordinals `≤ α`. -/
structure AutTowerUpTo (G : SmallGroup.{u}) (α : Ordinal.{u}) : Type (u + 1) where
  obj : Set.Iic α → SmallGroup.{u}
  map : ∀ {x y : Set.Iic α}, x ≤ y → (obj x).carrier →* (obj y).carrier
  map_id : ∀ x, map (le_refl x) = MonoidHom.id _
  map_comp : ∀ {x y z} (h₁ : x ≤ y) (h₂ : y ≤ z), map (h₁.trans h₂) = (map h₂).comp (map h₁)
  obj_zero : obj ⟨0, Set.mem_Iic.mpr bot_le⟩ = G
  obj_succ : ∀ (β : Ordinal.{u}) (h : Order.succ β ≤ α),
    obj ⟨Order.succ β, h⟩ = ⟨MulAut (obj ⟨β, (Order.le_succ β).trans h⟩).carrier⟩
  map_succ : ∀ (β : Ordinal.{u}) (h : Order.succ β ≤ α),
    (SmallGroup.castEquiv (obj_succ β h)).toMonoidHom.comp
      (map (x := ⟨β, (Order.le_succ β).trans h⟩) (y := ⟨Order.succ β, h⟩) (Order.le_succ β)) =
      MulAut.conj
  obj_limit : ∀ (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (h : o ≤ α),
    obj ⟨o, h⟩ = limitGroup o ho
      { obj := fun x => obj ⟨x.1, le_of_lt (lt_of_lt_of_le x.2 h)⟩
        map := fun hij => map hij
        map_id := fun x => map_id ⟨x.1, le_of_lt (lt_of_lt_of_le x.2 h)⟩
        map_comp := fun h₁ h₂ => map_comp h₁ h₂ }
  map_limit : ∀ (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (h : o ≤ α) (x : Set.Iio o),
    (SmallGroup.castEquiv (obj_limit o ho h)).toMonoidHom.comp
      (map (x := ⟨x.1, le_of_lt (lt_of_lt_of_le x.2 h)⟩) (y := ⟨o, h⟩) (le_of_lt x.2)) =
      limitMap o ho
        { obj := fun z => obj ⟨z.1, le_of_lt (lt_of_lt_of_le z.2 h)⟩
          map := fun hij => map hij
          map_id := fun z => map_id ⟨z.1, le_of_lt (lt_of_lt_of_le z.2 h)⟩
          map_comp := fun h₁ h₂ => map_comp h₁ h₂ } x

/-- Two groups `G` and `H` have *convergent* automorphism lines if some stages `G_α` and `H_β`
of their transfinite automorphism towers are isomorphic. -/
def Converges (G H : SmallGroup.{u}) : Prop :=
  ∃ (α β : Ordinal.{u}) (TG : AutTowerUpTo G α) (TH : AutTowerUpTo H β),
    Nonempty ((TG.obj ⟨α, Set.mem_Iic.mpr le_rfl⟩).carrier ≃*
              (TH.obj ⟨β, Set.mem_Iic.mpr le_rfl⟩).carrier)

/-- The convergence equivalence relation on the type `Group X` of all group structures on a
carrier `X : Type u`. (Since `Converges` is itself an equivalence relation, its equivalence
closure agrees with `Converges`.) -/
def convergesSetoid (X : Type u) : Setoid (Group X) where
  r := Relation.EqvGen (fun g₁ g₂ => Converges (@SmallGroup.mk X g₁) (@SmallGroup.mk X g₂))
  iseqv := Relation.EqvGen.is_equivalence _

/-- For every infinite cardinal `κ` (represented by an infinite carrier type `X : Type u` of
cardinality `κ`), the number of distinct parallel automorphism lines of groups of cardinality `κ`
is `2 ^ κ`. -/
theorem main :
    ∀ (X : Type u) [Infinite X],
      Cardinal.mk (Quotient (convergesSetoid X)) = 2 ^ Cardinal.mk X := by
  sorry

end

end OMA.S_mo_308218
