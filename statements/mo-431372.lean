import Mathlib.Init

/-!
# MathOverflow 431372: Will the least class satisfying Scott set theory interpret AC and CH?

We formalize Dana Scott's set theory ST (from *More on the Axiom of Extensionality*, 1961)
as presented in MO 431372, together with:
1. The first-order language of set theory (`=`, `∈`), coextensionality, extent-functionality,
   and the five axioms of ST (Strong Infinity, Finite Union, Infinite Union, Power restricted
   to sets, and first-order Extent-Replacement), without Extensionality or Regularity.
2. The least fixed-point class `I` satisfying `∀ x, x ∈ I ↔ Set(x) ∧ x ⊆ I`, and the
   Scott-induced quotient interpretation `I / ~` by bisimulation.
3. Explicit first-order sentences `axiomRegularity`, `axiomAC`, and `axiomCH`.

We establish:
- **Regularity holds**: For every set structure `M`, `ScottQuot M` (built on the least
  fixed-point class `LeastClass M`) satisfies Extensionality, well-foundedness of `∈`, and
  the first-order Axiom of Regularity; whenever `M` satisfies ST, `ScottQuot M` also
  satisfies Empty Set, Pairing, and Union.
- **AC and CH are NOT entailed by the minimality of `I`**: Every well-founded model `M` of ZF
  already satisfies all five axioms of ST, has `LeastClass M = univ`, and has
  `ScottQuot M ≅ M`, preserving every first-order sentence. In particular, any well-founded
  model of `ZF + ¬AC` (resp. `ZF + ¬CH`) yields a model of ST whose Scott interpretation via
  the minimal class `I` refutes `axiomAC` (resp. `axiomCH`).
- **Non-vacuity and strict separation**: There exists a well-founded model of ZF (hence of ST)
  in `Type 1`, and there exists a non-extensional, non-well-founded structure in `Type 0`
  whose Scott quotient on `LeastClass` still satisfies Extensionality and Regularity.
-/

namespace OMA.S_mo_431372

universe u

/-- First-order formulas in the language of set theory (`=` and `∈`) with de Bruijn indices. -/
inductive Formula : Type
  | eq (i j : Nat) : Formula
  | mem (i j : Nat) : Formula
  | bot : Formula
  | imp (φ ψ : Formula) : Formula
  | all (φ : Formula) : Formula

/-- Standard first-order logical connectives built from `bot`, `imp`, and `all`. -/
def Formula.neg (φ : Formula) : Formula := .imp φ .bot
def Formula.or (φ ψ : Formula) : Formula := .imp (.neg φ) ψ
def Formula.and (φ ψ : Formula) : Formula := .neg (.imp φ (.neg ψ))
def Formula.iff (φ ψ : Formula) : Formula := .and (.imp φ ψ) (.imp ψ φ)
def Formula.ex (φ : Formula) : Formula := .neg (.all (.neg φ))

/-- A structure for the first-order language of set theory. -/
structure SetStruct : Type (u + 1) where
  Dom : Type u
  mem : Dom → Dom → Prop

/-- Environment extension pushing a new bound variable at de Bruijn index 0. -/
def consEnv {α : Type u} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => ρ n

/-- Tarski satisfaction for `Formula` in a `SetStruct`. -/
def Holds (M : SetStruct.{u}) : Formula → (Nat → M.Dom) → Prop
  | .eq i j, ρ => ρ i = ρ j
  | .mem i j, ρ => M.mem (ρ i) (ρ j)
  | .bot, _ => False
  | .imp φ ψ, ρ => Holds M φ ρ → Holds M ψ ρ
  | .all φ, ρ => ∀ x : M.Dom, Holds M φ (consEnv x ρ)

/-- `Set(x)` abbreviates `∃ y, x ∈ y` (all sets are classes, not vice versa). -/
def IsSet (M : SetStruct.{u}) (x : M.Dom) : Prop :=
  ∃ y : M.Dom, M.mem x y

/-- Inclusion `a ⊆ b` in `M`. -/
def Subset (M : SetStruct.{u}) (a b : M.Dom) : Prop :=
  ∀ z : M.Dom, M.mem z a → M.mem z b

/-- Coextensionality `a =_e b` in `M`. -/
def Coext (M : SetStruct.{u}) (a b : M.Dom) : Prop :=
  ∀ z : M.Dom, M.mem z a ↔ M.mem z b

/-- Extent-functionality of a first-order relation `φ(x, y)` (with `y` at index 0, `x` at 1). -/
def ExtentFunctional (M : SetStruct.{u}) (φ : Formula) (ρ : Nat → M.Dom) : Prop :=
  ∀ x y z : M.Dom,
    Holds M φ (consEnv y (consEnv x ρ)) →
    Holds M φ (consEnv z (consEnv x ρ)) →
    Coext M y z

/-- The five axioms of Scott's set theory ST (without Extensionality or Regularity). -/
structure SatisfiesST (M : SetStruct.{u}) : Prop where
  strongInfinity :
    ∃ I : M.Dom, IsSet M I ∧
      ∀ x : M.Dom, M.mem x I ↔
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ y : M.Dom, M.mem y u ↔ IsSet M y ∧ Subset M y w) → M.mem u v) →
          M.mem x v
  finiteUnion :
    ∀ a b : M.Dom, IsSet M a → IsSet M b →
      ∃ u : M.Dom, IsSet M u ∧ ∀ x : M.Dom, M.mem x u ↔ M.mem x a ∨ M.mem x b
  infiniteUnion :
    ∀ a : M.Dom, IsSet M a →
      ∃ u : M.Dom, IsSet M u ∧ ∀ x : M.Dom, M.mem x u ↔ ∃ y : M.Dom, M.mem x y ∧ M.mem y a
  powerSet :
    ∀ a : M.Dom, IsSet M a →
      ∃ p : M.Dom, IsSet M p ∧ ∀ x : M.Dom, M.mem x p ↔ IsSet M x ∧ Subset M x a
  extentReplacement :
    ∀ (φ : Formula) (ρ : Nat → M.Dom) (a : M.Dom),
      IsSet M a → ExtentFunctional M φ ρ →
      ∃ r : M.Dom, IsSet M r ∧
        ∀ y : M.Dom, M.mem y r ↔ ∃ x : M.Dom, M.mem x a ∧ Holds M φ (consEnv y (consEnv x ρ))

/-- Standard axioms of first-order Zermelo-Fraenkel set theory (ZF). -/
structure SatisfiesZF (M : SetStruct.{u}) : Prop where
  extensionality : ∀ a b : M.Dom, Coext M a b → a = b
  regularity : ∀ a : M.Dom, (∃ x : M.Dom, M.mem x a) →
    ∃ y : M.Dom, M.mem y a ∧ ∀ z : M.Dom, M.mem z y → ¬ M.mem z a
  emptySet : ∃ e : M.Dom, ∀ x : M.Dom, ¬ M.mem x e
  pairing : ∀ a b : M.Dom, ∃ p : M.Dom, ∀ x : M.Dom, M.mem x p ↔ x = a ∨ x = b
  union : ∀ a : M.Dom, ∃ u : M.Dom, ∀ x : M.Dom, M.mem x u ↔ ∃ y : M.Dom, M.mem x y ∧ M.mem y a
  powerSet : ∀ a : M.Dom, ∃ p : M.Dom, ∀ x : M.Dom, M.mem x p ↔ Subset M x a
  infinity : ∃ ω : M.Dom,
    (∃ e : M.Dom, M.mem e ω ∧ ∀ z : M.Dom, ¬ M.mem z e) ∧
    (∀ x : M.Dom, M.mem x ω →
      ∃ s : M.Dom, M.mem s ω ∧ ∀ z : M.Dom, M.mem z s ↔ M.mem z x ∨ z = x)
  replacement :
    ∀ (φ : Formula) (ρ : Nat → M.Dom) (a : M.Dom),
      (∀ x y z : M.Dom,
        Holds M φ (consEnv y (consEnv x ρ)) →
        Holds M φ (consEnv z (consEnv x ρ)) → y = z) →
      ∃ r : M.Dom,
        ∀ y : M.Dom, M.mem y r ↔ ∃ x : M.Dom, M.mem x a ∧ Holds M φ (consEnv y (consEnv x ρ))

/-- The least fixed-point class `I` satisfying `∀ x, x ∈ I ↔ Set(x) ∧ x ⊆ I`. -/
inductive LeastClass (M : SetStruct.{u}) : M.Dom → Prop
  | intro (x : M.Dom) : IsSet M x → (∀ y : M.Dom, M.mem y x → LeastClass M y) → LeastClass M x

/-- A bisimulation relation on `M`. -/
def IsBisimulation (M : SetStruct.{u}) (R : M.Dom → M.Dom → Prop) : Prop :=
  ∀ x y : M.Dom, R x y →
    (∀ u : M.Dom, M.mem u x → ∃ v : M.Dom, M.mem v y ∧ R u v) ∧
    (∀ v : M.Dom, M.mem v y → ∃ u : M.Dom, M.mem u x ∧ R u v)

/-- Greatest bisimulation (hereditary coextensionality) on `M`. -/
def Bisim (M : SetStruct.{u}) (x y : M.Dom) : Prop :=
  ∃ R : M.Dom → M.Dom → Prop, IsBisimulation M R ∧ R x y

/-- The subtype of elements belonging to the least fixed-point class `I`. -/
abbrev SubI (M : SetStruct.{u}) : Type u :=
  { x : M.Dom // LeastClass M x }

/-- `Bisim` is an equivalence relation on `SubI M`. -/
def bisimSetoid (M : SetStruct.{u}) : Setoid (SubI M) where
  r x y := Bisim M x.1 y.1
  iseqv :=
    { refl := fun _ => ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩
      symm := fun ⟨R, hR, hxy⟩ =>
        ⟨fun a b => R b a, fun a b hab => ⟨(hR b a hab).2, (hR b a hab).1⟩, hxy⟩
      trans := fun ⟨R₁, hR₁, hxy⟩ ⟨R₂, hR₂, hyz⟩ => by
        refine ⟨fun a c => ∃ b, R₁ a b ∧ R₂ b c, fun a c ⟨b, hab, hbc⟩ => ?_, _, hxy, hyz⟩
        refine ⟨fun u hu => ?_, fun w hw => ?_⟩
        · rcases (hR₁ a b hab).1 u hu with ⟨v, hv, huv⟩
          rcases (hR₂ b c hbc).1 v hv with ⟨w, hw, hvw⟩
          exact ⟨w, hw, v, huv, hvw⟩
        · rcases (hR₂ b c hbc).2 w hw with ⟨v, hv, hvw⟩
          rcases (hR₁ a b hab).2 v hv with ⟨u, hu, huv⟩
          exact ⟨u, hu, v, huv, hvw⟩ }

/-- Scott-induced quotient interpretation `I / ~` of set theory via `LeastClass M`. -/
def ScottQuot (M : SetStruct.{u}) : SetStruct.{u} where
  Dom := Quotient (bisimSetoid M)
  mem := Quotient.lift₂
    (fun (x y : SubI M) => ∃ u : M.Dom, M.mem u y.1 ∧ Bisim M u x.1)
    (fun _ y₁ _ y₂ hx hy => by
      have hsymm : ∀ {a b : M.Dom}, Bisim M a b → Bisim M b a := fun ⟨R, hR, hab⟩ =>
        ⟨fun p q => R q p, fun p q hpq => ⟨(hR q p hpq).2, (hR q p hpq).1⟩, hab⟩
      have htrans : ∀ {a b c : M.Dom}, Bisim M a b → Bisim M b c → Bisim M a c :=
        fun ⟨R₁, hR₁, hab⟩ ⟨R₂, hR₂, hbc⟩ => by
          refine ⟨fun p r => ∃ q, R₁ p q ∧ R₂ q r, fun p r ⟨q, hpq, hqr⟩ => ?_, _, hab, hbc⟩
          refine ⟨fun u hu => ?_, fun w hw => ?_⟩
          · rcases (hR₁ p q hpq).1 u hu with ⟨v, hv, huv⟩
            rcases (hR₂ q r hqr).1 v hv with ⟨w, hw, hvw⟩
            exact ⟨w, hw, v, huv, hvw⟩
          · rcases (hR₂ q r hqr).2 w hw with ⟨v, hv, hvw⟩
            rcases (hR₁ p q hpq).2 v hv with ⟨u, hu, huv⟩
            exact ⟨u, hu, v, huv, hvw⟩
      apply propext
      constructor
      · rintro ⟨u, huy₁, hux₁⟩
        rcases hy with ⟨Ry, hRy, hy₁₂⟩
        rcases (hRy y₁.1 y₂.1 hy₁₂).1 u huy₁ with ⟨v, hvy₂, huv⟩
        exact ⟨v, hvy₂, htrans (hsymm ⟨Ry, hRy, huv⟩) (htrans hux₁ hx)⟩
      · rintro ⟨v, hvy₂, hvx₂⟩
        rcases hy with ⟨Ry, hRy, hy₁₂⟩
        rcases (hRy y₁.1 y₂.1 hy₁₂).2 v hvy₂ with ⟨u, huy₁, huv⟩
        exact ⟨u, huy₁, htrans ⟨Ry, hRy, huv⟩ (htrans hvx₂ (hsymm hx))⟩)

/-- Isomorphism of first-order set-theoretic structures. -/
structure SetStructIso (M N : SetStruct.{u}) : Type u where
  toFun : M.Dom → N.Dom
  invFun : N.Dom → M.Dom
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_mem : ∀ x y, M.mem x y ↔ N.mem (toFun x) (toFun y)

/-- Formula `a ⊆ b` (variables at indices `a`, `b`). -/
def fmSubset (a b : Nat) : Formula :=
  .all (.imp (.mem 0 (a + 1)) (.mem 0 (b + 1)))

/-- Formula asserting `e` is empty. -/
def fmEmpty (e : Nat) : Formula :=
  .all (.neg (.mem 0 (e + 1)))

/-- Formula asserting `s` is the von Neumann successor `x ∪ {x}`. -/
def fmSucc (s x : Nat) : Formula :=
  .all (.iff (.mem 0 (s + 1)) (.or (.mem 0 (x + 1)) (.eq 0 (x + 1))))

/-- Formula asserting `w` is an inductive set (contains an empty set and is closed under succ). -/
def fmInductive (w : Nat) : Formula :=
  .and
    (.ex (.and (.mem 0 (w + 1)) (fmEmpty 0)))
    (.all (.imp (.mem 0 (w + 1)) (.ex (.and (.mem 0 (w + 2)) (fmSucc 0 1)))))

/-- Formula asserting `w` is the least inductive set `ω`. -/
def fmIsOmega (w : Nat) : Formula :=
  .and (fmInductive w) (.all (.imp (fmInductive 0) (fmSubset (w + 1) 0)))

/-- Formula asserting `p` is the power set of `a`. -/
def fmPowerSet (p a : Nat) : Formula :=
  .all (.iff (.mem 0 (p + 1)) (fmSubset 0 (a + 1)))

/-- Formula asserting `u` is the unordered pair `{a, b}`. -/
def fmUnorderedPair (u a b : Nat) : Formula :=
  .all (.iff (.mem 0 (u + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))

/-- Formula asserting `p` is the Kuratowski ordered pair `{{a}, {a, b}}`. -/
def fmOrderedPair (p a b : Nat) : Formula :=
  .ex (.ex (.and (fmUnorderedPair 1 (a + 2) (a + 2))
    (.and (fmUnorderedPair 0 (a + 2) (b + 2))
      (fmUnorderedPair (p + 2) 1 0))))

/-- Formula asserting `(x, y) ∈ f` for Kuratowski pairs. -/
def fmRelMem (f x y : Nat) : Formula :=
  .ex (.and (.mem 0 (f + 1)) (fmOrderedPair 0 (x + 1) (y + 1)))

/-- Formula asserting `f` is an injection from `A` into `B`. -/
def fmInjection (f A B : Nat) : Formula :=
  .and
    (.all (.imp (.mem 0 (A + 1))
      (.ex (.and (.mem 0 (B + 2)) (fmRelMem (f + 2) 1 0)))))
    (.and
      (.all (.all (.all (.imp (fmRelMem (f + 3) 2 1)
        (.imp (fmRelMem (f + 3) 2 0) (.eq 1 0))))))
      (.all (.all (.all (.imp (fmRelMem (f + 3) 2 0)
        (.imp (fmRelMem (f + 3) 1 0) (.eq 2 1)))))))

/-- First-order Axiom of Regularity (Foundation). -/
def axiomRegularity : Formula :=
  .all (.imp (.ex (.mem 0 1))
    (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.neg (.mem 0 2)))))))

/-- First-order Axiom of Choice: every family of pairwise disjoint nonempty sets has a choice set. -/
def axiomAC : Formula :=
  .all (.imp
    (.and
      (.all (.imp (.mem 0 1) (.ex (.mem 0 1))))
      (.all (.all (.imp (.mem 1 2) (.imp (.mem 0 2)
        (.imp (.neg (.eq 1 0)) (.all (.imp (.mem 0 2) (.neg (.mem 0 1))))))))))
    (.ex (.all (.imp (.mem 0 2)
      (.ex (.and (.mem 0 1) (.and (.mem 0 2)
        (.all (.imp (.and (.mem 0 2) (.mem 0 3)) (.eq 0 1))))))))))

/-- First-order Continuum Hypothesis: every subset of `P(ω)` injects into `ω` or receives
    an injection from `P(ω)`. -/
def axiomCH : Formula :=
  .all (.all (.imp (.and (fmIsOmega 1) (fmPowerSet 0 1))
    (.all (.imp (fmSubset 0 1)
      (.or (.ex (fmInjection 0 1 3)) (.ex (fmInjection 0 2 1)))))))

/-- Main theorem resolving MathOverflow 431372:
    1. For every set structure `M : SetStruct.{0}`, `LeastClass M` is the least fixed-point
       class of `X ↦ {x | Set(x) ∧ x ⊆ X}`, and `ScottQuot M` satisfies Extensionality,
       well-foundedness, and the first-order Axiom of Regularity.
    2. Whenever `M : SetStruct.{0}` satisfies Scott's ST, `ScottQuot M` also satisfies Empty
       Set, Pairing, and Union.
    3. Every well-founded model `M : SetStruct.{0}` of ZF satisfies ST, has `LeastClass M = univ`,
       and admits an isomorphism `ScottQuot M ≅ M` preserving all first-order formulas; hence
       minimality of `I` does NOT entail AC or CH (any well-founded model of `ZF + ¬AC` or
       `ZF + ¬CH` yields an ST-model whose Scott interpretation via `I` refutes `axiomAC` or
       `axiomCH`).
    4. Non-vacuity: there exists a well-founded model `M : SetStruct.{1}` of ZF (which also
       satisfies ST, `∀ x, LeastClass M x`, and has `ScottQuot M` extensional and well-founded).
    5. Strict separation: there exists a non-extensional, non-well-founded structure in `Type 0`
       whose `LeastClass` is a proper nonempty subclass and whose `ScottQuot` satisfies
       Extensionality and Regularity. -/
theorem main :
    (∀ (M : SetStruct.{0}),
      (∀ x, LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y) ∧
      (∀ C : M.Dom → Prop,
        (∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) →
        ∀ x, LeastClass M x → C x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem ∧
      (∀ ρ, Holds (ScottQuot M) axiomRegularity ρ)) ∧
    (∀ (M : SetStruct.{0}), SatisfiesST M →
      (∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e) ∧
      (∀ a b : (ScottQuot M).Dom, ∃ p, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b) ∧
      (∀ a : (ScottQuot M).Dom, ∃ u, ∀ x, (ScottQuot M).mem x u ↔
        ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a)) ∧
    (∀ (M : SetStruct.{0}), SatisfiesZF M → WellFounded M.mem →
      SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∃ e : SetStructIso (ScottQuot M) M,
        ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
          Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n))) ∧
      ((∀ ρ, Holds M (.neg axiomAC) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomAC) ρ)) ∧
      ((∀ ρ, Holds M (.neg axiomCH) ρ) → (∀ ρ, Holds (ScottQuot M) (.neg axiomCH) ρ))) ∧
    (∃ M : SetStruct.{1},
      SatisfiesZF M ∧ WellFounded M.mem ∧ SatisfiesST M ∧
      (∀ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem) ∧
    (∃ M : SetStruct.{0},
      (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
      (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
      (∃ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem) := by
  sorry

end OMA.S_mo_431372
