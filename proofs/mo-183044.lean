import OMAStatements.S_mo_183044
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.Abel
import Mathlib.Topology.Compactness.Compact

/-!
# Hereditary Finite Basability of a Pseudovariety of Monoids

We resolve MathOverflow question 183044 (posed by `E W H Lee`, October 9, 2014), proving that
every subpseudovariety of the pseudovariety `V_fin` of finite monoids defined by the identities
`x h x y t y = x h y x t y` and `x h y t x y = x h y t y x` is finitely based in the sense of
Reiterman's theorem. We further establish an explicit finite pseudoidentity basis decomposition
for every subpseudovariety of `V_fin`, an exact criterion characterizing the subpseudovarieties
finitely based by countable `omega`-identities (implying that every aperiodic subpseudovariety
has a finite basis using only `1`, multiplication, and `x^omega`), unboundedness of the
equational and pseudoidentity variable rank, failure of equational definability inside both
`V_fin` and its aperiodic subpseudovariety, and exact subpseudovariety lattice cardinalities.
-/

namespace Mathoverflow183044

/-- An `n`-ary implicit operation on finite monoids (Reiterman 1982; Almeida 1994). -/
structure ImplicitOp (n : ℕ) where
  /-- Evaluation of the implicit operation on a finite monoid `M` at a tuple `Fin n → M`. -/
  eval : ∀ (M : Type) [Monoid M] [Finite M], (Fin n → M) → M
  /-- Naturality with respect to every monoid homomorphism between finite monoids. -/
  map_hom : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N) (a : Fin n → M),
    f (eval M a) = eval N (f ∘ a)
private lemma ImplicitOp.ext {n : ℕ} {u v : ImplicitOp n} (h : u.eval = v.eval) : u = v := by
  cases u; cases v; cases h; rfl

/-- Pointwise multiplication of `n`-ary implicit operations. -/
def ImplicitOp.mulOp {n : ℕ} (u v : ImplicitOp n) : ImplicitOp n where
  eval M _ _ a := u.eval M a * v.eval M a
  map_hom f a := (map_mul f _ _).trans (congrArg₂ (· * ·) (u.map_hom f a) (v.map_hom f a))

/-- The constant identity `n`-ary implicit operation. -/
def ImplicitOp.oneOp (n : ℕ) : ImplicitOp n where
  eval _ _ _ _ := 1
  map_hom f _ := map_one f

/-- The `i`-th coordinate projection as an `n`-ary implicit operation. -/
def ImplicitOp.proj {n : ℕ} (i : Fin n) : ImplicitOp n where
  eval _ _ _ a := a i
  map_hom _ _ := rfl

/-- Composition of a unary implicit operation with an `n`-ary implicit operation. -/
def ImplicitOp.compUnary {n : ℕ} (u : ImplicitOp 1) (v : ImplicitOp n) : ImplicitOp n where
  eval M _ _ a := u.eval M (fun _ => v.eval M a)
  map_hom f a := (u.map_hom f _).trans (congrArg (u.eval _) (funext fun _ => v.map_hom f a))

/-- Finite product of a list of `n`-ary implicit operations. -/
def ImplicitOp.listProd {n : ℕ} : List (ImplicitOp n) → ImplicitOp n
  | [] => ImplicitOp.oneOp n
  | u :: us => u.mulOp (ImplicitOp.listProd us)

/-- A finite word `List (Fin n)` viewed as an explicit `n`-ary implicit operation. -/
def ImplicitOp.ofWord {n : ℕ} (w : List (Fin n)) : ImplicitOp n where
  eval _ _ _ a := (w.map a).prod
  map_hom f a := (map_list_prod f (w.map a)).trans (congrArg List.prod List.map_map)

/-- A pseudoidentity for finite monoids: a pair of implicit operations of a common finite arity. -/
structure Pseudoidentity where
  /-- Number of variables of the pseudoidentity. -/
  arity : ℕ
  /-- Left-hand implicit operation. -/
  lhs : ImplicitOp arity
  /-- Right-hand implicit operation. -/
  rhs : ImplicitOp arity
private abbrev PsId := Pseudoidentity
/-- A finite monoid `M` satisfies a pseudoidentity `p` when `p.lhs` and `p.rhs` agree on `M`. -/
def Pseudoidentity.Holds (p : Pseudoidentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a : Fin
  p.arity → M, p.lhs.eval M a = p.rhs.eval M a

/-- A pseudovariety of finite monoids. -/
structure MonoidPseudovariety where
  /-- Membership predicate on finite monoids in `Type`. -/
  Mem : ∀ (M : Type) [Monoid M] [Finite M], Prop
  /-- The one-element monoid lies in the pseudovariety. -/
  unit_mem : Mem PUnit
  /-- Closure under injective monoid homomorphisms (submonoids and isomorphic copies). -/
  submonoid_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
    Function.Injective f → Mem N → Mem M
  /-- Closure under surjective monoid homomorphisms (quotients). -/
  quotient_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
    Function.Surjective f → Mem M → Mem N
  /-- Closure under binary direct products. -/
  prod_mem : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N], Mem M → Mem N → Mem (M × N)
private abbrev MonPV := MonoidPseudovariety
private lemma MonoidPseudovariety.ext {W₁ W₂ : MonPV} (h : ∀ (M : Type) [Monoid M] [Finite M],
  W₁.Mem M ↔ W₂.Mem M) : W₁ = W₂ := by
  cases W₁ with | mk m₁ _ _ _ _ =>
  cases W₂ with | mk m₂ _ _ _ _ =>
  congr; funext M instM instF; exact propext (@h M instM instF)

/-- A pseudoidentity `p` holds throughout a pseudovariety `W`. -/
def MonoidPseudovariety.Satisfies (W : MonoidPseudovariety) (p : Pseudoidentity) : Prop := ∀ (M :
  Type) [Monoid M] [Finite M], W.Mem M → p.Holds M

/-- Inclusion of pseudovarieties: `W` is a subpseudovariety of `V`. -/
def MonoidPseudovariety.IsSub (W V : MonoidPseudovariety) : Prop := ∀ (M : Type) [Monoid M] [Finite
  M], W.Mem M → V.Mem M

/-- The type of all subpseudovarieties of a given monoid pseudovariety `V`. -/
def Subpseudovariety (V : MonoidPseudovariety) : Type 1 := {W : MonoidPseudovariety // W.IsSub V}

/-- A pseudovariety `W` of finite monoids is finitely based if there is a finite set `B` of
pseudoidentities defining `W` among all finite monoids. -/
def MonoidPseudovariety.IsFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B : Finset
  Pseudoidentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B, p.Holds M

/-- Lee's defining pair of monoid identities `(*)` from MathOverflow 183044. -/
def SatisfiesStar (M : Type*) [Monoid M] : Prop := (∀ x h y t : M, x * h * x * y * t * y = x * h * y
  * x * t * y) ∧ (∀ x h y t : M, x * h * y * t * x * y = x * h * y * t * y * x)
private abbrev SatSt (M : Type*) [Monoid M] := SatisfiesStar M
/-- A finite monoid `M` is aperiodic if every element `x` satisfies `x^n = x^(n+1)` for some `n`. -/
def IsAperiodicMonoid (M : Type*) [Monoid M] : Prop := ∀ x : M, ∃ n : ℕ, x ^ n = x ^ (n + 1)
private lemma star_inj {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (hf : Function.Injective f)
  (hN : SatSt N) : SatSt M := by
  refine ⟨fun x h y t => hf ?_, fun x h y t => hf ?_⟩
  · simpa only [map_mul] using hN.1 (f x) (f h) (f y) (f t)
  · simpa only [map_mul] using hN.2 (f x) (f h) (f y) (f t)

/-- The pseudovariety `V_fin` of all finite monoids satisfying `(*)`. -/
def leePseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M
  unit_mem := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  submonoid_mem f hf hN :=
    let m5 (a b c d e g : _) := (map_mul f (a * b * c * d * e) g).trans
      (congrArg (· * f g) ((map_mul f (a * b * c * d) e).trans (congrArg (· * f e) ((map_mul f (a *
        b * c) d).trans (congrArg (· * f d) ((map_mul f (a * b) c).trans (congrArg (· * f c)
        (map_mul f a b))))))))
    ⟨fun x h y t => hf ((m5 x h x y t y).trans ((hN.1 _ _ _ _).trans (m5 x h y x t y).symm)), fun x
      h y t => hf ((m5 x h y t x y).trans ((hN.2 _ _ _ _).trans (m5 x h y t y x).symm))⟩
  quotient_mem f hf hM :=
    let m5 (a b c d e g : _) := (map_mul f (a * b * c * d * e) g).trans
      (congrArg (· * f g) ((map_mul f (a * b * c * d) e).trans (congrArg (· * f e) ((map_mul f (a *
        b * c) d).trans (congrArg (· * f d) ((map_mul f (a * b) c).trans (congrArg (· * f c)
        (map_mul f a b))))))))
    ⟨fun x h y t => let ⟨x', hx⟩ := hf x; let ⟨h', hh⟩ := hf h; let ⟨y', hy⟩ := hf y
      let ⟨t', ht⟩ := hf t; hx ▸ hh ▸ hy ▸ ht ▸ (m5 x' h' x' y' t' y').symm.trans
        ((congrArg f (hM.1 x' h' y' t')).trans (m5 x' h' y' x' t' y')),
     fun x h y t => let ⟨x', hx⟩ := hf x; let ⟨h', hh⟩ := hf h; let ⟨y', hy⟩ := hf y
      let ⟨t', ht⟩ := hf t; hx ▸ hh ▸ hy ▸ ht ▸ (m5 x' h' y' t' x' y').symm.trans
        ((congrArg f (hM.2 x' h' y' t')).trans (m5 x' h' y' t' y' x'))⟩
  prod_mem hM hN := ⟨fun x h y t => Prod.ext (hM.1 x.1 h.1 y.1 t.1) (hN.1 x.2 h.2 y.2 t.2), fun x h
    y t => Prod.ext (hM.2 x.1 h.1 y.1 t.1) (hN.2 x.2 h.2 y.2 t.2)⟩
private abbrev leePV := leePseudovariety
/-- The aperiodic subpseudovariety `V_fin ∩ Ap` of all finite aperiodic monoids satisfying `(*)`. -/
def leeAperiodicPseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M
  unit_mem := ⟨leePseudovariety.unit_mem, fun _ => ⟨0, rfl⟩⟩
  submonoid_mem f hf hN :=
    ⟨leePseudovariety.submonoid_mem f hf hN.1, fun x => let ⟨n, hn⟩ := hN.2 (f x)
      ⟨n, hf ((map_pow f x n).trans (hn.trans (map_pow f x (n + 1)).symm))⟩⟩
  quotient_mem f hf hM := ⟨leePseudovariety.quotient_mem f hf hM.1, fun y =>
      let ⟨x, hx⟩ := hf y; let ⟨n, hn⟩ := hM.2 x
      ⟨n, hx ▸ (map_pow f x n).symm.trans ((congrArg f hn).trans (map_pow f x (n + 1)))⟩⟩
  prod_mem hM hN :=
    let rec stp {T : Type} [Monoid T] (z : T) {a : ℕ} (h : z ^ a = z ^ (a + 1)) :
        ∀ d : ℕ, z ^ (a + d) = z ^ (a + d + 1)
      | 0 => h
      | d + 1 => (pow_succ z (a + d)).trans
          ((congrArg (· * z) (stp z h d)).trans (pow_succ z (a + d + 1)).symm)
    ⟨leePseudovariety.prod_mem hM.1 hN.1, fun x =>
      let ⟨m, hm⟩ := hM.2 x.1; let ⟨n, hn⟩ := hN.2 x.2
      ⟨m + n, Prod.ext (stp x.1 hm n) (add_comm n m ▸ stp x.2 hn m)⟩⟩
private abbrev leeAP := leeAperiodicPseudovariety
/-- An ordinary monoid identity over a finite variable set `Fin arity`. -/
structure MonoidIdentity where
  /-- Number of variables. -/
  arity : ℕ
  /-- Left-hand word. -/
  lhs : List (Fin arity)
  /-- Right-hand word. -/
  rhs : List (Fin arity)

/-- Satisfaction of an ordinary monoid identity `p` in an arbitrary monoid `M`. -/
def MonoidIdentity.Holds (p : MonoidIdentity) (M : Type*) [Monoid M] : Prop := ∀ a : Fin p.arity →
  M, (p.lhs.map a).prod = (p.rhs.map a).prod

/-- An ordinary monoid identity viewed as a pseudoidentity on finite monoids. -/
def MonoidIdentity.toPseudoidentity (p : MonoidIdentity) : Pseudoidentity where
  arity := p.arity
  lhs := ImplicitOp.ofWord p.lhs
  rhs := ImplicitOp.ofWord p.rhs

/-- The first defining identity `x h x y t y = x h y x t y` of `(*)`. -/
def starIdentity1 : MonoidIdentity where
  arity := 4
  lhs := [0, 1, 0, 2, 3, 2]
  rhs := [0, 1, 2, 0, 3, 2]
private abbrev stId1 := starIdentity1
/-- The second defining identity `x h y t x y = x h y t y x` of `(*)`. -/
def starIdentity2 : MonoidIdentity where
  arity := 4
  lhs := [0, 1, 2, 3, 0, 2]
  rhs := [0, 1, 2, 3, 2, 0]
private abbrev stId2 := starIdentity2
/-- The commutativity identity `x y = y x`. -/
def commIdentity : MonoidIdentity where
  arity := 2
  lhs := [0, 1]
  rhs := [1, 0]
private abbrev comId := commIdentity
private lemma hSI (M : Type*) [Monoid M] : (starIdentity1.Holds M ∧ starIdentity2.Holds M) ↔
  SatSt M := by
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun x h y t => ?_, fun x h y t => ?_⟩
    · let a : Fin 4 → M := fun i => if i = 0 then x else if i = 1 then h else if i = 2 then y else t
      simpa [starIdentity1, a, mul_assoc] using h1 a
    · let a : Fin 4 → M := fun i => if i = 0 then x else if i = 1 then h else if i = 2 then y else t
      simpa [starIdentity2, a, mul_assoc] using h2 a
  · rintro ⟨h1, h2⟩; refine ⟨fun a => ?_, fun a => ?_⟩
    · let b : Fin 4 → M := a
      change b 0 * (b 1 * (b 0 * (b 2 * (b 3 * (b 2 * 1))))) = b 0 * (b 1 * (b 2 * (b 0 * (b 3 * (b
        2 * 1)))))
      simpa only [mul_one, mul_assoc] using h1 (b 0) (b 1) (b 2) (b 3)
    · let b : Fin 4 → M := a
      change b 0 * (b 1 * (b 2 * (b 3 * (b 0 * (b 2 * 1))))) = b 0 * (b 1 * (b 2 * (b 3 * (b 2 * (b
        0 * 1)))))
      simpa only [mul_one, mul_assoc] using h2 (b 0) (b 1) (b 2) (b 3)
private lemma hC0 (M : Type*) [Monoid M] : commIdentity.Holds M ↔ ∀ x y : M, x * y = y * x :=
  by
  constructor
  · intro hc x y; simpa [commIdentity] using hc fun i : Fin 2 => if i = 0 then x else y
  · intro hc a; let b : Fin 2 → M := a
    change b 0 * (b 1 * 1) = b 1 * (b 0 * 1); simp only [mul_one, hc (b 0) (b 1)]

/-- Generalized subword embedding on `List α` induced by a relation `r : α → α → Prop`. -/
inductive SubwordRel {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  | nil : ∀ l, SubwordRel r [] l
  | skip {a : α} {l₁ l₂ : List α} : SubwordRel r l₁ l₂ → SubwordRel r l₁ (a :: l₂)
  | cons {a b : α} {l₁ l₂ : List α} : r a b → SubwordRel r l₁ l₂ → SubwordRel r (a :: l₁) (b :: l₂)
private lemma SubwordRel.refl {α : Type*} {r : α → α → Prop} (hr : ∀ x, r x x) : ∀ l : List α,
  SubwordRel r l l
  | [] => .nil []
  | a :: l => .cons (hr a) (SubwordRel.refl hr l)
private lemma SubwordRel.trans {α : Type*} {r : α → α → Prop} (ht : ∀ {x y z}, r x y → r y z → r x
  z) : ∀ {l₁ l₂ l₃ : List α}, SubwordRel r l₁ l₂ → SubwordRel r l₂ l₃ → SubwordRel r l₁ l₃ := by
  intro l₁ l₂ l₃ h₁₂ h₂₃; induction h₂₃ generalizing l₁ with
  | nil _ => cases h₁₂; exact .nil _
  | skip _ ih => exact .skip (ih h₁₂)
  | cons hbc _ ih =>
    cases h₁₂ with
    | nil _ => exact .nil _
    | skip h => exact .skip (ih h)
    | cons hab h => exact .cons (ht hab hbc) (ih h)
private instance subwordRel_isPreorder {α : Type*} (r : α → α → Prop) [IsPreorder α r] : IsPreorder
  (List α) (SubwordRel r) where
  refl := SubwordRel.refl (fun x => refl_of r x)
  trans _ _ _ := SubwordRel.trans (fun h₁ h₂ => _root_.trans h₁ h₂)
private def IsBadSeq {α : Type*} (r : α → α → Prop) (f : ℕ → α) : Prop := ∀ i j : ℕ, i < j → ¬ r (f
  i) (f j)
private def ExtendsPrefix {α : Type*} (f : ℕ → List α) (n : ℕ) (g : ℕ → List α) : Prop := ∀ k < n, g
  k = f k

/-- Higman's lemma (1952), proved via Nash-Williams's minimal bad sequence argument (1963). -/
theorem higman_subwordRel {α : Type*} {r : α → α → Prop} [IsPreorder α r] (hr : WellQuasiOrdered r)
  : WellQuasiOrdered (SubwordRel r) := by
  classical
  by_contra hnot; have hex : ∃ f : ℕ → List α, IsBadSeq (SubwordRel r) f := by
    simp only [WellQuasiOrdered, not_forall, not_exists, not_and] at hnot; rcases hnot with ⟨f, hf⟩
    exact ⟨f, hf⟩
  have step : ∀ (pref : List (List α)), (∃ g : ℕ → List α, IsBadSeq (SubwordRel r) g ∧ ∀ k (hk : k <
    pref.length), g k = pref[k]) → ∃ l : List α, (∃ g : ℕ → List α, IsBadSeq (SubwordRel r) g ∧ (∀ k
    (hk : k < pref.length), g k = pref[k]) ∧ g pref.length = l) ∧ ∀ l' : List α, l'.length <
    l.length → ¬ ∃ g : ℕ → List α, IsBadSeq (SubwordRel r) g ∧ (∀ k (hk : k < pref.length), g k =
    pref[k]) ∧ g pref.length = l' := by
    intro pref hpref
    let P : ℕ → Prop := fun len =>
      ∃ l : List α, l.length = len ∧ ∃ g : ℕ → List α, IsBadSeq (SubwordRel r) g ∧ (∀ k (hk : k <
        pref.length), g k = pref[k]) ∧ g pref.length = l
    have hP : ∃ len, P len := by
      rcases hpref with ⟨g, hbad, hg⟩
      exact ⟨(g pref.length).length, g pref.length, rfl, g, hbad, hg, rfl⟩
    rcases Nat.find_spec hP with ⟨l, hlen, hl⟩; refine ⟨l, hl, fun l' hl' h' => ?_⟩
    exact Nat.find_min hP (hlen ▸ hl') ⟨l', rfl, h'⟩
  let build : ∀ n : ℕ, {pref : List (List α) // pref.length = n ∧
      (∃ g : ℕ → List α, IsBadSeq (SubwordRel r) g ∧ ∀ k (hk : k < pref.length), g k = pref[k]) ∧
      ∀ i (hi : i < pref.length) (l' : List α), l'.length < pref[i].length → ¬ ∃ g : ℕ → List α,
        IsBadSeq (SubwordRel r) g ∧ (∀ k (hk : k < i), g k = pref[k]) ∧ g i = l'} :=
    Nat.rec ⟨[], rfl, ⟨hex.choose, hex.choose_spec, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, fun
      _ hi => absurd hi (Nat.not_lt_zero _)⟩ (fun n prev =>
        let s := step prev.1 prev.2.2.1
        let l := s.choose
        let hs := s.choose_spec
        ⟨prev.1 ++ [l], by simp [prev.2.1],
          by
            rcases hs.1 with ⟨g, hbad, hg1, hg2⟩; refine ⟨g, hbad, fun k hk => ?_⟩
            rw [List.length_append, List.length_singleton] at hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · rw [List.getElem_append_left hlt]; exact hg1 k hlt
            · rw [List.getElem_append_right (le_refl _)]
              simpa only [Nat.sub_self, List.getElem_cons_zero] using hg2,
          by
            intro i hi l' hl'; rw [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · rw [List.getElem_append_left hlt] at hl'; intro ⟨g, hbad, hg1, hg2⟩
              refine prev.2.2.2 i hlt l' hl' ⟨g, hbad, fun k hk => ?_, hg2⟩
              have hkp : k < prev.1.length := Nat.lt_trans hk hlt
              exact (hg1 k hk).trans (List.getElem_append_left hkp)
            · simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at hl'
              intro ⟨g, hbad, hg1, hg2⟩; refine hs.2 l' hl' ⟨g, hbad, fun k hk => ?_, hg2⟩
              exact (hg1 k hk).trans (List.getElem_append_left hk)⟩)
  have hprefix : ∀ n k (hk : k < n), (build n).1[k]'((build n).2.1.symm ▸ hk) = (build (k +
    1)).1[k]'(by rw [(build (k + 1)).2.1]; exact Nat.lt_succ_self k) := by
    intro n; induction n with
    | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hlt' : k < (build n).1.length := (build n).2.1.symm ▸ hlt
        exact (List.getElem_append_left hlt').trans (ih k hlt)
      · rfl
  let m : ℕ → List α := fun k =>
    (build (k + 1)).1[k]'(by rw [(build (k + 1)).2.1]; exact Nat.lt_succ_self k)
  have hm_bad : IsBadSeq (SubwordRel r) m := by
    intro i j hij; rcases (build (j + 1)).2.2.1 with ⟨g, hbad, hg⟩; have hi : g i = m i := by
      have hilt : i < j + 1 := Nat.lt_succ_of_lt hij
      exact (hg i ((build (j + 1)).2.1.symm ▸ hilt)).trans (hprefix (j + 1) i hilt)
    have hj : g j = m j := (hg j ((build (j + 1)).2.1.symm ▸ Nat.lt_succ_self j)).trans (hprefix (j
      + 1) j (Nat.lt_succ_self j))
    rw [← hi, ← hj]; exact hbad i j hij
  have hm_min : ∀ n (l' : List α), l'.length < (m n).length → ¬ ∃ g : ℕ → List α, IsBadSeq
    (SubwordRel r) g ∧ ExtendsPrefix m n g ∧ g n = l' := by
    intro n l' hl' ⟨g, hbad, hg1, hg2⟩; have hn : n < (build (n + 1)).1.length := by
      rw [(build (n + 1)).2.1]; exact Nat.lt_succ_self n
    refine (build (n + 1)).2.2.2 n hn l' hl' ⟨g, hbad, fun k hk => ?_, hg2⟩
    exact (hg1 k hk).trans (hprefix (n + 1) k (Nat.lt_succ_of_lt hk)).symm
  have hm_ne : ∀ k, m k ≠ [] := by
    intro k hk; exact hm_bad k (k + 1) (Nat.lt_succ_self k) (hk ▸ SubwordRel.nil _)
  let hd : ℕ → α := fun k => (m k).head (hm_ne k)
  let tl : ℕ → List α := fun k => (m k).tail
  have hcons : ∀ k, m k = hd k :: tl k := fun k => (List.cons_head_tail (hm_ne k)).symm
  rcases hr.exists_monotone_subseq hd with ⟨φ, hφ_hd⟩; have hφ_mono : StrictMono φ := φ.strictMono
  let g : ℕ → List α := fun k => if k < φ 0 then m k else tl (φ (k - φ 0))
  have hlen_lt : (tl (φ 0)).length < (m (φ 0)).length := by
    rw [hcons (φ 0), List.length_cons]; exact Nat.lt_succ_self _
  refine hm_min (φ 0) (tl (φ 0)) hlen_lt ⟨g, ?_, fun k hk => if_pos hk, by simp [g]⟩
  intro i j hij hrel; by_cases hi : i < φ 0
  · by_cases hj : j < φ 0
    · simp only [g, if_pos hi, if_pos hj] at hrel; exact hm_bad i j hij hrel
    · simp only [g, if_pos hi, if_neg hj] at hrel
      have hij' : i < φ (j - φ 0) := lt_of_lt_of_le hi (hφ_mono.monotone (Nat.zero_le (j - φ 0)))
      refine hm_bad i (φ (j - φ 0)) hij' ?_
      rw [hcons (φ (j - φ 0))]; exact SubwordRel.skip hrel
  · have hj : ¬ j < φ 0 := fun h => hi (Nat.lt_trans hij h)
    simp only [g, if_neg hi, if_neg hj] at hrel; have hsub : i - φ 0 < j - φ 0 := by omega
    refine hm_bad (φ (i - φ 0)) (φ (j - φ 0)) (hφ_mono hsub) ?_
    rw [hcons (φ (i - φ 0)), hcons (φ (j - φ 0))]
    exact SubwordRel.cons (hφ_hd (i - φ 0) (j - φ 0) (Nat.le_of_lt hsub)) hrel
private lemma ex_stMono {S : Set ℕ} (hS : S.Infinite) : ∃ emb : ℕ → ℕ, StrictMono emb ∧ ∀ k, emb k ∈
  S := by
  have hgt : ∀ b : ℕ, ∃ m ∈ S, b < m := fun b => by
    rcases (hS.sdiff (Set.finite_le_nat b)).nonempty with ⟨m, hmS, hmb⟩
    exact ⟨m, hmS, Nat.lt_of_not_ge hmb⟩
  rcases hS.nonempty with ⟨m₀, hm₀⟩; let emb : ℕ → ℕ := Nat.rec m₀ (fun _ prev => (hgt prev).choose)
  refine ⟨emb, strictMono_nat_of_lt_succ fun k => (Classical.choose_spec (hgt (emb k))).2, ?_⟩
  intro k; cases k with
  | zero => exact hm₀
  | succ k => exact (Classical.choose_spec (hgt (emb k))).1
private lemma wqo_sum {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (hr : WellQuasiOrdered r)
  (hs : WellQuasiOrdered s) : WellQuasiOrdered (Sum.LiftRel r s) := by
  intro f; by_cases hL : Set.Infinite {n : ℕ | ∃ a, f n = Sum.inl a}
  · rcases ex_stMono hL with ⟨emb, hemb, hmem⟩
    rcases hr (fun k => (hmem k).choose) with ⟨i, j, hij, hrij⟩
    refine ⟨emb i, emb j, hemb hij, ?_⟩
    rw [(hmem i).choose_spec, (hmem j).choose_spec]; exact Sum.LiftRel.inl hrij
  · have hfin : Set.Finite {n : ℕ | ∃ a, f n = Sum.inl a} := Set.not_infinite.mp hL
    have hR : Set.Infinite {n : ℕ | ∃ b, f n = Sum.inr b} := by
      refine (Set.infinite_univ.sdiff hfin).mono ?_
      intro n ⟨_, hn⟩; cases hfn : f n with
      | inl a => exact absurd ⟨a, hfn⟩ hn
      | inr b => exact ⟨b, hfn⟩
    rcases ex_stMono hR with ⟨emb, hemb, hmem⟩
    rcases hs (fun k => (hmem k).choose) with ⟨i, j, hij, hsij⟩
    refine ⟨emb i, emb j, hemb hij, ?_⟩
    rw [(hmem i).choose_spec, (hmem j).choose_spec]; exact Sum.LiftRel.inr hsij
private lemma ex_wqoB {α : Type*} {r : α → α → Prop} (hr : WellQuasiOrdered r) (S : Set α) : ∃ B :
  Finset α, (↑B : Set α) ⊆ S ∧ ∀ x ∈ S, ∃ b ∈ B, r b x := by
  classical
  by_contra hnot; have hstep : ∀ B : Finset α, (↑B : Set α) ⊆ S → ∃ x ∈ S, ∀ b ∈ B, ¬ r b x := by
    intro B hBS; by_contra hB; refine hnot ⟨B, hBS, fun x hx => ?_⟩
    by_contra hx'; exact hB ⟨x, hx, fun b hb => fun hrbx => hx' ⟨b, hb, hrbx⟩⟩
  let L : ∀ n : ℕ, {l : List α // l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → ¬ r l[i] l[j]} :=
    Nat.rec ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ hi => absurd hi (Nat.not_lt_zero
      _)⟩ (fun n prev =>
        let B := prev.1.toFinset
        have hBS : (↑B : Set α) ⊆ S := fun z hz => prev.2.2.1 z (List.mem_toFinset.mp hz)
        let ex := hstep B hBS
        let x := ex.choose
        let hx := ex.choose_spec
        ⟨prev.1 ++ [x], by simp [prev.2.1],
          fun z hz => by
            rcases List.mem_append.mp hz with hz' | hz'
            · exact prev.2.2.1 z hz'
            · simp only [List.mem_singleton] at hz'; exact hz' ▸ hx.1,
          fun i j hi hj hij => by
            rw [List.length_append, List.length_singleton] at hi hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
            · have hilt : i < prev.1.length := Nat.lt_trans hij hjlt
              rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
              exact prev.2.2.2 i j hilt hjlt hij
            · have hilt : i < prev.1.length := hij; rw [List.getElem_append_left hilt]
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact hx.2 prev.1[i] (List.mem_toFinset.mpr (List.getElem_mem hilt))⟩)
  have hLpref : ∀ n k (hk : k < n), (L n).1[k]'((L n).2.1.symm ▸ hk) =
      (L (k + 1)).1[k]'((L (k + 1)).2.1.symm ▸ Nat.lt_succ_self k) := by
    intro n; induction n with
    | zero => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hlt' : k < (L n).1.length := (L n).2.1.symm ▸ hlt
        exact (List.getElem_append_left hlt').trans (ih k hlt)
      · rfl
  let v : ℕ → α := fun k =>
    (L (k + 1)).1[k]'(by rw [(L (k + 1)).2.1]; exact Nat.lt_succ_self k)
  rcases hr v with ⟨i, j, hij, hrij⟩
  have hi : i < (L (j + 1)).1.length := by rw [(L (j + 1)).2.1]; exact Nat.lt_succ_of_lt hij
  have hj : j < (L (j + 1)).1.length := by rw [(L (j + 1)).2.1]; exact Nat.lt_succ_self j
  refine (L (j + 1)).2.2.2 i j hi hj hij ?_
  rwa [hLpref (j + 1) i (Nat.lt_succ_of_lt hij), hLpref (j + 1) j (Nat.lt_succ_self j)]
private lemma MonoidPseudovariety.pi_mem (W : MonPV) {ι : Type} [Finite ι] (M : ι → Type) [∀ i,
  Monoid (M i)] [∀ i, Finite (M i)] (hM : ∀ i, W.Mem (M i)) : W.Mem (∀ i, M i) := by
  cases nonempty_fintype ι
  suffices ∀ (k : ℕ) (κ : Type) [Fintype κ], Fintype.card κ = k → ∀ (N : κ → Type) [∀ j, Monoid (N
    j)] [∀ j, Finite (N j)], (∀ j, W.Mem (N j)) → W.Mem (∀ j, N j) from this (Fintype.card ι) ι rfl
    M hM
  intro k; induction k with
  | zero =>
    intro κ _ h0 N _ _ _; have hempty : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    let f : (∀ j, N j) →* PUnit :=
      { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl }
    refine W.submonoid_mem f (fun _ _ _ => funext fun j => (hempty.false j).elim) W.unit_mem
  | succ k ih =>
    intro κ _ hk N _ _ hN; classical
    obtain ⟨j₀⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by omega); let κ' := {j : κ // j ≠ j₀}
    have hcard : Fintype.card κ' = k := by
      have hc : Fintype.card {j : κ // j = j₀} = 1 := Fintype.card_unique
      have hsum := Fintype.card_congr (Equiv.sumCompl (fun j : κ => j = j₀))
      rw [Fintype.card_sum, hc, hk] at hsum; have hsum' : 1 + Fintype.card κ' = k + 1 := hsum; omega
    have hrest : W.Mem (∀ j : κ', N j.1) := ih κ' hcard (fun j => N j.1) (fun j => hN j.1)
    have hprod : W.Mem (N j₀ × ∀ j : κ', N j.1) := W.prod_mem (hN j₀) hrest
    let f : (∀ j, N j) →* (N j₀ × ∀ j : κ', N j.1) :=
      { toFun := fun x => (x j₀, fun j => x j.1)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine W.submonoid_mem f (fun x y hxy => funext fun j => ?_) hprod
    by_cases hj : j = j₀
    · subst hj; exact congrArg Prod.fst hxy
    · exact congrFun (congrArg Prod.snd hxy) ⟨j, hj⟩
private structure FCr (k : ℕ) : Type where
  idx : Fin k
private def finCarEq (k : ℕ) : FCr k ≃ Fin k where
  toFun x := x.idx
  invFun i := ⟨i⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
private instance instFintypeFinCarrier (k : ℕ) : Fintype (FCr k) := Fintype.ofEquiv (Fin k)
  (finCarEq k).symm
private instance instFiniteFinCarrier (k : ℕ) : Finite (FCr k) := Finite.of_fintype (FCr k)
private instance instDecidableEqFinCarrier (k : ℕ) : DecidableEq (FCr k) := fun x y =>
  decidable_of_iff (x.idx = y.idx)
    ⟨fun h => by cases x; cases y; exact congrArg FCr.mk h, congrArg FCr.idx⟩
private instance instFiniteMonoidFinCarrier (k : ℕ) : Finite (Monoid (FCr k)) := by
  refine Finite.of_injective (fun (m : Monoid (FCr k)) =>
      (@One.one (FCr k) m.toOne, fun x y : FCr k => @Mul.mul (FCr k) m.toMul x y)) ?_
  intro m₁ m₂ h; cases m₁ with
  | @mk sg₁ o₁ _ _ np₁ z₁ s₁ =>
    cases sg₁ with
    | @mk m₁' _ =>
      cases m₁' with
      | mk mul₁ =>
        cases o₁ with
        | mk one₁ =>
          cases m₂ with
          | @mk sg₂ o₂ _ _ np₂ z₂ s₂ =>
            cases sg₂ with
            | @mk m₂' _ =>
              cases m₂' with
              | mk mul₂ =>
                cases o₂ with
                | mk one₂ =>
                  have hone : one₁ = one₂ := congrArg Prod.fst h
                  have hmul : mul₁ = mul₂ := congrArg Prod.snd h; subst hone; subst hmul
                  have hnpow : np₁ = np₂ := by
                    cases np₁ with
                    | mk f₁ =>
                      cases np₂ with
                      | mk f₂ =>
                        congr; funext n x; induction n with
                        | zero => exact (z₁ x).trans (z₂ x).symm
                        | succ n ih =>
                          exact (s₁ n x).trans ((congrArg (fun y => mul₁ y x) ih).trans (s₂ n
                            x).symm)
                  subst hnpow; rfl
private structure PFM (n : ℕ) : Type where
  size : ℕ
  mon : Monoid (FCr size)
  tup : Fin n → FCr size
private instance instMonoidPointedCarrier {n : ℕ} (q : PFM n) : Monoid (FCr q.size) := q.mon
private instance instCntPt (n : ℕ) : Countable (PFM n) := by
  let e : PFM n ≃ Σ (k : ℕ) (_ : Monoid (FCr k)), Fin n → FCr k :=
    { toFun := fun q => ⟨q.size, q.mon, q.tup⟩
      invFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      left_inv := fun q => by cases q; rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact Countable.of_equiv _ e.symm
private noncomputable def sk0 (M : Type*) [Monoid M] [Finite M] : Σ (k : ℕ) (inst : Monoid (FCr
  k)), {e : FCr k ≃ M // ∀ x y, e (@Mul.mul (FCr k) inst.toMul x y) = e x * e y} :=
  let ft : Fintype M := Fintype.ofFinite M
  let k : ℕ := @Fintype.card M ft
  let e : FCr k ≃ M := (finCarEq k).trans (@Fintype.equivFin M ft).symm
  let inst : Monoid (FCr k) :=
    { mul := fun x y => e.symm (e x * e y)
      one := e.symm 1
      mul_assoc := fun x y z => by
        change e.symm (e (e.symm (e x * e y)) * e z) = e.symm (e x * e (e.symm (e y * e z)))
        rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
      one_mul := fun x => by
        change e.symm (e (e.symm 1) * e x) = x; rw [e.apply_symm_apply, one_mul, e.symm_apply_apply]
      mul_one := fun x => by
        change e.symm (e x * e (e.symm 1)) = x
        rw [e.apply_symm_apply, mul_one, e.symm_apply_apply] }
  ⟨k, inst, ⟨e, fun x y => e.apply_symm_apply (e x * e y)⟩⟩
private noncomputable def ptOf {n : ℕ} (M : Type*) [Monoid M] [Finite M] (a : Fin n → M) : PFM n
  :=
  let sk := sk0 M
  ⟨sk.1, sk.2.1, sk.2.2.1.symm ∘ a⟩
private noncomputable def ptEqv {n : ℕ} (M : Type*) [Monoid M] [Finite M] (a : Fin n → M) :
    FCr (ptOf M a).size ≃* M :=
  { toEquiv := (sk0 M).2.2.1, map_mul' := (sk0 M).2.2.2 }
private lemma pointedEquiv_tup {n : ℕ} (M : Type*) [Monoid M] [Finite M] (a : Fin n → M) (i : Fin n)
  : ptEqv M a ((ptOf M a).tup i) = a i := (sk0 M).2.2.1.apply_symm_apply (a i)

/-- Reiterman's theorem (1982) for pseudovarieties of finite monoids. -/
theorem reiterman_iff (W : MonoidPseudovariety) (M : Type) [Monoid M] [Finite M] : W.Mem M ↔ ∀ p :
  Pseudoidentity, W.Satisfies p → p.Holds M := by
  refine ⟨fun hM p hp => hp M hM, fun hsat => ?_⟩
  classical
  by_contra hnotM; let skM := sk0 M
  let n : ℕ := skM.1
  let aM0 : Fin n → M := fun i => skM.2.2.1 ⟨i⟩
  let pM : PFM n := ptOf M aM0
  have haM0_surj : Function.Surjective aM0 := fun y =>
    ⟨(skM.2.2.1.symm y).idx, skM.2.2.1.apply_symm_apply y⟩
  let Ω := ∀ q : PFM n, FCr q.size
  let _ : ∀ q : PFM n, TopologicalSpace (FCr q.size) := fun _ => ⊥
  have _ : ∀ q : PFM n, DiscreteTopology (FCr q.size) := fun _ => ⟨rfl⟩
  have _ : CompactSpace Ω := Pi.compactSpace; have _ : CompactSpace (Ω × Ω) := instCompactSpaceProd
  have hClosedCoordEq : ∀ (q₁ q₂ : PFM n) (g : FCr q₁.size → FCr q₂.size), IsClosed {ω : Ω
    | g (ω q₁) = ω q₂} := by
    intro q₁ q₂ g
    have heq : {ω : Ω | g (ω q₁) = ω q₂} = (fun ω : Ω => (ω q₁, ω q₂)) ⁻¹' {p | g p.1 = p.2} := rfl
    rw [heq]
    have hcont : Continuous (fun ω : Ω => (ω q₁, ω q₂)) := (continuous_apply q₁).prodMk
      (continuous_apply q₂)
    exact (isClosed_discrete _).preimage hcont
  let HomCompat : Set Ω :=
    {ω | ∀ (q₁ q₂ : PFM n) (f : FCr q₁.size →* FCr q₂.size), f ∘ q₁.tup = q₂.tup → f (ω q₁)
      = ω q₂}
  have hClosedCompat : IsClosed HomCompat := by
    have heq : HomCompat = ⋂ (q₁ : PFM n) (q₂ : PFM n) (f : FCr q₁.size →* FCr q₂.size)
      (_ : f ∘ q₁.tup = q₂.tup),
        {ω : Ω | f (ω q₁) = ω q₂} := by ext; simp [HomCompat]
    rw [heq]
    exact isClosed_iInter fun q₁ => isClosed_iInter fun q₂ =>
      isClosed_iInter fun f => isClosed_iInter fun _ => hClosedCoordEq q₁ q₂ f
  let wordPt : List (Fin n) → Ω := fun w q => (w.map q.tup).prod
  have hWordCompat : ∀ w, wordPt w ∈ HomCompat := fun w q₁ q₂ f hf => by
    simp only [wordPt, map_list_prod, List.map_map, hf]
  let toImpl : ∀ ω ∈ HomCompat, ImplicitOp n := fun ω hω =>
    { eval := fun N _ _ a => ptEqv N a (ω (ptOf N a))
      map_hom := fun {N₁ N₂} _ _ _ _ f a => by
        let q₁ := ptOf N₁ a
        let q₂ := ptOf N₂ (f ∘ a)
        let e₁ := ptEqv N₁ a
        let e₂ := ptEqv N₂ (f ∘ a)
        let g : FCr q₁.size →* FCr q₂.size :=
          (e₂.symm.toMonoidHom.comp f).comp e₁.toMonoidHom
        have hg : g ∘ q₁.tup = q₂.tup := funext fun i =>
          congrArg (fun z => e₂.symm (f z)) (pointedEquiv_tup N₁ a i)
        exact (e₂.apply_symm_apply (f (e₁ (ω q₁)))).symm.trans (congrArg e₂ (hω q₁ q₂ g hg)) }
  let Base : Set (Ω × Ω) :=
    {pair | pair.1 ∈ HomCompat ∧ pair.2 ∈ HomCompat ∧ pair.1 pM ≠ pair.2 pM}
  have hClosedPairEq : ∀ q : PFM n, IsClosed {pair : Ω × Ω | pair.1 q = pair.2 q} := fun q => by
    have hcont : Continuous (fun pair : Ω × Ω => (pair.1 q, pair.2 q)) := ((continuous_apply q).comp
      continuous_fst).prodMk ((continuous_apply q).comp continuous_snd)
    exact (isClosed_discrete {p : FCr q.size × FCr q.size | p.1 = p.2}).preimage hcont
  have hClosedNe : IsClosed {pair : Ω × Ω | pair.1 pM ≠ pair.2 pM} := by
    have hcont : Continuous (fun pair : Ω × Ω => (pair.1 pM, pair.2 pM)) := ((continuous_apply
      pM).comp continuous_fst).prodMk ((continuous_apply pM).comp continuous_snd)
    exact (isClosed_discrete {p : FCr pM.size × FCr pM.size | p.1 ≠ p.2}).preimage hcont
  have hClosedBase : IsClosed Base := (hClosedCompat.preimage continuous_fst).inter
    ((hClosedCompat.preimage continuous_snd).inter hClosedNe)
  let IW := {q : PFM n // W.Mem (FCr q.size)}
  let K : Finset IW → Set (Ω × Ω) := fun F =>
    Base ∩ {pair | ∀ q ∈ F, pair.1 q.1 = pair.2 q.1}
  have hK_closed : ∀ F, IsClosed (K F) := fun F => by
    refine hClosedBase.inter ?_
    have heq : {pair : Ω × Ω | ∀ q ∈ F, pair.1 q.1 = pair.2 q.1} =
        ⋂ q ∈ F, {pair : Ω × Ω | pair.1 q.1 = pair.2 q.1} := by ext; simp
    rw [heq]; exact isClosed_biInter fun q _ => hClosedPairEq q.1
  have hK_nonempty : ∀ F : Finset IW, (K F).Nonempty := by
    intro F; by_contra hFempty
    have hfactor : ∀ u v : List (Fin n), (∀ q ∈ F, wordPt u q.1 = wordPt v q.1) → wordPt u pM =
      wordPt v pM := by
      intro u v huv; by_contra hne
      exact hFempty ⟨(wordPt u, wordPt v), ⟨hWordCompat u, hWordCompat v, hne⟩, huv⟩
    let P := ∀ q : F, FCr q.1.1.size
    have hPMem : W.Mem P := W.pi_mem (fun q : F => FCr q.1.1.size) (fun q => q.1.2)
    let aF : Fin n → P := fun i q => q.1.1.tup i
    let evalF : List (Fin n) → P := fun w => (w.map aF).prod
    have hevalF : ∀ (w : List (Fin n)) (q : F), evalF w q = wordPt w q.1.1 := by
      intro w q
      let pr : P →* FCr q.1.1.size := Pi.evalMonoidHom (fun r : F => FCr r.1.1.size) q
      exact (map_list_prod pr (w.map aF)).trans (by rw [List.map_map]; rfl)
    let S : Submonoid P := Submonoid.closure (Set.range aF)
    have hSMem : W.Mem S := W.submonoid_mem S.subtype Subtype.val_injective hPMem
    have hS_word : ∀ s : S, ∃ w : List (Fin n), evalF w = s.1 := fun ⟨s, hs⟩ =>
      Submonoid.closure_induction
        (fun _ hx => by rcases hx with ⟨i, rfl⟩; exact ⟨[i], by simp [evalF]⟩)
        ⟨[], rfl⟩
        (fun _ _ _ _ ⟨wx, hwx⟩ ⟨wy, hwy⟩ =>
          ⟨wx ++ wy, by simp [evalF, List.map_append, List.prod_append, hwx, hwy]⟩) hs
    let eM := ptEqv M aM0
    let φFun : S → M := fun s => eM (wordPt ((hS_word s).choose) pM)
    have hφ_spec : ∀ (s : S) (w : List (Fin n)), evalF w = s.1 → φFun s = eM (wordPt w pM) := by
      intro s w hw; refine congrArg eM (hfactor _ w fun q hq => ?_)
      rw [← hevalF _ ⟨q, hq⟩, ← hevalF w ⟨q, hq⟩, (hS_word s).choose_spec, hw]
    let φ : S →* M :=
      { toFun := φFun
        map_one' := (hφ_spec 1 [] rfl).trans eM.map_one
        map_mul' := fun s₁ s₂ => by
          rcases hS_word s₁ with ⟨w₁, hw₁⟩; rcases hS_word s₂ with ⟨w₂, hw₂⟩
          rw [hφ_spec s₁ w₁ hw₁, hφ_spec s₂ w₂ hw₂, hφ_spec (s₁ * s₂) (w₁ ++ w₂) (by simp [evalF,
            List.map_append, List.prod_append, hw₁, hw₂])]
          simp only [wordPt, List.map_append, List.prod_append, map_mul] }
    have hφ_surj : Function.Surjective φ := fun y => by
      rcases haM0_surj y with ⟨j, rfl⟩; refine ⟨⟨aF j, Submonoid.subset_closure ⟨j, rfl⟩⟩, ?_⟩
      change φFun ⟨aF j, _⟩ = aM0 j; rw [hφ_spec _ [j] (by simp [evalF])]
      simp only [wordPt, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact pointedEquiv_tup M aM0 j
    exact hnotM (W.quotient_mem φ hφ_surj hSMem)
  have hdir : Directed (· ⊇ ·) K := fun F₁ F₂ =>
    ⟨F₁ ∪ F₂, fun _ hp => ⟨hp.1, fun q hq => hp.2 q (Finset.mem_union_left F₂ hq)⟩, fun _ hp =>
      ⟨hp.1, fun q hq => hp.2 q (Finset.mem_union_right F₁ hq)⟩⟩
  obtain ⟨⟨ω₁, ω₂⟩, hmem⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    hdir hK_nonempty (fun F => (hK_closed F).isCompact) hK_closed
  rcases (Set.mem_iInter.mp hmem ∅).1 with ⟨hω₁, hω₂, hneM⟩
  let pid : PsId := ⟨n, toImpl ω₁ hω₁, toImpl ω₂ hω₂⟩
  have hWpid : W.Satisfies pid := fun N _ _ hWN a => by
    let q := ptOf N a
    have hqW : W.Mem (FCr q.size) := W.submonoid_mem (ptEqv N a).toMonoidHom (ptEqv N
      a).injective hWN
    exact congrArg (ptEqv N a) ((Set.mem_iInter.mp hmem {⟨q, hqW⟩}).2 ⟨q, hqW⟩
      (Finset.mem_singleton_self _))
  exact hneM ((ptEqv M aM0).injective (hsat pid hWpid aM0))
private lemma ImplicitOp.ex_wseq {n : ℕ} (u : ImplicitOp n) : ∃ w : ℕ → List (Fin n), ∀ (M : Type)
  [Monoid M] [Finite M] (a : Fin n → M), ∃ K : ℕ, ∀ k ≥ K, ((w k).map a).prod = u.eval M a := by
  classical
  have hfin : ∀ F : Finset (PFM n), ∃ w : List (Fin n), ∀ q ∈ F, (w.map q.tup).prod = u.eval
    (FCr q.size) q.tup := by
    intro F; let P := ∀ q : F, FCr q.1.size
    let aF : Fin n → P := fun i q => q.1.tup i
    let S : Submonoid P := Submonoid.closure (Set.range aF)
    let aS : Fin n → S := fun i => ⟨aF i, Submonoid.subset_closure ⟨i, rfl⟩⟩
    let s₀ : S := u.eval S aS
    have hex : ∃ w : List (Fin n), (w.map aS).prod = s₀ := by
      rcases s₀ with ⟨sval, hsval⟩
      suffices ∀ x ∈ S, ∃ w : List (Fin n), ((w.map aS).prod : S).1 = x by
        rcases this sval hsval with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩
      intro x hx
      refine Submonoid.closure_induction
        (fun _ hmem => by rcases hmem with ⟨i, rfl⟩; exact ⟨[i], by simp [aS]⟩)
        ⟨[], rfl⟩
        (fun _ _ _ _ ⟨wx, hwx⟩ ⟨wy, hwy⟩ =>
          ⟨wx ++ wy, by simp [List.map_append, List.prod_append, hwx, hwy]⟩) hx
    rcases hex with ⟨w, hw⟩; refine ⟨w, fun q hq => ?_⟩
    let proj : S →* FCr q.size :=
      (Pi.evalMonoidHom (fun r : F => FCr r.1.size) ⟨q, hq⟩).comp S.subtype
    have h1 : proj (w.map aS).prod = (w.map q.tup).prod := by rw [map_list_prod, List.map_map]; rfl
    exact h1.symm.trans ((congrArg proj hw).trans (u.map_hom proj aS))
  obtain ⟨enc, henc⟩ := exists_injective_nat (PFM n)
  let Fseq : ℕ → Finset (PFM n) := fun k =>
    (Finset.range (k + 1)).filterMap (fun m => if h : ∃ q, enc q = m then some (h.choose) else none)
      (fun a b q hqa hqb => by
        by_cases ha : ∃ r, enc r = a <;> by_cases hb : ∃ r, enc r = b
        · rw [dif_pos ha] at hqa; rw [dif_pos hb] at hqb
          have h1 : ha.choose = q := Option.some.inj hqa
          have h2 : hb.choose = q := Option.some.inj hqb
          exact (ha.choose_spec).symm.trans (h1.trans h2.symm ▸ hb.choose_spec)
        · rw [dif_neg hb] at hqb; cases hqb
        · rw [dif_neg ha] at hqa; cases hqa
        · rw [dif_neg ha] at hqa; cases hqa)
  refine ⟨fun k => Classical.choose (hfin (Fseq k)), fun M _ _ a => ?_⟩
  let q := ptOf M a
  let e := ptEqv M a
  refine ⟨enc q, fun k hk => ?_⟩
  have hqF : q ∈ Fseq k := by
    simp only [Fseq, Finset.mem_filterMap, Finset.mem_range]
    refine ⟨enc q, Nat.lt_succ_of_le hk, ?_⟩
    have hex : ∃ r, enc r = enc q := ⟨q, rfl⟩; rw [dif_pos hex]
    exact congrArg some (henc (hex.choose_spec))
  let wk := Classical.choose (hfin (Fseq k))
  have hspec : (wk.map q.tup).prod = u.eval (FCr q.size) q.tup := Classical.choose_spec (hfin
    (Fseq k)) q hqF
  have hlhs : e (wk.map q.tup).prod = (wk.map a).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (congrArg (fun g => List.map g wk) (funext (pointedEquiv_tup M a)))
  have hrhs : e (u.eval (FCr q.size) q.tup) = u.eval M a := (u.map_hom e.toMonoidHom q.tup).trans
    (congrArg (u.eval M) (funext (pointedEquiv_tup M a)))
  exact hlhs.symm.trans ((congrArg e hspec).trans hrhs)

/-- A profinite integer `α ∈ ℤ̂ = lim_{← d > 0} ℤ/dℤ`. -/
structure ProfiniteInt where
  /-- Residue modulo `d` for each positive integer `d`. -/
  res : ∀ (d : ℕ), 0 < d → ZMod d
  /-- Compatibility under `d₁ ∣ d₂`. -/
  compat : ∀ {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h : d₁ ∣ d₂), ZMod.castHom h (ZMod d₁) (res
    d₂ hd₂) = res d₁ hd₁
private abbrev ZHat := ProfiniteInt
private lemma ProfiniteInt.ext {α β : ZHat} (h : α.res = β.res) : α = β := by
  cases α; cases β; cases h; rfl
instance : Zero ProfiniteInt where
  zero := ⟨fun _ _ => 0, fun _ _ _ => map_zero _⟩
instance : One ProfiniteInt where
  one := ⟨fun _ _ => 1, fun _ _ _ => map_one _⟩
instance : Add ProfiniteInt where
  add α β := ⟨fun d hd => α.res d hd + β.res d hd, fun hd₁ hd₂ h => (map_add _ _ _).trans (congrArg₂
    (· + ·) (α.compat hd₁ hd₂ h) (β.compat hd₁ hd₂ h))⟩
instance : Neg ProfiniteInt where
  neg α := ⟨fun d hd => -α.res d hd, fun hd₁ hd₂ h => (map_neg _ _).trans (congrArg Neg.neg
    (α.compat hd₁ hd₂ h))⟩
instance : Sub ProfiniteInt where
  sub α β := α + (-β)
instance : Mul ProfiniteInt where
  mul α β := ⟨fun d hd => α.res d hd * β.res d hd, fun hd₁ hd₂ h => (map_mul _ _ _).trans (congrArg₂
    (· * ·) (α.compat hd₁ hd₂ h) (β.compat hd₁ hd₂ h))⟩

/-- Canonical embedding `ℤ → ℤ̂`. -/
def ProfiniteInt.ofInt (c : ℤ) : ProfiniteInt where
  res d _ := (c : ZMod d)
  compat _ _ _ := map_intCast _ c

instance : CommRing ProfiniteInt :=
  let eq {u v : ProfiniteInt} (h : ∀ d hd, u.res d hd = v.res d hd) : u = v :=
    match u, v, funext fun d => funext (h d) with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { add_assoc _ _ _ := eq fun _ _ => add_assoc _ _ _
    zero_add _ := eq fun _ _ => zero_add _
    add_zero _ := eq fun _ _ => add_zero _
    add_comm _ _ := eq fun _ _ => add_comm _ _
    neg_add_cancel _ := eq fun _ _ => neg_add_cancel _
    sub_eq_add_neg _ _ := rfl
    nsmul := nsmulRec
    zsmul := zsmulRec
    mul_assoc _ _ _ := eq fun _ _ => mul_assoc _ _ _
    one_mul _ := eq fun _ _ => one_mul _
    mul_one _ := eq fun _ _ => mul_one _
    mul_comm _ _ := eq fun _ _ => mul_comm _ _
    left_distrib _ _ _ := eq fun _ _ => left_distrib _ _ _
    right_distrib _ _ _ := eq fun _ _ => right_distrib _ _ _
    zero_mul _ := eq fun _ _ => zero_mul _
    mul_zero _ := eq fun _ _ => mul_zero _
    natCast n := ⟨fun _ _ => (n : ZMod _), fun _ _ _ => map_natCast _ n⟩
    natCast_zero := eq fun _ _ => Nat.cast_zero
    natCast_succ n := eq fun _ _ => Nat.cast_succ n
    intCast := ProfiniteInt.ofInt
    intCast_ofNat n := eq fun _ _ => Int.cast_natCast n
    intCast_negSucc n := eq fun _ _ => Int.cast_negSucc n }
private lemma rz0 (d : ℕ) (hd : 0 < d) : (0 : ZHat).res d hd = 0 := rfl
private lemma rz1 (d : ℕ) (hd : 0 < d) : (1 : ZHat).res d hd = 1 := rfl
private lemma rza (α β : ZHat) (d : ℕ) (hd : 0 < d) : (α + β).res d hd = α.res d hd
  + β.res d hd := rfl
private lemma rzn (α : ZHat) (d : ℕ) (hd : 0 < d) : (-α).res d hd = -α.res d hd :=
  rfl
private lemma rzm (α β : ZHat) (d : ℕ) (hd : 0 < d) : (α * β).res d hd = α.res d hd
  * β.res d hd := rfl
private lemma rzi (z : ℤ) (d : ℕ) (hd : 0 < d) : (z : ZHat).res d hd = (z : ZMod d)
    := rfl
private lemma rzk (n : ℕ) (d : ℕ) (hd : 0 < d) : ((n : ZHat).res d hd) = (n : ZMod
  d) := rfl
/-- Divisibility of a profinite integer `α` by a positive integer `d`: `α.res d hd = 0`. -/
def ProfiniteInt.DvdBy (d : ℕ) (α : ProfiniteInt) : Prop := ∀ hd : 0 < d, α.res d hd = 0
private lemma ProfiniteInt.compat_val {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (h : d₁ ∣ d₂) (α :
  ZHat) : (α.res d₂ hd₂).val ≡ (α.res d₁ hd₁).val [MOD d₁] := by
  have _ : NeZero d₁ := ⟨Nat.ne_of_gt hd₁⟩; have _ : NeZero d₂ := ⟨Nat.ne_of_gt hd₂⟩
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← map_natCast (ZMod.castHom h (ZMod
    d₁)), ZMod.natCast_zmod_val]
  exact α.compat hd₁ hd₂ h
private lemma mAM (q d r : ℕ) : q * d + r ≡ r [MOD d] := by
  rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
private lemma xEP {M : Type*} [Monoid M] [Finite M] (x : M) : ∃ d : ℕ, 0 < d ∧ ∃ I : ℕ, ∀ k ≥
  I, x ^ (k + d) = x ^ k := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, i, fun k hk => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc x ^ (i + t + (j - i)) = x ^ j * x ^ t := by
          rw [← pow_add]; congr 1; omega
      _ = x ^ i * x ^ t := by rw [heq.symm]
      _ = x ^ (i + t) := (pow_add x i t).symm
  · refine ⟨i - j, by omega, j, fun k hk => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc x ^ (j + t + (i - j)) = x ^ i * x ^ t := by
          rw [← pow_add]; congr 1; omega
      _ = x ^ j * x ^ t := by rw [heq]
      _ = x ^ (j + t) := (pow_add x j t).symm
private lemma pOP {M : Type*} [Monoid M] {x : M} {d I : ℕ} (hper : ∀ k ≥ I, x ^ (k + d) = x ^
  k) : ∀ {a b : ℕ}, I ≤ a → I ≤ b → a ≡ b [MOD d] → x ^ a = x ^ b := by
  have hmul : ∀ k ≥ I, ∀ q : ℕ, x ^ (k + q * d) = x ^ k := by
    intro k hk q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  intro a b ha hb hmod; rcases le_total a b with hab | hba
  · have hdvd : d ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmod; rcases hdvd with ⟨q, hq⟩
    have hb_eq : b = a + q * d := by rw [mul_comm]; omega
    rw [hb_eq, hmul a ha q]
  · have hdvd : d ∣ a - b := (Nat.modEq_iff_dvd' hba).mp hmod.symm; rcases hdvd with ⟨q, hq⟩
    have ha_eq : a = b + q * d := by rw [mul_comm]; omega
    rw [ha_eq, hmul b hb q]

/-- The minimal eventual period of an element `x` of a finite monoid `M`. -/
noncomputable def elemPeriod {M : Type*} [Monoid M] [Finite M] (x : M) : ℕ := sInf {p : ℕ | 0 < p ∧
  ∃ I : ℕ, ∀ k ≥ I, x ^ (k + p) = x ^ k}
private lemma epP {M : Type*} [Monoid M] [Finite M] (x : M) : 0 < elemPeriod x :=
  (Nat.sInf_mem (xEP x)).1
private lemma ePS {M : Type*} [Monoid M] [Finite M] (x : M) : ∃ I : ℕ, ∀ k ≥ I, x ^ (k +
  elemPeriod x) = x ^ k := (Nat.sInf_mem (xEP x)).2
private lemma epD {M : Type*} [Monoid M] [Finite M] (x : M) {d I : ℕ} (_hd : 0 < d) (hper : ∀
  k ≥ I, x ^ (k + d) = x ^ k) : elemPeriod x ∣ d := by
  let p := elemPeriod x
  have hp : 0 < p := epP x; rcases ePS x with ⟨I₀, hper₀⟩; let g := Nat.gcd p d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hp
  suffices hg_per : ∃ J : ℕ, ∀ k ≥ J, x ^ (k + g) = x ^ k by
    have hle : p ≤ g := Nat.sInf_le ⟨hg_pos, hg_per⟩
    have hgp : g = p := le_antisymm (Nat.le_of_dvd hp (Nat.gcd_dvd_left p d)) hle
    have hgd : g ∣ d := Nat.gcd_dvd_right p d; rwa [hgp] at hgd
  refine ⟨max I I₀, fun k hk => ?_⟩
  let A : ℤ := Nat.gcdA p d; let B : ℤ := Nat.gcdB p d
  let u₁ := A.toNat; let u₂ := (-A).toNat; let v₁ := B.toNat; let v₂ := (-B).toNat
  have heqN : g + u₂ * p + v₂ * d = u₁ * p + v₁ * d := by
    have hb : (g : ℤ) = p * ((u₁ : ℤ) - u₂) + d * ((v₁ : ℤ) - v₂) := by
      rw [show (u₁ : ℤ) - u₂ = A by omega, show (v₁ : ℤ) - v₂ = B by omega]
      exact Nat.gcd_eq_gcd_ab p d
    have hm (s q : ℕ) : (s : ℤ) * q = ((q * s : ℕ) : ℤ) := by simp [mul_comm]
    rw [mul_sub, mul_sub, hm, hm, hm, hm] at hb; omega
  have hp_iter : ∀ m ≥ I₀, ∀ q : ℕ, x ^ (m + q * p) = x ^ m := by
    intro m hm q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper₀ _ (by omega), ih]
  have hd_iter : ∀ m ≥ I, ∀ q : ℕ, x ^ (m + q * d) = x ^ m := by
    intro m hm q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  calc x ^ (k + g)
      = x ^ (k + g + u₂ * p) := (hp_iter (k + g) (by omega) u₂).symm
    _ = x ^ (k + g + u₂ * p + v₂ * d) := (hd_iter _ (by omega) v₂).symm
    _ = x ^ (k + u₁ * p + v₁ * d) := by congr 1; omega
    _ = x ^ (k + u₁ * p) := hd_iter _ (by omega) v₁
    _ = x ^ k := hp_iter _ (by omega) u₁

/-- Evaluation `x^{ω + α}` of a profinite integer `α ∈ ℤ̂` on an element `x` of a finite monoid. -/
noncomputable def omegaPow {M : Type*} [Monoid M] [Finite M] (α : ProfiniteInt) (x : M) : M :=
  let d := elemPeriod x
  let I := sInf {I : ℕ | ∀ k ≥ I, x ^ (k + d) = x ^ k}
  x ^ ((I + 1) * d + (if hd : 0 < d then (α.res d hd).val else 0))
private lemma opP {M : Type*} [Monoid M] [Finite M] (α : ZHat) (x : M) {d I k : ℕ} (hd : 0 < d)
  (hper : ∀ m ≥ I, x ^ (m + d) = x ^ m) (hk : I ≤ k) (hmod : k ≡ (α.res d hd).val [MOD d]) :
  omegaPow α x = x ^ k := by
  let p := elemPeriod x
  have hp : 0 < p := epP x; let I₀ := sInf {I : ℕ | ∀ k ≥ I, x ^ (k + p) = x ^ k}
  have hper₀ : ∀ m ≥ I₀, x ^ (m + p) = x ^ m := Nat.sInf_mem (ePS x)
  have hp_dvd : p ∣ d := epD x hd hper
  have hmod_p : k ≡ (α.res p hp).val [MOD p] := (hmod.of_dvd hp_dvd).trans (α.compat_val hp hd
    hp_dvd)
  let N := (max I I₀ + 1) * d + (α.res d hd).val
  have h1 : omegaPow α x = x ^ N := by
    dsimp only [omegaPow]; rw [dif_pos hp]; refine pOP hper₀ ?_ ?_ ?_
    · exact le_trans (Nat.le_succ I₀) (le_trans (Nat.le_mul_of_pos_right (I₀ + 1) hp)
      (Nat.le_add_right _ _))
    · have : max I I₀ + 1 ≤ (max I I₀ + 1) * d := Nat.le_mul_of_pos_right _ hd
      have : I₀ ≤ max I I₀ := le_max_right I I₀; exact le_trans this (by omega)
    · have hA : (I₀ + 1) * p + (α.res p hp).val ≡ (α.res p hp).val [MOD p] := mAM (I₀ + 1) p _
      have hB : N ≡ (α.res d hd).val [MOD d] := mAM (max I I₀ + 1) d _
      exact hA.trans ((α.compat_val hp hd hp_dvd).symm.trans (hB.of_dvd hp_dvd).symm)
  have h2 : x ^ N = x ^ k := by
    refine pOP hper ?_ hk ?_
    · have : max I I₀ + 1 ≤ (max I I₀ + 1) * d := Nat.le_mul_of_pos_right _ hd
      have : I ≤ max I I₀ := le_max_left I I₀; exact le_trans this (by omega)
    · exact (mAM (max I I₀ + 1) d _).trans hmod.symm
  exact h1.trans h2
private lemma map_omP {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N] (α : ZHat) (f : M →*
  N) (x : M) : f (omegaPow α x) = omegaPow α (f x) := by
  let d := elemPeriod x
  have hd : 0 < d := epP x; rcases ePS x with ⟨I, hper⟩
  have hper_f : ∀ m ≥ I, f x ^ (m + d) = f x ^ m := fun m hm => by
    rw [← map_pow, hper m hm, map_pow]
  let k := (I + 1) * d + (α.res d hd).val
  have hk : I ≤ k := by have := Nat.le_mul_of_pos_right (I + 1) hd; omega
  have hmod : k ≡ (α.res d hd).val [MOD d] := mAM (I + 1) d _
  rw [opP α x hd hper hk hmod, map_pow, opP α (f x) hd hper_f hk hmod]

/-- The unary implicit operation `x ↦ x^{ω + α}` associated with `α ∈ ℤ̂`. -/
noncomputable def omegaAddOp (α : ProfiniteInt) : ImplicitOp 1 :=
  open scoped Classical in
  if h : ∃ u : ImplicitOp 1, ∀ (M : Type) [Monoid M] [Finite M] (a : Fin 1 → M), u.eval M a =
    omegaPow α (a 0) then h.choose else ImplicitOp.oneOp 1
private lemma oEv (α : ZHat) (M : Type) [Monoid M] [Finite M] (a : Fin 1 → M) : (omegaAddOp
  α).eval M a = omegaPow α (a 0) := by
  classical
  have hex : ∃ u : ImplicitOp 1, ∀ (N : Type) [Monoid N] [Finite N] (b : Fin 1 → N), u.eval N b =
    omegaPow α (b 0) := ⟨⟨fun _ _ _ b => omegaPow α (b 0), fun f b => map_omP α f (b 0)⟩, fun _ _ _
    _ => rfl⟩
  dsimp only [omegaAddOp]; rw [dif_pos hex]; exact (hex.choose_spec) M a
private lemma opM {M : Type*} [Monoid M] [Finite M] (α β : ZHat) (x : M) : omegaPow α x *
  omegaPow β x = omegaPow (α + β) x := by
  let d := elemPeriod x
  have hd : 0 < d := epP x; have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  rcases ePS x with ⟨I, hper⟩; let k₁ := (I + 1) * d + (α.res d hd).val
  let k₂ := (I + 1) * d + (β.res d hd).val
  have hk₁ : I ≤ k₁ := by have := Nat.le_mul_of_pos_right (I + 1) hd; omega
  have hk₂ : I ≤ k₂ := by have := Nat.le_mul_of_pos_right (I + 1) hd; omega
  have hm₁ : k₁ ≡ (α.res d hd).val [MOD d] := mAM (I + 1) d _
  have hm₂ : k₂ ≡ (β.res d hd).val [MOD d] := mAM (I + 1) d _
  rw [opP α x hd hper hk₁ hm₁, opP β x hd hper hk₂ hm₂, ← pow_add]
  refine (opP (α + β) x hd hper (by omega) ?_).symm
  refine (hm₁.add hm₂).trans ?_
  rw [← ZMod.natCast_eq_natCast_iff]; simp [rza]
private lemma pOm {M : Type*} [Monoid M] [Finite M] (n : ℕ) (α : ZHat) (x : M) : x ^ n *
  omegaPow α x = omegaPow ((n : ZHat) + α) x := by
  let d := elemPeriod x
  have hd : 0 < d := epP x; have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  rcases ePS x with ⟨I, hper⟩; let k := (I + 1) * d + (α.res d hd).val
  have hk : I ≤ k := by have := Nat.le_mul_of_pos_right (I + 1) hd; omega
  have hm : k ≡ (α.res d hd).val [MOD d] := mAM (I + 1) d _
  rw [opP α x hd hper hk hm, ← pow_add]
  refine (opP ((n : ZHat) + α) x hd hper (by omega) ?_).symm
  refine ((Nat.ModEq.refl n).add hm).trans ?_
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      rza, rzk]
private lemma opK {M : Type*} [Monoid M] [Finite M] (α : ZHat) (n : ℕ) (x : M) : omegaPow α x *
  x ^ n = omegaPow (α + (n : ZHat)) x := by
  rw [add_comm, ← pOm]; let d := elemPeriod x
  have hd : 0 < d := epP x; rcases ePS x with ⟨I, hper⟩
  let k := (I + 1) * d + (α.res d hd).val
  have hk : I ≤ k := by have := Nat.le_mul_of_pos_right (I + 1) hd; omega
  have hm : k ≡ (α.res d hd).val [MOD d] := mAM (I + 1) d _
  rw [opP α x hd hper hk hm, ← pow_add, ← pow_add, add_comm]
private lemma op1 {M : Type*} [Monoid M] [Finite M] (α : ZHat) : omegaPow α (1 : M) = 1 := by
  simp [omegaPow]
private lemma opG {M : Type*} [Monoid M] [Finite M] {α β : ZHat} {x : M}
    (h : α.res (elemPeriod x) (epP x) = β.res (elemPeriod x) (epP x)) :
    omegaPow α x = omegaPow β x := by
  dsimp only [omegaPow]; rw [dif_pos (epP x), dif_pos (epP x), h]
private lemma opC {M : Type*} [Monoid M] [Finite M] (μ γ : ZHat) (x : M) : omegaPow γ (omegaPow
  μ x) = omegaPow (μ * γ) x := by
  let d := elemPeriod x
  have hd : 0 < d := epP x; have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hpow : ∀ m : ℕ, 1 ≤ m → (omegaPow μ x) ^ m = omegaPow (μ * (m : ZHat)) x := by
    intro m hm; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm; induction t with
    | zero => simp
    | succ t ih =>
      rw [show 1 + (t + 1) = (1 + t) + 1 by omega, pow_succ, ih (by omega),
        opM]
      refine congrArg (fun z => omegaPow z x) ?_
      rw [Nat.cast_add ((1 + t : ℕ)) 1, Nat.cast_one, mul_add, mul_one]
  have hper_y : ∀ m ≥ 1, (omegaPow μ x) ^ (m + d) = (omegaPow μ x) ^ m := by
    intro m hm; rw [hpow (m + d) (by omega), hpow m hm]
    have hres : (μ * ((m + d : ℕ) : ZHat)).res d hd = (μ * (m : ZHat)).res d hd := by
      rw [rzm, rzm, rzk, rzk];
          simp
    exact opG hres
  let k := 2 * d + (γ.res d hd).val
  have hk : 1 ≤ k := by omega
  have hmk : k ≡ (γ.res d hd).val [MOD d] := mAM 2 d _
  rw [opP γ (omegaPow μ x) hd hper_y hk hmk, hpow k hk]
  have hres : (μ * (k : ZHat)).res d hd = (μ * γ).res d hd := by
    have hkcast : (k : ZMod d) = γ.res d hd := by
      rw [← ZMod.natCast_zmod_val (γ.res d hd), ZMod.natCast_eq_natCast_iff]; exact hmk
    rw [rzm, rzm, rzk, hkcast]
  exact opG hres
private lemma op0 {M : Type*} [Monoid M] [Finite M] (γ : ZHat) (x : M) : omegaPow γ x =
  omegaPow 0 x ↔ γ.res (elemPeriod x) (epP x) = 0 := by
  let d := elemPeriod x
  have hd : 0 < d := epP x; have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let I := sInf {I : ℕ | ∀ k ≥ I, x ^ (k + d) = x ^ k}
  let r := (γ.res d hd).val
  constructor
  · intro heq; by_cases hr0 : r = 0
    · exact (ZMod.val_eq_zero (γ.res d hd)).mp hr0
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0; have hr_lt : r < d := (γ.res d hd).val_lt
      have hbase : x ^ ((I + 1) * d + r) = x ^ ((I + 1) * d) := by
        simpa [omegaPow, hd, rz0, d, I, r] using heq
      have hr_per : ∀ k ≥ (I + 1) * d, x ^ (k + r) = x ^ k := by
        intro k hk; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        calc x ^ ((I + 1) * d + t + r) = x ^ ((I + 1) * d + r) * x ^ t := by
              rw [← pow_add]; congr 1; omega
          _ = x ^ ((I + 1) * d) * x ^ t := by rw [hbase]
          _ = x ^ ((I + 1) * d + t) := (pow_add _ _ _).symm
      have hdvd : d ∣ r := epD x hr_pos hr_per
      exact absurd (Nat.le_of_dvd hr_pos hdvd) (not_le_of_gt hr_lt)
  · intro h0; exact opG h0
private noncomputable def pIn (bound : ℕ → WithTop ℕ) : ZHat where
  res d _ :=
    let s : ℕ → ℕ := fun p => p ^ d.factorization p
    let a : ℕ → ℕ := fun p => match bound p with
      | ⊤ => 0
      | (m : ℕ) => p ^ m
    have hco : (d.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime s) := by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors
        hq)).mpr hpq).pow _ _
    have hpos : ∀ p ∈ d.primeFactors, s p ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    ((Nat.chineseRemainderOfFinset a s d.primeFactors hpos hco).1 : ZMod d)
  compat {d₁ d₂} hd₁ hd₂ hdvd := by
    have _ : NeZero d₁ := ⟨Nat.ne_of_gt hd₁⟩; let a : ℕ → ℕ := fun p => match bound p with
      | ⊤ => 0
      | (m : ℕ) => p ^ m
    let s₁ : ℕ → ℕ := fun p => p ^ d₁.factorization p
    let s₂ : ℕ → ℕ := fun p => p ^ d₂.factorization p
    have hco₁ : (d₁.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime s₁) := fun p hp q hq
      hpq =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors
          hq)).mpr hpq).pow _ _
    have hco₂ : (d₂.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime s₂) := fun p hp q hq
      hpq =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors
          hq)).mpr hpq).pow _ _
    have hpos₁ : ∀ p ∈ d₁.primeFactors, s₁ p ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpos₂ : ∀ p ∈ d₂.primeFactors, s₂ p ≠ 0 := fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    let c₁ := Nat.chineseRemainderOfFinset a s₁ d₁.primeFactors hpos₁ hco₁
    let c₂ := Nat.chineseRemainderOfFinset a s₂ d₂.primeFactors hpos₂ hco₂
    change ZMod.castHom hdvd (ZMod d₁) (c₂.1 : ZMod d₂) = (c₁.1 : ZMod d₁)
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    have hprod : (d₁.primeFactors.toList.map s₁).prod = d₁ := (Finset.prod_map_toList
      d₁.primeFactors s₁).trans (Nat.prod_factorization_pow_eq_self hd₁.ne')
    suffices hmod : c₂.1 ≡ c₁.1 [MOD (d₁.primeFactors.toList.map s₁).prod] by rwa [hprod] at hmod
    rw [Nat.modEq_list_map_prod_iff (d₁.primeFactors.nodup_toList.pairwise_of_forall_ne fun p hp q
        hq hpq =>
      hco₁ (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hpq)]
    intro p hp; have hp₁ : p ∈ d₁.primeFactors := Finset.mem_toList.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂ : p ∈ d₂.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans
      (Nat.dvd_of_mem_primeFactors hp₁) hdvd, hd₂.ne'⟩
    have hle : d₁.factorization p ≤ d₂.factorization p := (Nat.factorization_le_iff_dvd hd₁.ne'
      hd₂.ne').mpr hdvd p
    have hs_dvd : s₁ p ∣ s₂ p := pow_dvd_pow p hle
    exact ((c₂.2 p hp₂).of_dvd hs_dvd).trans (c₁.2 p hp₁).symm
private lemma prInt_iff (bound : ℕ → WithTop ℕ) (d : ℕ) (hd : 0 < d) : (pIn bound).res d hd = 0 ↔
  ∀ p : ℕ, p.Prime → (d.factorization p : WithTop ℕ) ≤ bound p := by
  have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩; let s : ℕ → ℕ := fun p => p ^ d.factorization p
  let a : ℕ → ℕ := fun p => match bound p with
    | ⊤ => 0
    | (m : ℕ) => p ^ m
  have hco : (d.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime s) := fun p hp q hq hpq
    =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors
        hq)).mpr hpq).pow _ _
  have hpos : ∀ p ∈ d.primeFactors, s p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  let c := Nat.chineseRemainderOfFinset a s d.primeFactors hpos hco
  change (c.1 : ZMod d) = 0 ↔ _; rw [ZMod.natCast_eq_zero_iff]
  have hprod : (d.primeFactors.toList.map s).prod = d := (Finset.prod_map_toList d.primeFactors
    s).trans (Nat.prod_factorization_pow_eq_self hd.ne')
  have hmod_iff : d ∣ c.1 ↔ ∀ p ∈ d.primeFactors, s p ∣ a p := by
    have h2 : c.1 ≡ 0 [MOD (d.primeFactors.toList.map s).prod] ↔ ∀ p ∈ d.primeFactors, s p ∣ a p :=
      by
      rw [Nat.modEq_list_map_prod_iff (d.primeFactors.nodup_toList.pairwise_of_forall_ne fun p hp q
          hq hpq =>
      hco (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hpq)]
      refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
      · exact Nat.modEq_zero_iff_dvd.mp ((c.2 p hp).symm.trans (h p (Finset.mem_toList.mpr hp)))
      · exact (c.2 p (Finset.mem_toList.mp hp)).trans (Nat.modEq_zero_iff_dvd.mpr (h p
        (Finset.mem_toList.mp hp)))
    rw [hprod] at h2; exact Nat.modEq_zero_iff_dvd.symm.trans h2
  rw [hmod_iff]; constructor
  · intro h p hp; by_cases hmem : p ∈ d.primeFactors
    · have hdvd := h p hmem; cases hbp : bound p with
      | top => exact le_top
      | coe m =>
        simp only [a, s, hbp] at hdvd
        exact WithTop.coe_le_coe.mpr ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd)
    · have hf0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hpd =>
        hmem (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩)
      rw [hf0]; exact bot_le
  · intro h p hmem; have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem; have hle := h p hp
    cases hbp : bound p with
    | top => simp [a, hbp]
    | coe m =>
      rw [hbp] at hle; simp only [a, s, hbp]; exact pow_dvd_pow p (WithTop.coe_le_coe.mp hle)
private lemma ePI (D : Set ℕ) (hD : ∀ m ∈ D, 0 < m) : ∃ γ : ZHat, (∀ m ∈ D, ∀ hm : 0 < m, γ.res
  m hm = 0) ∧ ∀ (d : ℕ) (hd : 0 < d), γ.res d hd = 0 → ∀ α : ZHat, (∀ m ∈ D, ∀ hm : 0 < m, α.res m
  hm = 0) → α.res d hd = 0 := by
  classical
  let bound : ℕ → WithTop ℕ := fun p =>
    if h : ∃ B : ℕ, ∀ m ∈ D, m.factorization p ≤ B then (Nat.find h : WithTop ℕ) else ⊤
  refine ⟨pIn bound, ?_, ?_⟩
  · intro m hm hmpos; rw [prInt_iff]; intro p _; simp only [bound]; split_ifs with h
    · exact WithTop.coe_le_coe.mpr (Nat.find_spec h m hm)
    · exact le_top
  · intro d hd hγ α hα; have _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    have hbound := (prInt_iff bound d hd).mp hγ
    suffices hdvd : d ∣ (α.res d hd).val by
      simpa using (ZMod.natCast_eq_zero_iff (α.res d hd).val d).mpr hdvd
    let s : ℕ → ℕ := fun p => p ^ d.factorization p
    have hpd : (d.primeFactors.toList.map s).prod = d :=
      (Finset.prod_map_toList d.primeFactors s).trans (Nat.prod_factorization_pow_eq_self hd.ne')
    conv_lhs => rw [← hpd]
    rw [← Nat.modEq_zero_iff_dvd, Nat.modEq_list_map_prod_iff
      (d.primeFactors.nodup_toList.pairwise_of_forall_ne fun p hp q hq hpq =>
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp))
            (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hq))).mpr hpq).pow _ _)]
    intro p hp; have hpm := Finset.mem_toList.mp hp; have hpp := Nat.prime_of_mem_primeFactors hpm
    have hkp : 0 < d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa
      [Nat.support_factorization] using hpm))
    have hle := hbound p hpp; simp only [bound] at hle
    have ⟨m, hmD, hkm⟩ : ∃ m ∈ D, d.factorization p ≤ m.factorization p := by
      by_contra hno; split_ifs at hle with hB
      · have hlt : d.factorization p - 1 < Nat.find hB := by
          have : d.factorization p ≤ Nat.find hB := WithTop.coe_le_coe.mp hle; omega
        exact Nat.find_min hB hlt fun m hm => by
          by_contra h; exact hno ⟨m, hm, by omega⟩
      · exact hB ⟨d.factorization p, fun m hm => by by_contra h; exact hno ⟨m, hm, by omega⟩⟩
    have h2 := α.compat_val (pow_pos hpp.pos _) (hD m hmD) (dvd_trans (pow_dvd_pow p hkm)
      (Nat.ordProj_dvd m p))
    rw [hα m hmD (hD m hmD), ZMod.val_zero] at h2
    exact (α.compat_val (pow_pos hpp.pos _) hd (Nat.ordProj_dvd d p)).trans h2.symm

/-- The group pseudoidentity `x^ω = 1`. -/
noncomputable def groupPseudoidentity : Pseudoidentity where
  arity := 1
  lhs := omegaAddOp 0
  rhs := ImplicitOp.oneOp 1
private noncomputable abbrev grpId := groupPseudoidentity
/-- The unary period pseudoidentity `x^{ω + γ} = x^ω` (`γ ∈ ℤ̂`). -/
noncomputable def periodPseudoidentity (γ : ProfiniteInt) : Pseudoidentity where
  arity := 1
  lhs := omegaAddOp γ
  rhs := omegaAddOp 0
private noncomputable abbrev perId := periodPseudoidentity
/-- The two-variable group-centrality pseudoidentity `x^{ω + γ} h x^ω = x^ω h x^{ω + γ}`. -/
noncomputable def centralPseudoidentity (γ : ProfiniteInt) : Pseudoidentity where
  arity := 2
  lhs := ((omegaAddOp γ).compUnary (ImplicitOp.proj 0)).mulOp ((ImplicitOp.proj 1).mulOp
    ((omegaAddOp 0).compUnary (ImplicitOp.proj 0)))
  rhs := ((omegaAddOp 0).compUnary (ImplicitOp.proj 0)).mulOp ((ImplicitOp.proj 1).mulOp
    ((omegaAddOp γ).compUnary (ImplicitOp.proj 0)))
private noncomputable abbrev cenId := centralPseudoidentity
private lemma hPI (γ : ZHat) (M : Type) [Monoid M] [Finite M] : (perId γ).Holds M ↔ ∀ x : M,
  omegaPow γ x = omegaPow 0 x := by
  simp only [perId, Pseudoidentity.Holds, periodPseudoidentity, oEv]
  exact ⟨fun h x => h fun _ => x, fun h a => h (a 0)⟩
private lemma hCI (γ : ZHat) (M : Type) [Monoid M] [Finite M] : (cenId γ).Holds M ↔ ∀ x h : M,
  omegaPow γ x * (h * omegaPow 0 x) = omegaPow 0 x * (h * omegaPow γ x) := by
  simp only [cenId, Pseudoidentity.Holds, centralPseudoidentity, ImplicitOp.mulOp,
    ImplicitOp.compUnary, ImplicitOp.proj, oEv]
  exact ⟨fun hc x h => by simpa using hc fun i : Fin 2 => if i = 0 then x else h,
    fun hc a => hc (a 0) (a 1)⟩
private lemma oId {M : Type*} [Monoid M] [Finite M] (x : M) :
    omegaPow 0 x * omegaPow 0 x = omegaPow 0 x := by rw [opM, add_zero]
private lemma per_cen {γ : ZHat} {M : Type} [Monoid M] [Finite M] (h : (perId γ).Holds M) : (cenId
  γ).Holds M := (hCI γ M).mpr fun x y => by rw [(hPI γ M).mp h x]
private lemma ex_cenP {M : Type*} [Monoid M] [Finite M] (x h : M) : ∃ c : ℕ, 0 < c ∧ omegaPow (c :
  ZHat) x * (h * omegaPow 0 x) = omegaPow 0 x * (h * omegaPow (c : ZHat) x) := by
  refine ⟨elemPeriod x, epP x, ?_⟩
  have h0 : omegaPow ((elemPeriod x : ℕ) : ZHat) x = omegaPow 0 x := by
    rw [op0]; exact ZMod.natCast_self _
  rw [h0]
private noncomputable def cenPer {M : Type*} [Monoid M] [Finite M] (x h : M) : ℕ := by
  classical exact Nat.find (ex_cenP x h)
private lemma cpP {M : Type*} [Monoid M] [Finite M] (x h : M) : 0 < cenPer x h := by
  classical exact (Nat.find_spec (ex_cenP x h)).1
private lemma cCI {M : Type*} [Monoid M] [Finite M] (x h : M) (γ : ZHat) : omegaPow γ x * (h *
  omegaPow 0 x) = omegaPow 0 x * (h * omegaPow γ x) ↔ γ.res (cenPer x h) (cpP x h) = 0 := by
  classical
  let Q : ZHat → Prop := fun α =>
    omegaPow α x * (h * omegaPow 0 x) = omegaPow 0 x * (h * omegaPow α x)
  have hadd : ∀ {α β}, Q α → Q β → Q (α + β) := fun {α β} hα hβ => by
    change omegaPow (α + β) x * _ = _
    rw [← opM, mul_assoc (omegaPow α x), hβ, ← mul_assoc (omegaPow α x), opM, add_zero, show
      omegaPow α x * (h * omegaPow β x) = (omegaPow α x * (h * omegaPow 0 x)) * omegaPow β x by
        simp [mul_assoc, opM], hα]
    simp [mul_assoc, opM]
  have hneg : ∀ {α}, Q α → Q (-α) := fun {α} hα => by
    have h1 := congrArg (fun t => omegaPow (-α) x * t * omegaPow (-α) x) hα.symm
    simp only [← mul_assoc, opM, neg_add_cancel, add_zero] at h1
    simpa only [mul_assoc, opM, add_neg_cancel, zero_add] using h1
  let c := cenPer x h
  obtain ⟨hcp, hQc⟩ : 0 < c ∧ Q c := Nat.find_spec (ex_cenP x h); have _ : NeZero c := ⟨hcp.ne'⟩
  have hmul : ∀ q : ℕ, Q ((c * q : ℕ) : ZHat) := fun q => by
    induction q with
    | zero => rw [Nat.mul_zero, Nat.cast_zero]
    | succ q ih => rw [Nat.mul_succ, Nat.cast_add]; exact hadd ih hQc
  have hdvd : ∀ m : ℕ, Q m ↔ c ∣ m := fun m => ⟨fun hm => by
    have hrem : Q ((m % c : ℕ) : ZHat) := by
      have h1 := hadd hm (hneg (hmul (m / c)))
      rwa [← sub_eq_add_neg, ← Nat.cast_sub (Nat.mul_div_le m c),
        show m - c * (m / c) = m % c by have := Nat.div_add_mod m c; omega] at h1
    exact Nat.dvd_of_mod_eq_zero <| Classical.byContradiction fun hn =>
      not_lt_of_ge (Nat.find_min' (ex_cenP x h) ⟨Nat.pos_of_ne_zero hn, hrem⟩) (Nat.mod_lt m hcp),
    fun ⟨q, hq⟩ => hq ▸ hmul q⟩
  let d := elemPeriod x; have hd := epP x; have _ : NeZero d := ⟨hd.ne'⟩
  have hcd : c ∣ d := (hdvd d).mp <| by
    change omegaPow (d : ZHat) x * _ = _; rw [(op0 (d : ZHat) x).mpr (ZMod.natCast_self d)]
  let r := (γ.res d hd).val
  have hγr : omegaPow γ x = omegaPow (r : ZHat) x :=
    opG (ZMod.natCast_zmod_val (γ.res d hd)).symm
  have hrc : (r : ZMod c) = γ.res c hcp := by
    rw [← ZMod.natCast_zmod_val (γ.res c hcp), ZMod.natCast_eq_natCast_iff]
    exact γ.compat_val hcp hd hcd
  change Q γ ↔ _; rw [show Q γ ↔ Q r by dsimp [Q]; rw [hγr], hdvd r, ← ZMod.natCast_eq_zero_iff,
      hrc]

/-- Principality of the period ideal `J_per(W)` in `ℤ̂`. -/
theorem exists_principal_period (W : MonoidPseudovariety) : ∃ γ₀ : ProfiniteInt, W.Satisfies
  (periodPseudoidentity γ₀) ∧ ∀ γ : ProfiniteInt, W.Satisfies (periodPseudoidentity γ) → ∀ (M :
  Type) [Monoid M] [Finite M], (periodPseudoidentity γ₀).Holds M → (periodPseudoidentity γ).Holds M
  := by
  let D : Set ℕ := {m | ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
    W.Mem M ∧ ∃ x : M, m = elemPeriod x}
  have hD : ∀ m ∈ D, 0 < m := by rintro m ⟨M, _, _, _, x, rfl⟩; exact epP x
  rcases ePI D hD with ⟨γ₀, hγ₀_mem, hγ₀_imp⟩; refine ⟨γ₀, ?_, ?_⟩
  · intro M _ _ hWM; rw [hPI]; intro x; rw [op0]
    exact hγ₀_mem _ ⟨M, _, _, hWM, x, rfl⟩ (epP x)
  · intro γ hWγ M _ _ hMγ₀; rw [hPI] at hMγ₀ ⊢; intro x; rw [op0]
    refine hγ₀_imp (elemPeriod x) (epP x) ((op0 γ₀ x).mp (hMγ₀ x)) γ ?_
    rintro m ⟨N, instN, instFN, hWN, y, rfl⟩ _
    exact (@op0 N instN instFN γ y).mp ((@hPI γ N instN instFN).mp (hWγ N hWN) y)

/-- Principality of the group-centrality ideal `J_cen(W)` in `ℤ̂`. -/
theorem exists_principal_central (W : MonoidPseudovariety) : ∃ γ₁ : ProfiniteInt, W.Satisfies
  (centralPseudoidentity γ₁) ∧ ∀ γ : ProfiniteInt, W.Satisfies (centralPseudoidentity γ) → ∀ (M :
  Type) [Monoid M] [Finite M], (centralPseudoidentity γ₁).Holds M → (centralPseudoidentity γ).Holds
  M := by
  let D : Set ℕ := {m | ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
    W.Mem M ∧ ∃ x h : M, m = cenPer x h}
  have hD : ∀ m ∈ D, 0 < m := by rintro m ⟨M, _, _, _, x, h, rfl⟩; exact cpP x h
  rcases ePI D hD with ⟨γ₁, hγ₁_mem, hγ₁_imp⟩; refine ⟨γ₁, ?_, ?_⟩
  · intro M _ _ hWM; rw [hCI]; intro x h; rw [cCI]
    exact hγ₁_mem _ ⟨M, _, _, hWM, x, h, rfl⟩ _
  · intro γ hWγ M _ _ hMγ₁; rw [hCI] at hMγ₁ ⊢; intro x h; rw [cCI]
    refine hγ₁_imp (cenPer x h) _ ((cCI x h γ₁).mp (hMγ₁ x h)) γ ?_
    rintro m ⟨N, instN, instFN, hWN, y, k, rfl⟩ _
    exact (@cCI N instN instFN y k γ).mp ((@hCI γ N instN instFN).mp (hWγ N hWN) y k)

/-- Generalized exponents `ℕ ⊔ (ω + ℤ̂)` classifying unary implicit operations on finite monoids. -/
inductive ProfiniteExp : Type
  | fin : ℕ → ProfiniteExp
  | inf : ProfiniteInt → ProfiniteExp
private abbrev PExp := ProfiniteExp
/-- Evaluation `x^E` of a generalized exponent `E ∈ ℕ ⊔ (ω + ℤ̂)` on `x : M`. -/
noncomputable def ProfiniteExp.eval {M : Type*} [Monoid M] [Finite M] : ProfiniteExp → M → M
  | .fin n, x => x ^ n
  | .inf α, x => omegaPow α x

/-- Projection `ρ : ℕ ⊔ (ω + ℤ̂) → ℤ̂` recording the underlying profinite integer residue. -/
def ProfiniteExp.rho : ProfiniteExp → ProfiniteInt
  | .fin n => (n : ProfiniteInt)
  | .inf α => α

/-- Addition of generalized exponents matching `x^{E₁ + E₂} = x^{E₁} * x^{E₂}`. -/
def ProfiniteExp.add : ProfiniteExp → ProfiniteExp → ProfiniteExp
  | .fin m, .fin n => .fin (m + n)
  | .fin m, .inf α => .inf ((m : ProfiniteInt) + α)
  | .inf α, .fin n => .inf (α + (n : ProfiniteInt))
  | .inf α, .inf β => .inf (α + β)
private lemma ProfiniteExp.ev_add {M : Type*} [Monoid M] [Finite M] (E₁ E₂ : PExp) (x : M) : (E₁.add
  E₂).eval x = E₁.eval x * E₂.eval x := by
  cases E₁ with
  | fin m =>
    cases E₂ with
    | fin n => exact pow_add x m n
    | inf α => exact (pOm m α x).symm
  | inf α =>
    cases E₂ with
    | fin n => exact (opK α n x).symm
    | inf β => exact (opM α β x).symm
private lemma ProfiniteExp.ev_one {M : Type*} [Monoid M] [Finite M] (E : PExp) : E.eval (1 : M) = 1
  := by
  cases E with
  | fin n => exact one_pow n
  | inf α => exact op1 α
private lemma ProfiniteExp.om0_ev1 {M : Type*} [Monoid M] [Finite M] (E : PExp) (x : M) : omegaPow 0
  x * E.eval (omegaPow 1 x) = omegaPow E.rho x := by
  cases E with
  | fin n =>
    induction n with
    | zero => simp [ProfiniteExp.eval, ProfiniteExp.rho]
    | succ n ih =>
      have ih' : omegaPow 0 x * (omegaPow 1 x) ^ n = omegaPow (n : ZHat) x := ih
      rw [ProfiniteExp.eval, pow_succ, ← mul_assoc, ih', opM]
      simp [ProfiniteExp.rho, Nat.cast_add]
  | inf α => simp [ProfiniteExp.eval, ProfiniteExp.rho, opC, opM]
private lemma ex_expSubF (e : ℕ → ℕ) : ∃ (φ : ℕ → ℕ) (E : PExp), StrictMono φ ∧ (∀ (M : Type*)
  [Monoid M] [Finite M] (x : M), ∃ K : ℕ, ∀ k ≥ K, x ^ e (φ k) = E.eval x) ∧ ((∃ m, E = .fin m ∧ ∀
  k, e (φ k) = m) ∨ ((∃ α, E = .inf α) ∧ ∀ k, k ≤ e (φ k))) := by
  classical
  by_cases hbdd : ∃ n : ℕ, Set.Infinite {k : ℕ | e k = n}
  · rcases hbdd with ⟨n, hn⟩; rcases ex_stMono hn with ⟨φ, hφ, hm⟩
    exact ⟨φ, .fin n, hφ, fun _ _ _ x => ⟨0, fun k _ => congrArg (x ^ ·) (hm k)⟩, Or.inl ⟨n, rfl,
      hm⟩⟩
  · have hfin_le : ∀ B : ℕ, Set.Finite {k : ℕ | e k ≤ B} := fun B =>
      ((Finset.finite_toSet (Finset.range (B + 1))).biUnion fun n _ =>
        Set.not_infinite.mp fun hi => hbdd ⟨n, hi⟩).subset fun k (hk : e k ≤ B) =>
          Set.mem_iUnion₂.mpr ⟨e k, Finset.mem_range.mpr (by omega), rfl⟩
    have hdiv : ∀ (S : Set ℕ), S.Infinite → ∀ d > 0, ∃ r : ZMod d, Set.Infinite {k ∈ S | (e k : ZMod
      d) = r} := fun S hS d hd => by
      have _ : NeZero d := ⟨hd.ne'⟩
      by_contra hno; refine hS ((Set.finite_iUnion fun r : ZMod d =>
        Set.not_infinite.mp fun hr => hno ⟨r, hr⟩).subset fun k hk =>
          Set.mem_iUnion.mpr ⟨(e k : ZMod d), hk, rfl⟩)
    let chain : ∀ m : ℕ, {S : Set ℕ // S.Infinite ∧
        ∃ r : ZMod (m + 1).factorial, ∀ k ∈ S, (e k : ZMod (m + 1).factorial) = r} :=
      Nat.rec ⟨Set.univ, Set.infinite_univ, 0, fun _ _ => Subsingleton.elim (α := ZMod 1) _ _⟩ fun m
        pr =>
          let ex := hdiv pr.1 pr.2.1 _ (Nat.factorial_pos (m + 2))
          ⟨_, ex.choose_spec, ex.choose, fun _ hk => hk.2⟩
    have hsub : ∀ {a b}, a ≤ b → (chain b).1 ⊆ (chain a).1 := fun {a b} hab => by
      induction hab with | refl => exact fun _ h => h | step _ ih => exact fun _ h => ih h.1
    have hpick : ∀ k b : ℕ, ∃ m ∈ (chain k).1, b < m ∧ k ≤ e m := fun k b => by
      rcases ((chain k).2.1.sdiff ((Set.finite_le_nat b).union (hfin_le k))).nonempty with
        ⟨m, hm, hn⟩
      exact ⟨m, hm, by by_contra h; exact hn (Or.inl (show m ≤ b by omega)),
        by by_contra h; exact hn (Or.inr (show e m ≤ k by omega))⟩
    let φ : ℕ → ℕ := Nat.rec ((hpick 0 0).choose)
      fun k pr => Classical.choose (hpick (k + 1) pr)
    have hφm : ∀ k, φ k ∈ (chain k).1 := fun k => by
      cases k with
      | zero => exact ((hpick 0 0).choose_spec).1
      | succ k => exact (Classical.choose_spec (hpick (k + 1) (φ k))).1
    have hφs : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hpick (k + 1) (φ k))).2.1
    have hφg : ∀ k, k ≤ e (φ k) := fun k => by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k => exact (Classical.choose_spec (hpick (k + 1) (φ k))).2.2
    have hmc : ∀ d (hd : 0 < d) {k₁ k₂}, d ≤ k₁ → d ≤ k₂ → (e (φ k₁) : ZMod d) = (e (φ k₂) : ZMod d)
      := fun d hd {k₁ k₂} hk₁ hk₂ => by
      have hdvd : d ∣ (d - 1 + 1).factorial :=
        (show d - 1 + 1 = d by omega).symm ▸ Nat.dvd_factorial hd le_rfl
      rcases (chain (d - 1)).2.2 with ⟨r, hr⟩
      have h12 := (hr _ (hsub (by omega) (hφm k₁))).trans (hr _ (hsub (by omega) (hφm k₂))).symm
      simpa only [map_natCast] using congrArg (ZMod.castHom hdvd (ZMod d)) h12
    let α : ZHat := ⟨fun d _ => (e (φ d) : ZMod d), fun hd₁ hd₂ hdvd => by
      rw [map_natCast]; exact hmc _ hd₁ (Nat.le_of_dvd hd₂ hdvd) le_rfl⟩
    refine ⟨φ, .inf α, hφs, fun M _ _ x => ?_, Or.inr ⟨⟨α, rfl⟩, hφg⟩⟩
    have hd := epP x; have _ : NeZero (elemPeriod x) := ⟨hd.ne'⟩
    rcases ePS x with ⟨I, hper⟩
    refine ⟨max I (elemPeriod x), fun k hk => (opP α x hd hper (by have := hφg k; omega)
      ?_).symm⟩
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    exact hmc _ hd (le_trans (le_max_right _ _) hk) le_rfl
private lemma ex_expSub (e : ℕ → ℕ) : ∃ (φ : ℕ → ℕ) (E : PExp), StrictMono φ ∧ ∀ (M : Type*) [Monoid
  M] [Finite M] (x : M), ∃ K : ℕ, ∀ k ≥ K, x ^ e (φ k) = E.eval x := by
  rcases ex_expSubF e with ⟨φ, E, h1, h2, _⟩; exact ⟨φ, E, h1, h2⟩
private lemma ProfiniteExp.ex_pow {M : Type*} [Monoid M] [Finite M] (E : PExp) (x : M) :
    match E with
    | .fin n => E.eval x = x ^ n
    | .inf _ => ∃ k : ℕ, 2 ≤ k ∧ E.eval x = x ^ k := by
  cases E with
  | fin _ => rfl
  | inf α =>
    have hd := epP x; let I := (ePS x).choose
    refine ⟨(I + 2) * elemPeriod x + (α.res _ hd).val, ?_, opP α x hd ((ePS x).choose_spec)
      ?_ (mAM (I + 2) _ _)⟩ <;>
    exact le_trans (by omega) (le_trans (Nat.le_mul_of_pos_right (I + 2) hd) (Nat.le_add_right _ _))
private def HFc {M : Type*} [Monoid M] (x L : M) : Prop := ∃ u v : M, L = u * x * v
private lemma fmL {M : Type*} [Monoid M] {x L : M} (h : HFc x L) (R : M) :
    HFc x (L * R) := by rcases h with ⟨u, v, rfl⟩; exact ⟨u, v * R, by simp [mul_assoc]⟩
private lemma fmR {M : Type*} [Monoid M] {x R : M} (L : M) (h : HFc x R) :
    HFc x (L * R) := by rcases h with ⟨u, v, rfl⟩; exact ⟨L * u, v, by simp [mul_assoc]⟩
private lemma fac_self {M : Type*} [Monoid M] (x : M) : HFc x x := ⟨1, 1, by simp⟩
private lemma fac_memL {M : Type*} [Monoid M] {ι : Type*} (a : ι → M) {i : ι} {l : List ι} (hi : i ∈
  l) : HFc (a i) (l.map a).prod := by
  rcases List.append_of_mem hi with ⟨l₁, l₂, rfl⟩
  exact ⟨(l₁.map a).prod, (l₂.map a).prod, by simp [mul_assoc]⟩
private lemma fac_pow {M : Type*} [Monoid M] (x : M) {m : ℕ} (hm : 1 ≤ m) : HFc x (x ^ m) :=
  ⟨1, x ^ (m - 1), by rw [one_mul, ← pow_succ', show m - 1 + 1 = m by omega]⟩
private lemma fEx {M : Type*} [Monoid M] [Finite M] {E : PExp} (hE : E ≠ .fin 0) (x : M) :
  HFc x (E.eval x) := by
  cases E with
  | fin n => exact fac_pow x (Nat.pos_of_ne_zero fun h => hE (h ▸ rfl))
  | inf α => rcases ProfiniteExp.ex_pow (.inf α) x with ⟨k, hk, he⟩; exact he ▸ fac_pow x (by omega)
private lemma star_swap_lr {M : Type*} [Monoid M] (hM : SatSt M) {x y L R : M} (hx : HFc x L) (hy
  : HFc y R) : L * (x * y) * R = L * (y * x) * R := by
  rcases hx with ⟨u₁, u₂, rfl⟩; rcases hy with ⟨v₁, v₂, rfl⟩
  calc u₁ * x * u₂ * (x * y) * (v₁ * y * v₂) = u₁ * (x * u₂ * x * y * v₁ * y) * v₂ := by simp
      [mul_assoc]
    _ = _ := by rw [hM.1 x u₂ y v₁]; simp [mul_assoc]
private def HTw {M : Type*} [Monoid M] (x y L : M) : Prop := (∃ p₁ p₂ p₃ : M, L = p₁ * x * p₂ * y
  * p₃) ∨ (∃ p₁ p₂ p₃ : M, L = p₁ * y * p₂ * x * p₃)
private lemma tLR {M : Type*} [Monoid M] {x y A B : M} (hx : HFc x A) (hy : HFc y B) :
  HTw x y (A * B) := by
  rcases hx with ⟨u₁, u₂, rfl⟩; rcases hy with ⟨v₁, v₂, rfl⟩
  exact Or.inl ⟨u₁, u₂ * v₁, v₂, by simp [mul_assoc]⟩
private lemma twS {M : Type*} [Monoid M] {x y L : M} (h : HTw x y L) : HTw y x L :=
  h.symm
private lemma tmL {M : Type*} [Monoid M] {x y R : M} (L : M) (h : HTw x y R) : HTw x y (L
  * R) :=
  h.imp (fun ⟨a, b, c, e⟩ => ⟨L * a, b, c, by simp [e, mul_assoc]⟩)
    (fun ⟨a, b, c, e⟩ => ⟨L * a, b, c, by simp [e, mul_assoc]⟩)
private lemma tmR {M : Type*} [Monoid M] {x y L : M} (h : HTw x y L) (R : M) : HTw x y (L
  * R) :=
  h.imp (fun ⟨a, b, c, e⟩ => ⟨a, b, c * R, by simp [e, mul_assoc]⟩)
    (fun ⟨a, b, c, e⟩ => ⟨a, b, c * R, by simp [e, mul_assoc]⟩)
private lemma two_memL {M : Type*} [Monoid M] {ι : Type*} (a : ι → M) {i j : ι} (hij : i ≠ j) {l :
  List ι} (hi : i ∈ l) (hj : j ∈ l) : HTw (a i) (a j) (l.map a).prod := by
  rcases List.append_of_mem hi with ⟨l₁, l₂, rfl⟩; rcases List.mem_append.mp hj with h1 | h2
  · rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    exact (tLR (fac_memL a h1) (fmL (fac_self _) _)).symm
  · have h3 := (List.mem_cons.mp h2).resolve_left hij.symm
    rw [show ((l₁ ++ i :: l₂).map a).prod = ((l₁.map a).prod * a i) * (l₂.map a).prod by
      simp [mul_assoc]]
    exact tLR (fmR _ (fac_self _)) (fac_memL a h3)
private lemma star_comm_ll {M : Type*} [Monoid M] (hM : SatSt M) {x y L : M} (R : M) (hL : HTw x
  y L) : L * (x * y) * R = L * (y * x) * R := by
  rcases hL with ⟨p₁, p₂, p₃, rfl⟩ | ⟨p₁, p₂, p₃, rfl⟩
  · calc p₁ * x * p₂ * y * p₃ * (x * y) * R = p₁ * (x * p₂ * y * p₃ * x * y) * R := by simp
      [mul_assoc]
      _ = _ := by rw [hM.2 x p₂ y p₃]; simp [mul_assoc]
  · calc p₁ * y * p₂ * x * p₃ * (x * y) * R = p₁ * (y * p₂ * x * p₃ * x * y) * R := by simp
      [mul_assoc]
      _ = _ := by rw [← hM.2 y p₂ x p₃]; simp [mul_assoc]
private lemma star_comm_ll_pow {M : Type*} [Monoid M] (hM : SatSt M) {x y L : M} (R : M) (hL :
  HTw x y L) (a b : ℕ) : L * (x ^ a * y ^ b) * R = L * (y ^ b * x ^ a) * R := by
  have h1 : ∀ k (L' R' : M), HTw x y L' → L' * (x * y ^ k) * R' = L' * (y ^ k * x) * R' := fun k
    => by
      induction k with
      | zero => intro _ _ _; simp
      | succ k ih =>
        intro L' R' h; rw [pow_succ', ← mul_assoc x y,
          show L' * (x * y * y ^ k) * R' = L' * (x * y) * (y ^ k * R') by simp [mul_assoc],
          star_comm_ll hM _ h,
          show L' * (y * x) * (y ^ k * R') = (L' * y) * (x * y ^ k) * R' by simp [mul_assoc],
          ih _ _ (tmR h y)]; simp [mul_assoc]
  induction a generalizing R with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, show L * (x ^ a * x * y ^ b) * R = (L * x ^ a) * (x * y ^ b) * R by
        simp [mul_assoc], h1 b _ _ (tmR hL _),
      show (L * x ^ a) * (y ^ b * x) * R = L * (x ^ a * y ^ b) * (x * R) by simp [mul_assoc],
      ih (x * R)]; simp [mul_assoc]
private lemma star_comm_lr_pow {M : Type*} [Monoid M] (hM : SatSt M) {x y L R : M} (hx : HFc x L)
  (hy : HFc y R) (a b : ℕ) : L * (x ^ a * y ^ b) * R = L * (y ^ b * x ^ a) * R := by
  have h1 : ∀ k (L' R' : M), HFc x L' → HFc y R' → L' * (x * y ^ k) * R' = L' * (y ^ k * x) *
    R' := fun k => by
    induction k with
    | zero => intro _ _ _ _; simp
    | succ k ih =>
      intro L' R' hx' hy'; rw [pow_succ',
        show L' * (x * (y * y ^ k)) * R' = L' * (x * y) * (y ^ k * R') by simp [mul_assoc],
        star_swap_lr hM hx' (fmR _ hy'),
        show L' * (y * x) * (y ^ k * R') = (L' * y) * (x * y ^ k) * R' by simp [mul_assoc],
        ih _ _ (fmL hx' y) hy']; simp [mul_assoc]
  induction a generalizing R with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, show L * (x ^ a * x * y ^ b) * R = (L * x ^ a) * (x * y ^ b) * R by
        simp [mul_assoc], h1 b _ _ (fmL hx _) hy,
      show (L * x ^ a) * (y ^ b * x) * R = L * (x ^ a * y ^ b) * (x * R) by simp [mul_assoc],
      ih (fmR x hy)]; simp [mul_assoc]
private lemma sON {M : Type*} [Monoid M] (hM : SatSt M) {x y L R : M} {b : ℕ} (hx : HFc x L)
  (hy : HFc y R ∨ 2 ≤ b) (a : ℕ) : L * (y ^ b * x ^ a) * R = L * (x ^ a * y ^ b) * R := by
  rcases hy with hyR | hb2
  · exact (star_comm_lr_pow hM hx hyR a b).symm
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    induction a generalizing L R with
    | zero => simp
    | succ a ih =>
      have h1 : L * (y ^ (c + 2) * x) * (x ^ a * R) = L * (x * y ^ (c + 2)) * (x ^ a * R) := by
        calc L * (y ^ (c + 2) * x) * (x ^ a * R)
            = (L * y ^ (c + 1)) * (y * x) * (x ^ a * R) := by simp [pow_succ, mul_assoc]
          _ = (L * y ^ (c + 1)) * (x * y) * (x ^ a * R) := star_comm_ll hM _
                (tLR hx (fac_pow y (by omega))).symm
          _ = L * (y ^ (c + 1) * x ^ 1) * (y * (x ^ a * R)) := by simp [mul_assoc]
          _ = L * (x ^ 1 * y ^ (c + 1)) * (y * (x ^ a * R)) :=
                (star_comm_lr_pow hM hx (fmL (fac_self y) _) 1 (c + 1)).symm
          _ = _ := by simp [pow_succ, mul_assoc]
      calc L * (y ^ (c + 2) * x ^ (a + 1)) * R
          = L * (y ^ (c + 2) * x) * (x ^ a * R) := by simp [pow_succ', mul_assoc]
        _ = (L * x) * (y ^ (c + 2) * x ^ a) * R := by rw [h1]; simp [mul_assoc]
        _ = (L * x) * (x ^ a * y ^ (c + 2)) * R := ih (fmL hx x)
        _ = _ := by simp [pow_succ', mul_assoc]
private def fOc {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (fOc xs).filter fun y => if y ≠ x then true else false
private lemma mFO {α : Type*} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ fOc l ↔ x ∈ l
  | [] => Iff.rfl
  | y :: _ => by
    simp only [fOc, List.mem_cons, List.mem_filter, ite_eq_left_iff, not_not, Bool.false_eq_true,
      imp_false, mFO]
    exact ⟨fun h => h.imp_right And.left, fun h => h.elim Or.inl fun h' => if e : x = y then Or.inl
      e else Or.inr ⟨h', e⟩⟩
private lemma nFO {α : Type*} [DecidableEq α] : ∀ l : List α, (fOc l).Nodup
  | [] => List.nodup_nil
  | _ :: xs => List.nodup_cons.mpr ⟨by simp [List.mem_filter], (nFO xs).filter _⟩
private def eNt {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) (xs : List (Fin n)) (cnt : Fin n →
  ℕ) : M := (xs.map fun i => a i ^ cnt i).prod
private lemma evNat_zflt {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) (p : Fin n → Bool) (xs :
  List (Fin n)) (cnt : Fin n → ℕ) (hz : ∀ i ∈ xs, p i = false → cnt i = 0) : eNt a (xs.filter p)
  cnt = eNt a xs cnt := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]; have hi := ih fun i m => hz i (List.mem_cons_of_mem x m)
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hi]; simp [eNt, hz x List.mem_cons_self hpx]
    · simp only [↓reduceIte, eNt, List.map_cons, List.prod_cons]; exact congrArg _ hi
private lemma st_pullO {M : Type*} [Monoid M] {n : ℕ} (hM : SatSt M) (a : Fin n → M) (L R : M) (c :
  Fin n) (m : ℕ) (xs : List (Fin n)) (cnt : Fin n → ℕ) (hxs : xs.Nodup) (hc : c ∈ xs) (hL : ∀ z ∈
  xs, z ≠ c → HTw (a c) (a z) L) : L * (a c ^ m * eNt a xs cnt) * R = L * eNt a xs (fun i =>
  if i = c then m + cnt c else cnt i) * R := by
  induction xs generalizing L with
  | nil => cases hc
  | cons z zs ih =>
    rcases List.nodup_cons.mp hxs with ⟨hzn, hzs⟩; rcases List.mem_cons.mp hc with rfl | hczs
    · have ht : eNt a zs (fun i => if i = c then m + cnt c else cnt i) =
          eNt a zs cnt :=
        congrArg List.prod (List.map_congr_left fun i hi => by
          dsimp; rw [if_neg fun e : i = c => hzn (e ▸ hi)])
      simp only [eNt, List.map_cons, List.prod_cons, ↓reduceIte] at ht ⊢
      rw [ht, pow_add]; simp [mul_assoc]
    · have hcz : c ≠ z := fun e => hzn (e ▸ hczs)
      simp only [eNt, List.map_cons, List.prod_cons, if_neg hcz.symm]
      calc L * (a c ^ m * (a z ^ cnt z * (zs.map fun i => a i ^ cnt i).prod)) * R
          = (L * a z ^ cnt z) * (a c ^ m * eNt a zs cnt) * R := by
              rw [show L * (a c ^ m * (a z ^ cnt z * (zs.map fun i => a i ^ cnt i).prod)) * R = L *
                (a c ^ m * a z ^ cnt z) * (eNt a zs cnt * R) by
                simp [eNt, mul_assoc],
                star_comm_ll_pow hM _ (hL z List.mem_cons_self hcz.symm) m (cnt z)]
              simp [mul_assoc]
        _ = _ := by
              rw [ih _ hzs hczs fun w hw hwc =>
                tmR (hL w (List.mem_cons_of_mem z hw) hwc) _]
              simp [eNt, mul_assoc]
private lemma st_pushN {M : Type*} [Monoid M] {n : ℕ} (hM : SatSt M) (a : Fin n → M) (L R : M) (c :
  Fin n) (m : ℕ) (xs : List (Fin n)) (cnt : Fin n → ℕ) (hL : ∀ z ∈ xs, HFc (a z) L) (hc : HFc
  (a c) R ∨ 2 ≤ m) : L * (a c ^ m * eNt a xs cnt) * R = L * (eNt a xs cnt * a c ^ m) * R := by
  induction xs generalizing L with
  | nil => simp [eNt]
  | cons z zs ih =>
    simp only [eNt, List.map_cons, List.prod_cons]
    calc L * (a c ^ m * (a z ^ cnt z * eNt a zs cnt)) * R
        = (L * a z ^ cnt z) * (a c ^ m * eNt a zs cnt) * R := by
            rw [show L * (a c ^ m * (a z ^ cnt z * eNt a zs cnt)) * R =
              L * (a c ^ m * a z ^ cnt z) * (eNt a zs cnt * R) by simp [mul_assoc],
              sON hM (hL z List.mem_cons_self) (hc.imp (fmR _) id) (cnt z)]; simp
                [mul_assoc]
      _ = _ := by
            rw [ih _ fun w hw => fmL (hL w (List.mem_cons_of_mem z hw)) _]
            simp [eNt, mul_assoc]
private structure WTp (n : ℕ) where
  simples : List (Fin n)
  simples_nodup : simples.Nodup
  blockOld : Fin (simples.length + 1) → List (Fin n)
  blockNew : Fin (simples.length + 1) → List (Fin n)
  old_nodup : ∀ b, (blockOld b).Nodup
  new_nodup : ∀ b, (blockNew b).Nodup
private instance instFiniteWordTemplate (n : ℕ) : Finite (WTp n) := by
  have hnd : Finite {l : List (Fin n) // l.Nodup} := Finite.of_injective (fun l : {l : List (Fin n)
    // l.Nodup} =>
        (⟨⟨l.1.length, Nat.lt_succ_of_le (l.2.length_le_card.trans_eq (Fintype.card_fin n))⟩, fun i
          => l.1[i.1]⟩ : Σ k : Fin (n + 1), Fin k.1 → Fin n))
      fun a b h => Subtype.ext <| List.ext_getElem (congrArg (fun s => s.1.1) h) fun i h1 _ => by
        rcases a with ⟨la, ha⟩; rcases b with ⟨lb, hb⟩; rcases Sigma.mk.inj h with ⟨h1', h2'⟩
        have hfn : ∀ {k₁ k₂ : Fin (n + 1)} (hk : k₁ = k₂) (f : Fin k₁.1 → Fin n) (g : Fin k₂.1 → Fin
          n), f ≍ g → ∀ j (hj : j < k₁.1), f ⟨j, hj⟩ = g ⟨j, congrArg Fin.val hk ▸ hj⟩ := by
          rintro k _ rfl f g hfg j hj; cases eq_of_heq hfg; rfl
        exact hfn h1' _ _ h2' i h1
  let _ := hnd
  exact Finite.of_injective (fun t : WTp n =>
      (⟨⟨t.simples, t.simples_nodup⟩, fun b => ⟨t.blockOld b, t.old_nodup b⟩, fun b => ⟨t.blockNew
        b, t.new_nodup b⟩⟩ : Σ s : {l : List (Fin n) // l.Nodup}, (Fin (s.1.length + 1) → {l : List
        (Fin n) // l.Nodup}) × (Fin (s.1.length + 1) → {l : List (Fin n) // l.Nodup})))
    fun a b h => by
      cases a; cases b; dsimp at h; have hs := congrArg (fun x => x.1.1) h; subst hs
      rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2) with ⟨h1, h2⟩; congr
      · funext i; exact congrArg Subtype.val (congrFun h1 i)
      · funext i; exact congrArg Subtype.val (congrFun h2 i)
private def nBl {α : Type*} [DecidableEq α] (h x : α) : Bool := if x ≠ h then true else false
private def memBool {α : Type*} [DecidableEq α] (s : List α) (x : α) : Bool := if x ∈ s then true
  else false
private def splSimp {n : ℕ} (w : List (Fin n)) : ∀ hs : List (Fin n), Fin (hs.length + 1) → List
  (Fin n)
  | [], _ => w
  | h :: hs, b => Fin.cases (w.takeWhile (nBl h))
      (fun j => splSimp (w.dropWhile (nBl h)).tail hs j) b
private lemma split_single_occ {n : ℕ} {w : List (Fin n)} {h : Fin n} (hc : w.count h = 1) : w =
  w.takeWhile (nBl h) ++ h :: (w.dropWhile (nBl h)).tail ∧ h ∉ w.takeWhile (nBl h) ∧ h ∉
  (w.dropWhile (nBl h)).tail := by
  induction w with
  | nil => simp at hc
  | cons x xs ih =>
    by_cases hxh : x = h
    · subst hxh; rw [List.count_cons_self] at hc
      simp [nBl, List.count_eq_zero.mp (show xs.count x = 0 by omega)]
    · rw [List.count_cons_of_ne hxh] at hc; rcases ih hc with ⟨he, hb, ha⟩
      simp only [List.takeWhile_cons, List.dropWhile_cons, nBl, if_pos hxh, ↓reduceIte]
      exact ⟨by simpa using congrArg (x :: ·) he, fun hm => (List.mem_cons.mp hm).elim (fun e => hxh
        e.symm) hb, ha⟩
private def jnBlks {n : ℕ} : ∀ hs : List (Fin n), (Fin (hs.length + 1) → List (Fin n)) → List (Fin
  n)
  | [], blk => blk 0
  | h :: hs, blk => blk 0 ++ h :: jnBlks hs (fun j => blk j.succ)
private lemma jn_splS {n : ℕ} : ∀ (hs w : List (Fin n)), hs.Nodup → (∀ h ∈ hs, w.count h = 1) →
  w.filter (memBool hs) = hs → jnBlks hs (splSimp w hs) = w ∧ ∀ (b : Fin (hs.length + 1)) h, h ∈ hs
  → h ∉ splSimp w hs b
  | [], _, _, _, _ => ⟨rfl, fun _ _ h => nomatch h⟩
  | h :: hs, w, hnd, hcnt, hord => by
    rcases List.nodup_cons.mp hnd with ⟨hhn, hnds⟩
    rcases split_single_occ (hcnt h List.mem_cons_self) with ⟨hw, hhb, hha⟩
    set bef := w.takeWhile (nBl h); set aft := (w.dropWhile (nBl h)).tail
    have hbn : ∀ s ∈ hs, s ∉ bef := fun s hs' hsb => by
      cases hfb : bef.filter (memBool (h :: hs)) with
      | nil =>
        have : s ∈ bef.filter (memBool (h :: hs)) := List.mem_filter.mpr ⟨hsb, if_pos
          (List.mem_cons_of_mem h hs')⟩
        rw [hfb] at this; cases this
      | cons z zs =>
        have hzb := (List.mem_filter.mp (hfb ▸ List.mem_cons_self)).1
        rw [hw, List.filter_append, hfb, List.cons_append] at hord
        exact hhb ((List.cons.inj hord).1 ▸ hzb)
    have hfb0 : bef.filter (memBool (h :: hs)) = [] := List.filter_eq_nil_iff.mpr fun x hxb => by
        simp only [memBool, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not, List.mem_cons,
          not_or]
        exact ⟨fun e => hhb (e ▸ hxb), fun hx => hbn x hx hxb⟩
    have hac : ∀ s ∈ hs, aft.count s = 1 := fun s hs' => by
      have hc := hcnt s (List.mem_cons_of_mem h hs')
      rw [hw, List.count_append, List.count_cons_of_ne (fun e : h = s => hhn (e ▸ hs')),
        List.count_eq_zero_of_not_mem (hbn s hs'), zero_add] at hc; exact hc
    have hao : aft.filter (memBool hs) = hs := by
      rw [hw, List.filter_append, hfb0, List.nil_append, List.filter_cons_of_pos (show memBool (h ::
        hs) h = true from if_pos List.mem_cons_self)] at hord
      exact (List.filter_congr fun x hxa => by
        have : x ≠ h := fun e => hha (e ▸ hxa); simp [memBool, this]).trans (List.cons.inj hord).2
    rcases jn_splS hs aft hnds hac hao with ⟨hj, hno⟩
    refine ⟨by change bef ++ h :: jnBlks hs (splSimp aft hs) = w; rw [hj]; exact hw.symm, fun b s
      hsm => ?_⟩
    refine Fin.cases (by simpa [splSimp] using (List.mem_cons.mp hsm).elim (· ▸ hhb) (hbn s)) (fun j
      => (List.mem_cons.mp hsm).elim (fun e hm => hha (hj ▸ e ▸ ?_)) (hno j s)) b
    have hmj : ∀ (ls : List (Fin n)) (bk : Fin (ls.length + 1) → List (Fin n)) k, s ∈ bk k → s ∈
      jnBlks ls bk := fun ls => by
      induction ls with
      | nil => intro bk k hm; rwa [Fin.eq_zero k] at hm
      | cons t ts ih =>
        intro bk k; refine Fin.cases (List.mem_append_left _) (fun r hr => List.mem_append_right _
          (List.mem_cons_of_mem t (ih _ r hr))) k
    exact hmj hs _ j hm
private lemma cJB {n : ℕ} (x : Fin n) : ∀ (hs : List (Fin n)) (blk : Fin (hs.length +
  1) → List (Fin n)), x ∉ hs → (jnBlks hs blk).count x = ∑ b : Fin (hs.length + 1), (blk b).count x
  | [], blk, _ => by simp [jnBlks]
  | h :: hs, blk, hx => by
    have hxh : x ≠ h := fun e => hx (e ▸ List.mem_cons_self)
    rw [jnBlks, List.count_append, List.count_cons_of_ne hxh.symm, cJB x hs _ (fun m =>
      hx (List.mem_cons_of_mem h m)), ← Finset.add_sum_erase (a := (0 : Fin (hs.length + 1 + 1)))
      Finset.univ (fun b => (blk b).count x) (Finset.mem_univ _)]
    congr 1; refine Finset.sum_bij (fun (j : Fin (hs.length + 1)) _ => j.succ) (fun j _ =>
      Finset.mem_erase.mpr ⟨j.succ_ne_zero, Finset.mem_univ _⟩) (fun _ _ _ _ => Fin.succ_inj.mp)
      (fun (k : Fin (hs.length + 1 + 1)) hk => by
        have h0 : k.1 ≠ 0 := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
        exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun _ _ => rfl)
private def eCh {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) : ∀ hs : List (Fin n), (Fin
  (hs.length + 1) → M) → M
  | [], f => f 0
  | h :: hs, f => f 0 * (a h * eCh a hs fun j => f j.succ)
private def eTN {M : Type*} [Monoid M] {n : ℕ} (t : WTp n) (exp : Fin (t.simples.length + 1)
  → Fin n → ℕ) (a : Fin n → M) : M := eCh a t.simples fun b =>
    eNt a (t.blockOld b) (exp b) * eNt a (t.blockNew b) (exp b)
private noncomputable def ePw {M : Type*} [Monoid M] [Finite M] {n : ℕ} (a : Fin n → M) (xs : List
  (Fin n)) (exp : Fin n → PExp) : M := (xs.map fun i => (exp i).eval (a i)).prod
private noncomputable def evTmpl {M : Type*} [Monoid M] [Finite M] {n : ℕ} (t : WTp n) (exp : Fin
  (t.simples.length + 1) → Fin n → PExp) (a : Fin n → M) : M := eCh a t.simples fun b =>
    ePw a (t.blockOld b) (exp b) * ePw a (t.blockNew b) (exp b)
private def prefB {n : ℕ} : ∀ hs : List (Fin n), (Fin (hs.length + 1) → List (Fin n)) → Fin
  (hs.length + 1) → List (Fin n)
  | [], _, _ => []
  | h :: hs, blk, b => Fin.cases [] (fun j => blk 0 ++ h :: prefB hs (fun k => blk k.succ) j) b
private def suffB {n : ℕ} : ∀ hs : List (Fin n), (Fin (hs.length + 1) → List (Fin n)) → Fin
  (hs.length + 1) → List (Fin n)
  | [], _, _ => []
  | h :: hs, blk, b =>
    Fin.cases (h :: jnBlks hs fun k => blk k.succ) (fun j => suffB hs (fun k => blk k.succ) j) b
private lemma prefix_blk_suffix_eq {n : ℕ} : ∀ (hs : List (Fin n)) (blk : Fin (hs.length + 1) → List
  (Fin n)) b, prefB hs blk b ++ blk b ++ suffB hs blk b = jnBlks hs blk
  | [], blk, b => by rw [Fin.eq_zero b]; simp [prefB, suffB, jnBlks]
  | h :: hs, blk, b => Fin.cases (by simp [prefB, suffB, jnBlks])
      (fun j => by
        simpa [prefB, suffB, jnBlks, List.append_assoc] using congrArg (fun r => blk 0 ++ h :: r)
          (prefix_blk_suffix_eq hs (fun k => blk k.succ) j)) b
private lemma mem_prefB {n : ℕ} : ∀ (hs : List (Fin n)) (blk : Fin (hs.length + 1) → List (Fin n)) b
  x, x ∉ hs → (x ∈ prefB hs blk b ↔ ∃ i < b, x ∈ blk i)
  | [], _, b, _, _ => by rw [Fin.eq_zero b]; simp [prefB]
  | h :: hs, blk, b, x, hx => Fin.cases (by simp [prefB]) (fun j => by
      have hxh : x ≠ h := fun e => hx (e ▸ List.mem_cons_self)
      simp only [prefB, Fin.cases_succ, List.mem_append, List.mem_cons, hxh, false_or, mem_prefB hs
        _ j x (fun m => hx (List.mem_cons_of_mem h m))]
      exact ⟨fun h => h.elim (⟨0, j.succ_pos, ·⟩) fun ⟨i, hl, hm⟩ =>
          ⟨i.succ, Fin.succ_lt_succ_iff.mpr hl, hm⟩,
        fun ⟨i, hl, hm⟩ => Fin.cases (fun _ => Or.inl) (fun k hk hk' => Or.inr ⟨k,
          Fin.succ_lt_succ_iff.mp hk, hk'⟩) i hl hm⟩) b
private lemma pr_jnCh {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) : ∀ (hs : List (Fin n)) (blk :
  Fin (hs.length + 1) → List (Fin n)) (f : Fin (hs.length + 1) → M) (pref : List (Fin n)) (R : M),
  (∀ b S, (∀ x ∈ suffB hs blk b, HFc (a x) S) → ((pref ++ prefB hs blk b).map a).prod * ((blk
  b).map a).prod * S = ((pref ++ prefB hs blk b).map a).prod * f b * S) → (∀ b x, x ∈ blk b → HFc
  (a x) (f b)) → (pref.map a).prod * ((jnBlks hs blk).map a).prod * R = (pref.map a).prod * eCh a
  hs f * R
  | [], blk, f, pref, R, hstep, _ => by
    simpa [jnBlks, eCh, prefB] using
      hstep 0 R fun _ h => nomatch h
  | h :: hs, blk, f, pref, R, hstep, hfac => by
    have ht := pr_jnCh a hs (fun k => blk k.succ) (fun k => f k.succ) (pref ++ blk 0 ++ [h]) R
      (fun j S hS => by simpa [prefB, List.append_assoc] using hstep j.succ S hS)
      (fun j => hfac j.succ)
    have hfc : ∀ (ts : List (Fin n)) (bl : Fin (ts.length + 1) → List (Fin n)) (g : Fin (ts.length +
      1) → M), (∀ k x, x ∈ bl k → HFc (a x) (g k)) → ∀ x ∈ jnBlks ts bl, HFc (a x) (eCh a ts
      g) := fun ts => by
      induction ts with
      | nil => exact fun _ _ hg x hx => hg 0 x hx
      | cons t ts ih =>
        intro bl g hg x hx; rcases List.mem_append.mp hx with h0 | hr
        · exact fmL (hg 0 x h0) _
        · exact fmR _ <| (List.mem_cons.mp hr).elim (fun e => e ▸ fmL (fac_self _) _) (fun
          hm => fmR _ (ih _ _ (fun k => hg k.succ) x hm))
    have h0 := hstep 0 (a h * eCh a hs (fun k => f k.succ) * R) fun x hx =>
      fmL ((List.mem_cons.mp hx).elim (fun e => e ▸ fmL (fac_self _) _) (fun hm =>
        fmR _ (hfc hs _ _ (fun k => hfac k.succ) x hm))) R
    simp only [prefB, Fin.cases_zero, List.append_nil] at h0
    calc (pref.map a).prod * ((jnBlks (h :: hs) blk).map a).prod * R
        = ((pref ++ blk 0 ++ [h]).map a).prod * ((jnBlks hs fun k => blk k.succ).map a).prod * R :=
          by simp [jnBlks, mul_assoc]
      _ = (pref.map a).prod * ((blk 0).map a).prod *
            (a h * eCh a hs (fun k => f k.succ) * R) := by rw [ht]; simp [mul_assoc]
      _ = _ := by rw [h0]; simp [eCh, mul_assoc]
private def wTp {n : ℕ} (w : List (Fin n)) : Σ t : WTp n, Fin (t.simples.length + 1) → Fin n →
  ℕ :=
  let hs := fOc (w.filter fun x => if w.count x = 1 then true else false)
  let blk := splSimp w hs
  ⟨{ simples :=
                      hs
     simples_nodup := nFO _
     blockOld := fun b => (List.finRange n).filter fun x =>
       if x ∈ prefB hs blk b ∧ x ∉ hs then true else false
     blockNew := fun b => (fOc (blk b)).filter fun x =>
       if x ∉ prefB hs blk b then true else false
     old_nodup := fun _ => (List.nodup_finRange n).filter _
     new_nodup := fun b => (nFO (blk b)).filter _ },
   fun b i => (blk b).count i⟩
private lemma wdTmpl_sp {n : ℕ} (w : List (Fin n)) :
    let r := wTp w
    (∀ i, i ∈ r.1.simples ↔ w.count i = 1) ∧
    (∀ b i, i ∈ r.1.simples → r.2 b i = 0) ∧
    (∀ b i, i ∉ r.1.blockOld b → i ∉ r.1.blockNew b → r.2 b i = 0) ∧
    (∀ b i, i ∈ r.1.blockOld b ↔ ∃ b' < b, i ∈ r.1.blockNew b') ∧
    (∀ b i, i ∈ r.1.blockNew b → 1 ≤ r.2 b i ∧ ∀ b' < b, r.2 b' i = 0) ∧
    (∀ i, 0 < ∑ b, r.2 b i → 2 ≤ ∑ b, r.2 b i) ∧
    (∀ (M : Type*) [Monoid M], SatSt M → ∀ a : Fin n → M, (w.map a).prod = eTN r.1 r.2 a) := by
  let r := wTp w; set t := r.1; set exp := r.2; let hs := t.simples; let blk := splSimp w hs
  have hms : ∀ i, i ∈ hs ↔ w.count i = 1 := fun i => by
    simp only [hs, t, r, wTp, mFO, List.mem_filter, ite_eq_left_iff, Bool.false_eq_true,
      imp_false, not_not]
    exact ⟨And.right, fun h => ⟨List.count_pos_iff.mp (by omega), h⟩⟩
  have hord : w.filter (memBool hs) = hs := by
    have hf : w.filter (memBool hs) = w.filter (fun x => if w.count x = 1 then true else false) :=
      List.filter_congr fun x _ => by simp [memBool, hms x]
    have hndf : (w.filter fun x => if w.count x = 1 then true else false).Nodup :=
      List.nodup_iff_count_le_one.mpr fun x => by
        by_cases hx : w.count x = 1
        · have hle : ∀ l : List (Fin n), (l.filter fun y => if w.count y = 1 then true else
            false).count x ≤ l.count x := by
            intro l; induction l with
            | nil => simp
            | cons y ys ih =>
              rw [List.filter_cons]; by_cases hy1 : w.count y = 1
              · simp only [if_pos hy1, ↓reduceIte]; by_cases e : y = x
                · subst e; simp only [List.count_cons_self]; exact Nat.succ_le_succ ih
                · rwa [List.count_cons_of_ne e, List.count_cons_of_ne e]
              · simp only [if_neg hy1, Bool.false_eq_true, ↓reduceIte]
                rw [List.count_cons]; exact ih.trans (Nat.le_add_right _ _)
          exact (hle w).trans (le_of_eq hx)
        · rw [List.count_eq_zero.mpr fun m => by
            have := (List.mem_filter.mp m).2; simp [hx] at this]; exact Nat.zero_le 1
    have hid : ∀ l : List (Fin n), l.Nodup → fOc l = l := fun l hl => by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rcases List.nodup_cons.mp hl with ⟨hx, hxs⟩; simp only [fOc, ih hxs]
        exact congrArg (x :: ·) (List.filter_eq_self.mpr fun y hy => if_pos fun e : y = x => hx (e ▸
            hy))
    exact hf.trans (hid _ hndf).symm
  rcases jn_splS hs w t.simples_nodup (fun h hh => (hms h).mp hh) hord with
    ⟨hjoin, hno⟩
  have h1 : ∀ b i, i ∈ hs → exp b i = 0 := fun b i hi => List.count_eq_zero_of_not_mem (hno b i hi)
  have h2 : ∀ b i, i ∉ t.blockOld b → i ∉ t.blockNew b → exp b i = 0 := fun b i ho hnw =>
    List.count_eq_zero_of_not_mem fun hm =>
      if hp : i ∈ prefB hs blk b then ho (List.mem_filter.mpr ⟨List.mem_finRange i, if_pos ⟨hp, fun
        s => hno b i s hm⟩⟩)
      else hnw (List.mem_filter.mpr ⟨mFO.mpr hm, if_pos hp⟩)
  have h3 : ∀ b i, i ∈ t.blockOld b ↔ ∃ b' < b, i ∈ t.blockNew b' := fun b i => by
    change i ∈ (List.finRange n).filter (fun x =>
        if x ∈ prefB hs blk b ∧ x ∉ hs then true else false) ↔
      ∃ b' < b, i ∈ (fOc (blk b')).filter (fun x => if x ∉ prefB hs blk b' then true else false)
    simp only [List.mem_filter, List.mem_finRange, true_and, ite_eq_left_iff, Bool.false_eq_true,
      imp_false, not_not, mFO]
    refine ⟨fun ⟨hp, hns⟩ => ?_, fun ⟨b', hlt, hm, _⟩ =>
      ⟨(mem_prefB hs blk b i fun s => hno b' i s hm).mpr ⟨b', hlt, hm⟩, fun s => hno b' i s hm⟩⟩
    have hex : ∃ k : ℕ, ∃ hk : k < b.1, i ∈ blk ⟨k, lt_trans hk b.2⟩ := by
      rcases (mem_prefB hs blk b i hns).mp hp with ⟨b', hl, hm⟩; exact ⟨b'.1, hl, hm⟩
    classical
    let k := Nat.find hex; rcases Nat.find_spec hex with ⟨hk, hmk⟩
    exact ⟨⟨k, lt_trans hk b.2⟩, hk, hmk, fun hp' => by
      rcases (mem_prefB hs blk _ i hns).mp hp' with ⟨b'', hl, hm⟩
      exact Nat.find_min hex hl ⟨lt_trans hl hk, hm⟩⟩
  have h4 : ∀ b i, i ∈ t.blockNew b → 1 ≤ exp b i ∧ ∀ b' < b, exp b' i = 0 := fun b i hnw => by
    rcases List.mem_filter.mp hnw with ⟨hm1, hm2⟩; have hm := mFO.mp hm1
    have hnp : i ∉ prefB hs blk b := by split_ifs at hm2 with h; exact h
    exact ⟨List.count_pos_iff.mpr hm, fun b' hl => List.count_eq_zero_of_not_mem fun hm' =>
      hnp ((mem_prefB hs blk b i fun s => hno b i s hm).mpr ⟨b', hl, hm'⟩)⟩
  have h6 : ∀ i, 0 < ∑ b, exp b i → 2 ≤ ∑ b, exp b i := fun i hp => by
    by_cases hi : w.count i = 1
    · simp [h1 _ i ((hms i).mpr hi)] at hp
    · have : ∑ b, exp b i = w.count i :=
        (cJB i hs blk (mt (hms i).mp hi)).symm.trans (congrArg (List.count i) hjoin)
      omega
  refine ⟨hms, h1, h2, h3, h4, h6, fun M _ hM a => ?_⟩
  have hnorm : ∀ (pref B : List (Fin n)) (S : M), (∀ x ∈ B, x ∉ pref → HFc (a x) S ∨ 2 ≤ B.count
    x) → (pref.map a).prod * (B.map a).prod * S = (pref.map a).prod * (eNt a ((List.finRange
    n).filter (memBool pref)) B.count * eNt a ((fOc B).filter fun x => if x ∉ pref then true
    else false) B.count) *
          S := fun pref B S => by
    induction B generalizing pref with
    | nil =>
      have h0 : ∀ xs, eNt a xs (fun _ => 0) = 1 := fun xs => by
        induction xs with | nil => rfl | cons _ _ _ => simp [eNt]
      intro _; simp [fOc, List.count_nil, h0]
    | cons c Bs ih =>
      intro hcond; let oA := (List.finRange n).filter (memBool pref)
      let oA' := (List.finRange n).filter (memBool (pref ++ [c]))
      let nA := (fOc (c :: Bs)).filter fun x => if x ∉ pref then true else false
      let nA' := (fOc Bs).filter fun x => if x ∉ pref ++ [c] then true else false
      have hst : (pref.map a).prod * ((c :: Bs).map a).prod * S = ((pref.map a).prod * a c) * (eNt
        a oA' Bs.count * eNt a nA' Bs.count) * S := by
        simpa [oA', nA', mul_assoc] using ih (pref ++ [c]) fun x hx hxn => by
          have hxc : x ≠ c := fun e => hxn (by simp [e])
          simpa [List.count_cons_of_ne hxc.symm] using hcond x (List.mem_cons_of_mem c hx) fun hp =>
            hxn (List.mem_append_left _ hp)
      rw [hst]
      have hcu : (fun i => if i = c then 1 + Bs.count c else Bs.count i) = (c :: Bs).count := funext
        fun i => by
          by_cases e : i = c
          · subst e; simp [add_comm]
          · simp [e, List.count_cons_of_ne (Ne.symm e)]
      have hcin : c ∈ oA' := List.mem_filter.mpr ⟨List.mem_finRange c, if_pos (by simp)⟩
      have hnd' : oA'.Nodup := (List.nodup_finRange n).filter _
      have hmem_p : ∀ {l z}, z ∈ (List.finRange n).filter (memBool l) → z ∈ l := fun hz => by
        have h := (List.mem_filter.mp hz).2; dsimp [memBool] at h; split_ifs at h with m; exact m
      have hcnt_ne : ∀ xs, c ∉ xs → eNt a xs Bs.count = eNt a xs (c :: Bs).count := fun xs hnc
        => congrArg List.prod (List.map_congr_left fun i hi => by
          dsimp; rw [List.count_cons_of_ne fun e : c = i => hnc (e ▸ hi)])
      by_cases hcp : c ∈ pref
      · have hoe : oA' = oA := List.filter_congr fun x _ => by
          simp only [memBool, List.mem_append, List.mem_singleton]
          by_cases e : x = c; · subst e; simp [hcp]
          · simp [e]
        have hne : nA' = nA := by
          simp only [nA, nA', fOc, List.filter_cons, if_neg (not_not.mpr hcp),
            List.filter_filter]
          exact List.filter_congr fun x _ => by by_cases e : x = c <;> simp [e, hcp]
        have hp := st_pullO hM a (pref.map a).prod (eNt a nA' Bs.count * S) c 1 oA' Bs.count hnd'
          hcin fun z hz hzc =>
            two_memL a hzc.symm hcp (hmem_p (show z ∈ oA from hoe ▸ hz))
        have hcn : c ∉ nA := fun h => by have := (List.mem_filter.mp h).2; simp [hcp] at this
        rw [hcu, pow_one, hoe, hne, hcnt_ne nA hcn] at hp
        rw [hoe, hne, hcnt_ne nA hcn]; simpa only [mul_assoc] using hp
      · have hne : nA = c :: nA' := by
          simp only [nA, nA', fOc, List.filter_cons, if_pos hcp, List.filter_filter]
          exact congrArg (c :: ·) (List.filter_congr fun x _ => by by_cases e : x = c <;> simp [e])
        have hos : oA = oA'.filter (nBl c) := by
          simp only [oA, oA', List.filter_filter]
          exact List.filter_congr fun x _ => by by_cases e : x = c <;> simp [memBool, nBl, e,
              hcp]
        have hco : c ∉ oA := fun h => hcp (hmem_p h)
        have hcn' : c ∉ nA' := fun h => by have := (List.mem_filter.mp h).2; simp at this
        have hz : eNt a oA Bs.count = eNt a oA' (fun i => if i = c then 0 else Bs.count i) :=
          (congrArg List.prod (List.map_congr_left fun i hi => by
            dsimp; rw [if_neg fun e : i = c => hco (e ▸ hi)])).trans
            (hos ▸ evNat_zflt a (nBl c) oA' _ fun i _ hf => by
              by_cases e : i = c; · simp [e]
              · simp [nBl, e] at hf)
        have hpc := (st_pullO hM a ((pref.map a).prod * a c) (eNt a nA' Bs.count * S) c (Bs.count
          c) oA' (fun i => if i = c then 0 else Bs.count i) hnd' hcin fun z hz hzc =>
            (tLR (fac_memL a ((List.mem_append.mp (hmem_p hz)).resolve_right fun h => hzc
              (List.mem_singleton.mp h))) (fac_self (a c))).symm).symm
        have hfu : eNt a oA' (fun i => if i = c then Bs.count c + (if i = c then 0 else Bs.count
          c) else if i = c then 0 else Bs.count i) = eNt a oA' Bs.count :=
          congrArg List.prod (List.map_congr_left fun i _ => by by_cases e : i = c <;> simp [e])
        simp only [ite_true, add_zero] at hfu hpc
        rw [show (fun i => if i = c then Bs.count c else if i = c then 0 else Bs.count i) =
          Bs.count from funext fun i => by by_cases e : i = c <;> simp [e], ← hz] at hpc
        have hps := st_pushN hM a (pref.map a).prod (eNt a nA' Bs.count * S) c ((c :: Bs).count c)
          oA Bs.count (fun z hz => fac_memL a (hmem_p hz)) ((hcond c List.mem_cons_self hcp).imp
          (fmR _) id)
        have hcc : a c * a c ^ Bs.count c = a c ^ (c :: Bs).count c := by
          rw [List.count_cons_self, pow_succ']
        calc ((pref.map a).prod * a c) * (eNt a oA' Bs.count * eNt a nA' Bs.count) * S
            = (pref.map a).prod * (a c ^ (c :: Bs).count c * eNt a oA Bs.count) * (eNt a nA'
              Bs.count * S) := by simpa only [← hcc, mul_assoc] using hpc
          _ = _ := by
                rw [hps, hcnt_ne oA hco, hcnt_ne nA' hcn']
                change _ = (pref.map a).prod * (eNt a oA _ * eNt a nA _) * S
                rw [hne]; simp [eNt, mul_assoc]
  have hm := pr_jnCh a hs blk (fun b => eNt a (t.blockOld b) (exp b) * eNt a (t.blockNew b) (exp
    b)) [] 1 (fun b S hS => by
      rw [List.nil_append]
      have ho : eNt a (t.blockOld b) (blk b).count = eNt a ((List.finRange n).filter (memBool
        (prefB hs blk b))) (blk b).count := by
        have hf : t.blockOld b = ((List.finRange n).filter (memBool (prefB hs blk b))).filter (fun x
          => if x ∉ hs then true else false) := by
          change (List.finRange n).filter (fun x => if x ∈ prefB hs blk b ∧ x ∉ hs then true else
            false) = _; rw [List.filter_filter]
          refine List.filter_congr fun x _ => ?_
          by_cases p : x ∈ prefB hs blk b <;> by_cases sx : x ∈ hs <;>
            simp [memBool, p, sx]
        exact hf ▸ evNat_zflt a _ _ _ fun i _ hf' =>
          List.count_eq_zero_of_not_mem fun hi => by
            by_cases hs' : i ∈ hs; · exact hno b i hs' hi
            · rw [if_pos hs'] at hf'; cases hf'
      rw [show exp b = (blk b).count from rfl, ho]
      refine hnorm (prefB hs blk b) (blk b) S fun x hx hxp => ?_
      have hd := (prefix_blk_suffix_eq hs blk b).trans hjoin; have hw2 : 2 ≤ w.count x := by
        have : w.count x ≠ 1 := fun e => hno b x ((hms x).mpr e) hx
        have : 0 < w.count x := List.count_pos_iff.mpr (hd ▸ by simp [hx]); omega
      rw [← hd, List.count_append, List.count_append, List.count_eq_zero_of_not_mem hxp, zero_add]
        at hw2
      exact if hxs : x ∈ suffB hs blk b then Or.inl (hS x hxs) else Or.inr (by rwa
        [List.count_eq_zero_of_not_mem hxs, add_zero] at hw2))
    (fun b x hx => by
      have hpin : ∀ xs, x ∈ xs → HFc (a x) (eNt a xs (exp b)) := fun xs hm => by
        rcases List.append_of_mem hm with ⟨l₁, l₂, rfl⟩
        simp only [eNt, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        exact fmR _ (fmL (fac_pow _ (List.count_pos_iff.mpr hx)) _)
      exact if hxp : x ∈ prefB hs blk b then fmL (hpin _ (List.mem_filter.mpr
        ⟨List.mem_finRange x, if_pos ⟨hxp, fun s => hno b x s hx⟩⟩)) _
      else fmR _ (hpin _ (List.mem_filter.mpr ⟨mFO.mpr hx, if_pos hxp⟩)))
  rw [hjoin] at hm; simpa [eTN] using hm
private structure PNF (n : ℕ) where
  tmpl : WTp n
  exp : Fin (tmpl.simples.length + 1) → Fin n → PExp
  exp_simple : ∀ b i, i ∈ tmpl.simples → exp b i = .fin 0
  exp_outside : ∀ b i, i ∉ tmpl.blockOld b → i ∉ tmpl.blockNew b → exp b i = .fin 0
  old_iff : ∀ b i, i ∈ tmpl.blockOld b ↔ ∃ b' < b, i ∈ tmpl.blockNew b'
  new_first : ∀ b i, i ∈ tmpl.blockNew b → exp b i ≠ .fin 0 ∧ ∀ b' < b, exp b' i = .fin 0
  rep_ge_two : ∀ b i, i ∈ tmpl.blockNew b → (∃ b' α, exp b' i = .inf α) ∨
      2 ≤ ∑ b', match exp b' i with | .fin m => m | .inf _ => 0
private lemma op_toNF {n : ℕ} (u : ImplicitOp n) : ∃ nf : PNF n, ∀ (M : Type) [Monoid M] [Finite
  M], SatSt M → ∀ a : Fin n → M, u.eval M a = evTmpl nf.tmpl nf.exp a := by
  classical
  rcases u.ex_wseq with ⟨w, hw⟩
  have hexT : ∃ t : WTp n, Set.Infinite {k | (wTp (w k)).1 = t} := by
    by_contra hno; exact Set.infinite_univ ((Set.finite_iUnion fun t : WTp n =>
      Set.not_infinite.mp fun ht => hno ⟨t, ht⟩).subset fun k _ => Set.mem_iUnion.mpr ⟨_, rfl⟩)
  rcases hexT with ⟨t, hti⟩; rcases ex_stMono hti with ⟨ψ₀, hψ₀, hψm⟩
  let Idx := Fin (t.simples.length + 1) × Fin n
  let raw : ℕ → Idx → ℕ := fun k p =>
    (wTp (w (ψ₀ k))).2 (p.1.cast (by rw [hψm k])) p.2
  have hsim : ∀ L : List Idx, ∃ (φ : ℕ → ℕ) (E : Idx → PExp), StrictMono φ ∧ ∀ p ∈ L, (∀ (M : Type)
    [Monoid M] [Finite M] (x : M), ∃ K, ∀ k ≥ K, x ^ raw (φ k) p = (E p).eval x) ∧ ((∃ m, E p = .fin
    m ∧ ∀ k, raw (φ k) p = m) ∨ ((∃ α, E p = .inf α) ∧ ∀ k, k ≤ raw (φ k) p)) := fun L => by
    induction L with
    | nil => exact ⟨id, fun _ => .fin 0, strictMono_id, fun _ h => nomatch h⟩
    | cons p ps ih =>
      rcases ih with ⟨φ₁, E₁, hφ₁, hps⟩
      rcases ex_expSubF (fun k => raw (φ₁ k) p) with ⟨φ₂, Ep, hφ₂, h1, h2⟩
      refine ⟨φ₁ ∘ φ₂, fun q => if q = p then Ep else E₁ q, hφ₁.comp hφ₂, fun q hq => ?_⟩
      by_cases e : q = p
      · subst e; simp only [↓reduceIte]; exact ⟨fun M _ _ x => h1 M x, h2⟩
      · simp only [if_neg e]; rcases hps q ((List.mem_cons.mp hq).resolve_left e) with ⟨c1, c2⟩
        exact ⟨fun M _ _ x => let ⟨K, hK⟩ := c1 M x
            ⟨K, fun k hk => hK _ (le_trans hk (hφ₂.id_le k))⟩,
          c2.imp (fun ⟨m, hm, hc⟩ => ⟨m, hm, fun k => hc (φ₂ k)⟩) fun ⟨hi, hg⟩ => ⟨hi, fun k =>
            le_trans (hφ₂.id_le k) (hg (φ₂ k))⟩⟩
  rcases hsim (Finset.univ : Finset Idx).toList with ⟨φ, E, hφ, hE⟩
  have hEp := fun b i => hE (b, i) (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hz0 : ∀ b i, (∀ k, raw (φ k) (b, i) = 0) → E (b, i) = .fin 0 := fun b i hz => by
    rcases (hEp b i).2 with ⟨m, hm, hc⟩ | ⟨_, hg⟩
    · exact ((hc 0).symm.trans (hz 0)) ▸ hm
    · have := hg 1; rw [hz 1] at this; omega
  have hsk : ∀ k, (∀ b i, i ∈ t.simples → raw (φ k) (b, i) = 0) ∧ (∀ b i, i ∉ t.blockOld b → i ∉
    t.blockNew b → raw (φ k) (b, i) = 0) ∧ (∀ b i, i ∈ t.blockOld b ↔ ∃ b' < b, i ∈ t.blockNew b') ∧
    (∀ b i, i ∈ t.blockNew b → 1 ≤ raw (φ k) (b, i) ∧ ∀ b' < b, raw (φ k) (b', i) = 0) ∧ (∀ i, 0 < ∑
    b, raw (φ k) (b, i) → 2 ≤ ∑ b, raw (φ k) (b, i)) ∧ (∀ (M : Type) [Monoid M], SatSt M → ∀ a : Fin
    n → M, ((w (ψ₀ (φ k))).map a).prod = eTN t (fun b i => raw (φ k) (b, i)) a) := fun k => by
      have hgen : ∀ (r : Σ t' : WTp n, Fin (t'.simples.length + 1) → Fin n → ℕ) (he : r.1 = t),
        ((∀ i, i ∈ r.1.simples ↔ (w (ψ₀ (φ k))).count i = 1) ∧ (∀ b i, i ∈ r.1.simples → r.2 b i =
        0) ∧ (∀ b i, i ∉ r.1.blockOld b → i ∉ r.1.blockNew b → r.2 b i = 0) ∧ (∀ b i, i ∈
        r.1.blockOld b ↔ ∃ b' < b, i ∈ r.1.blockNew b') ∧ (∀ b i, i ∈ r.1.blockNew b → 1 ≤ r.2 b i ∧
        ∀ b' < b, r.2 b' i = 0) ∧ (∀ i, 0 < ∑ b, r.2 b i → 2 ≤ ∑ b, r.2 b i) ∧ (∀ (M : Type) [Monoid
        M], SatSt M → ∀ a : Fin n → M, ((w (ψ₀ (φ k))).map a).prod = eTN r.1 r.2 a)) → (∀ (b :
        Fin (t.simples.length + 1)) i, i ∈ t.simples → r.2 (b.cast (by rw [he])) i = 0) ∧ (∀ (b :
        Fin (t.simples.length + 1)) i, i ∉ t.blockOld b → i ∉ t.blockNew b → r.2 (b.cast (by rw
        [he])) i = 0) ∧ (∀ b i, i ∈ t.blockOld b ↔ ∃ b' < b, i ∈ t.blockNew b') ∧ (∀ (b : Fin
        (t.simples.length + 1)) i, i ∈ t.blockNew b → 1 ≤ r.2 (b.cast (by rw [he])) i ∧ ∀ (b' : Fin
        (t.simples.length + 1)), b' < b → r.2 (b'.cast (by rw [he])) i = 0) ∧ (∀ i, 0 < ∑ b : Fin
        (t.simples.length + 1), r.2 (b.cast (by rw [he])) i → 2 ≤ ∑ b : Fin (t.simples.length + 1),
        r.2 (b.cast (by rw [he])) i) ∧ (∀ (M : Type) [Monoid M], SatSt M → ∀ a : Fin n → M, ((w (ψ₀
        (φ k))).map a).prod = eTN t (fun b i => r.2 (b.cast (by rw [he])) i) a) := by
        rintro ⟨t', ex'⟩ rfl h; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun M
          _ => h.2.2.2.2.2.2 M⟩
      exact hgen _ (hψm (φ k)) (wdTmpl_sp (w (ψ₀ (φ k))))
  refine ⟨⟨t, fun b i => E (b, i), fun b i h => hz0 b i fun k => (hsk k).1 b i h, fun b i ho hn =>
    hz0 b i fun k => (hsk k).2.1 b i ho hn, (hsk 0).2.2.1, fun b i hn => And.intro (fun h0 => (hEp b
    i).2.elim (fun ⟨_, hm, hc⟩ => absurd (ProfiniteExp.fin.inj (hm.symm.trans h0) ▸ hc 0 ▸ ((hsk
    0).2.2.2.1 b i hn).1) (by omega)) (fun ⟨⟨_, hα⟩, _⟩ => ProfiniteExp.noConfusion (hα.symm.trans
    h0))) (fun b' hl => hz0 b' i fun k => ((hsk k).2.2.2.1 b i hn).2 b' hl), fun b i hn => if hi : ∃
    b' α, E (b', i) = .inf α then Or.inl hi else Or.inr <| by
      have heq : (∑ b', match E (b', i) with | .fin m => m | .inf _ => 0) =
          ∑ b', raw (φ 0) (b', i) := Finset.sum_congr rfl fun b' _ => by
        rcases (hEp b' i).2 with ⟨m, hm, hc⟩ | ⟨⟨α, hα⟩, _⟩
        · rw [hm]; exact (hc 0).symm
        · exact (hi ⟨b', α, hα⟩).elim
      rw [heq]; exact (hsk 0).2.2.2.2.1 i <| lt_of_lt_of_le ((hsk 0).2.2.2.1 b i hn).1
        (Finset.single_le_sum (f := fun b' => raw (φ 0) (b', i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))⟩,
    fun M _ _ hM a => ?_⟩
  rcases hw M a with ⟨Kw, hKw⟩
  let fK := fun p : Idx => Classical.choose ((hEp p.1 p.2).1 M (a p.2))
  let K := max Kw (Finset.univ.sup fK)
  rw [← hKw _ (le_trans (le_max_left _ _) ((hψ₀.comp hφ).id_le K))]; dsimp only [Function.comp]; rw
      [(hsk K).2.2.2.2.2 M hM a]
  have hpt : ∀ b i, a i ^ raw (φ K) (b, i) = (E (b, i)).eval (a i) := fun b i =>
    Classical.choose_spec ((hEp b i).1 M (a i)) K (le_trans (Finset.le_sup (f := fK)
      (Finset.mem_univ (b, i))) (le_max_right _ _))
  have hcc : ∀ (hs : List (Fin n)) (f g : Fin (hs.length + 1) → M), (∀ b, f b = g b) → eCh a hs f =
    eCh a hs g := fun hs => by
    induction hs with
    | nil => exact fun _ _ h => h 0
    | cons _ _ ih => exact fun _ _ h => by simp [eCh, h 0, ih _ _ fun j => h j.succ]
  exact hcc t.simples _ _ fun b => congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun i
    _ => hpt b i)) (congrArg List.prod (List.map_congr_left fun i _ => hpt b i))
private lemma star_comm_ll_prof {M : Type*} [Monoid M] [Finite M] (hM : SatSt M) {x y L : M} (R : M)
  (hL : HTw x y L) (Ex Ey : PExp) : L * (Ex.eval x * Ey.eval y) * R = L * (Ey.eval y * Ex.eval x)
  * R := by
  have hp : ∀ (E : PExp) (z : M), ∃ k, E.eval z = z ^ k := fun E z => by
    cases E with
    | fin m => exact ⟨m, rfl⟩
    | inf α => rcases ProfiniteExp.ex_pow (.inf α) z with ⟨k, _, h⟩; exact ⟨k, h⟩
  rcases hp Ex x with ⟨a, ha⟩; rcases hp Ey y with ⟨b, hb⟩
  rw [ha, hb]; exact star_comm_ll_pow hM R hL a b
private lemma st_lrP {M : Type*} [Monoid M] [Finite M] (hM : SatSt M) {x y L R : M} (hx : HFc x
  L) (hy : HFc y R) (Ex Ey : PExp) : L * (Ex.eval x * Ey.eval y) * R = L * (Ey.eval y * Ex.eval
  x) * R := by
  have hp : ∀ (E : PExp) (z : M), ∃ k, E.eval z = z ^ k := fun E z => by
    cases E with
    | fin m => exact ⟨m, rfl⟩
    | inf α => rcases ProfiniteExp.ex_pow (.inf α) z with ⟨k, _, h⟩; exact ⟨k, h⟩
  rcases hp Ex x with ⟨a, ha⟩; rcases hp Ey y with ⟨b, hb⟩
  rw [ha, hb]; exact star_comm_lr_pow hM hx hy a b
private lemma sNP {M : Type*} [Monoid M] [Finite M] (hM : SatSt M) {x y L R : M} (hx : HFc x
  L) (Ey Ex : PExp) (hy : HFc y R ∨ (∃ m, 2 ≤ m ∧ Ey = .fin m) ∨ (∃ α, Ey = .inf α)) : L *
  (Ey.eval y * Ex.eval x) * R = L * (Ex.eval x * Ey.eval y) * R := by
  have hp : ∀ (E : PExp) (z : M), ∃ k, E.eval z = z ^ k := fun E z => by
    cases E with
    | fin m => exact ⟨m, rfl⟩
    | inf α => rcases ProfiniteExp.ex_pow (.inf α) z with ⟨k, _, h⟩; exact ⟨k, h⟩
  rcases hp Ex x with ⟨kx, hkx⟩; rw [hkx]; rcases hy with hR | ⟨m, hm, rfl⟩ | ⟨α, rfl⟩
  · rcases hp Ey y with ⟨ky, hky⟩; rw [hky]; exact sON hM hx (Or.inl hR) kx
  · exact sON hM hx (Or.inr hm) kx
  · rcases ProfiniteExp.ex_pow (.inf α) y with ⟨ky, h2, hky⟩
    rw [hky]; exact sON hM hx (Or.inr h2) kx

/-- Extended exponents `ℕ ⊔ {ω}` represented by `WithTop ℕ`, used in Type `(2_ω)` bases. -/
def withTopToProf : WithTop ℕ → ProfiniteExp
  | (m : ℕ) => .fin m
  | ⊤ => .inf 0

/-- Collapse a generalized exponent `E ∈ ℕ ⊔ (ω + ℤ̂)` to `ℕ ⊔ {ω}` by forgetting the `ℤ̂` shift. -/
def ProfiniteExp.toWithTop : ProfiniteExp → WithTop ℕ
  | .fin m => (m : WithTop ℕ)
  | .inf _ => ⊤

/-- Explicit code for a Type `(2_ω)` pseudoidentity `x^{e₀} y^{f₀} ∏_{j=1}^r. -/
structure Type2OmegaCode where
  /-- Initial `x`-exponent `e₀ ∈ ℕ ⊔ {ω}`. -/
  e0 : WithTop ℕ
  /-- Initial `y`-exponent `f₀ ∈ ℕ ⊔ {ω}`. -/
  f0 : WithTop ℕ
  /-- Tail pairs `[(e₁, f₁), ..., (e_r, f_r)]` over `ℕ ⊔ {ω}`. -/
  rest : List (WithTop ℕ × WithTop ℕ)
private abbrev T2Cd := Type2OmegaCode
/-- Evaluate the tail `∏_{j=1}^r (h_j x^{e_j} y^{f_j})` of a Type `(2_ps)` pseudoidentity. -/
noncomputable def evalType2Tail {M : Type*} [Monoid M] [Finite M] (x y : M) : ∀ (rest : List
  (ProfiniteExp × ProfiniteExp)), (Fin rest.length → M) → M
  | [], _ => 1
  | (e, f) :: rs, hs => hs 0 * (e.eval x * (f.eval y * evalType2Tail x y rs (fun j => hs j.succ)))
private lemma e2C {M : Type*} [Monoid M] [Finite M] (x y : M) (l : List (PExp × PExp)) {g h :
  Fin l.length → M} (hgh : ∀ j, g j = h j) : evalType2Tail x y l g = evalType2Tail x y l h :=
  congrArg (evalType2Tail x y l) (funext hgh)
private lemma evalType2Tail_map_cons {α M : Type*} [Monoid M] [Finite M] (x y : M) (F : α → PExp ×
  PExp) (p : α) (rs : List α) (hs : Fin ((p :: rs).map F).length → M) : evalType2Tail x y ((p ::
  rs).map F) hs =
      hs ⟨0, by simp⟩ * ((F p).1.eval x * ((F p).2.eval y *
        evalType2Tail x y (rs.map F) (fun j => hs j.succ))) := rfl

/-- Semantic satisfaction of a general Type `(2_ps)` pseudoidentity over `ℕ ⊔ (ω + ℤ̂)`. -/
def Type2ProfHolds (e0 f0 : ProfiniteExp) (rest : List (ProfiniteExp × ProfiniteExp)) (M : Type)
  [Monoid M] [Finite M] : Prop := ∀ (x y : M) (hs : Fin rest.length → M), e0.eval x * f0.eval y *
  evalType2Tail x y rest hs = f0.eval y * e0.eval x * evalType2Tail x y rest hs
private noncomputable abbrev T2Hld := Type2ProfHolds
/-- Reindex variables of an implicit operation along a map `Fin m → Fin n`. -/
def ImplicitOp.reindex {m n : ℕ} (σ : Fin m → Fin n) (u : ImplicitOp m) : ImplicitOp n where
  eval M _ _ a := u.eval M (a ∘ σ)
  map_hom f a := u.map_hom f (a ∘ σ)

/-- Implicit operation evaluating coordinate `i` to a profinite exponent `E`. -/
noncomputable def expToImplicit {n : ℕ} (E : ProfiniteExp) (i : Fin n) : ImplicitOp n :=
  match E with
  | .fin m => ImplicitOp.ofWord (List.replicate m i)
  | .inf α => (omegaAddOp α).compUnary (ImplicitOp.proj i)
private lemma expOp_ev {n : ℕ} (E : PExp) (i : Fin n) (M : Type) [Monoid M] [Finite M] (a : Fin n →
  M) : (expToImplicit E i).eval M a = E.eval (a i) := by
  cases E with
  | fin m => simp [expToImplicit, ImplicitOp.ofWord, ProfiniteExp.eval]
  | inf α => simp [expToImplicit, ImplicitOp.compUnary, ImplicitOp.proj, oEv, ProfiniteExp.eval]

/-- Implicit operation representing the tail `h_1 x^{e_1} y^{f_1} ... -/
noncomputable def type2TailOp : ∀ (rest : List (ProfiniteExp × ProfiniteExp)), ImplicitOp
  (rest.length + 2)
  | [] => ImplicitOp.oneOp 2
  | (e, f) :: rs =>
    let xIdx : Fin (rs.length + 1 + 2) := ⟨0, Nat.succ_pos _⟩
    let yIdx : Fin (rs.length + 1 + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    let hIdx : Fin (rs.length + 1 + 2) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩
    let shift : Fin (rs.length + 2) → Fin (rs.length + 1 + 2) := fun i =>
      if i.1 = 0 then xIdx else if i.1 = 1 then yIdx else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (ImplicitOp.proj hIdx).mulOp ((expToImplicit e xIdx).mulOp ((expToImplicit f yIdx).mulOp
      ((type2TailOp rs).reindex shift)))
private lemma t2Op_ev (rest : List (PExp × PExp)) (M : Type) [Monoid M] [Finite M] (a : Fin
  (rest.length + 2) → M) : (type2TailOp rest).eval M a = evalType2Tail (a ⟨0, Nat.succ_pos _⟩) (a
  ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩) rest (fun j => a ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩) :=
  by
  induction rest with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨e, f⟩
    simp only [type2TailOp, evalType2Tail, ImplicitOp.mulOp, ImplicitOp.reindex, expOp_ev,
      ImplicitOp.proj, Fin.val_zero, zero_add]
    congr 3; rw [ih]; refine congrArg (evalType2Tail _ _ rs) (funext fun j => ?_)
    dsimp only [Function.comp_apply]; have h0 : j.1 + 2 ≠ 0 := by omega
    have h1 : j.1 + 2 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]; rfl

/-- The concrete `Pseudoidentity` associated to a `Type2OmegaCode` (using only `1`, `*`, `x^ω`). -/
noncomputable def Type2OmegaCode.toPseudoidentity (c : Type2OmegaCode) : Pseudoidentity :=
  let rProf := c.rest.map (fun p => (withTopToProf p.1, withTopToProf p.2))
  let tail := type2TailOp rProf
  let xOp := expToImplicit (withTopToProf c.e0) ⟨0, Nat.succ_pos _⟩
  let yOp := expToImplicit (withTopToProf c.f0) ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  { arity := rProf.length + 2
    lhs := (xOp.mulOp yOp).mulOp tail
    rhs := (yOp.mulOp xOp).mulOp tail }
private lemma Type2OmegaCode.h_iff (c : T2Cd) (M : Type) [Monoid M] [Finite M] :
  c.toPseudoidentity.Holds M ↔ T2Hld (withTopToProf c.e0) (withTopToProf c.f0) (c.rest.map (fun p =>
  (withTopToProf p.1, withTopToProf p.2))) M := by
  let rProf := c.rest.map (fun p => (withTopToProf p.1, withTopToProf p.2))
  constructor
  · intro h x y hs
    let a : Fin (rProf.length + 2) → M := fun i =>
      if h0 : i.1 = 0 then x
      else if h1 : i.1 = 1 then y
      else hs ⟨i.1 - 2, by have hi := i.2; simp [rProf] at hi; omega⟩
    have ha := h a
    simp only [Type2OmegaCode.toPseudoidentity, ImplicitOp.mulOp, expOp_ev, t2Op_ev] at ha
    simpa [a, rProf] using ha
  · intro h a
    have ha := h (a ⟨0, Nat.succ_pos _⟩) (a ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩) (fun j => a ⟨j.1
      + 2, Nat.add_lt_add_right j.2 2⟩)
    simpa [Pseudoidentity.Holds, Type2OmegaCode.toPseudoidentity, ImplicitOp.mulOp, expOp_ev,
      t2Op_ev, rProf] using ha

/-- Total multiplicity `≥ 2` for a list of profinite exponents. -/
def TotalGeTwo (es : List ProfiniteExp) : Prop := (∃ E ∈ es, ∃ α, E = .inf α) ∨
    2 ≤ (es.map (fun E => match E with | .fin m => m | .inf _ => 0)).sum
private abbrev Tot2 := TotalGeTwo
private lemma t2_symm {M : Type} [Monoid M] [Finite M] (hM : SatSt M) (a0 b0 : PExp) (rs : List
  (PExp × PExp)) (ha : a0 ≠ .fin 0) (hb : b0 ≠ .fin 0) : T2Hld a0 b0 rs M ↔ T2Hld b0 a0 (rs.map
  Prod.swap) M := by
  have hsw : ∀ (x y L : M), HTw x y L → ∀ (ls : List (PExp × PExp)) (g : Fin ls.length → M), L *
    evalType2Tail x y ls g = L * evalType2Tail y x (ls.map Prod.swap) (fun j => g (j.cast (by
    simp))) := by
    intro x y L hL ls; induction ls generalizing L with
    | nil => intro _; rfl
    | cons p ls ih =>
      intro g; dsimp only [List.map_cons, evalType2Tail]
      have hc := star_comm_ll_prof hM (L := L * g 0) (evalType2Tail x y ls fun j => g j.succ)
        (tmR hL _) p.1 p.2
      calc L * (g 0 * (p.1.eval x * (p.2.eval y * evalType2Tail x y ls fun j => g j.succ)))
          = (L * g 0 * (p.2.eval y * p.1.eval x)) * evalType2Tail x y ls (fun j => g j.succ) := by
              simpa only [mul_assoc] using hc
        _ = _ := by rw [ih _ (tmR (tmR hL _) _)]; simp only [mul_assoc]; rfl
  have h1 : ∀ x y : M, HTw x y (a0.eval x * b0.eval y) := fun x y =>
    tLR (fEx ha x) (fEx hb y)
  have h2 : ∀ x y : M, HTw x y (b0.eval y * a0.eval x) := fun x y =>
    (tLR (fEx hb y) (fEx ha x)).symm
  have hmap : ∀ (x y : M) (g : Fin (rs.map Prod.swap).length → M), evalType2Tail y x (rs.map
    Prod.swap) g = evalType2Tail y x (rs.map Prod.swap) (fun j => g (j.cast rfl)) := fun _ _ _ =>
    rfl
  refine ⟨fun h y x hs => ?_, fun h x y hs =>
    (hsw x y _ (h1 x y) rs hs).trans ((h y x _).symm.trans (hsw x y _ (h2 x y) rs hs).symm)⟩
  let g : Fin rs.length → M := fun j => hs (j.cast (by simp))
  exact (hsw x y _ (h2 x y) rs g).symm.trans ((h x y g).symm.trans (hsw x y _ (h1 x y) rs g))
private lemma t2H {M : Type} [Monoid M] [Finite M] (hM : SatSt M) {a0 a1 b0 w : PExp} {rs :
  List (PExp × PExp)} (ha : a0 ≠ .fin 0) (hb : Tot2 (b0 :: rs.map Prod.snd)) (hw : ∀ x : M, a0.eval
  x * w.eval x = a1.eval x) (h : T2Hld a0 b0 rs M) :
    T2Hld a1 b0 rs M := fun x y hs => by
  have htf : ∀ (ls : List (PExp × PExp)) (g : Fin ls.length → M), (∃ p ∈ ls, p.2 ≠ .fin 0) → HFc
    y (evalType2Tail x y ls g) := fun ls => by
    induction ls with
    | nil => rintro _ ⟨_, hm, _⟩; cases hm
    | cons _ _ ih =>
      rintro g ⟨q, hq, hn⟩; exact (List.mem_cons.mp hq).elim (fun e => e ▸ fmR _ (fmR _
        (fmL (fEx hn y) _))) (fun h' => fmR _ (fmR _ (fmR _ (ih (fun j => g
        j.succ) ⟨q, h', hn⟩))))
  have hcl : a1.eval x * b0.eval y * evalType2Tail x y rs hs = a0.eval x * b0.eval y * (w.eval x *
    evalType2Tail x y rs hs) := by
    rw [← hw x]; have hx := fEx ha x; by_cases hex : ∃ p ∈ rs, p.2 ≠ .fin 0
    · simpa only [mul_assoc] using st_lrP hM hx (htf rs hs hex) w b0
    · have hz : ∀ p ∈ rs, p.2 = .fin 0 := fun p hp =>
        Classical.byContradiction fun hn => hex ⟨p, hp, hn⟩
      have hb2 : (∃ m, 2 ≤ m ∧ b0 = .fin m) ∨ (∃ β, b0 = .inf β) := by
        rcases hb with ⟨e, he, β, rfl⟩ | hsum
        · exact (List.mem_cons.mp he).elim (fun h => Or.inr ⟨β, h.symm⟩) fun hm => by
            rcases List.mem_map.mp hm with ⟨p, hp, he'⟩; cases (hz p hp).symm.trans he'
        · cases b0 with
          | inf β => exact Or.inr ⟨β, rfl⟩
          | fin m =>
            have h0 : ((rs.map Prod.snd).map fun E => match E with | .fin k => k | .inf _ => 0).sum
                = 0 :=
              List.sum_eq_zero fun _ hk => by
                rcases List.mem_map.mp hk with ⟨_, hm, rfl⟩
                rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩; simp [hz p hp]
            have hsum' : 2 ≤ m + ((rs.map Prod.snd).map fun E =>
                match E with | .fin k => k | .inf _ => 0).sum := hsum
            rw [h0, add_zero] at hsum'; exact Or.inl ⟨m, hsum', rfl⟩
      simpa only [mul_assoc] using (sNP hM hx b0 w (Or.inr hb2)).symm
  change a1.eval x * b0.eval y * _ = b0.eval y * a1.eval x * _; rw [hcl]; cases rs with
  | nil =>
    have h0 : a0.eval x * b0.eval y * 1 = b0.eval y * a0.eval x * 1 := h x y Fin.elim0
    simpa only [evalType2Tail, mul_one, mul_assoc, hw x] using congrArg (· * w.eval x) h0
  | cons p rs' =>
    let hs' : Fin (p :: rs').length → M := Fin.cases (w.eval x * hs 0) fun j => hs j.succ
    have ht : w.eval x * evalType2Tail x y (p :: rs') hs = evalType2Tail x y (p :: rs') hs' :=
      (mul_assoc _ _ _).symm
    have h0 : a0.eval x * b0.eval y * _ = b0.eval y * a0.eval x * _ := h x y hs'
    rw [ht, h0, ← ht]; simp only [← mul_assoc]; rw [mul_assoc (b0.eval y), hw x]
private lemma t2C (e0 f0 : PExp) (rest : List (PExp × PExp)) (he0 : e0 ≠ .fin 0) (hf0 : f0 ≠ .fin
  0) (hx2 : Tot2 (e0 :: rest.map Prod.fst)) (hy2 : Tot2 (f0 :: rest.map Prod.snd)) (M : Type)
  [Monoid M] [Finite M] (hM : SatSt M) : T2Hld e0 f0 rest M ↔ T2Hld (withTopToProf e0.toWithTop)
  (withTopToProf f0.toWithTop) (rest.map fun p => (withTopToProf p.1.toWithTop, withTopToProf
  p.2.toWithTop)) M := by
  let col : PExp → PExp := fun e => withTopToProf e.toWithTop
  have hsh : ∀ (α δ : ZHat) (b0 : PExp) (rs : List (PExp × PExp)), Tot2 (b0 :: rs.map Prod.snd) →
    T2Hld (.inf α) b0 rs M → T2Hld (.inf (α + δ)) b0 rs M := fun α δ b0 rs hb => t2H hM (w :=
    .inf δ) (by simp) hb fun x => by simp [ProfiniteExp.eval, ← opM]
  have hhd : ∀ (a0 b0 : PExp) (rs : List (PExp × PExp)), Tot2 (b0 :: rs.map Prod.snd) → (T2Hld a0 b0
    rs M ↔ T2Hld (col a0) b0 rs M) := fun a0 b0 rs hb => by
    cases a0 with
    | fin _ => exact Iff.rfl
    | inf α => exact ⟨by
        simpa [col, ProfiniteExp.toWithTop, withTopToProf] using hsh α (-α) b0 rs hb,
        by simpa [col, ProfiniteExp.toWithTop, withTopToProf] using hsh 0 α b0 rs hb⟩
  have htl : ∀ (a0 b0 : PExp) (rs : List (PExp × PExp)), T2Hld a0 b0 rs M ↔ T2Hld a0 b0 (rs.map fun
    p => (col p.1, p.2)) M := fun a0 b0 rs => by
    have hsh' : ∀ (x y : M) (ls : List (PExp × PExp)), (∀ g : Fin ls.length → M, ∃ g' : Fin
      ls.length → M, evalType2Tail x y ls g = evalType2Tail x y (ls.map fun p => (col p.1, p.2)) fun
      j => g' (j.cast (by simp))) ∧ (∀ g : Fin ls.length → M, ∃ g' : Fin ls.length → M,
      evalType2Tail x y (ls.map fun p => (col p.1, p.2)) (fun j => g (j.cast (by simp))) =
      evalType2Tail x y ls g') := fun x y ls => by
      induction ls with
      | nil => exact ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => ⟨Fin.elim0, rfl⟩⟩
      | cons p ls ih =>
        rcases p with ⟨e, f⟩; refine ⟨fun g => ?_, fun g => ?_⟩
        · rcases (ih).1 (fun j => g j.succ) with ⟨g', hg'⟩
          cases e with
          | fin _ => exact ⟨Fin.cases (g 0) g', congrArg _ (congrArg _ (congrArg _ hg'))⟩
          | inf α => refine ⟨Fin.cases (g 0 * omegaPow α x) g', ?_⟩
                     change g 0 * (omegaPow α x * (f.eval y * _)) = (g 0 * omegaPow α x) * (omegaPow
                       0 x * (f.eval y * _))
                     rw [hg']; simp only [← mul_assoc]
                     rw [mul_assoc (g 0) (omegaPow α x) (omegaPow 0 x), opM, add_zero]; rfl
        · rcases (ih).2 (fun j => g j.succ) with ⟨g', hg'⟩
          cases e with
          | fin _ => exact ⟨Fin.cases (g 0) g', congrArg _ (congrArg _ (congrArg _ hg'))⟩
          | inf α => refine ⟨Fin.cases (g 0 * omegaPow (-α) x) g', ?_⟩
                     change g 0 * (omegaPow 0 x * (f.eval y * evalType2Tail x y (ls.map fun p =>
                       (col p.1, p.2)) fun j => (g (j.cast (by simp)).succ))) = (g 0 * omegaPow (-α)
                       x) * (omegaPow α x * (f.eval y * evalType2Tail x y ls g'))
                     rw [hg']; simp only [← mul_assoc]
                     rw [mul_assoc (g 0) (omegaPow (-α) x), opM, neg_add_cancel]
    exact ⟨fun h x y hs => let ⟨g', hg'⟩ := (hsh' x y rs).2 fun j => hs (j.cast (by simp))
        (congrArg (_ * ·) hg').trans ((h x y g').trans (congrArg (_ * ·) hg'.symm)),
      fun h x y hs => let ⟨g', hg'⟩ := (hsh' x y rs).1 hs
        (congrArg (_ * ·) hg').trans ((h x y _).trans (congrArg (_ * ·) hg'.symm))⟩
  have hne : ∀ {e}, e ≠ .fin 0 → col e ≠ .fin 0 := fun {e} h => by
    cases e with | fin k => exact h | inf _ => exact fun hc => nomatch hc
  have hxc : Tot2 (col e0 :: (rest.map Prod.swap).map Prod.snd) := by
    have : (rest.map Prod.swap).map Prod.snd = rest.map Prod.fst := by rw [List.map_map]; rfl
    rw [this]; rcases hx2 with ⟨e, he, α, rfl⟩ | hsum
    · rcases List.mem_cons.mp he with h0 | hm
      · exact Or.inl ⟨col (.inf α), h0 ▸ List.mem_cons_self, 0, rfl⟩
      · exact Or.inl ⟨.inf α, List.mem_cons_of_mem _ hm, α, rfl⟩
    · cases e0 <;> [exact Or.inr hsum; exact Or.inl ⟨.inf 0, List.mem_cons_self, 0, rfl⟩]
  have hstep1 := (hhd e0 f0 rest hy2).trans (t2_symm hM _ _ _ (hne he0) hf0)
  have hstep2 := (hhd f0 (col e0) (rest.map Prod.swap) hxc).trans ((htl (col f0) (col e0) (rest.map
    Prod.swap)).trans (t2_symm hM _ _ _ (hne hf0) (hne he0)))
  have hrw : ((rest.map Prod.swap).map fun p => (col p.1, p.2)).map Prod.swap =
      rest.map fun p => (p.1, col p.2) := by simp [List.map_map]
  rw [hrw] at hstep2; have hfin := htl (col e0) (col f0) (rest.map fun p => (p.1, col p.2))
  have hrw2 : (rest.map fun p => (p.1, col p.2)).map (fun p => (col p.1, p.2)) =
      rest.map fun p => (col p.1, col p.2) := by simp [List.map_map]
  rw [hrw2] at hfin; exact hstep1.trans (hstep2.trans hfin)
private def T2LE (c₁ c₂ : T2Cd) : Prop := c₁.e0 ≤ c₂.e0 ∧ c₁.f0 ≤ c₂.f0 ∧ SubwordRel (fun p q :
  WithTop ℕ × WithTop ℕ => p.1 ≤ q.1 ∧ p.2 ≤ q.2) c₁.rest c₂.rest
private lemma wqo_type2CodeLE : WellQuasiOrdered T2LE := by
  let P := WithTop ℕ × WithTop ℕ
  have hP : WellQuasiOrdered (fun p q : P => p ≤ q) := wellQuasiOrdered_le
  have hL : WellQuasiOrdered (SubwordRel (fun p q : P => p ≤ q)) := higman_subwordRel hP
  have hProd : WellQuasiOrdered (fun a b : P × List P => a.1 ≤ b.1 ∧ SubwordRel (fun p q : P => p ≤
    q) a.2 b.2) := WellQuasiOrdered.prod hP hL
  intro f; rcases hProd (fun k => (((f k).e0, (f k).f0), (f k).rest)) with ⟨i, j, hij, h1, h2⟩
  exact ⟨i, j, hij, h1.1, h1.2, h2⟩

/-- Validity of a `Type2OmegaCode`: `e₀ ≥ 1`, `f₀ ≥ 1`, total `x ≥ 2`, total `y ≥ 2`. -/
def Type2OmegaCode.IsValid (c : Type2OmegaCode) : Prop := 1 ≤ c.e0 ∧ 1 ≤ c.f0 ∧ TotalGeTwo
  (withTopToProf c.e0 :: c.rest.map (fun p => withTopToProf p.1)) ∧ TotalGeTwo (withTopToProf c.f0
  :: c.rest.map (fun p => withTopToProf p.2))
private lemma wTop_spl {u v : WithTop ℕ} (h : u ≤ v) : ∃ w : PExp, ∀ {M : Type*} [Monoid M] [Finite
  M] (x : M), (withTopToProf v).eval x = (withTopToProf u).eval x * w.eval x ∧ (withTopToProf
  v).eval x = w.eval x * (withTopToProf u).eval x := by
  cases u with
  | top =>
    cases v with
    | top => exact ⟨.fin 0, fun x => by simp [ProfiniteExp.eval]⟩
    | coe m => exact absurd h (by simp)
  | coe m =>
    cases v with
    | top => exact ⟨.inf (-(m : ZHat)), fun x => by
        simp [withTopToProf, ProfiniteExp.eval, pOm, opK]⟩
    | coe k =>
      have hmk : m ≤ k := WithTop.coe_le_coe.mp h; exact ⟨.fin (k - m), fun x => by
        simp only [withTopToProf, ProfiniteExp.eval, ← pow_add]
        exact ⟨congrArg (x ^ ·) (by omega), congrArg (x ^ ·) (by omega)⟩⟩
private lemma t2_mono {c₁ c₂ : T2Cd} (hv₁ : c₁.IsValid) (hle : T2LE c₁ c₂) (M : Type) [Monoid M]
  [Finite M] (hM : SatSt M) (h : c₁.toPseudoidentity.Holds M) : c₂.toPseudoidentity.Holds M := by
  rw [Type2OmegaCode.h_iff] at h ⊢; rcases hv₁ with ⟨he1, hf1, hx1, hy1⟩
  rcases hle with ⟨he0, hf0, hsr⟩
  let toP : List (WithTop ℕ × WithTop ℕ) → List (PExp × PExp) :=
    List.map fun p => (withTopToProf p.1, withTopToProf p.2)
  have hfac : ∀ {r₁ r₂ : List (WithTop ℕ × WithTop ℕ)}, SubwordRel (fun p q : WithTop ℕ × WithTop ℕ
    => p.1 ≤ q.1 ∧ p.2 ≤ q.2) r₁ r₂ → ∀ (x y : M) (g₂ : Fin r₂.length → M), ∃ (g₁ : Fin r₁.length →
    M) (suf : M), ∀ L : M, HTw x y L → L * evalType2Tail x y (toP r₂) (fun j => g₂ (j.cast (by
    simp [toP]))) = L * evalType2Tail x y (toP r₁) (fun j => g₁ (j.cast (by simp [toP]))) * suf :=
    by
    intro r₁ r₂ hs; induction hs with
    | nil r₂ =>
      exact fun x y g₂ => ⟨Fin.elim0, evalType2Tail x y (toP r₂) fun j => g₂ (j.cast (by simp
          [toP])),
        fun L _ => by change L * _ = (L * 1) * _; rw [mul_one]⟩
    | @skip q r₁ r₂ hs' ih =>
      intro x y g₂; rcases ih x y (fun j => g₂ j.succ) with ⟨g₁, suf, hih⟩
      cases r₁ with
      | nil =>
        exact ⟨Fin.elim0, evalType2Tail x y (toP (q :: r₂)) fun j => g₂ (j.cast (by simp [toP])),
          fun L _ => by change L * _ = (L * 1) * _; rw [mul_one]⟩
      | cons p₁ s₁ =>
        let pre := g₂ 0 * (withTopToProf q.1).eval x * (withTopToProf q.2).eval y
        refine ⟨Fin.cases (pre * g₁ 0) fun j => g₁ j.succ, suf, fun L hL => ?_⟩
        have h1 := hih (L * pre) (tmR hL _)
        change L * (g₂ 0 * ((withTopToProf q.1).eval x * ((withTopToProf q.2).eval y * evalType2Tail
          x y (toP r₂) fun j => g₂ (j.cast (by simp [toP])).succ))) = L * ((pre * g₁ 0) *
          ((withTopToProf p₁.1).eval x * ((withTopToProf p₁.2).eval y * evalType2Tail x y (toP s₁)
          fun j => g₁ (j.cast (by simp [toP])).succ))) * suf
        have h1' : (L * pre) * evalType2Tail x y (toP r₂) (fun j => g₂ (j.cast (by simp
          [toP])).succ) = (L * pre) * (g₁ 0 * ((withTopToProf p₁.1).eval x * ((withTopToProf
          p₁.2).eval y * evalType2Tail x y (toP s₁) fun j => g₁ (j.cast (by simp [toP])).succ))) *
          suf := h1
        exact (by simp only [pre, mul_assoc] : _ = _).trans (h1'.trans (by simp only [pre,
            mul_assoc]))
    | @cons p q r₁ r₂ hpq hs' ih =>
      intro x y g₂; rcases wTop_spl hpq.1 with ⟨wx, hwx⟩; rcases wTop_spl hpq.2 with ⟨wy, hwy⟩
      rcases ih x y (fun j => g₂ j.succ) with ⟨g₁, suf, hih⟩
      let ex := wx.eval x * wy.eval y
      have hhd : ∀ (L R : M), HTw x y L → L * (g₂ 0 * ((withTopToProf q.1).eval x *
        ((withTopToProf q.2).eval y * R))) = L * g₂ 0 * (withTopToProf p.1).eval x * (withTopToProf
        p.2).eval y * (ex * R) := by
        intro L R hL; rw [(hwx x).1, (hwy y).1]
        have hc := star_comm_ll_prof hM (L := L * g₂ 0 * (withTopToProf p.1).eval x) (wy.eval y * R)
          (tmR (tmR hL _) _) wx (withTopToProf p.2)
        simpa only [ex, mul_assoc] using hc
      cases r₁ with
      | nil =>
        refine ⟨fun _ => g₂ 0, ex * suf, fun L hL => ?_⟩
        have h1 := hih (L * g₂ 0 * (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex)
          (tmR (tmR (tmR (tmR hL _) _) _) _)
        have h1' : (L * g₂ 0 * (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex) *
          evalType2Tail x y (toP r₂) (fun j => g₂ (j.cast (by simp [toP])).succ) = (L * g₂ 0 *
          (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex) * 1 * suf := h1
        rw [mul_one] at h1'
        change L * (g₂ 0 * ((withTopToProf q.1).eval x * ((withTopToProf q.2).eval y * _))) = L *
          (g₂ 0 * ((withTopToProf p.1).eval x * ((withTopToProf p.2).eval y * 1))) * (ex * suf)
        exact (hhd L _ hL).trans ((mul_assoc _ ex _).symm.trans (h1'.trans (by simp only [mul_one,
            mul_assoc])))
      | cons p₂ s₁ =>
        refine ⟨Fin.cases (g₂ 0) (Fin.cases (ex * g₁ 0) fun j => g₁ j.succ), suf, fun L hL => ?_⟩
        have h1 := hih (L * g₂ 0 * (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex)
          (tmR (tmR (tmR (tmR hL _) _) _) _)
        have h1' : (L * g₂ 0 * (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex) *
          evalType2Tail x y (toP r₂) (fun j => g₂ (j.cast (by simp [toP])).succ) = (L * g₂ 0 *
          (withTopToProf p.1).eval x * (withTopToProf p.2).eval y * ex) * (g₁ 0 * ((withTopToProf
          p₂.1).eval x * ((withTopToProf p₂.2).eval y * evalType2Tail x y (toP s₁) fun j => g₁
          (j.cast (by simp [toP])).succ))) * suf := h1
        change L * (g₂ 0 * ((withTopToProf q.1).eval x * ((withTopToProf q.2).eval y * _))) = L *
          (g₂ 0 * ((withTopToProf p.1).eval x * ((withTopToProf p.2).eval y * ((ex * g₁ 0) *
          ((withTopToProf p₂.1).eval x * ((withTopToProf p₂.2).eval y * evalType2Tail x y (toP s₁)
          fun j => g₁ (j.cast (by simp [toP])).succ)))))) * suf
        exact (hhd L _ hL).trans ((mul_assoc _ ex _).symm.trans (h1'.trans (by simp only
            [mul_assoc])))
  have hne1 : ∀ {u : WithTop ℕ}, 1 ≤ u → withTopToProf u ≠ .fin 0 := fun {u} hu => by
    cases u with | top => simp [withTopToProf] | coe k =>
      have := WithTop.coe_le_coe.mp hu; simp [withTopToProf]; omega
  have he1' := hne1 he1; have hf1' := hne1 hf1
  have h1 : T2Hld (withTopToProf c₁.e0) (withTopToProf c₁.f0) (toP c₂.rest) M := by
    intro x y hs₂; rcases hfac hsr x y (fun j => hs₂ (j.cast (by simp [toP]))) with ⟨g₁, suf, hsp⟩
    have hL1 : HTw x y ((withTopToProf c₁.e0).eval x * (withTopToProf c₁.f0).eval y) := tLR
      (fEx he1' x) (fEx hf1' y)
    have hL2 : HTw x y ((withTopToProf c₁.f0).eval y * (withTopToProf c₁.e0).eval x) := twS
      (tLR (fEx hf1' y) (fEx he1' x))
    exact (hsp _ hL1).trans ((congrArg (· * suf) (h x y _)).trans (hsp _ hL2).symm)
  have hraise : ∀ {a₁ a₂ b : WithTop ℕ} {rs : List (WithTop ℕ × WithTop ℕ)}, a₁ ≤ a₂ → withTopToProf
    a₁ ≠ .fin 0 → Tot2 (withTopToProf b :: (toP rs).map Prod.snd) → T2Hld (withTopToProf a₁)
    (withTopToProf b) (toP rs) M → T2Hld (withTopToProf a₂) (withTopToProf b) (toP rs) M :=
    fun ha ha1 hb ht => let ⟨wx, hwx⟩ := wTop_spl ha
      t2H hM ha1 hb (fun x => (hwx x).1.symm) ht
  have hge2_sub : ∀ {r₁ r₂ : List (WithTop ℕ × WithTop ℕ)}, SubwordRel (fun p q : WithTop ℕ ×
    WithTop ℕ => p.1 ≤ q.1 ∧ p.2 ≤ q.2) r₁ r₂ → ∀ {u v : WithTop ℕ}, u ≤ v → (Tot2 (withTopToProf u
    :: (toP r₁).map Prod.fst) → Tot2 (withTopToProf v :: (toP r₂).map Prod.fst)) ∧ (Tot2
    (withTopToProf u :: (toP r₁).map Prod.snd) → Tot2 (withTopToProf v :: (toP r₂).map Prod.snd)) :=
    by
    have h1d : ∀ {l₁ l₂ : List (WithTop ℕ)}, SubwordRel (· ≤ ·) l₁ l₂ → Tot2 (l₁.map withTopToProf)
      → Tot2 (l₂.map withTopToProf) := by
      intro l₁ l₂ hs; induction hs with
      | nil _ => rintro (⟨_, h, _⟩ | h) <;> simp at h
      | @skip z l₁ l₂ _ ih =>
        intro ht; rcases ih ht with ⟨e, he, α, rfl⟩ | hsum
        · exact Or.inl ⟨_, List.mem_cons_of_mem _ he, α, rfl⟩
        · exact Or.inr (by simp only [List.map_cons, List.sum_cons]; omega)
      | @cons a b l₁ l₂ hab hs' ih =>
        intro ht; cases b with
        | top => exact Or.inl ⟨.inf 0, List.mem_cons_self, 0, rfl⟩
        | coe kb =>
          cases a with
          | top => exact absurd hab (by simp)
          | coe ka =>
            have hle' : ka ≤ kb := WithTop.coe_le_coe.mp hab; rcases ht with ⟨e, he, α, rfl⟩ | hsum
            · rcases List.mem_cons.mp he with h0 | hm
              · cases h0
              · rcases ih (Or.inl ⟨_, hm, α, rfl⟩) with ⟨e', he', β, rfl⟩ | hs2
                · exact Or.inl ⟨_, List.mem_cons_of_mem _ he', β, rfl⟩
                · exact Or.inr (by simp only [List.map_cons, List.sum_cons, withTopToProf]; omega)
            · by_cases h2 : 2 ≤ ((l₁.map withTopToProf).map fun E =>
                match E with | .fin m => m | .inf _ => 0).sum
              · rcases ih (Or.inr h2) with ⟨e', he', β, rfl⟩ | hs2
                · exact Or.inl ⟨_, List.mem_cons_of_mem _ he', β, rfl⟩
                · exact Or.inr (by simp only [List.map_cons, List.sum_cons, withTopToProf]; omega)
              · have hsub_sum : ∀ {x y : List (WithTop ℕ)}, SubwordRel (· ≤ ·) x y →
                    (∀ w ∈ y, w ≠ ⊤) →
                    ((x.map withTopToProf).map fun | .fin m => m | .inf _ => 0).sum ≤
                    ((y.map withTopToProf).map fun | .fin m => m | .inf _ => 0).sum := by
                  intro x y hxy; induction hxy with
                  | nil _ => intro _; simp
                  | skip _ ihy =>
                    intro hy; have := ihy fun w hw => hy w (List.mem_cons_of_mem _ hw)
                    simp only [List.map_cons, List.sum_cons]; omega
                  | @cons u v _ _ huv _ ihy =>
                    intro hy; have hv := hy v List.mem_cons_self
                    cases v with | top => exact (hv rfl).elim | coe kv =>
                    cases u with | top => exact absurd huv (by simp) | coe ku =>
                    have := WithTop.coe_le_coe.mp huv
                    have := ihy fun w hw => hy w (List.mem_cons_of_mem _ hw)
                    simp only [List.map_cons, List.sum_cons, withTopToProf]; omega
                by_cases htop : ∃ w ∈ l₂, w = ⊤
                · rcases htop with ⟨_, hw, rfl⟩
                  exact Or.inl ⟨.inf 0, List.mem_cons_of_mem _ (List.mem_map_of_mem hw), 0, rfl⟩
                · have hss := hsub_sum hs' fun w hw e => htop ⟨w, hw, e⟩
                  have h1s : ∀ (m : ℕ) (ls : List (WithTop ℕ)), ((List.map withTopToProf ((m :
                    WithTop ℕ) :: ls)).map
                      fun E => match E with | .fin n => n | .inf _ => 0).sum =
                    m + ((ls.map withTopToProf).map
                      fun E => match E with | .fin n => n | .inf _ => 0).sum := fun _ _ => rfl
                  refine Or.inr ?_; change 2 ≤ ka + _ at hsum; change 2 ≤ kb + _; exact le_trans
                      hsum (Nat.add_le_add hle' hss)
    have hmp : ∀ {r₁ r₂ : List (WithTop ℕ × WithTop ℕ)}, SubwordRel (fun p q : WithTop ℕ × WithTop ℕ
      => p.1 ≤ q.1 ∧ p.2 ≤ q.2) r₁ r₂ → SubwordRel (· ≤ ·) (r₁.map Prod.fst) (r₂.map Prod.fst) ∧
      SubwordRel (· ≤ ·) (r₁.map Prod.snd) (r₂.map Prod.snd) := by
      intro r₁ r₂ hs; induction hs with
      | nil _ => exact ⟨.nil _, .nil _⟩
      | skip _ ih => exact ⟨.skip ih.1, .skip ih.2⟩
      | cons hp _ ih => exact ⟨.cons hp.1 ih.1, .cons hp.2 ih.2⟩
    intro r₁ r₂ hs u v huv
    have hf1 : ∀ r : List (WithTop ℕ × WithTop ℕ), (toP r).map Prod.fst = (r.map Prod.fst).map
        withTopToProf :=
      fun r => by simp [toP, List.map_map]
    have hf2 : ∀ r : List (WithTop ℕ × WithTop ℕ), (toP r).map Prod.snd = (r.map Prod.snd).map
        withTopToProf :=
      fun r => by simp [toP, List.map_map]
    simp only [hf1, hf2]
    exact ⟨h1d (l₁ := u :: r₁.map Prod.fst) (l₂ := v :: r₂.map Prod.fst) (.cons huv (hmp hs).1), h1d
      (l₁ := u :: r₁.map Prod.snd) (l₂ := v :: r₂.map Prod.snd) (.cons huv (hmp hs).2)⟩
  have hne_up : ∀ {u v : WithTop ℕ}, u ≤ v → withTopToProf u ≠ .fin 0 → withTopToProf v ≠ .fin 0 :=
      by
    intro u v huv hu; cases v with
    | top => simp [withTopToProf]
    | coe k => cases u with | top => exact absurd huv (by simp) | coe m =>
      have := WithTop.coe_le_coe.mp huv; simp [withTopToProf] at hu ⊢; omega
  have hy2 : Tot2 (withTopToProf c₁.f0 :: (toP c₂.rest).map Prod.snd) := (hge2_sub hsr le_rfl).2 (by
    rwa [show (toP c₁.rest).map Prod.snd =
      c₁.rest.map fun p => withTopToProf p.2 by simp [toP, List.map_map]])
  have h2 := hraise he0 he1' hy2 h1; have he2 := hne_up he0 he1'
  have h2s := (t2_symm hM _ _ _ he2 hf1').mp h2
  have hsw : (toP c₂.rest).map Prod.swap = toP (c₂.rest.map Prod.swap) := by simp [toP,
      List.map_map]
  rw [hsw] at h2s
  have hx2 : Tot2 (withTopToProf c₂.e0 :: (toP (c₂.rest.map Prod.swap)).map Prod.snd) := by
    rw [show (toP (c₂.rest.map Prod.swap)).map Prod.snd = (toP c₂.rest).map Prod.fst by
      simp [toP, List.map_map]]
    exact (hge2_sub hsr he0).1 (by rwa [show (toP c₁.rest).map Prod.fst =
      c₁.rest.map fun p => withTopToProf p.1 by simp [toP, List.map_map]])
  have h3s := hraise hf0 hf1' hx2 h2s; rw [← hsw] at h3s
  exact (t2_symm hM _ _ _ he2 (hne_up hf0 hf1')).mpr h3s

/-- Finite basis theorem for all Type `(2_ps)` pseudoidentities of any pseudovariety `W`. -/
theorem exists_finite_type2_basis (W : MonoidPseudovariety) : ∃ B₂ : Finset Type2OmegaCode, (∀ c ∈
  B₂, c.IsValid ∧ W.Satisfies c.toPseudoidentity) ∧ ∀ (e0 f0 : ProfiniteExp) (rest : List
  (ProfiniteExp × ProfiniteExp)), e0 ≠ .fin 0 → f0 ≠ .fin 0 → TotalGeTwo (e0 :: rest.map Prod.fst) →
  TotalGeTwo (f0 :: rest.map Prod.snd) → (∀ (N : Type) [Monoid N] [Finite N], W.Mem N →
  Type2ProfHolds e0 f0 rest N) → W.IsSub leePseudovariety → ∀ (M : Type) [Monoid M] [Finite M],
  SatisfiesStar M → (∀ c ∈ B₂, c.toPseudoidentity.Holds M) → Type2ProfHolds e0 f0 rest M := by
  let S : Set T2Cd := {c | c.IsValid ∧ W.Satisfies c.toPseudoidentity}
  rcases ex_wqoB wqo_type2CodeLE S with ⟨B₂, hB₂S, hB₂dom⟩
  refine ⟨B₂, fun c hc => hB₂S hc, fun e0 f0 rest he0 hf0 hx2 hy2 hW hWsub M _ _ hM hMB => ?_⟩
  let c : T2Cd :=
    ⟨e0.toWithTop, f0.toWithTop, rest.map (fun p => (p.1.toWithTop, p.2.toWithTop))⟩
  have hge1 : ∀ E : PExp, E ≠ .fin 0 → 1 ≤ E.toWithTop := fun E hE => by
    cases E with
    | inf _ => exact le_top
    | fin m =>
      cases m with
      | zero => exact absurd rfl hE
      | succ k => exact WithTop.coe_le_coe.mpr (Nat.succ_pos k)
  have htot_map : ∀ (E : PExp) (es : List PExp), Tot2 (E :: es) → Tot2 (withTopToProf E.toWithTop ::
    es.map (fun x => withTopToProf x.toWithTop)) := by
    intro E es ht; rcases ht with ⟨F, hFm, α, rfl⟩ | hsum
    · refine Or.inl ⟨.inf 0, ?_, 0, rfl⟩
      rcases List.mem_cons.mp hFm with h1 | h2
      · rw [← h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨.inf α, h2, rfl⟩)
    · refine Or.inr ?_
      have hc' : ∀ ls : List PExp,
          ((ls.map fun x => withTopToProf x.toWithTop).map fun | .fin m => m | .inf _ => 0) =
          ls.map fun | .fin m => m | .inf _ => 0 := fun ls => by
        induction ls with
        | nil => rfl
        | cons u us ih =>
          cases u <;> exact congrArg (_ :: ·) ih
      simpa only [← List.map_cons] using (congrArg List.sum (hc' (E :: es))).symm ▸ hsum
  have hc_val : c.IsValid := ⟨hge1 e0 he0, hge1 f0 hf0,
    by simpa [c, List.map_map, Function.comp_def] using htot_map e0 (rest.map Prod.fst) hx2,
    by simpa [c, List.map_map, Function.comp_def] using htot_map f0 (rest.map Prod.snd) hy2⟩
  have hc_W : W.Satisfies c.toPseudoidentity := fun N _ _ hWN => by
    rw [Type2OmegaCode.h_iff]; have hcol := t2C e0 f0 rest he0 hf0 hx2 hy2 N (hWsub N hWN)
    simpa [c, List.map_map, Function.comp_def] using hcol.mp (hW N hWN)
  rcases hB₂dom c ⟨hc_val, hc_W⟩ with ⟨b, hbB, hbc⟩
  have hcM : c.toPseudoidentity.Holds M := t2_mono (hB₂S hbB).1 hbc M hM (hMB b hbB)
  rw [Type2OmegaCode.h_iff] at hcM; refine (t2C e0 f0 rest he0 hf0 hx2 hy2 M hM).mpr ?_
  simpa [c, List.map_map, Function.comp_def] using hcM

/-- Countable integral-profinite exponents `ℕ ⊔ (ω + ℤ)` used in Type `(1_{ω+ℤ})` bases. -/
inductive OmegaZExp : Type
  | fin : ℕ → OmegaZExp
  | inf : ℤ → OmegaZExp

/-- Embed `ℕ ⊔ (ω + ℤ)` into `ℕ ⊔ (ω + ℤ̂)`. -/
def OmegaZExp.toProf : OmegaZExp → ProfiniteExp
  | .fin m => .fin m
  | .inf c => .inf (c : ProfiniteInt)

/-- Addition on `ℕ ⊔ (ω + ℤ)` compatible with `toProf`. -/
def OmegaZExp.add : OmegaZExp → OmegaZExp → OmegaZExp
  | .fin m, .fin n => .fin (m + n)
  | .fin m, .inf c => .inf ((m : ℤ) + c)
  | .inf c, .fin n => .inf (c + (n : ℤ))
  | .inf c, .inf d => .inf (c + d)
private lemma OmegaZExp.toP_add (u v : OmegaZExp) : (u.add v).toProf = u.toProf.add v.toProf := by
  cases u <;> cases v <;> simp [OmegaZExp.add, OmegaZExp.toProf, ProfiniteExp.add]

/-- Evaluate a Type `(1_ps)` word `x^{e_0} h_1 x^{e_1} ... -/
noncomputable def evalType1Word {M : Type*} [Monoid M] [Finite M] (x : M) : ∀ (es : List
  ProfiniteExp), (Fin (es.length - 1) → M) → M
  | [], _ => 1
  | [e], _ => e.eval x
  | e₁ :: e₂ :: es, hs =>
    e₁.eval x * (hs ⟨0, Nat.succ_pos es.length⟩ * evalType1Word x (e₂ :: es) (fun j => hs j.succ))

/-- Semantic satisfaction of a Type `(1_ps)` pseudoidentity `W(e) = W(f)` (same length). -/
def Type1ProfHolds (e f : List ProfiniteExp) (M : Type) [Monoid M] [Finite M] : Prop := ∃ hlen :
  e.length = f.length, ∀ (x : M) (hs : Fin (e.length - 1) → M), evalType1Word x e hs = evalType1Word
  x f (fun j => hs (j.cast (congrArg (· - 1) hlen.symm)))
private noncomputable abbrev T1Hld := Type1ProfHolds
/-- Implicit operation representing the Type `(1_ps)` word `x^{e_0} h_1 x^{e_1} ... -/
noncomputable def type1WordOp : ∀ (es : List ProfiniteExp), ImplicitOp (es.length - 1 + 1)
  | [] => ImplicitOp.oneOp 1
  | [e] => expToImplicit e ⟨0, Nat.succ_pos 0⟩
  | e₁ :: e₂ :: es =>
    let xIdx : Fin (es.length + 1 + 1) := ⟨0, Nat.succ_pos _⟩
    let hIdx : Fin (es.length + 1 + 1) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    let shift : Fin ((e₂ :: es).length - 1 + 1) → Fin (es.length + 1 + 1) := fun i =>
      if i.1 = 0 then xIdx else ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    (expToImplicit e₁ xIdx).mulOp ((ImplicitOp.proj hIdx).mulOp ((type1WordOp (e₂ :: es)).reindex
      shift))
private lemma t1Op_ev (es : List PExp) (M : Type) [Monoid M] [Finite M] (a : Fin (es.length - 1 + 1)
  → M) : (type1WordOp es).eval M a = evalType1Word (a ⟨0, Nat.succ_pos _⟩) es (fun j => a ⟨j.1 + 1,
  Nat.succ_lt_succ j.2⟩) := by
  induction es with
  | nil => rfl
  | cons e₁ rest ih =>
    cases rest with
    | nil => simp [type1WordOp, evalType1Word, expOp_ev]
    | cons e₂ es =>
      simp only [type1WordOp, evalType1Word, ImplicitOp.mulOp, ImplicitOp.reindex, expOp_ev,
        ImplicitOp.proj]
      congr 2; rw [ih]; refine congrArg (evalType1Word _ (e₂ :: es)) (funext fun j => ?_)
      dsimp only [Function.comp_apply]; have h0 : j.1 + 1 ≠ 0 := by omega
      simp only [h0, ↓reduceIte]; rfl

/-- Explicit code for a Type `(1_{ω+ℤ})` pseudoidentity `W(e) = W(f)` over `ℕ ⊔ (ω + ℤ)`. -/
structure Type1OmegaZCode where
  /-- Left-hand exponent list `[e_0, ..., e_r]` over `ℕ ⊔ (ω + ℤ)`. -/
  lhs : List OmegaZExp
  /-- Right-hand exponent list `[f_0, ..., f_r]` over `ℕ ⊔ (ω + ℤ)`. -/
  rhs : List OmegaZExp
  /-- Equal block count on both sides. -/
  len_eq : lhs.length = rhs.length
  /-- Nonempty exponent lists (`r + 1 ≥ 1`). -/
  nonempty : lhs ≠ []
private abbrev T1Cd := Type1OmegaZCode
/-- Concrete `Pseudoidentity` associated to a `Type1OmegaZCode` (using only `1, *, x^{ω+c}`). -/
noncomputable def Type1OmegaZCode.toPseudoidentity (c : Type1OmegaZCode) : Pseudoidentity :=
  let eP := c.lhs.map OmegaZExp.toProf
  let fP := c.rhs.map OmegaZExp.toProf
  let castIdx : Fin (fP.length - 1 + 1) → Fin (eP.length - 1 + 1) :=
    Fin.cast (congrArg (fun k => k - 1 + 1) ((List.length_map OmegaZExp.toProf).trans
      (c.len_eq.symm.trans (List.length_map OmegaZExp.toProf).symm)))
  { arity := eP.length - 1 + 1
    lhs := type1WordOp eP
    rhs := (type1WordOp fP).reindex castIdx }
private lemma Type1OmegaZCode.h_iff (c : T1Cd) (M : Type) [Monoid M] [Finite M] :
  c.toPseudoidentity.Holds M ↔ T1Hld (c.lhs.map OmegaZExp.toProf) (c.rhs.map OmegaZExp.toProf) M :=
  by
  have hlen : (c.lhs.map OmegaZExp.toProf).length = (c.rhs.map OmegaZExp.toProf).length := by
    simp [c.len_eq]
  constructor
  · intro h; refine ⟨hlen, fun x hs => ?_⟩
    let a : Fin (1 + (c.lhs.length - 1)) → M := fun i =>
      if hi : i.1 = 0 then x else hs ⟨i.1 - 1, by simp; omega⟩
    let a' : Fin ((c.lhs.map OmegaZExp.toProf).length - 1 + 1) → M :=
      fun i => a (i.cast (by simp; omega))
    have ha := h a'; dsimp only [Type1OmegaZCode.toPseudoidentity, ImplicitOp.reindex] at ha
    rw [t1Op_ev, t1Op_ev] at ha; have h0 : a' ⟨0, Nat.succ_pos _⟩ = x := rfl
    have h1 : (fun j : Fin ((c.lhs.map OmegaZExp.toProf).length - 1) =>
        a' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) = hs := funext fun j => by
      dsimp only [a', a, Fin.val_cast]; rw [dif_neg (Nat.succ_ne_zero j.1)]; rfl
    rw [h0, h1] at ha; refine ha.trans (congrArg (evalType1Word _ _) (funext fun j => ?_))
    dsimp only [Function.comp_apply, a', a, Fin.val_cast]; rw [dif_neg (Nat.succ_ne_zero j.1)]
    exact congrArg hs (Fin.ext (Nat.add_sub_cancel j.1 1))
  · rintro ⟨_, h⟩ a
    have ha := h (a ⟨0, Nat.succ_pos _⟩) (fun j => a ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
    have hL := t1Op_ev (c.lhs.map OmegaZExp.toProf) M a
    have hR := t1Op_ev (c.rhs.map OmegaZExp.toProf) M (a ∘ Fin.cast (congrArg (fun k => k - 1 + 1)
      ((List.length_map OmegaZExp.toProf).trans (c.len_eq.symm.trans (List.length_map
      OmegaZExp.toProf).symm))))
    exact hL.trans (ha.trans hR.symm)

/-- A `Type1OmegaZCode` is pure-`ω` if every infinite exponent has integer offset `0` (`x^ω`). -/
def Type1OmegaZCode.IsPureOmega (c : Type1OmegaZCode) : Prop := (∀ u ∈ c.lhs, ∀ d : ℤ, u = .inf d →
  d = 0) ∧ (∀ v ∈ c.rhs, ∀ d : ℤ, v = .inf d → d = 0)
private def rSm (es : List PExp) : ZHat := (es.map ProfiniteExp.rho).sum
private lemma evalType1Word_all_one {M : Type*} [Monoid M] [Finite M] (x : M) : ∀ es : List PExp,
  omegaPow 0 x * evalType1Word (omegaPow 1 x) es (fun _ => 1) = omegaPow (rSm es) x
  | [] => by simp [evalType1Word, rSm]
  | [e] => by simp [evalType1Word, rSm, ProfiniteExp.om0_ev1]
  | e₁ :: e₂ :: es => by
    have ih := evalType1Word_all_one x (e₂ :: es)
    calc omegaPow 0 x * evalType1Word (omegaPow 1 x) (e₁ :: e₂ :: es) (fun _ => 1)
        = (omegaPow 0 x * e₁.eval (omegaPow 1 x)) * (omegaPow 0 x * evalType1Word (omegaPow 1 x) (e₂
          :: es) (fun _ => 1)) := by
          rw [evalType1Word, one_mul, ← mul_assoc, ProfiniteExp.om0_ev1]
          conv_lhs => rw [show omegaPow e₁.rho x = omegaPow e₁.rho x * omegaPow 0 x by
            rw [opM, add_zero]]
          rw [mul_assoc]
      _ = omegaPow (rSm (e₁ :: e₂ :: es)) x := by
          rw [ProfiniteExp.om0_ev1, ih, opM]; simp [rSm]
private lemma eval_omegaPow_one_comm_zero {M : Type*} [Monoid M] [Finite M] (E : PExp) (x : M) :
  E.eval (omegaPow 1 x) * omegaPow 0 x = omegaPow 0 x * E.eval (omegaPow 1 x) := by
  cases E with
  | fin m =>
    induction m with
    | zero => simp [ProfiniteExp.eval]
    | succ k ih =>
      simp only [ProfiniteExp.eval, pow_succ] at ih ⊢
      calc omegaPow 1 x ^ k * omegaPow 1 x * omegaPow 0 x
          = omegaPow 1 x ^ k * (omegaPow 0 x * omegaPow 1 x) := by simp [mul_assoc, opM]
        _ = (omegaPow 1 x ^ k * omegaPow 0 x) * omegaPow 1 x := by simp [mul_assoc]
        _ = omegaPow 0 x * (omegaPow 1 x ^ k * omegaPow 1 x) := by rw [ih, mul_assoc]
  | inf α => simp [ProfiniteExp.eval, opC, opM]
private lemma evT1_1h {M : Type*} [Monoid M] [Finite M] (x h : M) : ∀ (es : List PExp) (t : ℕ), 1 ≤
  t → t < es.length → omegaPow 0 x * evalType1Word (omegaPow 1 x) es (fun j => if j.1 + 1 = t then h
  else 1) * omegaPow 0 x = omegaPow (rSm (es.take t)) x * (h * omegaPow (rSm (es.drop t)) x)
  | [], _, _, ht2 => absurd ht2 (Nat.not_lt_zero _)
  | [_], _, ht1, ht2 => by simp at ht2; omega
  | e₁ :: e₂ :: es, t, ht1, ht2 => by
    have hcomm_all : ∀ ls : List PExp, evalType1Word (omegaPow 1 x) ls (fun _ => 1) * omegaPow 0 x =
      omegaPow 0 x * evalType1Word (omegaPow 1 x) ls (fun _ => 1) := fun ls => by
      induction ls with
      | nil => simp [evalType1Word]
      | cons u us ihu =>
        cases us with
        | nil => exact eval_omegaPow_one_comm_zero u x
        | cons v vs =>
          simp only [evalType1Word, one_mul, mul_assoc, ihu]
          rw [← mul_assoc (u.eval _), eval_omegaPow_one_comm_zero, mul_assoc]
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
    · have htail : (fun j : Fin ((e₂ :: es).length - 1) =>
          if j.succ.1 + 1 = 1 then h else (1 : M)) = fun _ => 1 := funext fun j => by
        simp only [Fin.val_succ]; exact if_neg (by omega)
      rw [evalType1Word, if_pos rfl, htail]
      calc omegaPow 0 x * (e₁.eval (omegaPow 1 x) *
              (h * evalType1Word (omegaPow 1 x) (e₂ :: es) (fun _ => 1))) * omegaPow 0 x
          = (omegaPow 0 x * e₁.eval (omegaPow 1 x)) * (h * (omegaPow 0 x * evalType1Word (omegaPow 1
            x) (e₂ :: es) (fun _ => 1))) := by
            simp only [mul_assoc, hcomm_all]
        _ = omegaPow e₁.rho x * (h * omegaPow (rSm (e₂ :: es)) x) := by
            rw [ProfiniteExp.om0_ev1, evalType1Word_all_one]
        _ = _ := by simp [rSm]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hfn : (fun j : Fin ((e₂ :: es).length - 1) =>
          if j.succ.1 + 1 = t' + 1 then h else (1 : M)) =
          (fun j => if j.1 + 1 = t' then h else 1) := funext fun j => by
        simp only [Fin.val_succ, Nat.succ_inj]
      have hih := evT1_1h x h (e₂ :: es) t' (by omega) (by simp at ht2 ⊢; omega)
      rw [evalType1Word, if_neg (show (0 : ℕ) + 1 ≠ t' + 1 by omega), one_mul, hfn]
      calc omegaPow 0 x * (e₁.eval (omegaPow 1 x) *
              evalType1Word (omegaPow 1 x) (e₂ :: es) (fun j => if j.1 + 1 = t' then h else 1)) *
                omegaPow 0 x
          = (omegaPow 0 x * e₁.eval (omegaPow 1 x)) * (omegaPow 0 x * evalType1Word (omegaPow 1 x)
            (e₂ :: es) (fun j => if j.1 + 1 = t' then h else 1) * omegaPow 0 x) := by
            let W := evalType1Word (omegaPow 1 x) (e₂ :: es)
              (fun j => if j.1 + 1 = t' then h else 1)
            calc omegaPow 0 x * (e₁.eval (omegaPow 1 x) * W) * omegaPow 0 x
                = (omegaPow 0 x * e₁.eval (omegaPow 1 x)) * (W * omegaPow 0 x) := by
                  simp only [mul_assoc]
              _ = omegaPow e₁.rho x * (omegaPow 0 x * W * omegaPow 0 x) := by
                  rw [ProfiniteExp.om0_ev1]
                  have hz : omegaPow e₁.rho x = omegaPow e₁.rho x * omegaPow 0 x := by
                    rw [opM, add_zero]
                  conv_lhs => rw [hz]
                  simp only [mul_assoc]
              _ = _ := by rw [ProfiniteExp.om0_ev1]
        _ = omegaPow (e₁.rho + rSm ((e₂ :: es).take t')) x *
              (h * omegaPow (rSm ((e₂ :: es).drop t')) x) := by
            rw [ProfiniteExp.om0_ev1, hih, ← mul_assoc, opM]
        _ = _ := by simp [rSm]
private lemma t1_perCen {e f : List PExp} (M : Type) [Monoid M] [Finite M] (h : T1Hld e f M) :
  (perId (rSm e - rSm f)).Holds M ∧ ∀ t : ℕ, (cenId (rSm (e.take t) - rSm (f.take
  t))).Holds M := by
  rcases h with ⟨hlen, heq⟩; have hper : (perId (rSm e - rSm f)).Holds M := by
    rw [hPI]; intro x; have h1 := congrArg (omegaPow 0 x * ·) (heq (omegaPow 1 x) (fun _ => 1))
    rw [evalType1Word_all_one, evalType1Word_all_one] at h1
    have h2 := congrArg (· * omegaPow (-rSm f) x) h1; simpa [opM, sub_eq_add_neg] using h2
  refine ⟨hper, fun t => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; rw [hCI]; intro x k; simp [rSm]
  · by_cases htl : e.length ≤ t
    · rw [List.take_of_length_le htl, List.take_of_length_le (hlen ▸ htl)]; rw [hCI]; intro x k
      have hp := (hPI _ M).mp hper x; rw [hp]
    · have ht1 : 1 ≤ t := by omega
      have ht2 : t < e.length := by omega
      rw [hCI]; intro x k
      have h1 := congrArg (fun z => omegaPow 0 x * z * omegaPow 0 x) (heq (omegaPow 1 x) (fun j =>
        if j.1 + 1 = t then k else 1))
      have h1e := evT1_1h x k e t ht1 ht2; have h1f := evT1_1h x k f t ht1 (hlen ▸ ht2)
      simp only [Fin.val_cast] at h1; rw [h1e, h1f] at h1
      have h2 := congrArg (fun z => omegaPow (-rSm (f.take t)) x * z * omegaPow (-rSm (e.drop
        t)) x) h1
      simp only [mul_assoc, opM] at h2
      have hL : omegaPow (-rSm (f.take t)) x * (omegaPow (rSm (e.take t)) x * (k * omegaPow
        (rSm (e.drop t) + -rSm (e.drop t)) x)) = omegaPow (rSm (e.take t) - rSm (f.take
        t)) x * (k * omegaPow 0 x) := by
        simp only [← mul_assoc, opM, add_neg_cancel, sub_eq_add_neg, add_comm]
      have hR_exp : omegaPow (rSm (f.drop t) + -rSm (e.drop t)) x = omegaPow (rSm (e.take
        t) - rSm (f.take t)) x := by
        have hsum_e : rSm (e.take t) + rSm (e.drop t) = rSm e := by
          rw [rSm, rSm, ← List.sum_append, ← List.map_append, List.take_append_drop]; rfl
        have hsum_f : rSm (f.take t) + rSm (f.drop t) = rSm f := by
          rw [rSm, rSm, ← List.sum_append, ← List.map_append, List.take_append_drop]; rfl
        have halg : rSm (f.drop t) + -rSm (e.drop t) = (rSm (e.take t) - rSm (f.take t))
          + -(rSm e - rSm f) := by
          have he' : rSm (e.drop t) = rSm e - rSm (e.take t) := eq_sub_of_add_eq' hsum_e
          have hf' : rSm (f.drop t) = rSm f - rSm (f.take t) := eq_sub_of_add_eq' hsum_f
          rw [he', hf']; abel
        have hp := (hPI _ M).mp hper x
        have hpneg : omegaPow (-(rSm e - rSm f)) x = omegaPow 0 x := by
          calc omegaPow (-(rSm e - rSm f)) x
              = omegaPow (-(rSm e - rSm f)) x * omegaPow 0 x := by rw [opM, add_zero]
            _ = omegaPow (-(rSm e - rSm f)) x * omegaPow (rSm e - rSm f) x := by rw [hp]
            _ = omegaPow 0 x := by rw [opM, neg_add_cancel]
        rw [halg, ← opM, hpneg, opM, add_zero]
      have hR : omegaPow (-rSm (f.take t)) x * (omegaPow (rSm (f.take t)) x * (k * omegaPow
        (rSm (f.drop t) + -rSm (e.drop t)) x)) = omegaPow 0 x * (k * omegaPow (rSm (e.take
        t) - rSm (f.take t)) x) := by
        rw [hR_exp, ← mul_assoc, opM, neg_add_cancel]
      rw [hL, hR] at h2; exact h2
private lemma e1C {M : Type*} [Monoid M] [Finite M] (x : M) {e₁ e₂ : List PExp} (he : e₁ = e₂)
  {g : Fin (e₁.length - 1) → M} {h : Fin (e₂.length - 1) → M} (hgh : ∀ j, g j = h (j.cast (by rw
  [he]))) : evalType1Word x e₁ g = evalType1Word x e₂ h := by
  subst he; exact congrArg (evalType1Word x e₁) (funext hgh)
private lemma ev1_cs {M : Type} [Monoid M] [Finite M] (x : M) (a : PExp) {l : List PExp}
    (hl : l ≠ [])
    (g : Fin ((a :: l).length - 1) → M) : evalType1Word x (a :: l) g = a.eval x *
      (g ⟨0, by cases l with | nil => exact (hl rfl).elim | cons _ _ => exact Nat.succ_pos _⟩ *
        evalType1Word x l fun j => g ⟨j.1 + 1, by
          cases l with | nil => exact (hl rfl).elim | cons _ _ => exact Nat.succ_lt_succ j.2⟩) := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl
private lemma t1T {u v : List PExp} (hlen : u.length = v.length) {M : Type} [Monoid M] [Finite
  M] (hagree : ∀ m (hm : m < u.length), u[m] = v[m]'(hlen ▸ hm) ∨ (∃ α, u[m] = .inf α) ∧ (∃ β,
  v[m]'(hlen ▸ hm) = .inf β)) (hcen : ∀ t, (cenId (rSm (u.take t) - rSm (v.take t))).Holds M)
  (hper : (perId (rSm u - rSm v)).Holds M) :
    T1Hld u v M := by
  classical
  have hrcs : ∀ (z : PExp) (zs : List PExp), rSm (z :: zs) = z.rho + rSm zs := fun _ _ =>
    List.sum_cons
  refine ⟨hlen, ?_⟩
  suffices ∀ (L : ℕ) (u v : List PExp) (hl : u.length = v.length), u.length = L → (∀ m (hm : m <
    u.length), u[m] = v[m]'(hl ▸ hm) ∨ (∃ α, u[m] = .inf α) ∧ (∃ β, v[m]'(hl ▸ hm) = .inf β)) → (∀
    t, (cenId (rSm (u.take t) - rSm (v.take t))).Holds M) → (perId (rSm u - rSm
    v)).Holds M → ∀ (x : M) (hs : Fin (u.length - 1) → M), evalType1Word x u hs = evalType1Word x v
    fun j => hs (j.cast (congrArg (· - 1) hl.symm)) from this u.length u v hlen rfl hagree hcen hper
  clear hlen hagree hcen hper u v; intro L; induction L with
  | zero => intro u v hl hL _ _ _ _ _; cases u <;> cases v <;> first | rfl | nomatch hL
  | succ L ih =>
    intro u v hl hL hag hc hp x hs; cases u with | nil => cases hL | cons a as =>
    cases v with | nil => cases hl | cons b bs =>
    have hlas := Nat.succ.inj hl; have hLas := Nat.succ.inj hL; by_cases hab : a = b
    · subst hab; cases as with
      | nil => cases bs <;> [rfl; cases hlas]
      | cons a₂ as' => cases bs with | nil => cases hlas | cons b₂ bs' =>
        exact congrArg (a.eval x * ·) (congrArg (hs ⟨0, by simp⟩ * ·) (ih _ _ hlas hLas
          (fun m hm => hag (m + 1) (Nat.succ_lt_succ hm))
          (fun t => by simpa [List.take_succ_cons, hrcs, add_sub_add_left_eq_sub] using hc (t + 1))
          (by simpa [hrcs, add_sub_add_left_eq_sub] using hp) x fun j => hs j.succ))
    · rcases (hag 0 (Nat.succ_pos _)).resolve_left hab with ⟨⟨α, rfl⟩, ⟨β, rfl⟩⟩; let δ := α - β
      by_cases hnx : ∃ k, ∃ hk : k < as.length, (∃ α', as[k] = .inf α') ∧ (∃ β', (bs[k]'(hlas ▸ hk))
        = .inf β')
      · let k := Nat.find hnx; rcases Nat.find_spec hnx with ⟨hk, ⟨α', hα'⟩, β', hβ'⟩
        let as' := as.set k (.inf (α' + δ))
        have hsp : ∀ ξ, as.set k (.inf ξ) = as.take k ++ .inf ξ :: as.drop (k + 1) := fun ξ => by
          conv_lhs => rw [← List.take_append_drop k (as.set k (.inf ξ))]
          have htk : (as.set k (.inf ξ)).take k = as.take k := List.ext_getElem (by simp)
            fun i hi _ => by
              rw [List.getElem_take, List.getElem_take, List.getElem_set_ne]
              simp only [List.length_take, lt_min_iff] at hi; omega
          have hdp : (as.set k (.inf ξ)).drop k = .inf ξ :: as.drop (k + 1) :=
            List.ext_getElem (by simp; omega) fun i hi _ => by
              cases i with
              | zero => simp
              | succ i =>
                simp only [List.getElem_drop, List.getElem_cons_succ]
                rw [List.getElem_set_ne (by omega)]
                simp only [show k + (i + 1) = k + 1 + i by omega]
          rw [htk, hdp]
        have hmid : ∀ (ps tl : List PExp) (g : Fin (ps.length + 1 + tl.length) → M), ∃ H R : M,
            ∀ η ξ : ZHat, evalType1Word x (.inf η :: (ps ++ .inf ξ :: tl))
              (fun j => g (j.cast (by simp; omega))) =
              omegaPow η x * (H * omegaPow 0 x) * omegaPow ξ x * R := fun ps tl => by
          induction ps with
          | nil => intro g; cases tl with
            | nil => exact ⟨g 0, 1, fun η ξ => by
                simp [evalType1Word, ProfiniteExp.eval, mul_assoc, opM]⟩
            | cons d tl' => refine ⟨g 0, g ⟨1, by simp⟩ * evalType1Word x (d :: tl')
                fun j => g ⟨j.1 + 2, by have := j.2; simp at this ⊢; omega⟩, fun η ξ => ?_⟩
                            dsimp only [List.nil_append, evalType1Word, ProfiniteExp.eval]
                            simp only [← mul_assoc]; congr 2; simp [mul_assoc, opM]
          | cons p ps ihp =>
            intro g; rcases ihp (fun j => if j.1 = 0 then g 0 * p.eval x * g ⟨1, by simp; omega⟩
              else g ⟨j.1 + 1, by simp; omega⟩) with ⟨H, R, hH⟩
            refine ⟨H, R, fun η ξ => ?_⟩; rw [← hH η ξ]
            rw [ev1_cs x (.inf η) (by simp),
              show evalType1Word x ((p :: ps) ++ .inf ξ :: tl) _ =
                evalType1Word x (p :: (ps ++ .inf ξ :: tl)) _ from rfl,
              ev1_cs x p (by simp), ev1_cs x (.inf η) (by simp)]
            dsimp only [Fin.val_cast]; rw [if_pos rfl]; simp only [mul_assoc]
            refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (e1C x rfl fun j => ?_))))
            dsimp
        rcases hmid (as.take k) (as.drop (k + 1)) (fun j => hs (j.cast (by simp; omega))) with ⟨H,
          R, hH⟩
        have hcd := (hCI δ M).mp (by simpa [rSm, ProfiniteExp.rho, δ] using hc 1) x H
        have hst : evalType1Word x (.inf α :: as) hs = evalType1Word x (.inf β :: as') fun j => hs
          (j.cast (by simp [as'])) := by
          have ha0 : as = as.take k ++ .inf α' :: as.drop (k + 1) := by
            have h1 := hsp α'; rw [← hα', List.set_getElem_self] at h1; exact hα' ▸ h1
          refine ((e1C x (congrArg _ ha0) fun _ => rfl).trans (hH α α')).trans (Eq.trans ?_
            ((e1C x (congrArg _ (hsp _)) fun _ => rfl).trans (hH β (α' + δ))).symm)
          have h1 : omegaPow α x * (H * omegaPow 0 x) = omegaPow β x * (H * omegaPow δ x) := by
            rw [show α = β + δ by dsimp [δ]; abel, ← opM, mul_assoc, hcd,
              ← mul_assoc, opM, add_zero]
          rw [h1]; simp only [mul_assoc, opM, zero_add, add_comm δ α']
        have hrs : ∀ t, rSm (as'.take t) = rSm (as.take t) + if k < t then δ else 0 := fun t
          => by
            have : ∀ (ls : List PExp) (i : ℕ) (hi : i < ls.length) (α₀ : ZHat), ls[i] = .inf α₀ → ∀
              s, rSm ((ls.set i (.inf (α₀ + δ))).take s) = rSm (ls.take s) + if i < s then δ
              else 0 := fun ls => by
              induction ls with
              | nil => intro _ h; cases h
              | cons e ls ihl => intro i hi α₀ he s; cases s with
                | zero => simp [rSm]
                | succ s => cases i with
                  | zero => dsimp at he; subst he; simp [List.take_succ_cons, hrcs,
                      ProfiniteExp.rho]; abel
                  | succ i => simp only [List.set_cons_succ, List.take_succ_cons, hrcs,
                      ihl i (Nat.lt_of_succ_lt_succ hi) α₀ he s, Nat.succ_lt_succ_iff, add_assoc]
            exact this as k hk α' hα' t
        have hih := ih as' bs (by simpa [as'] using hlas) (by simpa [as'] using hLas)
          (fun m hm => by
            by_cases em : k = m
            · subst em; exact Or.inr ⟨⟨α' + δ, by simp [as']⟩, ⟨β', hβ'⟩⟩
            · have hma : m < as.length := by simpa [as'] using hm
              simpa [as', List.getElem_set, em] using hag (m + 1) (Nat.succ_lt_succ hma))
          (fun t => by
            rw [hrs t]; split_ifs with hkt
            · simpa [List.take_succ_cons, hrcs, ProfiniteExp.rho, show rSm (as.take t) + δ -
              rSm (bs.take t) =
                  α + rSm (as.take t) - (β + rSm (bs.take t)) by dsimp [δ]; abel] using hc (t
                      + 1)
            · have he : as.take t = bs.take t := List.ext_getElem (by simp [hlas]) fun m h1 _ => by
                have hm : m < k := by simp at h1; omega
                simpa using (hag (m + 1) (Nat.succ_lt_succ (lt_trans hm hk))).resolve_right fun hr
                  => Nat.find_min hnx hm ⟨lt_trans hm hk, hr⟩
              rw [add_zero, he, sub_self]; exact (hCI 0 M).mpr fun _ _ => rfl)
          (by have h0 := hrs as.length
              rw [List.take_of_length_le (by simp [as']), List.take_length, if_pos hk] at h0
              simpa [hrcs, ProfiniteExp.rho, h0, show rSm as + δ - rSm bs =
                α + rSm as - (β + rSm bs) by dsimp [δ]; abel] using hp)
          x fun j => hs ⟨j.1 + 1, by have := j.2; simp [as'] at this; omega⟩
        refine hst.trans ?_
        have has0 : 0 < as.length := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
        rw [ev1_cs x _ (fun h => by
            have := congrArg List.length h
            simp only [as', List.length_set, List.length_nil] at this
            omega),
          ev1_cs x _ (fun h => by
            have := congrArg List.length h; simp only [← hlas, List.length_nil] at this; omega)]
        exact congrArg _ (congrArg _ ((e1C x rfl fun _ => rfl).trans (hih.trans (e1C x rfl
          fun _ => rfl))))
      · have : as = bs := List.ext_getElem hlas fun m h1 _ =>
          (hag (m + 1) (Nat.succ_lt_succ h1)).resolve_right fun hr => hnx ⟨m, h1, hr⟩
        subst this; have h1 : (perId δ).Holds M := by
          simpa [hrcs, ProfiniteExp.rho, show α + rSm as - (β + rSm as) = δ by
            dsimp [δ]; abel] using hp
        have he : omegaPow α x = omegaPow β x := by
          simpa [δ, opM, sub_add_cancel] using congrArg (· * omegaPow β x) ((hPI δ M).mp h1
            x)
        cases as <;> simp [evalType1Word, ProfiniteExp.eval, he]
private def ProfiniteExp.isInf : PExp → Bool
  | .fin _ => false
  | .inf _ => true
private def fNt : PExp → ℤ
  | .fin k => k
  | .inf _ => 0
private def mkPA : ℤ → List PExp → List PExp → List OmegaZExp
  | _, [], _ => []
  | _, _, [] => []
  | c, a :: as, .fin kb :: bs => .fin kb :: mkPA (c + (fNt a - kb)) as bs
  | c, a :: as, .inf _ :: bs =>
    let c' := c + fNt a
    if bs.any ProfiniteExp.isInf then .inf c' :: mkPA 0 as bs
    else .inf (c' + (as.zipWith (fun u v => fNt u - fNt v) bs).sum) :: mkPA 0 as bs
private lemma mpL : ∀ c (u v : List PExp), u.length = v.length → (mkPA c u v).length = v.length
  | _, [], [], _ => rfl
  | _, _ :: _, [], h => nomatch h
  | _, [], _ :: _, h => nomatch h
  | _, _ :: as, .fin _ :: bs, h => congrArg Nat.succ (mpL _ as bs (Nat.succ.inj h))
  | _, _ :: as, .inf _ :: bs, h => by
    dsimp only [mkPA]; split_ifs <;>
      exact congrArg Nat.succ (mpL 0 as bs (Nat.succ.inj h))
private def mPt (a b : List PExp) : List OmegaZExp := mkPA 0 a b
private lemma mpS (a b : List PExp) (hlen : a.length = b.length) (ha_pure : ∀ m (hm : m <
  a.length), (∃ k, a[m] = .fin k) ∨ a[m] = .inf 0) (hsub : ∀ m (hm : m < a.length), a[m].isInf =
  true → (b[m]'(hlen ▸ hm)).isInf = true) (hexP : ∃ m, ∃ hm : m < b.length, b[m].isInf = true) :
    let bt := mPt a b
    bt.length = b.length ∧
    ∀ (M : Type) [Monoid M] [Finite M], (∀ t, (cenId (rSm (a.take t) - rSm (b.take t))).Holds
      M) → (perId (rSm a - rSm b)).Holds M → T1Hld b (bt.map OmegaZExp.toProf) M := by
  let fd : PExp → PExp → ℤ := fun u v => fNt u - fNt v
  have hfsum : ∀ (p q : List PExp) (h : p.length = q.length), (∀ m (hm : m < p.length), p[m].isInf =
    true → (q[m]'(h ▸ hm)).isInf = true) → q.any ProfiniteExp.isInf = false → (((p.zipWith fd q).sum
    : ℤ) : ZHat) = rSm p - rSm q := by
    intro p; induction p with
    | nil => intro q h _ _; cases q <;> [simp [rSm]; cases h]
    | cons x ps ih =>
      intro q h hs hq; cases q with | nil => cases h | cons y qs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hq
      cases y with | inf _ => cases hq.1 | fin ky =>
      cases x with
      | inf _ => cases hs 0 (Nat.succ_pos _) rfl
      | fin kx =>
        have hrec := ih qs (Nat.succ.inj h) (fun m hm => hs (m + 1) (Nat.succ_lt_succ hm)) hq.2
        simp only [rSm, List.map_cons, List.sum_cons, List.zipWith_cons_cons, Int.cast_add, fd,
          fNt, Int.cast_sub, Int.cast_natCast, ProfiniteExp.rho] at hrec ⊢
        rw [hrec]; abel
  have hfeq : ∀ (c : ℤ) (p q : List PExp), p.length = q.length → q.any ProfiniteExp.isInf = false →
    (mkPA c p q).map OmegaZExp.toProf = q := by
    intro c p; induction p generalizing c with
    | nil => intro q h _; cases q <;> [rfl; cases h]
    | cons x ps ih =>
      intro q h hq; cases q with | nil => cases h | cons y qs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hq
      cases y with | inf _ => cases hq.1 | fin ky =>
      exact congrArg _ (ih _ qs (Nat.succ.inj h) hq.2)
  have hcs : ∀ (z : PExp) (zs : List PExp), rSm (z :: zs) = z.rho + rSm zs := fun _ _ =>
    List.sum_cons
  have haux : ∀ (u v : List PExp) (hl : u.length = v.length) (_ : ∀ m (hm : m < u.length), (∃ k,
    u[m] = .fin k) ∨ u[m] = .inf 0) (_ : ∀ m (hm : m < u.length), u[m].isInf = true → (v[m]'(hl ▸
    hm)).isInf = true) (c : ℤ),
      let rP := (mkPA c u v).map OmegaZExp.toProf
      (∀ m (hm : m < v.length),
        let _ : m < rP.length := by simp [rP, mpL c u v hl, hm]
        v[m] = rP[m] ∨ (∃ α, v[m] = .inf α) ∧ (∃ β, rP[m] = .inf β)) ∧
      (v.any ProfiniteExp.isInf = true → rSm rP - rSm v = c + (rSm u - rSm v)) ∧
      (∀ t, let d := rSm (rP.take t) - rSm (v.take t)
        d = 0 ∨ (∃ s, d = c + (rSm (u.take s) - rSm (v.take s))) ∨ d = c + (rSm u - rSm
          v)) := fun u => by
    induction u with
    | nil =>
      intro v hl _ _ _; cases v with
      | nil =>
        exact And.intro (fun _ h => (Nat.not_lt_zero _ h).elim)
          (And.intro (fun h => Bool.noConfusion h) fun _ => Or.inl (sub_self _))
      | cons _ _ => cases hl
    | cons x us ih =>
      intro v hl hp hs c; cases v with | nil => cases hl | cons y vs =>
      have hl' := Nat.succ.inj hl; have hp' := fun m hm => hp (m + 1) (Nat.succ_lt_succ hm)
      have hs' := fun m hm => hs (m + 1) (Nat.succ_lt_succ hm)
      have hxr : ((fNt x : ℤ) : ZHat) = x.rho := by
        rcases hp 0 (Nat.succ_pos _) with ⟨_, rfl⟩ | rfl <;> simp [fNt, ProfiniteExp.rho]
      cases y with
      | fin ky =>
        rcases ih vs hl' hp' hs' (c + (fNt x - ky)) with ⟨hag, htot, htk⟩
        refine ⟨fun m hm => by cases m <;> [exact Or.inl rfl; exact hag _ (Nat.lt_of_succ_lt_succ
            hm)],
          fun ha => by
            have ht := htot (by simpa [ProfiniteExp.isInf] using ha)
            simp only [mkPA, List.map_cons, hcs, OmegaZExp.toProf, ProfiniteExp.rho, Int.cast_add,
              Int.cast_sub, Int.cast_natCast, hxr] at ht ⊢
            rw [add_sub_add_left_eq_sub, ht]; abel,
          fun t => by cases t with
            | zero => exact Or.inl (sub_self _)
            | succ t =>
              simp only [mkPA, List.map_cons, List.take_succ_cons, OmegaZExp.toProf, hcs,
                add_sub_add_left_eq_sub]
              refine (htk t).imp id fun h => h.imp (fun ⟨s, he⟩ => ⟨s + 1, ?_⟩) fun he => ?_
              · rw [he]
                simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hxr, ProfiniteExp.rho]
                abel
              · rw [he, List.take_succ_cons, List.take_succ_cons, hcs, hcs]
                simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hxr, ProfiniteExp.rho]
                abel⟩
      | inf β =>
        rcases ih vs hl' hp' hs' 0 with ⟨hag, htot, htk⟩
        have hnf : vs.any ProfiniteExp.isInf = false → (((c + fNt x + (us.zipWith fd vs).sum : ℤ)
          : ZHat) + rSm vs) - (β + rSm vs) = c + (x.rho + rSm us - (β + rSm vs)) := fun
          hvf => by
          rw [Int.cast_add, Int.cast_add, hxr, hfsum us vs hl' hs' hvf]; abel
        refine ⟨fun m hm => by cases m with
            | zero => refine Or.inr ⟨⟨β, rfl⟩, ?_⟩; dsimp [mkPA]; split_ifs <;> exact ⟨_, rfl⟩
            | succ m => dsimp [mkPA]; split_ifs <;> exact hag m (Nat.lt_of_succ_lt_succ hm),
          fun _ => by
            by_cases hvb : vs.any ProfiniteExp.isInf = true
            · have ht := htot hvb; simp only [Int.cast_zero, zero_add] at ht
              simp only [mkPA, hvb, ↓reduceIte, List.map_cons, hcs, OmegaZExp.toProf,
                ProfiniteExp.rho, Int.cast_add, hxr]
              rw [show ∀ p q r s : ZHat, (p + q) - (r + s) = p - r + (q - s) by intros; abel, ht]
              abel
            · have hvf := Bool.eq_false_iff.mpr hvb
              dsimp only [mkPA]; rw [if_neg (by simp [hvf]), List.map_cons, hcs, hcs,
                OmegaZExp.toProf, ProfiniteExp.rho, ProfiniteExp.rho, hfeq 0 us vs hl' hvf]
              exact hnf hvf,
          fun t => by cases t with
            | zero => exact Or.inl (sub_self _)
            | succ t =>
              by_cases hvb : vs.any ProfiniteExp.isInf = true
              · change _ = 0 ∨ _
                simp only [mkPA, hvb, ↓reduceIte, List.map_cons, List.take_succ_cons, hcs,
                  OmegaZExp.toProf, ProfiniteExp.rho, Int.cast_add, hxr]
                rw [show ∀ p q r s : ZHat, (p + q) - (r + s) = p - r + (q - s) by intros; abel]
                rcases htk t with h0 | ⟨s, he⟩ | he
                · refine Or.inr (Or.inl ⟨1, ?_⟩)
                  have hz : rSm [] = 0 := rfl
                  simp only [h0, List.take_succ_cons, List.take_zero, hcs, hz, ProfiniteExp.rho];
                      abel
                · refine Or.inr (Or.inl ⟨s + 1, ?_⟩)
                  simp only [he, Int.cast_zero, zero_add, List.take_succ_cons, hcs,
                      ProfiniteExp.rho]; abel
                · refine Or.inr (Or.inr ?_)
                  simp only [Int.cast_zero, zero_add] at he
                  rw [he]; abel
              · have hvf := Bool.eq_false_iff.mpr hvb; refine Or.inr (Or.inr ?_)
                simp only [mkPA, hvf, Bool.false_eq_true, ↓reduceIte, List.map_cons,
                  List.take_succ_cons, hcs, OmegaZExp.toProf, ProfiniteExp.rho, hfeq 0 us vs hl'
                  hvf, Int.cast_add, hxr]; rw [hfsum us vs hl' hs' hvf]; abel⟩
  have hbl : (mPt a b).length = b.length := mpL 0 a b hlen
  refine ⟨hbl, fun M _ _ hcen hper => ?_⟩
  rcases haux a b hlen ha_pure hsub 0 with ⟨hag, htot, htk⟩
  have hany : b.any ProfiniteExp.isInf = true := by
    rcases hexP with ⟨m, hm, h⟩; exact List.any_eq_true.mpr ⟨b[m], List.getElem_mem hm, h⟩
  have hneg_c : ∀ δ, (cenId δ).Holds M → (cenId (-δ)).Holds M := fun δ h => (hCI (-δ) M).mpr
    fun x y => by
      have hc := (hCI δ M).mp h x y; rw [cCI] at hc ⊢; simp [rzn, hc]
  have hneg_p : ∀ δ, (perId δ).Holds M → (perId (-δ)).Holds M := fun δ h => (hPI (-δ) M).mpr
    fun x => by
      have hp := (hPI δ M).mp h x; rw [op0] at hp ⊢; simp [rzn, hp]
  refine t1T (by simp [hbl]) hag (fun t => ?_) ?_
  · rw [show rSm (b.take t) - rSm (((mPt a b).map OmegaZExp.toProf).take t) =
      -(rSm (((mPt a b).map OmegaZExp.toProf).take t) - rSm (b.take t)) by abel]
    refine hneg_c _ ?_
    dsimp only [mPt]; rcases htk t with h0 | ⟨s, he⟩ | he
    · rw [h0]; exact (hCI 0 M).mpr fun _ _ => rfl
    · rw [he, Int.cast_zero, zero_add]; exact hcen s
    · rw [he, Int.cast_zero, zero_add]; exact per_cen hper
  · dsimp only [mPt]
    rw [show rSm b - rSm ((mkPA 0 a b).map OmegaZExp.toProf) =
      -(rSm ((mkPA 0 a b).map OmegaZExp.toProf) - rSm b) by abel,
      htot hany, Int.cast_zero, zero_add]
    exact hneg_p _ hper
private def sIf : List PExp → List PExp → Bool → List PExp
  | [], _, _ => []
  | e :: es, [], _ => e :: es
  | e :: es, .fin _ :: rs, neg => e :: sIf es rs neg
  | e :: es, .inf α :: rs, neg => e.add (.inf (if neg then -α else α)) :: sIf es rs neg
private lemma siL : ∀ (l ref : List PExp) (neg : Bool), (sIf l ref neg).length = l.length
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: es, .fin _ :: rs, neg => congrArg Nat.succ (siL es rs neg)
  | _ :: es, .inf _ :: rs, neg => congrArg Nat.succ (siL es rs neg)
private lemma sIG : ∀ (l ref : List PExp) (neg : Bool) (m : ℕ) (hm : m < l.length), (sIf l
  ref neg)[m]'(by rwa [siL]) = if hr : m < ref.length then
          match ref[m] with
          | .fin _ => l[m]
          | .inf α => l[m].add (.inf (if neg then -α else α))
        else l[m]
  | [], _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _ => by simp [sIf]
  | _ :: _, .fin _ :: _, _, 0, _ => by simp [sIf]
  | _ :: _, .inf _ :: _, _, 0, _ => by simp [sIf]
  | _ :: es, .fin _ :: rs, neg, m + 1, hm => by
    simpa [sIf, Nat.succ_lt_succ_iff] using sIG es rs neg m (Nat.lt_of_succ_lt_succ hm)
  | _ :: es, .inf _ :: rs, neg, m + 1, hm => by
    simpa [sIf, Nat.succ_lt_succ_iff] using sIG es rs neg m (Nat.lt_of_succ_lt_succ hm)
private lemma sIH : ∀ (ref : List PExp) (neg : Bool) {e f : List PExp} (M : Type) [Monoid M]
  [Finite M], T1Hld e f M → T1Hld (sIf e ref neg) (sIf f ref neg) M := by
  have hfac : ∀ (k : ℕ) (r : List PExp) (neg : Bool) (M : Type) [Monoid M] [Finite M] (x : M) (g :
    Fin k → M), ∃ (g' : Fin k → M) (suf : M), ∀ (l : List PExp) (hl : l.length = k + 1),
    evalType1Word x (sIf l r neg) (fun j => g (j.cast (by simp [siL, hl]))) = evalType1Word
    x l (fun j => g' (j.cast (by simp [hl]))) * suf := fun k => by
    induction k with
    | zero =>
      intro r neg M _ _ x _; let suf : M := match r with
        | .inf α :: _ => omegaPow (if neg then -α else α) x
        | _ => 1
      refine ⟨Fin.elim0, suf, fun l hl => ?_⟩
      rcases l with _ | ⟨e, _ | _⟩ <;> [cases hl; skip; cases hl]
      cases r with
      | nil => simp [sIf, evalType1Word, suf]
      | cons a rs => cases a; · simp [sIf, evalType1Word, suf]
                     · dsimp [sIf, evalType1Word, suf]; rw [ProfiniteExp.ev_add]; rfl
    | succ k ih =>
      intro r neg M _ _ x g; let δ : M := match r with
        | .inf α :: _ => omegaPow (if neg then -α else α) x
        | _ => 1
      rcases ih r.tail neg M x (fun j => g j.succ) with ⟨g', suf, htl⟩
      refine ⟨Fin.cases (δ * g 0) g', suf, fun l hl => ?_⟩
      rcases l with _ | ⟨e, _ | ⟨e₂, es⟩⟩ <;> [cases hl; cases hl; skip]
      have hrec := htl (e₂ :: es) (Nat.succ.inj hl)
      have hc1 : ∀ (hd : PExp) (r' : List PExp), evalType1Word x (hd :: sIf (e₂ :: es) r' neg)
        (fun j => g (j.cast (by simp [siL]; have := Nat.succ.inj hl; simp at this ⊢; omega)))
        = hd.eval x * (g 0 * evalType1Word x (sIf (e₂ :: es) r' neg) (fun j => g ((j.cast (by simp
        [siL, Nat.succ.inj hl])).succ))) := by
        intro hd r'
        have : ∀ (l : List PExp) (hl' : l.length = (e₂ :: es).length), evalType1Word x (hd :: l)
          (fun j => g (j.cast (by simp [hl']; have := Nat.succ.inj hl; simp at this ⊢; omega))) =
            hd.eval x * (g 0 * evalType1Word x l fun j => g ⟨j.1 + 1, by
              have := j.2; have := Nat.succ.inj hl; omega⟩) :=
          fun l hl' => by cases l with | nil => cases hl' | cons b bs =>
            dsimp only [evalType1Word]
            exact congrArg (hd.eval x * ·) (congrArg₂ (· * ·) (congrArg g (Fin.ext rfl)) (e1C x
              rfl fun _ => congrArg g (Fin.ext rfl)))
        exact this _ (siL _ _ _)
      have hc2 : evalType1Word x (e :: e₂ :: es) (fun j => Fin.cases (δ * g 0) g' (j.cast (by simp
        [hl]))) = e.eval x * ((δ * g 0) * evalType1Word x (e₂ :: es) (fun j => g' (j.cast (by simp
        [Nat.succ.inj hl])))) := by
        dsimp only [evalType1Word]
        exact congrArg (e.eval x * ·) (congrArg₂ (· * ·) rfl (e1C x rfl fun _ => rfl))
      rw [hc2]; cases r with
      | nil =>
        dsimp only [List.tail_nil] at hrec; dsimp only [sIf, δ]
        rw [one_mul]; exact (hc1 e []).trans (by rw [hrec]; simp only [mul_assoc])
      | cons a rs =>
        cases a <;> dsimp only [List.tail_cons] at hrec <;> dsimp only [sIf, δ]
        · rw [one_mul]; exact (hc1 e rs).trans (by rw [hrec]; simp only [mul_assoc])
        · exact (hc1 _ rs).trans (by
            rw [ProfiniteExp.ev_add, hrec]; dsimp only [ProfiniteExp.eval]; simp only [mul_assoc])
  intro ref neg e f M _ _ ⟨hl, hef⟩; refine ⟨by simp [siL, hl], fun x hs => ?_⟩
  cases e with
  | nil => cases f <;> [rfl; cases hl]
  | cons a as =>
    rcases hfac as.length ref neg M x (fun j => hs (j.cast (by simp [siL]))) with ⟨g', suf,
      hsp⟩
    have h1 := hsp (a :: as) rfl; have h2 := hsp f (hl.symm.trans rfl)
    exact ((e1C x rfl fun _ => rfl).trans h1).trans ((congrArg (· * suf) (hef x g')).trans
      (h2.symm.trans (e1C x rfl fun _ => rfl)))
private lemma shInf_slf (a : List PExp) :
    (a.map (fun E => match E with | .fin m => OmegaZExp.fin m | .inf _ => .inf 0)).map
      OmegaZExp.toProf = sIf a a true := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [sIf, OmegaZExp.toProf, ProfiniteExp.add, ih]
private lemma shInf_can : ∀ a : List PExp, sIf (sIf a a true) a false = a
  | [] => rfl
  | .fin _ :: xs => congrArg _ (shInf_can xs)
  | .inf α :: xs => by simp [sIf, ProfiniteExp.add, shInf_can xs]
private def pNO : PExp → OmegaZExp
  | .fin m => .fin m
  | .inf _ => .inf 0
private lemma t1_trans {a b c : List PExp} {M : Type} [Monoid M] [Finite M] (h1 : T1Hld a b M) (h2 :
  T1Hld b c M) : T1Hld a c M := ⟨h1.1.trans h2.1, fun x hs =>
    (h1.2 x hs).trans (by simpa using h2.2 x (fun j => hs (j.cast (by rw [h1.1]))))⟩
private lemma t1S {a b : List PExp} {M : Type} [Monoid M] [Finite M] (h1 : T1Hld a b M) : T1Hld
  b a M :=
  ⟨h1.1.symm, fun x hs => by simpa using (h1.2 x (fun j => hs (j.cast (by rw [h1.1])))).symm⟩
private lemma t1_sh1 (W : MonPV) (γ₀ γ₁ : ZHat) (hγ₀ : ∀ γ, W.Satisfies (perId γ) → ∀ (M : Type)
  [Monoid M] [Finite M], (perId γ₀).Holds M → (perId γ).Holds M) (hγ₁ : ∀ γ, W.Satisfies (cenId γ) →
  ∀ (M : Type) [Monoid M] [Finite M], (cenId γ₁).Holds M → (cenId γ).Holds M) {a b : List PExp}
  (hane : a ≠ []) (hab : a.length = b.length) (hWab : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N →
  T1Hld a b N) (M : Type) [Monoid M] [Finite M] (hM₀ : (perId γ₀).Holds M) (hM₁ : (cenId γ₁).Holds
  M) (hMT₁ : ∀ c : T1Cd, W.Satisfies c.toPseudoidentity → c.toPseudoidentity.Holds M) :
    T1Hld (sIf a a true) (sIf b a true) M := by
  let a' := sIf a a true; let b' := sIf b a true
  have ha_pi : (a.map pNO).map OmegaZExp.toProf = a' := by
    simpa [show pNO = fun E => match E with | .fin m => OmegaZExp.fin m | .inf _ => .inf 0
      from funext fun x => by cases x <;> rfl] using shInf_slf a
  have hlen : a'.length = b'.length := by simp [a', b', siL, hab]
  by_cases hinf : ∃ m, ∃ hm : m < b'.length, b'[m].isInf = true
  · have hsp := mpS a' b' hlen (fun m hm => by
        have hma : m < a.length := by simpa [a', siL] using hm
        dsimp only [a']; rw [sIG a a true m hma, dif_pos hma]
        cases a[m] <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr (by simp [ProfiniteExp.add])])
      (fun m hm hi => by
        have hma : m < a.length := by simpa [a', siL] using hm
        dsimp only [a', b'] at hi ⊢; rw [sIG a a true m hma, dif_pos hma] at hi
        rw [sIG b a true m (hab ▸ hma), dif_pos hma]
        cases ha : a[m]; · rw [ha] at hi; cases hi
        · cases b[m]'(hab ▸ hma) <;> rfl) hinf
    let c : T1Cd := ⟨a.map pNO, mPt a' b',
      by rw [List.length_map, hsp.1]; simp [b', siL, hab],
      fun h => hane (List.map_eq_nil_iff.mp h)⟩
    have hcM := (Type1OmegaZCode.h_iff c M).mp (hMT₁ c fun N _ _ hN => by
      have hL := sIH a true N (hWab N hN); rcases t1_perCen N hL with ⟨hp, hc⟩
      rw [Type1OmegaZCode.h_iff]; change T1Hld ((a.map pNO).map OmegaZExp.toProf) _ N
      rw [ha_pi]; exact t1_trans hL (hsp.2 N hc hp))
    change T1Hld ((a.map pNO).map OmegaZExp.toProf) _ M at hcM; rw [ha_pi] at hcM
    exact t1_trans hcM (t1S (hsp.2 M (fun t => hγ₁ _ (fun N _ _ hN =>
        (t1_perCen N (sIH a true N (hWab N hN))).2 t) M hM₁)
      (hγ₀ _ (fun N _ _ hN =>
        (t1_perCen N (sIH a true N (hWab N hN))).1) M hM₀)))
  · have hb_pi : (b'.map pNO).map OmegaZExp.toProf = b' := List.ext_getElem (by simp) fun m _ hm
    => by
        cases hbm : b'[m] with
        | fin k => simp [hbm, pNO, OmegaZExp.toProf]
        | inf α => exact (hinf ⟨m, hm, by simp [hbm, ProfiniteExp.isInf]⟩).elim
    let c : T1Cd := ⟨a.map pNO, b'.map pNO,
      by simp [b', siL, hab], fun h => hane (List.map_eq_nil_iff.mp h)⟩
    have hcM := (Type1OmegaZCode.h_iff c M).mp (hMT₁ c fun N _ _ hN => by
      rw [Type1OmegaZCode.h_iff]
      change T1Hld ((a.map pNO).map OmegaZExp.toProf) ((b'.map pNO).map OmegaZExp.toProf) N
      rw [ha_pi, hb_pi]; exact sIH a true N (hWab N hN))
    have hcM : T1Hld ((a.map pNO).map OmegaZExp.toProf)
      ((b'.map pNO).map OmegaZExp.toProf) M := hcM
    rwa [ha_pi, hb_pi] at hcM
private lemma t1_elim (W : MonPV) (γ₀ γ₁ : ZHat) (hγ₀ : ∀ γ, W.Satisfies (perId γ) → ∀ (M : Type)
  [Monoid M] [Finite M], (perId γ₀).Holds M → (perId γ).Holds M) (hγ₁ : ∀ γ, W.Satisfies (cenId γ) →
  ∀ (M : Type) [Monoid M] [Finite M], (cenId γ₁).Holds M → (cenId γ).Holds M) (e f : List PExp) (hne
  : e ≠ []) (hW : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld e f N) (M : Type) [Monoid M]
  [Finite M] (hM₀ : (perId γ₀).Holds M) (hM₁ : (cenId γ₁).Holds M) (hMT₁ : ∀ c : T1Cd, W.Satisfies
  c.toPseudoidentity → c.toPseudoidentity.Holds M) :
    T1Hld e f M := by
  have hlen : e.length = f.length := (hW PUnit W.unit_mem).1
  have hfne : f ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (hlen.trans (by simp [h])))
  have h1 : T1Hld e (sIf (sIf f e true) e false) M := by
    simpa [shInf_can] using sIH e false M (t1_sh1 W γ₀ γ₁ hγ₀ hγ₁ hne hlen hW M hM₀ hM₁ hMT₁)
  have h3 : T1Hld f (sIf (sIf e f true) f false) M := by
    simpa [shInf_can] using sIH f false M (t1_sh1 W γ₀ γ₁ hγ₀ hγ₁ hfne hlen.symm (fun N _ _ hN
      => t1S (hW N hN)) M hM₀ hM₁ hMT₁)
  let f0 : List PExp := f.map fun | .fin k => .fin k | .inf _ => .inf 0
  have h2 := sIH f0 false M h1
  have hev : sIf e f0 false = sIf (sIf e f true) f false := List.ext_getElem (by simp
    [siL, f0]) fun m _ hm => by
      have he : m < e.length := by simpa [siL] using hm
      have hf : m < f.length := hlen ▸ he
      rw [sIG e f0 false m he, dif_pos (by simp [f0, hf]), sIG _ f false m (by simp
        [siL, he]), dif_pos hf, sIG e f true m he, dif_pos hf]
      simp only [f0, List.getElem_map]; cases e[m] <;> cases f[m] <;> simp [ProfiniteExp.add]
  have huu : sIf (sIf (sIf f e true) e false) f0 false =
      sIf (sIf f e true) e false :=
    List.ext_getElem (by simp [siL]) fun m _ hm => by
      have hf : m < f.length := by simpa [siL] using hm
      have he : m < e.length := hlen.symm ▸ hf
      rw [sIG _ f0 false m (by simp [siL, hf]), dif_pos (by simp [f0, hf]), sIG _
        e false m (by simp [siL, hf]), dif_pos he, sIG f e true m hf, dif_pos he]
      simp only [f0, List.getElem_map]; cases e[m] <;> cases f[m] <;> simp [ProfiniteExp.add]
  rw [hev, huu] at h2; exact t1_trans h1 (t1_trans (t1S h2) (t1S h3))
private def StOZLE : OmegaZExp → OmegaZExp → Prop
  | .fin m, .fin n => m ≤ n
  | .inf _, .inf _ => True
  | _, _ => False
private instance instIsPreorderStrictOmegaZLE : IsPreorder OmegaZExp StOZLE where
  refl x := by cases x <;> simp [StOZLE]
  trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [StOZLE] at hxy hyz ⊢
    exact le_trans hxy hyz
private lemma wqo_strictOmegaZLE : WellQuasiOrdered StOZLE := by
  have hsum : WellQuasiOrdered (Sum.LiftRel (· ≤ · : ℕ → ℕ → Prop) (fun _ _ : Unit => True)) :=
    wqo_sum wellQuasiOrdered_le (fun _ => ⟨0, 1, Nat.zero_lt_one, trivial⟩)
  intro f
  let toSum : OmegaZExp → ℕ ⊕ Unit
    | .fin m => .inl m
    | .inf _ => .inr ()
  rcases hsum (fun k => toSum (f k)) with ⟨i, j, hij, hrel⟩
  refine ⟨i, j, hij, ?_⟩
  cases hfi : f i <;> cases hfj : f j <;> simp only [toSum, hfi, hfj] at hrel
  · cases hrel with | inl h => exact h
  · cases hrel
  · cases hrel
  · trivial
private lemma wqo_subwordStrictOmegaZLE : WellQuasiOrdered (SubwordRel StOZLE) := higman_subwordRel
  wqo_strictOmegaZLE
private def sXc : OmegaZExp → OmegaZExp → OmegaZExp
  | .fin m, .fin n => .fin (n - m)
  | .inf c₁, .inf c₂ => .inf (c₂ - c₁)
  | _, _ => .fin 0
private lemma aSX {u v : OmegaZExp} (h : StOZLE u v) : u.add (sXc u v) = v :=
  by
  cases u <;> cases v <;> simp only [StOZLE] at h
  · simp [OmegaZExp.add, sXc, Nat.add_sub_of_le h]
  · simp [OmegaZExp.add, sXc]
private def eKey : OmegaZExp → Bool × ℕ
  | .inf _ => (false, 0)
  | .fin n => (true, n)
private def eKL (p q : Bool × ℕ) : Prop := (p.1 = false ∧ q.1 = true) ∨ (p.1 = q.1 ∧ p.2 <
  q.2)
private lemma wf_entryKeyLt : WellFounded eKL := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) (fun p : Bool × ℕ =>
    (if p.1 then (1 : ℕ) else 0, p.2))) ?_
    (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  rintro ⟨b₁, n₁⟩ ⟨b₂, n₂⟩ (⟨rfl, rfl⟩ | ⟨rfl, hn⟩)
  · exact Prod.Lex.left _ _ Nat.zero_lt_one
  · exact Prod.Lex.right _ hn
private inductive Klt : List OmegaZExp → List OmegaZExp → Prop
  | head {a b : OmegaZExp} {as bs : List OmegaZExp} :
      as.length = bs.length → eKL (eKey a) (eKey b) →
      Klt (a :: as) (b :: bs)
  | tail {a b : OmegaZExp} {as bs : List OmegaZExp} :
      eKey a = eKey b → Klt as bs → Klt (a :: as) (b :: bs)
private lemma kTr : ∀ (u v : List OmegaZExp) (hlen : u.length = v.length),
  Klt u v ∨ Klt v u ∨ (∀ m (hm : m < u.length), eKey u[m] = eKey (v[m]'(hlen ▸ hm)))
  | [], [], _ => Or.inr (Or.inr fun _ hm => absurd hm (Nat.not_lt_zero _))
  | a :: as, b :: bs, hlen => by
    have hlas : as.length = bs.length := Nat.succ.inj hlen; cases ha : eKey a with | mk ba na =>
    cases hb : eKey b with | mk bb nb =>
    by_cases hbb : ba = bb
    · subst hbb; rcases lt_trichotomy na nb with hlt | rfl | hgt
      · exact Or.inl (.head hlas (by rw [ha, hb]; exact Or.inr ⟨rfl, hlt⟩))
      · rcases kTr as bs hlas with h1 | h2 | heq
        · exact Or.inl (.tail (ha.trans hb.symm) h1)
        · exact Or.inr (Or.inl (.tail (hb.trans ha.symm) h2))
        · refine Or.inr (Or.inr fun m hm => ?_)
          cases m with
          | zero => exact ha.trans hb.symm
          | succ m => exact heq m (Nat.lt_of_succ_lt_succ hm)
      · exact Or.inr (Or.inl (.head hlas.symm (by rw [ha, hb]; exact Or.inr ⟨rfl, hgt⟩)))
    · cases ba <;> cases bb
      · exact absurd rfl hbb
      · exact Or.inl (.head hlas (by rw [ha, hb]; exact Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl (.head hlas.symm (by rw [ha, hb]; exact Or.inl ⟨rfl, rfl⟩)))
      · exact absurd rfl hbb
private lemma listKeyLt_acc_len : ∀ (L : ℕ) (u : List OmegaZExp), u.length = L → Acc Klt u
  | 0, u, hu => Acc.intro u fun v hv => by cases u with | nil => cases hv | cons _ _ => cases hu
  | L + 1, u, hu => by
    cases u with
    | nil => cases hu
    | cons a as =>
      have has_len : as.length = L := Nat.succ.inj hu
      suffices ∀ (p : Bool × ℕ) (x : OmegaZExp), eKey x = p → ∀ (xs : List OmegaZExp), xs.length = L
        → Acc Klt (x :: xs) from this (eKey a) a rfl as has_len
      exact fun p => wf_entryKeyLt.fix (C := fun p => ∀ (x : OmegaZExp), eKey x = p → ∀ (xs : List
        OmegaZExp), xs.length = L → Acc Klt (x :: xs)) (fun p ihp x hxp xs hxs => by
      have hacc_xs : Acc Klt xs := listKeyLt_acc_len L xs hxs; induction hacc_xs with
      | intro xs _ ihxs =>
        refine Acc.intro (x :: xs) fun v hv => ?_
        cases hv with
        | @head y _ ys _ hyl hyx => exact ihp (eKey y) (hxp ▸ hyx) y rfl ys (hyl.trans hxs)
        | @tail y _ ys _ hyx hys =>
          have hys_len : ys.length = L := by
            have hlen_of : ∀ {w₁ w₂}, Klt w₁ w₂ → w₁.length = w₂.length := fun h => by
              induction h with
              | head hl _ => exact congrArg Nat.succ hl
              | tail _ _ ih => exact congrArg Nat.succ ih
            exact (hlen_of hys).trans hxs
          have hacc_xys := ihxs ys hys hys_len; refine Acc.intro (y :: ys) fun v' hv' => ?_
          have hv'' : Klt v' (x :: ys) := by
            cases hv' with
            | head hl' hlt' => exact .head hl' (hyx ▸ hlt')
            | tail heq' htl' => exact .tail (heq'.trans hyx) htl'
          exact hacc_xys.inv hv'') p
private lemma eAE {e f u : OmegaZExp} (heq : eKey f = eKey e) (hle : StOZLE
  e u) : eKey (f.add (sXc e u)) = eKey u := by
  cases e with
  | fin m =>
    cases f with
    | fin m' =>
      have hmm : m' = m := (Prod.mk.inj heq).2; subst hmm; cases u with
      | fin k =>
        have hmk : m' ≤ k := hle; simp [OmegaZExp.add, sXc, eKey, Nat.add_sub_of_le hmk]
      | inf d => exact hle.elim
    | inf _ => cases (Prod.mk.inj heq).1
  | inf c =>
    cases f with
    | fin _ => cases (Prod.mk.inj heq).1
    | inf c' =>
      cases u with
      | fin _ => exact hle.elim
      | inf d => rfl
private lemma eAL {e f u : OmegaZExp} (hlt : eKL (eKey f) (eKey e))
  (hle : StOZLE e u) : eKL (eKey (f.add (sXc e u))) (eKey u) := by
  cases e with
  | inf c => cases f <;> simp [eKey, eKL] at hlt
  | fin n =>
    cases u with
    | inf _ => cases hle
    | fin n' =>
      have hnn' : n ≤ n' := hle; cases f with
      | inf d => simp [OmegaZExp.add, sXc, eKey, eKL]
      | fin m =>
        have hmn : m < n := by simpa [eKey, eKL] using hlt
        simp only [OmegaZExp.add, sXc, eKey, eKL, true_and]; exact Or.inr (by omega)
private lemma swS {e f u : List OmegaZExp} (hne : e ≠ []) (hlen : e.length = f.length) (hlt :
  Klt f e) (hsub : SubwordRel StOZLE e u) : ∃ u' : List OmegaZExp, u'.length = u.length ∧
  Klt u' u ∧ ∀ (M : Type) [Monoid M] [Finite M], T1Hld (e.map OmegaZExp.toProf) (f.map
  OmegaZExp.toProf) M → T1Hld (u.map OmegaZExp.toProf) (u'.map OmegaZExp.toProf) M := by
  have hgen : ∀ {a w : List OmegaZExp}, SubwordRel StOZLE a w → ∀ (b : List OmegaZExp) (hab :
    a.length = b.length), ∃ w' : List OmegaZExp, w'.length = w.length ∧ (Klt b a → Klt
    w' w) ∧ (a = [] → w' = w) ∧ (a ≠ [] → ∀ (M : Type) [Monoid M] [Finite M] (x : M) (g : Fin
    (w.length - 1) → M), ∃ (L R : M) (g' : Fin (a.length - 1) → M), evalType1Word x (w.map
    OmegaZExp.toProf) (fun j => g (j.cast (by simp))) = L * evalType1Word x (a.map OmegaZExp.toProf)
    (fun j => g' (j.cast (by simp))) * R ∧ ∀ (hw' : w'.length = w.length), evalType1Word x (w'.map
    OmegaZExp.toProf) (fun j => g (j.cast (by simp [hw']))) = L * evalType1Word x (b.map
    OmegaZExp.toProf) (fun j => g' (j.cast (by simp [hab]))) * R) := by
    intro a w hsr; induction hsr with
    | nil w =>
      intro b _; exact ⟨w, rfl, (fun h => by cases h), (fun _ => rfl), fun h => (h rfl).elim⟩
    | @skip z a w hsr' ih =>
      intro b hab; rcases ih b hab with ⟨w', hw'l, hw'lt, hw'nil, hw'sem⟩
      refine ⟨z :: w', congrArg Nat.succ hw'l, fun h => .tail rfl (hw'lt h), fun ha0 => congrArg (z
        :: ·) (hw'nil ha0), fun hane M _ _ x g => ?_⟩
      cases w with
      | nil => cases hsr'; exact (hane rfl).elim
      | cons w₁ ws =>
        cases w' with
        | nil => cases hw'l
        | cons r₁ rs =>
          rcases hw'sem hane M x (fun j => g j.succ) with ⟨L, R, g', h1, h2⟩
          refine ⟨z.toProf.eval x * g ⟨0, Nat.succ_pos ws.length⟩ * L, R, g', ?_, fun _ => ?_⟩
          · exact (congrArg (fun t => z.toProf.eval x * (g ⟨0, Nat.succ_pos ws.length⟩ * t))
            h1).trans (by simp [mul_assoc])
          · exact (congrArg (fun t => z.toProf.eval x * (g ⟨0, Nat.succ_pos ws.length⟩ * t)) (h2
            hw'l)).trans (by simp [mul_assoc])
    | @cons ea z a w hle hsr' ih =>
      intro b hab; cases b with
      | nil => cases hab
      | cons fb bs =>
        have hab' : a.length = bs.length := Nat.succ.inj hab
        rcases ih bs hab' with ⟨w', hw'l, hw'lt, hw'nil, hw'sem⟩; let ex := sXc ea z
        refine ⟨fb.add ex :: w', congrArg Nat.succ hw'l, fun hba => by
          cases hba with
          | head _ hlt0 => exact .head hw'l (eAL hlt0 hle)
          | tail heq0 htl => exact .tail (eAE heq0 hle) (hw'lt htl),
          (fun h => by cases h), fun _ M _ _ x g => ?_⟩
        have hea : z.toProf.eval x = ea.toProf.eval x * ex.toProf.eval x := by
          rw [← ProfiniteExp.ev_add, ← OmegaZExp.toP_add, aSX hle]
        have hfb : (fb.add ex).toProf.eval x = fb.toProf.eval x * ex.toProf.eval x := by
          rw [OmegaZExp.toP_add, ProfiniteExp.ev_add]
        cases a with
        | nil =>
          cases bs with | cons _ _ => cases hab' | nil =>
          have hwe : w' = w := hw'nil rfl; subst w'
          cases w with
          | nil => exact ⟨1, ex.toProf.eval x, Fin.elim0,
              by change z.toProf.eval x = 1 * ea.toProf.eval x * _; rw [one_mul, hea],
              fun _ => by change (fb.add ex).toProf.eval x = 1 * fb.toProf.eval x * _
                          rw [one_mul, hfb]⟩
          | cons w₁ ws =>
            refine ⟨1, ex.toProf.eval x * (g ⟨0, by simp⟩ *
              evalType1Word x ((w₁ :: ws).map OmegaZExp.toProf)
                fun j => g ⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩),
              Fin.elim0, ?_, fun _ => ?_⟩
            · change z.toProf.eval x * (g _ * _) = 1 * ea.toProf.eval x * _
              rw [one_mul, hea, mul_assoc]
              exact congrArg _ (congrArg _ (congrArg _ (e1C x rfl fun _ => rfl)))
            · change (fb.add ex).toProf.eval x * (g _ * _) = 1 * fb.toProf.eval x * _
              rw [one_mul, hfb, mul_assoc]
              exact congrArg _ (congrArg _ (congrArg _ (e1C x rfl fun _ => rfl)))
        | cons ea₂ as =>
          cases bs with | nil => cases hab' | cons fb₂ bs' =>
          cases w with | nil => cases hsr' | cons w₁ ws =>
          cases w' with | nil => cases hw'l | cons r₁ rs =>
          rcases hw'sem (List.cons_ne_nil _ _) M x (fun j => g j.succ) with ⟨L, R, g', h1, h2⟩
          refine ⟨1, R, Fin.cases (ex.toProf.eval x * g ⟨0, Nat.succ_pos _⟩ * L) g', ?_, fun _ =>
            ?_⟩
          · dsimp only [List.map, evalType1Word, Fin.cases_zero]
            rw [hea, one_mul]
            refine (congrArg _ (congrArg _ ((e1C x rfl fun _ => rfl).trans h1))).trans ?_
            have heq : evalType1Word x ((ea₂ :: as).map OmegaZExp.toProf)
                (fun j => g' (j.cast (by simp))) =
                evalType1Word x (ea₂.toProf :: as.map OmegaZExp.toProf)
                  (fun j => Fin.cases (ex.toProf.eval x * g ⟨0, Nat.succ_pos _⟩ * L) g'
                    (Fin.cast (by simp) j.succ)) := e1C x rfl fun _ => rfl
            rw [heq]; change _ = _ * ((ex.toProf.eval x * g ⟨0, Nat.succ_pos _⟩ * L) * _) * R
            dsimp only [Fin.cast]; simp only [mul_assoc]
          · dsimp only [List.map, evalType1Word, Fin.cases_zero]
            rw [hfb, one_mul]
            refine (congrArg _ (congrArg _ ((e1C x rfl fun _ => rfl).trans (h2 hw'l)))).trans ?_
            have heq : evalType1Word x ((fb₂ :: bs').map OmegaZExp.toProf)
                (fun j => g' (j.cast (by simp [hab']))) =
                evalType1Word x (fb₂.toProf :: bs'.map OmegaZExp.toProf)
                  (fun j => Fin.cases (ex.toProf.eval x * g ⟨0, Nat.succ_pos _⟩ * L) g'
                    (Fin.cast (by simp [hab']) j.succ)) := e1C x rfl fun _ => rfl
            rw [heq]; change _ = _ * ((ex.toProf.eval x * g ⟨0, Nat.succ_pos _⟩ * L) * _) * R
            dsimp only [Fin.cast]; simp only [mul_assoc]
  rcases hgen hsub f hlen with ⟨u', hu'l, hu'lt, _, hu'sem⟩
  refine ⟨u', hu'l, hu'lt hlt, fun M _ _ ⟨_, hef⟩ => ⟨by simp [hu'l], fun x hs => ?_⟩⟩
  rcases hu'sem hne M x (fun j => hs (j.cast (by simp))) with ⟨L, R, g', h1, h2⟩
  have h1' : evalType1Word x (u.map OmegaZExp.toProf) hs = L * evalType1Word x (e.map
    OmegaZExp.toProf) (fun j => g' (j.cast (by simp))) * R := (e1C x rfl fun _ => rfl).trans h1
  have h2' : evalType1Word x (u'.map OmegaZExp.toProf) (fun j => hs (j.cast (by simp [hu'l]))) = L *
    evalType1Word x (f.map OmegaZExp.toProf) (fun j => g' (j.cast (by simp [hlen]))) * R :=
    (e1C x rfl fun _ => rfl).trans (h2 hu'l)
  rw [h1', h2', hef x (fun j => g' (j.cast (by simp)))]
  rfl

/-- Complete finite basis theorem for all Type `(1_ps)` pseudoidentities of ANY pseudovariety `W`
of finite monoids (holding unconditionally even without `(*)`): there exist `γ₀, γ₁ ∈ ℤ̂` and a
finite set `B₁` of Type `(1_{ω+ℤ})` codes, all satisfied by `W`, that together imply every Type
`(1_ps)` pseudoidentity of `W` in every finite monoid `M`. -/
theorem exists_finite_type1_basis (W : MonoidPseudovariety) : ∃ (γ₀ γ₁ : ProfiniteInt) (B₁ : Finset
  Type1OmegaZCode), W.Satisfies (periodPseudoidentity γ₀) ∧ W.Satisfies (centralPseudoidentity γ₁) ∧
  (∀ c ∈ B₁, W.Satisfies c.toPseudoidentity) ∧ ∀ (e f : List ProfiniteExp), e ≠ [] → (∀ (N : Type)
  [Monoid N] [Finite N], W.Mem N → Type1ProfHolds e f N) → ∀ (M : Type) [Monoid M] [Finite M],
  (periodPseudoidentity γ₀).Holds M → (centralPseudoidentity γ₁).Holds M → (∀ c ∈ B₁,
  c.toPseudoidentity.Holds M) →
          Type1ProfHolds e f M := by
  classical
  rcases exists_principal_period W with ⟨γ₀, hWγ₀, hγ₀_imp⟩
  rcases exists_principal_central W with ⟨γ₁, hWγ₁, hγ₁_imp⟩
  let Lead : Set (List OmegaZExp) := {u | u ≠ [] ∧ ∃ v : List OmegaZExp,
    u.length = v.length ∧ Klt v u ∧
    ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld (u.map OmegaZExp.toProf) (v.map
      OmegaZExp.toProf) N}
  rcases ex_wqoB wqo_subwordStrictOmegaZLE Lead with ⟨L₀, hL₀S, hL₀dom⟩
  let toCode : ∀ u ∈ L₀, T1Cd := fun u hu =>
    let hmem := hL₀S hu
    let v := hmem.2.choose
    let hv := hmem.2.choose_spec
    ⟨u, v, hv.1, hmem.1⟩
  let B₁ : Finset T1Cd := L₀.attach.image (fun x => toCode x.1 x.2)
  have hB₁_W : ∀ c ∈ B₁, W.Satisfies c.toPseudoidentity := by
    intro c hc; rcases Finset.mem_image.mp hc with ⟨⟨u, hu⟩, _, rfl⟩; intro N _ _ hWN
    rw [Type1OmegaZCode.h_iff]; exact (Classical.choose_spec (hL₀S hu).2).2.2 N hWN
  refine ⟨γ₀, γ₁, B₁, hWγ₀, hWγ₁, hB₁_W, fun e f hne hW M _ _ hM₀ hM₁ hMB₁ => ?_⟩
  refine t1_elim W γ₀ γ₁ hγ₀_imp hγ₁_imp e f hne hW M hM₀ hM₁ ?_
  have hnoeth : ∀ (L : ℕ) (u : List OmegaZExp), u.length = L → u ≠ [] → ∀ (v : List OmegaZExp) (huv
    : u.length = v.length), (Klt v u ∨ (∀ m (hm : m < u.length), eKey u[m] = eKey (v[m]'(huv ▸
    hm)))) → (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld (u.map OmegaZExp.toProf) (v.map
    OmegaZExp.toProf) N) → T1Hld (u.map OmegaZExp.toProf) (v.map OmegaZExp.toProf) M := by
    intro L u huL; induction listKeyLt_acc_len L u huL with
    | intro u _ ihu =>
      intro hune v huv hcmp hWuv; rcases hcmp with hvlt | heqkey
      · -- `u ∈ Lead`: pick `b ∈ L₀` with `SubwordRel StOZLE b u` and reduce `u → u'`!
        have huLead : u ∈ Lead := ⟨hune, v, huv, hvlt, hWuv⟩
        rcases hL₀dom u huLead with ⟨b, hbL, hbu⟩; let cb := toCode b hbL
        have hcbB : cb ∈ B₁ := Finset.mem_image.mpr ⟨⟨b, hbL⟩, Finset.mem_attach _ _, rfl⟩
        have hb_spec := Classical.choose_spec (hL₀S hbL).2
        rcases swS (hL₀S hbL).1 hb_spec.1 hb_spec.2.1 hbu with ⟨u', hu'len, hu'lt, hu'imp⟩
        have huu'_M : T1Hld (u.map OmegaZExp.toProf) (u'.map OmegaZExp.toProf) M := hu'imp M
          ((Type1OmegaZCode.h_iff cb M).mp (hMB₁ cb hcbB))
        have hu'v_W : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld (u'.map OmegaZExp.toProf)
          (v.map OmegaZExp.toProf) N := by
          intro N _ _ hWN; have h1 := hu'imp N (hb_spec.2.2 N hWN); have h2 := hWuv N hWN
          exact t1_trans (t1S h1) h2
        have hu'ne : u' ≠ [] := fun h0 => hune (List.eq_nil_of_length_eq_zero
          (by rw [← hu'len, h0]; rfl))
        have hu'v_M : T1Hld (u'.map OmegaZExp.toProf) (v.map OmegaZExp.toProf) M := by
          rcases kTr u' v (hu'len.trans huv) with h1 | h2 | h3
          · have hvne : v ≠ [] := fun h0 => hune (List.eq_nil_of_length_eq_zero
              (by rw [huv, h0]; rfl))
            have hvu' := ihu v hvlt (huv.symm.trans huL) hvne u' (hu'len.trans huv).symm (Or.inl h1)
              (fun N _ _ hWN =>
                let ⟨hl, he⟩ := hu'v_W N hWN; ⟨hl.symm, fun x hs => by simpa using (he x (fun j =>
                    hs (j.cast (by rw [hl])))).symm⟩)
            exact ⟨hvu'.1.symm, fun x hs => by simpa using (hvu'.2 x (fun j => hs (j.cast (by rw
                [hvu'.1])))).symm⟩
          · exact ihu u' hu'lt (hu'len.trans huL) hu'ne v (hu'len.trans huv) (Or.inl h2) hu'v_W
          · exact ihu u' hu'lt (hu'len.trans huL) hu'ne v (hu'len.trans huv) (Or.inr h3) hu'v_W
        exact ⟨huu'_M.1.trans hu'v_M.1, fun x hs => (huu'_M.2 x hs).trans (hu'v_M.2 x _)⟩
      · -- Equal `eKey` everywhere: follows directly from `{γ₀, γ₁}` via `t1T`!
        have hpM := hγ₀_imp _ (fun N _ _ hWN =>
          (t1_perCen N (hWuv N hWN)).1) M hM₀
        have hcM := fun t => hγ₁_imp _ (fun N _ _ hWN =>
          (t1_perCen N (hWuv N hWN)).2 t) M hM₁
        refine t1T (by simp [huv]) (fun m hm => ?_) hcM hpM
        have hmu : m < u.length := by simpa [siL] using hm
        have hk := heqkey m hmu; simp only [List.getElem_map]
        cases hum : u[m] <;> cases hvm : v[m]'(huv ▸ hmu) <;>
          simp only [hum, hvm, eKey, Prod.mk.injEq] at hk
        · exact Or.inl (by simp [hk.2, OmegaZExp.toProf])
        · exact absurd hk.1 (by simp)
        · exact absurd hk.1 (by simp)
        · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  intro c hcW; rw [Type1OmegaZCode.h_iff]
  have hWuv : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld (c.lhs.map OmegaZExp.toProf)
    (c.rhs.map OmegaZExp.toProf) N := fun N _ _ hWN => (Type1OmegaZCode.h_iff c N).mp (hcW N hWN)
  rcases kTr c.lhs c.rhs c.len_eq with h1 | h2 | h3
  · have hrne : c.rhs ≠ [] := by
      intro h0; exact c.nonempty (List.eq_nil_of_length_eq_zero (c.len_eq.trans (by simp [h0])))
    have hrev := hnoeth c.rhs.length c.rhs rfl hrne c.lhs c.len_eq.symm (Or.inl h1)
      (fun N _ _ hWN => let ⟨hl, he⟩ := hWuv N hWN; ⟨hl.symm, fun x hs => by simpa using (he x (fun
          j => hs (j.cast (by rw [hl])))).symm⟩)
    exact ⟨hrev.1.symm, fun x hs => by simpa using (hrev.2 x (fun j => hs (j.cast (by rw
        [hrev.1])))).symm⟩
  · exact hnoeth c.lhs.length c.lhs rfl c.nonempty c.rhs c.len_eq (Or.inl h2) hWuv
  · exact hnoeth c.lhs.length c.lhs rfl c.nonempty c.rhs c.len_eq (Or.inr h3) hWuv
private structure CG (d : ℕ) where
  val : ZMod d
private lemma cyE {d : ℕ} {a b : CG d} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl
private instance (d : ℕ) [NeZero d] : Finite (CG d) := Finite.of_injective CG.val fun _ _ =>
  cyE
private instance (d : ℕ) : CommMonoid (CG d) where
  one := ⟨0⟩
  mul a b := ⟨a.val + b.val⟩
  mul_assoc a b c := cyE (add_assoc a.val b.val c.val)
  one_mul a := cyE (zero_add a.val)
  mul_one a := cyE (add_zero a.val)
  mul_comm a b := cyE (add_comm a.val b.val)
private lemma cyP (d : ℕ) (a : CG d) : ∀ k : ℕ, (a ^ k).val = (k : ZMod d) * a.val
  | 0 => by change (0 : ZMod d) = (0 : ℕ) * a.val; simp
  | k + 1 => by
    rw [pow_succ]; change (a ^ k).val + a.val = ((k + 1 : ℕ) : ZMod d) * a.val
    rw [cyP d a k, Nat.cast_succ, add_mul, one_mul]
private lemma cyc_omP (d : ℕ) (hd : 0 < d) (α : ZHat) (a : CG d) :
    let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    (omegaPow α a).val = α.res d hd * a.val := by
  intro _
  have hper : ∀ r ≥ 0, a ^ (r + d) = a ^ r := fun r _ => cyE (by
    rw [cyP, cyP, Nat.cast_add, ZMod.natCast_self, add_zero])
  have hmod : d + (α.res d hd).val ≡ (α.res d hd).val [MOD d] := by
    change (d + (α.res d hd).val) % d = (α.res d hd).val % d; rw [Nat.add_mod_left]
  rw [opP α a hd hper (Nat.zero_le _) hmod, cyP, Nat.cast_add, ZMod.natCast_self, zero_add,
    ZMod.natCast_zmod_val]
private lemma cyM (W : MonPV) {M : Type} [Monoid M] [Finite M] (hWM : W.Mem M) (x : M) :
    let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
    W.Mem (CG (elemPeriod x)) := by
  classical
  let d := elemPeriod x; let _ : NeZero d := ⟨Nat.ne_of_gt (epP x)⟩
  let S : Submonoid M := Submonoid.powers (omegaPow 1 x)
  have hωeq : ∀ a b : ℕ, omegaPow (a : ZHat) x = omegaPow (b : ZHat) x ↔ (a : ZMod d) = (b : ZMod d)
    := fun a b => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : omegaPow ((a : ZHat) + -(b : ZHat)) x = omegaPow 0 x := by
        rw [← opM, h, opM, add_neg_cancel]
      exact eq_of_sub_eq_zero (by
        simpa [sub_eq_add_neg, rza, rzn, rzk]
          using (op0 _ x).mp h0)
    · have h0 : omegaPow ((a : ZHat) + -(b : ZHat)) x = omegaPow 0 x := (op0 _ x).mpr (by
          change (a : ZMod d) + -(b : ZMod d) = 0; rw [h, add_neg_cancel])
      calc omegaPow (a : ZHat) x
          = omegaPow ((a : ZHat) + -(b : ZHat)) x * omegaPow (b : ZHat) x := by rw [opM,
            neg_add_cancel_right]
        _ = omegaPow (b : ZHat) x := by rw [h0, opM, zero_add]
  have hpg : ∀ k : ℕ, omegaPow 0 x * omegaPow 1 x ^ k = omegaPow (k : ZHat) x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, opM, Nat.cast_succ]
  have hex : ∀ s : S, ∃ z : ZMod d, omegaPow 0 x * s.1 = omegaPow (z.val : ZHat) x := by
    rintro ⟨_, k, rfl⟩; exact ⟨k, (hpg k).trans ((hωeq _ _).mpr (ZMod.natCast_zmod_val _).symm)⟩
  have huni : ∀ {z₁ z₂ : ZMod d}, omegaPow (z₁.val : ZHat) x = omegaPow (z₂.val : ZHat) x → z₁ = z₂
    :=
    fun h => by simpa [ZMod.natCast_zmod_val] using (hωeq _ _).mp h
  let φ : S →* CG d :=
    { toFun := fun s => ⟨(hex s).choose⟩
      map_one' := cyE <| huni <| by
        have : (1 : CG d).val.val = 0 := ZMod.val_zero
        simpa [Submonoid.coe_one, mul_one, this] using ((hex 1).choose_spec).symm
      map_mul' := fun s₁ s₂ => cyE <| huni <| by
        have hc : ∀ k : ℕ, omegaPow 1 x ^ k * omegaPow 0 x = omegaPow 0 x * omegaPow 1 x ^ k :=
          fun k => by induction k with
            | zero => simp
            | succ k ih =>
              have h01 : omegaPow 1 x = omegaPow 0 x * omegaPow 1 x := by rw [opM, zero_add]
              calc omegaPow 1 x ^ (k + 1) * omegaPow 0 x
                  = omegaPow 1 x ^ k * (omegaPow 0 x * omegaPow 1 x) := by
                    rw [pow_succ, mul_assoc, opM, add_zero, ← h01]
                _ = omegaPow 0 x * omegaPow 1 x ^ (k + 1) := by
                    rw [← mul_assoc, ih, mul_assoc, ← pow_succ]
        obtain ⟨k₁, hk₁⟩ := s₁.2
        have hm : omegaPow 0 x * (s₁.1 * s₂.1) = (omegaPow 0 x * s₁.1) * (omegaPow 0 x * s₂.1) := by
          rw [← hk₁]
          calc omegaPow 0 x * (omegaPow 1 x ^ k₁ * s₂.1)
              = omegaPow 0 x * (omegaPow 1 x ^ k₁ * omegaPow 0 x) * s₂.1 := by
                rw [hc k₁, ← mul_assoc, ← mul_assoc, opM, add_zero]
            _ = _ := by simp only [mul_assoc]
        have hmul := (hex (s₁ * s₂)).choose_spec.symm.trans
          ((congrArg (omegaPow 0 x * ·) (rfl : (s₁ * s₂ : S).1 = s₁.1 * s₂.1)).trans
            (hm.trans (congrArg₂ (· * ·) (hex s₁).choose_spec (hex s₂).choose_spec)))
        rw [hmul, opM, ← Nat.cast_add]
        exact (hωeq _ _).mpr (by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact (ZMod.natCast_zmod_val (_ + _)).symm) }
  refine W.quotient_mem φ (fun ⟨z⟩ => ⟨⟨omegaPow 1 x ^ z.val, z.val, rfl⟩, cyE <| huni <| ((hex
    _).choose_spec).symm.trans (hpg z.val)⟩) (W.submonoid_mem S.subtype Subtype.val_injective hWM)
private structure TN (B : ℕ) where
  val : Fin (B + 2)
private instance (B : ℕ) : Finite (TN B) :=
  Finite.of_injective TN.val fun a b h => by cases a; cases b; cases h; rfl
private instance (B : ℕ) : CommMonoid (TN B) where
  one := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
  mul x y := ⟨⟨min (B + 1) (x.val.1 + y.val.1), by omega⟩⟩
  mul_assoc _ _ _ := congrArg TN.mk (Fin.ext (by
    change min _ (min _ _ + _) = min _ (_ + min _ _); omega))
  one_mul x := congrArg TN.mk (Fin.ext (by
    have := x.val.2; change min (B + 1) (0 + x.val.1) = x.val.1; omega))
  mul_one x := congrArg TN.mk (Fin.ext (by
    have := x.val.2; change min (B + 1) (x.val.1 + 0) = x.val.1; omega))
  mul_comm _ _ := congrArg TN.mk (Fin.ext (by change min _ (_ + _) = min _ (_ + _); omega))
private def truncGen (B : ℕ) : TN B := ⟨⟨1, by omega⟩⟩
private lemma trG_pow (B r : ℕ) : (truncGen B ^ r).val.1 = min (B + 1) r := by
  induction r with
  | zero => change (0 : ℕ) = _; omega
  | succ r ih => rw [pow_succ]; change min (B + 1) ((truncGen B ^ r).val.1 + 1) = _; rw [ih]; omega
private lemma truncGen_omegaPow_val (B : ℕ) (α : ZHat) : (omegaPow α (truncGen B)).val.1 = B + 1 :=
  by
  have hp : ∀ r ≥ B + 1, ∀ t, truncGen B ^ (r + t) = truncGen B ^ r := fun r hr t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc, show r + t + 1 = (r + t) + 1 from rfl]
      have h1 : truncGen B ^ ((r + t) + 1) = truncGen B ^ (r + t) := by
        exact congrArg TN.mk (Fin.ext ((trG_pow B (r + t + 1)).trans ((by omega : _ = min (B + 1)
            (r + t)).trans (trG_pow B (r + t)).symm)))
      exact h1.trans ih
  have hd := epP (truncGen B); let k := (B + 2) * elemPeriod (truncGen B) + (α.res _ hd).val
  have hk : B + 1 ≤ k := le_trans (by omega) (le_trans (Nat.le_mul_of_pos_right (B + 2) hd)
    (Nat.le_add_right _ _))
  rw [opP α _ hd (fun r hr => hp r hr _) hk (mAM _ _ _), trG_pow]; omega
theorem unary_implicitOp_classification (u : ImplicitOp 1) : ∃! E : ProfiniteExp, ∀ (M : Type)
  [Monoid M] [Finite M] (x : M), u.eval M (fun _ => x) = E.eval x := by
  rcases ImplicitOp.ex_wseq u with ⟨w, hw⟩
  rcases ex_expSub (fun k => (w k).length) with ⟨φ, E, hφ, hE⟩
  have hprod : ∀ {M : Type} [Monoid M] (x : M) (l : List (Fin 1)), (l.map (fun _ => x)).prod = x ^
    l.length := by
    intro M _ x l; induction l with
    | nil => simp
    | cons _ ls ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ']
  refine ⟨E, fun M _ _ x => ?_, fun E' hE' => ?_⟩
  · rcases hw M (fun _ => x) with ⟨K₁, hK₁⟩
    rcases hE M x with ⟨K₂, hK₂⟩; let K := max K₁ K₂
    have h1 := hK₁ (φ K) (le_trans (le_max_left K₁ K₂) (hφ.id_le K))
    have h2 := hK₂ K (le_max_right K₁ K₂); exact h1.symm.trans ((hprod x (w (φ K))).trans h2)
  · have heq : ∀ (M : Type) [Monoid M] [Finite M] (x : M), E'.eval x = E.eval x := fun M _ _ x =>
    (hE' M x).symm.trans (by
        rcases hw M (fun _ => x) with ⟨K₁, hK₁⟩
        rcases hE M x with ⟨K₂, hK₂⟩; let K := max K₁ K₂
        exact (hK₁ (φ K) (le_trans (le_max_left _ _) (hφ.id_le K))).symm.trans ((hprod x _).trans
          (hK₂ K (le_max_right _ _))))
    cases E' with
    | fin m =>
      cases E with
      | fin n =>
        have h := congrArg (fun z : TN (max m n) => z.val.1) (heq (TN (max m n)) (truncGen
          (max m n)))
        simp only [ProfiniteExp.eval, trG_pow] at h; exact congrArg ProfiniteExp.fin (by omega)
      | inf α =>
        have h := congrArg (fun z : TN m => z.val.1) (heq (TN m) (truncGen m))
        simp only [ProfiniteExp.eval, trG_pow, truncGen_omegaPow_val] at h; omega
    | inf β =>
      cases E with
      | fin n =>
        have h := congrArg (fun z : TN n => z.val.1) (heq (TN n) (truncGen n))
        simp only [ProfiniteExp.eval, trG_pow, truncGen_omegaPow_val] at h; omega
      | inf α =>
        congr 1; refine ProfiniteInt.ext (funext fun d => funext fun hd => ?_)
        let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
        have h := congrArg CG.val (heq (CG d) ⟨1⟩)
        simp only [ProfiniteExp.eval, cyc_omP d hd, mul_one] at h; exact h

/-- The unary index-collapse code `x^m = x^{ω + m}` (`m ∈ ℕ`). -/
def indexCollapseCode (m : ℕ) : Type1OmegaZCode where
  lhs := [.fin m]
  rhs := [.inf (m : ℤ)]
  len_eq := rfl
  nonempty := List.cons_ne_nil _ _
private abbrev idxCd := indexCollapseCode
private lemma hII (m : ℕ) (M : Type) [Monoid M] [Finite M] : (idxCd m).toPseudoidentity.Holds M
  ↔ ∀ x : M, x ^ m = omegaPow (m : ZHat) x := by
  rw [Type1OmegaZCode.h_iff]
  simp only [indexCollapseCode, Type1ProfHolds, List.map, evalType1Word, OmegaZExp.toProf,
    ProfiniteExp.eval, Int.cast_natCast]
  exact ⟨fun h x => h.2 x Fin.elim0, fun h => ⟨rfl, fun x _ => h x⟩⟩
private lemma idx_mono {m a : ℕ} (hma : m ≤ a) {M : Type} [Monoid M] [Finite M] (hm : (idxCd
  m).toPseudoidentity.Holds M) : (idxCd a).toPseudoidentity.Holds M := by
  rw [hII] at hm ⊢; intro x; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hma
  rw [pow_add, hm x, opK _ k x, Nat.cast_add]
private lemma iFl {a b : ℕ} (hab : a < b) {M : Type} [Monoid M] [Finite M] (h : ∀ x : M, x ^ a =
  x ^ b) : (idxCd a).toPseudoidentity.Holds M ∧ (perId ((b : ZHat) - (a : ZHat))).Holds M := by
  obtain ⟨k, hk_pos, rfl⟩ : ∃ k, 0 < k ∧ b = a + k := ⟨b - a, by omega, by omega⟩
  have hper : (perId (((a + k : ℕ) : ZHat) - (a : ZHat))).Holds M := by
    rw [hPI]; intro x
    have h1 : omegaPow 0 x * (omegaPow 1 x) ^ a = omegaPow 0 x * (omegaPow 1 x) ^ (a + k) := by
      rw [h (omegaPow 1 x)]
    have hpw : ∀ m : ℕ, omegaPow 0 x * (omegaPow 1 x) ^ m = omegaPow (m : ZHat) x := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ih, opM, Nat.cast_succ]
    rw [hpw, hpw] at h1
    calc omegaPow (((a + k : ℕ) : ZHat) - (a : ZHat)) x
        = omegaPow (((a + k : ℕ) : ZHat)) x * omegaPow (-(a : ZHat)) x := by
          rw [opM, sub_eq_add_neg]
      _ = omegaPow (a : ZHat) x * omegaPow (-(a : ZHat)) x := by rw [← h1]
      _ = omegaPow 0 x := by rw [opM, add_neg_cancel]
  refine ⟨(hII a M).mpr fun x => ?_, hper⟩
  have hiter : ∀ q : ℕ, x ^ (a + q * k) = x ^ a := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have hstep : x ^ (a + q * k + k) = x ^ (a + k) * x ^ (q * k) := by
        rw [← pow_add]; congr 1; omega
      rw [Nat.succ_mul, ← add_assoc, hstep, ← h x, ← pow_add, ih]
  have hd_dvd : elemPeriod x ∣ k := by
    have h0 := (hPI _ M).mp hper x; rw [Nat.cast_add, add_sub_cancel_left, op0] at h0
    let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
    exact (ZMod.natCast_eq_zero_iff k (elemPeriod x)).mp h0
  rcases hd_dvd with ⟨t, rfl⟩; let I := (ePS x).choose
  have hI : ∀ r ≥ I, x ^ (r + elemPeriod x) = x ^ r := (ePS x).choose_spec
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp at hk_pos
    · exact htp
  have hmod : a + (I + 1) * (elemPeriod x * t) ≡ ((a : ZHat).res (elemPeriod x) (epP x)).val
    [MOD elemPeriod x] := by
    have h1 : a + (I + 1) * (elemPeriod x * t) ≡ a [MOD elemPeriod x] := by
      rw [show (I + 1) * (elemPeriod x * t) = elemPeriod x * ((I + 1) * t) by
        rw [← mul_assoc, mul_comm (I + 1) (elemPeriod x), mul_assoc]]
      exact Nat.add_mul_mod_self_left a (elemPeriod x) ((I + 1) * t)
    refine h1.trans ?_
    let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    change (a : ZMod (elemPeriod x)) = (((a : ZMod (elemPeriod x)).val : ℕ) : ZMod (elemPeriod x))
    exact (ZMod.natCast_zmod_val _).symm
  have hge : I ≤ a + (I + 1) * (elemPeriod x * t) := by
    have := Nat.mul_pos (epP x) ht_pos
    have : I + 1 ≤ (I + 1) * (elemPeriod x * t) := Nat.le_mul_of_pos_right _ this; omega
  rw [opP (a : ZHat) x (epP x) hI hge hmod, hiter (I + 1)]
private lemma iFi {a : ℕ} {β : ZHat} {M : Type} [Monoid M] [Finite M] (h : ∀ x : M, x ^ a =
  omegaPow β x) : (idxCd a).toPseudoidentity.Holds M ∧ (perId (β - (a : ZHat))).Holds M := by
  have hcol : ∀ x : M, x ^ a = omegaPow (a : ZHat) x := fun x => by
    calc x ^ a = omegaPow β x := h x
      _ = omegaPow 0 x * omegaPow β x := by rw [opM, zero_add]
      _ = omegaPow 0 x * x ^ a := by rw [← h x]
      _ = omegaPow (a : ZHat) x := by rw [opK 0 a x, zero_add]
  refine ⟨(hII a M).mpr hcol, (hPI _ M).mpr fun x => ?_⟩
  have heq : omegaPow β x = omegaPow (a : ZHat) x := (h x).symm.trans (hcol x)
  calc omegaPow (β - (a : ZHat)) x
      = omegaPow β x * omegaPow (-(a : ZHat)) x := by rw [opM, sub_eq_add_neg]
    _ = omegaPow 0 x := by rw [heq, opM, add_neg_cancel]
private lemma gE1 {E : PExp} (hE : E ≠ .fin 0) {M : Type} [Monoid M] [Finite M] (h
  : ∀ x : M, E.eval x = 1) : groupPseudoidentity.Holds M := by
  intro a; let x := a (0 : Fin 1)
  change (omegaAddOp 0).eval M a = 1; rw [oEv 0 M a]
  have hidem : ∀ k : ℕ, 1 ≤ k → (omegaPow 0 x) ^ k = omegaPow 0 x := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; induction m with
    | zero => simp
    | succ m ih =>
      have ih := ih (Nat.le_add_right 1 m)
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ, ih,
        opM, add_zero]
  cases E with
  | fin m =>
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact (hE rfl).elim
      · exact hpos
    exact (hidem m hm).symm.trans (h (omegaPow 0 x))
  | inf α =>
    have h1 : omegaPow α (omegaPow 0 x) = omegaPow 0 x := by
      rcases ProfiniteExp.ex_pow (.inf α) (omegaPow 0 x) with ⟨k, hk, heq⟩
      exact heq.trans (hidem k (by omega))
    exact h1.symm.trans (h (omegaPow 0 x))
private lemma cSG {M : Type} [Monoid M] [Finite M] (hM : SatSt M) (hg :
  groupPseudoidentity.Holds M) : ∀ x y : M, x * y = y * x := by
  have h0 : ∀ z : M, omegaPow 0 z = 1 := fun z => by
    simpa [groupPseudoidentity, ImplicitOp.oneOp, oEv] using hg fun _ => z
  have hlinv : ∀ z : M, omegaPow (-1) z * z = 1 := fun z => by
    have := opK (-1) 1 z; simpa [h0 z] using this
  have hrinv : ∀ z : M, z * omegaPow (-1) z = 1 := fun z => by
    calc z * omegaPow (-1) z
        = (omegaPow (-1) z * z) * (z * omegaPow (-1) z) := by rw [hlinv z, one_mul]
      _ = omegaPow (-1) z * (z * (z * omegaPow (-1) z)) := by simp only [mul_assoc]
      _ = omegaPow (-1) z * (omegaPow (-1) z * z ^ 2) := by
          have hc : z ^ 2 * omegaPow (-1) z = omegaPow (-1) z * z ^ 2 := by
            rw [opK (-1) 2 z]
            calc z ^ 2 * omegaPow (-1) z
                = omegaPow (-1) z * (z * (z ^ 2 * omegaPow (-1) z)) := by
                  rw [← mul_assoc (omegaPow (-1) z) z, hlinv z, one_mul]
              _ = (omegaPow (-1) z * z ^ 3) * omegaPow (-1) z := by
                  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
              _ = omegaPow 1 z := by rw [opK, opM]; congr 1; norm_num
              _ = omegaPow ((-1 : ZHat) + ((2 : ℕ) : ZHat)) z := by congr 1; norm_num
          simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using congrArg (omegaPow (-1) z * ·)
              hc
      _ = omegaPow (-1) z * z := by
          rw [opK, show (-1 : ZHat) + ((2 : ℕ) : ZHat) =
            (0 : ZHat) + ((1 : ℕ) : ZHat) by norm_num,
            ← opK 0 1 z, h0 z, one_mul, pow_one]
      _ = 1 := hlinv z
  intro x y; have hs := hM.1 x 1 y 1; simp only [mul_one, mul_assoc] at hs
  calc x * y = omegaPow (-1) x * (x * (x * (y * y))) * omegaPow (-1) y := by
        simp only [← mul_assoc, hlinv x, one_mul]; simp only [mul_assoc, hrinv y, mul_one]
    _ = omegaPow (-1) x * (x * (y * (x * y))) * omegaPow (-1) y := by rw [hs]
    _ = y * x := by
        simp only [← mul_assoc, hlinv x, one_mul]; simp only [mul_assoc, hrinv y, mul_one]
private lemma op_commE {n : ℕ} (u : ImplicitOp n) : ∃ E : Fin n → PExp, ∀ (M : Type) [Monoid M]
  [Finite M], (∀ x y : M, x * y = y * x) → ∀ a : Fin n → M, u.eval M a = ((List.finRange n).map (fun
  i => (E i).eval (a i))).prod := by
  rcases ImplicitOp.ex_wseq u with ⟨w, hw⟩
  have hdiag : ∀ (m : ℕ) (hm : m ≤ n), ∃ (φ : ℕ → ℕ) (E : Fin m → PExp), StrictMono φ ∧ ∀ (j : Fin
    m) (M : Type) [Monoid M] [Finite M] (x : M), ∃ K, ∀ k ≥ K, x ^ (w (φ k)).count ⟨j.1,
    Nat.lt_of_lt_of_le j.2 hm⟩ = (E j).eval x := by
    intro m; induction m with
    | zero => exact fun _ => ⟨id, Fin.elim0, strictMono_id, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm; rcases ih (Nat.le_of_succ_le hm) with ⟨φ₀, E₀, hφ₀, hE₀⟩; let idx : Fin n := ⟨m, hm⟩
      rcases ex_expSub (fun k => (w (φ₀ k)).count idx) with ⟨ψ, Em, hψ, hEm⟩
      refine ⟨φ₀ ∘ ψ, Fin.snoc E₀ Em, hφ₀.comp hψ, fun j M _ _ x => ?_⟩
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · simpa using hEm M x
      · rcases hE₀ j₀ M x with ⟨K, hK⟩
        exact ⟨K, fun k hk => by
          simpa [Fin.snoc_castSucc] using hK (ψ k) (le_trans hk (hψ.id_le k))⟩
  rcases hdiag n (le_refl n) with ⟨φ, E, hφ, hE⟩; refine ⟨E, fun M _ _ hcomm a => ?_⟩
  have hword_comm : ∀ (l : List (Fin n)), (l.map a).prod = ((List.finRange n).map (fun i => a i ^
    l.count i)).prod := by
    intro l; induction l with
    | nil =>
      have : ∀ ls : List (Fin n), (ls.map (fun _ : Fin n => (1 : M))).prod = 1 := by
        intro ls; induction ls with | nil => rfl | cons _ _ ihs => rw [List.map_cons,
            List.prod_cons, ihs, mul_one]
      simp only [List.map_nil, List.prod_nil, List.count_nil, pow_zero]; exact (this _).symm
    | cons c ls ih =>
      have hpull : ∀ (xs : List (Fin n)), c ∈ xs → xs.Nodup → a c * (xs.map (fun i => a i ^ ls.count
        i)).prod = (xs.map (fun i => a i ^ (c :: ls).count i)).prod := by
        intro xs hmem hnd; induction xs with
        | nil => cases hmem
        | cons x xs ihx =>
          rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd'⟩
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← pow_succ',
            List.count_cons_self]
            congr 1; refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
            have hne : c ≠ y := fun h => hx_not (h ▸ hy)
            rw [List.count_cons_of_ne hne]
          · simp only [List.map_cons, List.prod_cons]
            have hne : c ≠ x := fun h => hx_not (h ▸ hmem')
            rw [← mul_assoc, hcomm (a c), mul_assoc, ihx hmem' hnd', List.count_cons_of_ne hne]
      rw [List.map_cons, List.prod_cons, ih, hpull (List.finRange n) (List.mem_finRange c)
        (List.nodup_finRange n)]
  rcases hw M a with ⟨K₀, hK₀⟩
  have hfin : ∃ K₁, ∀ i : Fin n, ∀ k ≥ K₁, a i ^ (w (φ k)).count i = (E i).eval (a i) := by
    choose Kf hKf using fun i : Fin n => hE i M (a i)
    refine ⟨(Finset.univ.sup Kf), fun i k hk =>
      hKf i k (le_trans (Finset.le_sup (Finset.mem_univ i)) hk)⟩
  rcases hfin with ⟨K₁, hK₁⟩; let K := max K₀ K₁
  rw [← hK₀ (φ K) (le_trans (le_max_left _ _) (hφ.id_le K)), hword_comm]
  exact congrArg List.prod (List.map_congr_left fun i _ => hK₁ i K (le_max_right _ _))
private lemma cmB (W : MonPV) (hcommW : W.Satisfies commIdentity.toPseudoidentity) : ∃ (γ₀ :
  ZHat) (optM : Option ℕ), W.Satisfies (perId γ₀) ∧ (∀ m, optM = some m → W.Satisfies (idxCd
  m).toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  commIdentity.toPseudoidentity.Holds M ∧ (perId γ₀).Holds M ∧ (∀ m, optM = some m → (idxCd
  m).toPseudoidentity.Holds M) := by
  classical
  rcases exists_principal_period W with ⟨γ₀, hW₀, hγ₀_imp⟩
  let optM : Option ℕ :=
    if h : ∃ m : ℕ, W.Satisfies (idxCd m).toPseudoidentity
    then some (Nat.find h) else none
  have hopt_W : ∀ m, optM = some m → W.Satisfies (idxCd m).toPseudoidentity := by
    intro m hm; dsimp only [optM] at hm; split_ifs at hm with h
    · cases hm; exact Nat.find_spec h
  have hopt_le : ∀ a : ℕ, W.Satisfies (idxCd a).toPseudoidentity → ∃ m, optM = some m ∧ m ≤ a := by
    intro a ha; have hex : ∃ m : ℕ, W.Satisfies (idxCd m).toPseudoidentity := ⟨a, ha⟩
    exact ⟨Nat.find hex, dif_pos hex, Nat.find_min' hex ha⟩
  refine ⟨γ₀, optM, hW₀, hopt_W, fun M _ _ => ⟨fun hWM =>
    ⟨hcommW M hWM, hW₀ M hWM, fun m hm => hopt_W m hm M hWM⟩, ?_⟩⟩
  rintro ⟨hcM, h₀M, hmM⟩; rw [reiterman_iff]; intro p hpW a
  have hMc : ∀ x y : M, x * y = y * x := (hC0 M).mp hcM; rcases op_commE p.lhs with ⟨E₁, hE₁⟩
  rcases op_commE p.rhs with ⟨E₂, hE₂⟩; change p.lhs.eval M a = p.rhs.eval M a
  rw [hE₁ M hMc a, hE₂ M hMc a]; refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  have h1s : ∀ (E : Fin p.arity → PExp) {N : Type} [Monoid N] [Finite N] (x : N) (L : List (Fin
    p.arity)), L.Nodup → i ∈ L → (L.map fun j => (E j).eval (if j = i then x else 1)).prod = (E
    i).eval x :=
    fun E {N} _ _ x L hL hi => by induction L with
      | nil => cases hi
      | cons j ls ih =>
        rcases List.nodup_cons.mp hL with ⟨hj, hls⟩; rcases List.mem_cons.mp hi with rfl | hi'
        · simp only [List.map_cons, List.prod_cons, ↓reduceIte]
          rw [List.prod_eq_one fun _ hx => by
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            simp [show q ≠ i from fun e => hj (e ▸ hq), ProfiniteExp.ev_one], mul_one]
        · simp [show j ≠ i from fun e => hj (e ▸ hi'), ProfiniteExp.ev_one, ih hls hi']
  have hiso : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, (E₁ i).eval x = (E₂ i).eval x
    := fun N _ _ hWN x => by
    have hc := (hC0 N).mp (hcommW N hWN)
    simpa [hE₁ N hc, hE₂ N hc, h1s _ x _ (List.nodup_finRange _) (List.mem_finRange i)] using hpW N
      hWN fun j => if j = i then x else 1
  have hsh : ∀ α β : ZHat, W.Satisfies (perId (α - β)) → omegaPow α (a i) = omegaPow β (a i) := fun
    α β hp => by
    rw [show α = α - β + β from (sub_add_cancel α β).symm, ← opM, (hPI _ M).mp (hγ₀_imp _
      hp M h₀M) (a i), opM, zero_add]
  have hcol : ∀ k, W.Satisfies (idxCd k).toPseudoidentity → a i ^ k = omegaPow (k : ZHat) (a i) :=
    fun k hc =>
    let ⟨m, hm, hmk⟩ := hopt_le k hc
    (hII k M).mp (idx_mono hmk (hmM m hm)) (a i)
  have hfi : ∀ k β, (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, x ^ k = omegaPow β x) →
    a i ^ k = omegaPow β (a i) := fun k β h =>
    (hcol k fun N _ _ hN => (iFi (h N hN)).1).trans (hsh k β (fun N _ _ hN => by
        have hp := (hPI _ N).mp (iFi (h N hN)).2; exact (hPI _ N).mpr fun x => by
          have h0 := (op0 _ x).mp (hp x)
          exact (op0 _ x).mpr (by
            rw [sub_eq_add_neg, rza, rzn, add_eq_zero_iff_eq_neg, neg_neg]
            rw [sub_eq_add_neg, rza, rzn, add_eq_zero_iff_eq_neg, neg_neg] at h0; exact h0.symm)))
  have hfl : ∀ k l, k < l → (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, x ^ k = x ^ l) →
    a i ^ k = a i ^ l := fun k l hkl h => by
    have hc : W.Satisfies (idxCd k).toPseudoidentity := fun N _ _ hN => (iFl hkl (h N hN)).1
    rw [hcol k hc, hcol l fun N _ _ hN => idx_mono (le_of_lt hkl) (hc N hN)]
    exact (hsh l k fun N _ _ hN => (iFl hkl (h N hN)).2).symm
  cases h1 : E₁ i <;> cases h2 : E₂ i <;> simp only [h1, h2, ProfiniteExp.eval] at hiso ⊢
  · rename_i k l; rcases lt_trichotomy k l with h | rfl | h
    · exact hfl k l h hiso
    · rfl
    · exact (hfl l k h fun N _ _ hN x => (hiso N hN x).symm).symm
  · exact hfi _ _ hiso
  · exact (hfi _ _ fun N _ _ hN x => (hiso N hN x).symm).symm
  · exact hsh _ _ fun N _ _ hN => (hPI _ N).mpr fun x => by
      rw [sub_eq_add_neg, ← opM, hiso N hN x, opM, add_neg_cancel]
private lemma pPr {α N : Type} [Monoid N] {l : List α} (hl : l.Nodup) (g : α → N) {s t : α}
  (h1 : ∀ j ∈ l, j ≠ s → j ≠ t → g j = 1) (h : ∃ a b c, l = a ++ s :: b ++ t :: c) : (l.map g).prod
  = g s * g t := by
  rcases h with ⟨a, b, c, rfl⟩; rw [List.append_assoc] at hl
  rcases List.nodup_append.mp hl with ⟨_, h₁, ha⟩; rcases List.nodup_cons.mp h₁ with ⟨hsn, h₂⟩
  rcases List.nodup_append.mp h₂ with ⟨_, h₃, hb⟩; rcases List.nodup_cons.mp h₃ with ⟨htn, _⟩
  have hz : ∀ q : List α, (∀ j ∈ q, j ∈ a ++ (s :: b ++ t :: c) ∧ j ≠ s ∧ j ≠ t) → (q.map g).prod =
    1 := fun q hq => List.prod_eq_one fun _ hx => by
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rcases hq j hj with ⟨hm, hs', ht'⟩; exact h1 j (List.append_assoc a _ _ ▸ hm) hs' ht'
  simp only [List.append_assoc, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hz
    a fun j hj => ⟨by simp [hj], fun e => ha j hj s (by simp) e, fun e => ha j hj t (by simp) e⟩, hz
    b fun j hj => ⟨by simp [hj], fun e => hsn (by simp [e ▸ hj]), fun e => hb j hj t (by simp) e⟩,
    hz c fun j hj => ⟨by simp [hj], fun e => hsn (by simp [e ▸ hj]), fun e => htn (e ▸ hj)⟩,
    one_mul, mul_one]
private lemma ex_invNd {α : Type} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hm : ∀ i, i ∈ l₁
  ↔ i ∈ l₂) (hne : l₁ ≠ l₂) : ∃ u v, u ≠ v ∧ (∃ a b c, l₁ = a ++ u :: b ++ v :: c) ∧ (∃ a b c, l₂ =
  a ++ v :: b ++ u :: c) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => exact (hne rfl).elim
    | cons y _ => cases (hm y).mpr List.mem_cons_self
  | cons x xs ih =>
    cases l₂ with
    | nil => cases (hm x).mp List.mem_cons_self
    | cons y ys =>
      rcases List.nodup_cons.mp h₁ with ⟨hxn, hxs⟩; rcases List.nodup_cons.mp h₂ with ⟨hyn, hys⟩
      by_cases e : x = y
      · subst e
        rcases ih hxs hys (fun i => ⟨fun h => (List.mem_cons.mp ((hm i).mp (List.mem_cons_of_mem x
          h))).resolve_left fun r => hxn (r ▸ h), fun h => (List.mem_cons.mp ((hm i).mpr
          (List.mem_cons_of_mem x h))).resolve_left fun r => hyn (r ▸ h)⟩) (fun r => hne (congrArg _
          r)) with ⟨u, v, huv, ⟨a, b, c, rfl⟩, ⟨a', b', c', rfl⟩⟩
        exact ⟨u, v, huv, ⟨x :: a, b, c, rfl⟩, ⟨x :: a', b', c', rfl⟩⟩
      · rcases List.append_of_mem ((List.mem_cons.mp ((hm y).mpr List.mem_cons_self)).resolve_left
        (Ne.symm e)) with ⟨b, c, rfl⟩
        rcases List.append_of_mem ((List.mem_cons.mp ((hm x).mp List.mem_cons_self)).resolve_left e)
          with ⟨b', c', rfl⟩
        exact ⟨x, y, e, ⟨[], b, c, rfl⟩, ⟨[], b', c', rfl⟩⟩
private lemma i1B (W : MonPV) (hW : W.IsSub leePV) (hng : ¬ W.Satisfies grpId) (hnc : ¬
  W.Satisfies commIdentity.toPseudoidentity) (hidx1 : W.Satisfies (idxCd 1).toPseudoidentity) : ∃ γ₀
  : ZHat, W.Satisfies (perId γ₀) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  starIdentity1.toPseudoidentity.Holds M ∧ starIdentity2.toPseudoidentity.Holds M ∧ (idxCd
  1).toPseudoidentity.Holds M ∧ (perId γ₀).Holds M := by
  classical
  rcases exists_principal_period W with ⟨γ₀, hW₀, hγ₀⟩
  refine ⟨γ₀, hW₀, fun M _ _ => ⟨fun h => ⟨((hSI M).mpr (hW M h)).1, ((hSI M).mpr (hW M
    h)).2, hidx1 M h, hW₀ M h⟩, fun ⟨hs1, hs2, hMi, hM₀⟩ => (reiterman_iff W M).mpr fun p hpW a =>
    ?_⟩⟩
  have hid1 : ∀ {N : Type} [Monoid N] [Finite N], (idxCd 1).toPseudoidentity.Holds N → ∀ x : N, x =
    omegaPow 1 x := fun hi x => by
    simpa using (hII 1 _).mp hi x
  have hev1 : ∀ {N : Type} [Monoid N] [Finite N], (idxCd 1).toPseudoidentity.Holds N → ∀ (E : PExp)
    (x : N), E ≠ .fin 0 → E.eval x = omegaPow E.rho x := fun hi E x hE => by
    cases E with
    | inf _ => rfl
    | fin m =>
      rcases m with _ | m; · exact (hE rfl).elim
      change x ^ (m + 1) = _; rw [pow_succ']
      conv_lhs => lhs; rw [hid1 hi x]
      simp [opK, ProfiniteExp.rho, add_comm]
  have hnf : ∀ u : ImplicitOp p.arity, ∃ (o : List (Fin p.arity)) (ρ : Fin p.arity → ZHat), o.Nodup
    ∧ ∀ {N : Type} [Monoid N] [Finite N], SatSt N → (idxCd 1).toPseudoidentity.Holds N → ∀ f : Fin
    p.arity → N, u.eval N f = (o.map fun i => omegaPow (ρ i) (f i)).prod := fun u => by
    rcases op_toNF u with ⟨nf, hnf⟩
    let blkL : Fin (nf.tmpl.simples.length + 1) → List (Fin p.arity × ZHat) := fun b =>
      ((nf.tmpl.blockOld b ++ nf.tmpl.blockNew b).filter fun i =>
        if nf.exp b i = .fin 0 then false else true).map fun i => (i, (nf.exp b i).rho)
    let flat : ∀ s : List (Fin p.arity),
        (Fin (s.length + 1) → List (Fin p.arity × ZHat)) → List (Fin p.arity × ZHat) := fun s =>
      List.rec (motive := fun l => (Fin (l.length + 1) → _) → _) (fun g => g 0)
        (fun c _ r g => g 0 ++ (c, 1) :: r fun b => g b.succ) s
    let seq := flat nf.tmpl.simples blkL
    let sumI : List (Fin p.arity × ZHat) → Fin p.arity → ZHat := fun xs i =>
      ((xs.filter fun q => if q.1 = i then true else false).map Prod.snd).sum
    refine ⟨fOc (seq.map Prod.fst), sumI seq, nFO _, fun {N} _ _ hNs hNi f => ?_⟩
    have hbl : ∀ b, ePw f (nf.tmpl.blockOld b) (nf.exp b) * ePw f (nf.tmpl.blockNew b) (nf.exp
      b) = ((blkL b).map fun q => omegaPow q.2 (f q.1)).prod := fun b => by
      have hl : ∀ ls : List (Fin p.arity), ePw f ls (nf.exp b) = (((ls.filter fun i => if nf.exp b
        i = .fin 0 then false else true).map fun i => (i, (nf.exp b i).rho)).map fun q => omegaPow
        q.2 (f q.1)).prod := fun ls => by
        induction ls with
        | nil => rfl
        | cons i ls ih =>
          change (nf.exp b i).eval (f i) * ePw f ls (nf.exp b) = _; rw [ih, List.filter_cons]
          by_cases h0 : nf.exp b i = .fin 0
          · simp [h0, ProfiniteExp.eval]
          · simp [h0, hev1 hNi _ _ h0]
      simp only [blkL, hl, List.filter_append, List.map_append, List.prod_append]
    have hfl : ∀ (s : List (Fin p.arity)) (g : Fin (s.length + 1) → List (Fin p.arity × ZHat)), eCh
      f s (fun b => ((g b).map fun q => omegaPow q.2 (f q.1)).prod) = ((flat s g).map fun q =>
      omegaPow q.2 (f q.1)).prod := fun s => by
      induction s with
      | nil => intro g; rfl
      | cons c cs ih =>
        intro g
        have he1 : eCh f (c :: cs) (fun b => ((g b).map fun q => omegaPow q.2 (f q.1)).prod) =
          ((g 0).map fun q => omegaPow q.2 (f q.1)).prod *
            (f c * eCh f cs fun b => ((g b.succ).map fun q => omegaPow q.2 (f q.1)).prod) := rfl
        have he2 : flat (c :: cs) g = g 0 ++ (c, 1) :: flat cs (fun b => g b.succ) := rfl
        rw [he1, he2]
        simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ← ih]
        rw [← hid1 hNi (f c)]
    have hcol : ∀ xs : List (Fin p.arity × ZHat), (xs.map fun q => omegaPow q.2 (f q.1)).prod =
      ((fOc (xs.map Prod.fst)).map fun i => omegaPow (sumI xs i) (f i)).prod := fun xs => by
      have hpul : ∀ (l : List (Fin p.arity)) (r : Fin p.arity → ZHat) (i : Fin p.arity) (α : ZHat),
        i ∈ l → l.Nodup → (l.map fun j => omegaPow (r j) (f j)).prod * omegaPow α (f i) = (l.map fun
        j => omegaPow (r j + if j = i then α else 0) (f j)).prod := fun l r i α => by
        induction l with
        | nil => intro h; cases h
        | cons z zs ih =>
          intro hi hnd; rcases List.nodup_cons.mp hnd with ⟨hzn, hzs⟩
          rcases List.mem_cons.mp hi with rfl | hi'
          · have hc := sNP hNs (x := f i) (y := (zs.map fun j => omegaPow (r j) (f j)).prod)
              (L := omegaPow (r i) (f i)) (R := 1)
              (fEx (E := ProfiniteExp.inf (r i)) (by simp) (f i)) (.inf 1) (.inf α)
              (Or.inr (Or.inr ⟨1, rfl⟩))
            dsimp only [ProfiniteExp.eval] at hc
            rw [List.map_cons, List.prod_cons, show omegaPow (r i) (f i) * _ * omegaPow α (f i) =
              omegaPow (r i) (f i) * (omegaPow 1 ((zs.map fun j => omegaPow (r j) (f j)).prod) *
                omegaPow α (f i)) * 1 by simp [← hid1 hNi, mul_assoc], hc, ← hid1 hNi,
              List.map_cons, List.prod_cons, if_pos rfl, ← opM, mul_one, mul_assoc]
            exact congrArg _ (congrArg _ (congrArg List.prod (List.map_congr_left fun j hj => by
              rw [if_neg fun e : j = i => hzn (e ▸ hj), add_zero])))
          · simp only [List.map_cons, List.prod_cons, mul_assoc, ih hi' hzs, if_neg (fun e : z = i
            => hzn (e ▸ hi')), add_zero]
      induction xs using List.reverseRecOn with
      | nil => rfl
      | append_singleton ys q ih =>
        have hfo : ∀ l : List (Fin p.arity), fOc (l ++ [q.1]) = if q.1 ∈ l then fOc l else
          fOc l ++ [q.1] := fun l => by
          induction l with
          | nil => rfl
          | cons z zs ihz =>
            change z :: (fOc (zs ++ [q.1])).filter (nBl z) = _
            rw [ihz]; by_cases e : q.1 = z
            · subst e; change _ = if _ then _ else _
              rw [if_pos List.mem_cons_self]; split_ifs with hm
              · rfl
              · rw [List.filter_append, show ([q.1].filter (nBl q.1)) = [] by simp [nBl],
                  List.append_nil]; rfl
            · change _ = if _ then _ else _
              by_cases hm : q.1 ∈ zs
              · rw [if_pos hm, if_pos (List.mem_cons_of_mem _ hm)]; rfl
              · rw [if_neg hm, if_neg (by simp [e, hm]), List.filter_append,
                  show ([q.1].filter (nBl z)) = [q.1] by simp [nBl, e]]; rfl
        have hsi : ∀ j, sumI (ys ++ [q]) j = sumI ys j + if j = q.1 then q.2 else 0 := fun j => by
          simp only [sumI, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
            List.filter_nil]
          by_cases e : q.1 = j
          · subst e; simp
          · simp [e, Ne.symm e]
        rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih,
          List.map_append, List.map_singleton, hfo]
        by_cases hm : q.1 ∈ ys.map Prod.fst
        · rw [if_pos hm, hpul _ _ q.1 q.2 (mFO.mpr hm) (nFO _)]; simp only [hsi]
        · have h0 : sumI ys q.1 = 0 := by
            have hf : ys.filter (fun x => if x.1 = q.1 then true else false) = [] :=
              List.filter_eq_nil_iff.mpr fun x hx => by
                simp [show x.1 ≠ q.1 from fun e => hm (e ▸ List.mem_map_of_mem (f := Prod.fst) hx)]
            dsimp only [sumI]; rw [hf]; rfl
          rw [if_neg hm, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun j hj => by
            rw [hsi, if_neg fun e : j = q.1 => hm (e ▸ mFO.mp hj), add_zero])) ?_
          rw [hsi, if_pos rfl, h0, zero_add]
    rw [hnf N hNs f]; exact (congrArg (eCh f nf.tmpl.simples) (funext hbl)).trans ((hfl
      nf.tmpl.simples blkL).trans (hcol seq))
  rcases hnf p.lhs with ⟨o₁, ρ₁, hnd₁, h₁⟩; rcases hnf p.rhs with ⟨o₂, ρ₂, hnd₂, h₂⟩
  have hsing : ∀ (o : List (Fin p.arity)) (ρ : Fin p.arity → ZHat), o.Nodup → ∀ (i : Fin p.arity) {N
    : Type} [Monoid N] [Finite N] (x : N), (o.map fun j => omegaPow (ρ j) (if j = i then x else
    1)).prod = if i ∈ o then omegaPow (ρ i) x else 1 := fun o ρ hnd i N _ _ x => by
    induction o with
    | nil => simp
    | cons j os ih =>
      rcases List.nodup_cons.mp hnd with ⟨hjn, hnds⟩
      simp only [List.map_cons, List.prod_cons, ih hnds, List.mem_cons]
      by_cases e : j = i; · subst e; simp [hjn]
      · simp [e, Ne.symm e, op1]
  have heq1 : ∀ i (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, (if i ∈ o₁ then omegaPow (ρ₁
    i) x else 1) = (if i ∈ o₂ then omegaPow (ρ₂ i) x else 1) := fun i N _ _ hN x => by
      simpa only [hsing o₁ ρ₁ hnd₁ i x, hsing o₂ ρ₂ hnd₂ i x] using (h₁ (hW N hN) (hidx1 N hN) (fun
        j => if j = i then x else 1)).symm.trans ((hpW N hN _).trans (h₂ (hW N hN) (hidx1 N hN) _))
  have hmem : ∀ i, i ∈ o₁ ↔ i ∈ o₂ := fun i => by
    have hi : ∀ (r : ZHat), (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, omegaPow r x =
      1) → False := fun r h => hng fun N _ _ hN x => by
        change (omegaAddOp 0).eval N x = 1; rw [oEv 0 N x]
        rw [show (0 : ZHat) = r * 0 from (mul_zero r).symm, ← opC, h N hN, op1]
    exact ⟨fun h1 => Classical.byContradiction fun h2 => hi (ρ₁ i) fun N _ _ hN x => by
        simpa [h1, h2] using heq1 i N hN x,
      fun h2 => Classical.byContradiction fun h1 => hi (ρ₂ i) fun N _ _ hN x => by
        simpa [h1, h2] using (heq1 i N hN x).symm⟩
  have hord : o₁ = o₂ := Classical.byContradiction fun hne => hnc fun N _ _ hN f => by
    rcases ex_invNd hnd₁ hnd₂ hmem hne with ⟨u, v, huv, h1, h2⟩
    have hωc : T2Hld (.inf 0) (.inf 0) [] N := fun x y _ => by
      let g : Fin p.arity → N := fun j =>
        if j = u then omegaPow 0 x else if j = v then omegaPow 0 y else 1
      have hp : ∀ (o : List (Fin p.arity)) (ρ : Fin p.arity → ZHat), o.Nodup → ∀ {s t}, (s = u ∧ t =
        v ∨ s = v ∧ t = u) → (∃ a b c, o = a ++ s :: b ++ t :: c) → (o.map fun j => omegaPow (ρ j)
        (g j)).prod = g s * g t := fun o ρ ho {s t} hst h => (pPr ho (fun j => omegaPow (ρ j)
        (g j)) (fun j _ hs ht => by
            rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g, hs, ht, op1]) h).trans
          (by rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [g, huv.symm, opC])
      simpa [evalType2Tail, ProfiniteExp.eval, g, huv.symm] using (hp o₁ ρ₁ hnd₁ (Or.inl ⟨rfl, rfl⟩)
        h1).symm.trans ((h₁ (hW N hN) (hidx1 N hN) g).symm.trans ((hpW N hN g).trans ((h₂ (hW N hN)
        (hidx1 N hN) g).trans (hp o₂ ρ₂ hnd₂ (Or.inr ⟨rfl, rfl⟩) h2))))
    let f0 : N := f (0 : Fin 2); let f1 : N := f (1 : Fin 2)
    have h11 : omegaPow 1 f0 * omegaPow 1 f1 * 1 = omegaPow 1 f1 * omegaPow 1 f0 * 1 := (t2C
      (.inf 1) (.inf 1) [] (by simp) (by simp) (Or.inl ⟨_, List.mem_cons_self, 1, rfl⟩) (Or.inl ⟨_,
      List.mem_cons_self, 1, rfl⟩) N (hW N hN)).mpr hωc f0 f1 Fin.elim0
    rw [mul_one, mul_one, ← hid1 (hidx1 N hN) f0, ← hid1 (hidx1 N hN) f1] at h11
    change f0 * (f1 * 1) = f1 * (f0 * 1); simpa only [mul_one] using h11
  subst hord; have hMs := (hSI M).mp ⟨hs1, hs2⟩; rw [h₁ hMs hMi a, h₂ hMs hMi a]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have hper : W.Satisfies (perId (ρ₁ i - ρ₂ i)) := fun N _ _ hN =>
    (hPI _ N).mpr fun x => by
      have h := heq1 i N hN x; rw [if_pos hi, if_pos hi] at h
      let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
      rw [op0, sub_eq_add_neg, rza, rzn, ← sub_eq_add_neg,
        sub_eq_zero]
      have h' : omegaPow (ρ₁ i + -ρ₂ i) x = omegaPow 0 x := by
        rw [← opM, h, opM, add_neg_cancel]
      have h0 := (op0 _ x).mp h'
      rwa [rza, rzn, add_eq_zero_iff_eq_neg, neg_neg] at h0
  have h0 := (hPI _ M).mp (hγ₀ _ hper M hM₀) (a i)
  calc omegaPow (ρ₁ i) (a i) = omegaPow (ρ₁ i - ρ₂ i) (a i) * omegaPow (ρ₂ i) (a i) := by
        rw [opM, sub_add_cancel]
    _ = omegaPow (ρ₂ i) (a i) := by rw [h0, opM, zero_add]
private def sEx : List PExp → PExp
  | [] => .fin 0
  | e :: es => e.add (sEx es)
private lemma sumProfExp_eval {M : Type*} [Monoid M] [Finite M] (x : M) : ∀ es : List PExp, (sEx
  es).eval x = (es.map (fun e => e.eval x)).prod
  | [] => by simp [sEx, ProfiniteExp.eval]
  | e :: es => by
    simp only [sEx, List.map_cons, List.prod_cons, ProfiniteExp.ev_add, sumProfExp_eval x es]
private lemma sumProfExp_eq_fin_zero : ∀ es : List PExp, sEx es = .fin 0 ↔ ∀ e ∈ es, e = .fin 0
  | [] => by simp [sEx]
  | e :: es => by
    simp only [sEx, List.mem_cons]; constructor
    · intro h; cases e with
      | inf α => cases hs : sEx es <;> rw [hs] at h <;> cases h
      | fin m =>
        cases hs : sEx es with
        | inf β => rw [hs] at h; cases h
        | fin k =>
          rw [hs] at h; simp only [ProfiniteExp.add, ProfiniteExp.fin.injEq] at h
          have hm0 : m = 0 := by omega
          have hk0 : k = 0 := by omega
          subst hm0 hk0; rintro _ (rfl | hmem)
          · rfl
          · exact (sumProfExp_eq_fin_zero es).mp hs _ hmem
    · intro h; rw [h e (Or.inl rfl), (sumProfExp_eq_fin_zero es).mpr fun u hu => h u (Or.inr hu)]
      rfl
private lemma t2S (es : List PExp) : Tot2 es ↔ (∃ m : ℕ, 2 ≤ m ∧ sEx es = .fin m) ∨ (∃ α,
  sEx es = .inf α) := by
  induction es with
  | nil => simp [Tot2, TotalGeTwo, sEx]
  | cons e es ih =>
    have hstep : (∃ u ∈ e :: es, ∃ α, u = .inf α) ↔ (∃ α, e = .inf α) ∨ (∃ u ∈ es, ∃ α, u = .inf α)
      := by
      simp only [List.mem_cons, exists_eq_or_imp]
    simp only [TotalGeTwo, hstep, List.map_cons, List.sum_cons, sEx]; cases e with
    | inf α =>
      refine ⟨fun _ => Or.inr ?_, fun _ => Or.inl (Or.inl ⟨α, rfl⟩)⟩
      cases sEx es <;> exact ⟨_, rfl⟩
    | fin m =>
      cases hs : sEx es with
      | inf β =>
        have hih : Tot2 es := ih.mpr (Or.inr ⟨β, hs⟩)
        refine ⟨fun _ => Or.inr ⟨_, rfl⟩, fun _ => ?_⟩
        rcases hih with ⟨u, hu, γ, hγ⟩ | hsum
        · exact Or.inl (Or.inr ⟨u, hu, γ, hγ⟩)
        · exact Or.inr (by dsimp only; omega)
      | fin k =>
        have hno_inf : ¬ ∃ u ∈ es, ∃ α, u = .inf α := by
          rintro ⟨u, hu, α, hα⟩
          have h1 : ∀ (ls : List PExp), (∃ q ∈ ls, ∃ β, q = .inf β) → ∃ β, sEx ls = .inf β := by
            intro ls; induction ls with
            | nil => rintro ⟨_, h, _⟩; cases h
            | cons q ls ihl =>
              rintro ⟨w, hw, β, rfl⟩; rcases List.mem_cons.mp hw with rfl | hw'
              · dsimp only [sEx]; cases sEx ls <;> exact ⟨_, rfl⟩
              · rcases ihl ⟨_, hw', β, rfl⟩ with ⟨γ, hγ⟩
                dsimp only [sEx]; rw [hγ]; cases q <;> exact ⟨_, rfl⟩
          rcases h1 es ⟨u, hu, α, hα⟩ with ⟨γ, hγ⟩; rw [hs] at hγ; cases hγ
        have hsum_eq : ∀ (ls : List PExp) (q : ℕ), sEx ls = .fin q →
            (ls.map fun u => match u with | .fin n => n | .inf _ => 0).sum = q := by
          intro ls; induction ls with
          | nil => intro q h; cases h; rfl
          | cons v vs ihv =>
            intro q h; dsimp only [sEx] at h
            cases v <;> cases hvs : sEx vs <;> rw [hvs] at h <;> cases h
            have := ihv _ hvs; simp only [List.map_cons, List.sum_cons]; omega
        have hsum_eq := hsum_eq es k hs
        simp only [ProfiniteExp.add, hno_inf, ProfiniteExp.fin.injEq, reduceCtorEq,
          exists_false, false_or]
        exact ⟨fun h => Or.inl ⟨m + k, by
            have : 2 ≤ m + (es.map fun u => match u with | .fin n => n | .inf _ => 0).sum := h
            omega, rfl⟩,
          fun h => by
            rcases h with ⟨_, h1, h2⟩ | h
            · change 2 ≤ m + (es.map fun u => match u with | .fin n => n | .inf _ => 0).sum; omega
            · exact h.elim⟩
private def PNF.totExp {n : ℕ} (nf : PNF n) (i : Fin n) : PExp := if i ∈ nf.tmpl.simples then
  .fin 1 else sEx (List.ofFn fun b => nf.exp b i)
private lemma evTmpl_1 {M : Type*} [Monoid M] [Finite M] {n : ℕ} (nf : PNF n) (i : Fin n) (x : M)
  : evTmpl nf.tmpl nf.exp (fun j => if j = i then x else 1) = (nf.totExp i).eval x := by
  classical
  let a : Fin n → M := fun j => if j = i then x else 1
  have hpl : ∀ b (ls : List (Fin n)), ls.Nodup → ePw a ls (nf.exp b) = if i ∈ ls then (nf.exp b
    i).eval x else 1 := fun b ls h => by
    induction ls with
    | nil => simp [ePw]
    | cons j ls ih =>
      rcases List.nodup_cons.mp h with ⟨hj, hs⟩
      change (nf.exp b j).eval (a j) * ePw a ls (nf.exp b) = _; rw [ih hs]
      by_cases e : j = i
      · subst e; simp [a, hj]
      · simp [a, e, show i ≠ j from Ne.symm e, ProfiniteExp.ev_one]
  have hbl : ∀ b, ePw a (nf.tmpl.blockOld b) (nf.exp b) * ePw a (nf.tmpl.blockNew b) (nf.exp b)
    = (nf.exp b i).eval x := fun b => by
    rw [hpl b _ (nf.tmpl.old_nodup b), hpl b _ (nf.tmpl.new_nodup b)]
    by_cases ho : i ∈ nf.tmpl.blockOld b
    · rcases (nf.old_iff b i).mp ho with ⟨b', hb', hn'⟩
      simp [ho, show i ∉ nf.tmpl.blockNew b from fun h =>
        (nf.new_first b' i hn').1 ((nf.new_first b i h).2 b' hb')]
    · by_cases hn : i ∈ nf.tmpl.blockNew b <;>
        simp [ho, hn, nf.exp_outside b i, ProfiniteExp.eval]
  change eCh a nf.tmpl.simples _ = _; rw [funext hbl]
  have h1c : ∀ (ts : List (Fin n)), i ∉ ts → eCh a ts (fun _ => (1 : M)) = 1 :=
    fun ts => by induction ts with
      | nil => intro _; rfl
      | cons t ts ih => intro hi; simp [eCh, a, show t ≠ i from fun e =>
          hi (e ▸ List.mem_cons_self), ih fun h => hi (List.mem_cons_of_mem _ h)]
  by_cases his : i ∈ nf.tmpl.simples
  · have h0 : (fun b => (nf.exp b i).eval x) = fun _ => (1 : M) :=
      funext fun b => by simp [nf.exp_simple b i his, ProfiniteExp.eval]
    rw [h0]; simp only [PNF.totExp, if_pos his, ProfiniteExp.eval, pow_one]
    have : ∀ (ts : List (Fin n)), ts.Nodup → i ∈ ts → eCh a ts (fun _ => (1 : M)) = x :=
      fun ts => by induction ts with
        | nil => intro _ h; cases h
        | cons t ts ih =>
          intro hnd hm; rcases List.nodup_cons.mp hnd with ⟨ht, hts⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp [eCh, a, h1c ts ht]
          · simp [eCh, a, show t ≠ i from fun e => ht (e ▸ hm'), ih hts hm']
    exact this _ nf.tmpl.simples_nodup his
  · simp only [PNF.totExp, if_neg his]
    have : ∀ (ts : List (Fin n)) (f : Fin (ts.length + 1) → PExp), i ∉ ts → eCh a ts (fun b => (f
      b).eval x) = (sEx (List.ofFn f)).eval x :=
      fun ts => by induction ts with
        | nil =>
          intro f _; simp only [eCh, List.ofFn_succ, List.ofFn_zero, sEx]
          cases f 0 <;> simp [ProfiniteExp.add, ProfiniteExp.eval]
        | cons t ts ih =>
          intro f hi; simp only [eCh, a, show t ≠ i from fun e =>
            hi (e ▸ List.mem_cons_self), ↓reduceIte, one_mul, List.ofFn_succ, sEx,
            ih (fun b => f b.succ) fun h => hi (List.mem_cons_of_mem _ h), ProfiniteExp.ev_add]
    exact this _ _ his
private lemma nf_rep2 {n : ℕ} (nf : PNF n) {i : Fin n} (hrep : ∃ b, i ∈ nf.tmpl.blockNew b) :
  Tot2 (List.ofFn fun b => nf.exp b i) := by
  rcases hrep with ⟨b, hb⟩; rcases nf.rep_ge_two b i hb with ⟨b', α, hα⟩ | hsum
  · exact Or.inl ⟨nf.exp b' i, List.mem_ofFn.mpr ⟨b', rfl⟩, α, hα⟩
  · right
    have : ∀ {m : ℕ} (g : Fin m → ℕ), (List.ofFn g).sum = ∑ k, g k := fun {m} => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro g; rw [List.ofFn_succ, List.sum_cons, ih,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
        refine congrArg (g 0 + ·) (Finset.sum_bij (fun (k : Fin m) _ => k.succ)
          (fun k _ => Finset.mem_erase.mpr ⟨k.succ_ne_zero, Finset.mem_univ _⟩)
          (fun _ _ _ _ => Fin.succ_inj.mp)
          (fun k hk =>
            have hk0 : k.1 ≠ 0 := fun e => (Finset.mem_erase.mp hk).1 (Fin.ext e)
            ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          fun _ _ => rfl)
    change 2 ≤ ((List.ofFn fun b => nf.exp b i).map fun e =>
      match e with | .fin m => m | .inf _ => 0).sum
    rw [List.map_ofFn, this]; exact hsum
private structure BCg {n : ℕ} (hs : List (Fin n)) (Rep : Fin n → Prop) where
  bo : Fin (hs.length + 1) → List (Fin n)
  bn : Fin (hs.length + 1) → List (Fin n)
  exp : Fin (hs.length + 1) → Fin n → PExp
  bo_nodup : ∀ b, (bo b).Nodup
  bn_nodup : ∀ b, (bn b).Nodup
  non_rep : ∀ i, ¬ Rep i → ∀ b, i ∉ bo b ∧ i ∉ bn b ∧ exp b i = .fin 0
  rep_ge2 : ∀ i, Rep i → Tot2 (List.ofFn fun b => exp b i)
  rep_first : ∀ i, Rep i → ∃ b₀ : Fin (hs.length + 1), exp b₀ i ≠ .fin 0 ∧ i ∈ bn b₀ ∧ i ∉ bo b₀ ∧
    (∀ b < b₀, i ∉ bo b ∧ i ∉ bn b ∧ exp b i = .fin 0) ∧ (∀ b, b₀ < b → i ∈ bo b ∧ i ∉ bn b)
private noncomputable def BCg.eval {M : Type*} [Monoid M] [Finite M] {n : ℕ} {hs : List (Fin n)}
  {Rep : Fin n → Prop} (cfg : BCg hs Rep) (a : Fin n → M) : M := eCh a hs fun b =>
    ePw a (cfg.bo b) (cfg.exp b) * ePw a (cfg.bn b) (cfg.exp b)
private def nfToBlockConfig {n : ℕ} (nf : PNF n) : BCg nf.tmpl.simples (fun i => ∃ b, i ∈
  nf.tmpl.blockNew b) where
  bo := nf.tmpl.blockOld
  bn := nf.tmpl.blockNew
  exp := nf.exp
  bo_nodup := nf.tmpl.old_nodup
  bn_nodup := nf.tmpl.new_nodup
  non_rep i hnr b := by
    have hno : i ∉ nf.tmpl.blockOld b := fun ho => by
      rcases (nf.old_iff b i).mp ho with ⟨b', _, hb'⟩; exact hnr ⟨b', hb'⟩
    have hnn : i ∉ nf.tmpl.blockNew b := fun hn => hnr ⟨b, hn⟩
    exact ⟨hno, hnn, nf.exp_outside b i hno hnn⟩
  rep_ge2 _ hr := nf_rep2 nf hr
  rep_first i hr := by
    rcases hr with ⟨b₀, hb₀⟩; have hnf0 := nf.new_first b₀ i hb₀
    have hno0 : i ∉ nf.tmpl.blockOld b₀ := fun ho => by
      rcases (nf.old_iff b₀ i).mp ho with ⟨b', hb', hb'n⟩
      exact (nf.new_first b' i hb'n).1 (hnf0.2 b' hb')
    refine ⟨b₀, hnf0.1, hb₀, hno0, fun b hb => ?_, fun b hb => ?_⟩
    · have hno : i ∉ nf.tmpl.blockOld b := fun ho => by
        rcases (nf.old_iff b i).mp ho with ⟨b', hb', hb'n⟩
        exact (nf.new_first b' i hb'n).1 (hnf0.2 b' (lt_trans hb' hb))
      have hnn : i ∉ nf.tmpl.blockNew b := fun hn =>
        (nf.new_first b i hn).1 (hnf0.2 b hb)
      exact ⟨hno, hnn, hnf0.2 b hb⟩
    · have hno : i ∈ nf.tmpl.blockOld b := (nf.old_iff b i).mpr ⟨b₀, hb, hb₀⟩
      have hnn : i ∉ nf.tmpl.blockNew b := fun hn =>
        hnf0.1 ((nf.new_first b i hn).2 b₀ hb)
      exact ⟨hno, hnn⟩
private lemma cfg_ev1 {M : Type*} [Monoid M] [Finite M] {n : ℕ} {hs : List (Fin n)} (hnd : hs.Nodup)
  {Rep : Fin n → Prop} (hdisj : ∀ j, Rep j → j ∉ hs) (cfg : BCg hs Rep) {i : Fin n} (hi : Rep i)
  (x : M) (g : Fin hs.length → M) : ∃ a : Fin n → M, a i = x ∧ (∀ t : Fin hs.length, a (hs[t.1]'t.2)
  = g t) ∧ (∀ j, j ≠ i → j ∉ hs → a j = 1) ∧ cfg.eval a = evalType1Word x (List.ofFn fun b =>
  cfg.exp b i) fun j => g (j.cast (by simp)) := by
  classical
  let a : Fin n → M := fun j => if j = i then x
    else if h : ∃ t : Fin hs.length, hs[t.1]'t.2 = j then g h.choose else 1
  have hai : a i = x := if_pos rfl
  have hahs : ∀ t : Fin hs.length, a (hs[t.1]'t.2) = g t := fun t => by
    have hex : ∃ s : Fin hs.length, hs[s.1]'s.2 = hs[t.1]'t.2 := ⟨t, rfl⟩
    simp only [a, show hs[t.1]'t.2 ≠ i from fun e => hdisj i hi (e ▸ List.getElem_mem t.2),
      ↓reduceIte, dif_pos hex]
    exact congrArg g (List.nodup_iff_injective_getElem.mp hnd hex.choose_spec)
  have ha1 : ∀ j, j ≠ i → j ∉ hs → a j = 1 := fun j h1 h2 => by
    simp [a, h1, show ¬ ∃ t : Fin hs.length, hs[t.1]'t.2 = j from fun ⟨t, e⟩ =>
      h2 (e ▸ List.getElem_mem t.2)]
  refine ⟨a, hai, hahs, ha1, ?_⟩
  have hpl : ∀ b (ls : List (Fin n)), ls.Nodup → (∀ j ∈ ls, j ∉ hs) → ePw a ls (cfg.exp b) = if i
    ∈ ls then (cfg.exp b i).eval x else 1 :=
    fun b ls hl hh => by induction ls with
      | nil => rfl
      | cons j ls ih =>
        rcases List.nodup_cons.mp hl with ⟨hj, hs'⟩
        change (cfg.exp b j).eval (a j) * ePw a ls (cfg.exp b) = _
        rw [ih hs' fun k hk => hh k (List.mem_cons_of_mem _ hk)]
        by_cases e : j = i; · subst e; simp [hai, hj]
        · simp [ha1 j e (hh j List.mem_cons_self), ProfiniteExp.ev_one, Ne.symm e]
  have hnh : ∀ b j, j ∈ cfg.bo b ∨ j ∈ cfg.bn b → j ∉ hs := fun b j h =>
    hdisj j (Classical.byContradiction fun hn =>
      h.elim (cfg.non_rep j hn b).1 (cfg.non_rep j hn b).2.1)
  have hbl : ∀ b, ePw a (cfg.bo b) (cfg.exp b) * ePw a (cfg.bn b) (cfg.exp b) = (cfg.exp b
    i).eval x := fun b => by
    rw [hpl b _ (cfg.bo_nodup b) fun j h => hnh b j (Or.inl h), hpl b _ (cfg.bn_nodup b) fun j h =>
      hnh b j (Or.inr h)]
    rcases cfg.rep_first i hi with ⟨b₀, _, hn0, ho0, hl, hg⟩
    rcases lt_trichotomy b b₀ with h | rfl | h
    · simp [(hl b h).1, (hl b h).2.1, (hl b h).2.2, ProfiniteExp.eval]
    · simp [ho0, hn0]
    · simp [(hg b h).1, (hg b h).2]
  change eCh a hs _ = _; rw [funext hbl]
  have hch : ∀ (ts : List (Fin n)) (f : Fin (ts.length + 1) → PExp) (gs : Fin ts.length → M), (∀ t :
    Fin ts.length, a (ts[t.1]'t.2) = gs t) → eCh a ts (fun b => (f b).eval x) = evalType1Word x
    (List.ofFn f) fun j => gs (j.cast (by simp)) := fun ts => by
    induction ts with
    | nil => intro _ _ _; rfl
    | cons t ts ih =>
      intro f gs hg
      have h0 : a t = gs ⟨0, Nat.succ_pos _⟩ := hg ⟨0, Nat.succ_pos _⟩
      rw [eCh, h0, ih (fun b => f b.succ) (fun j => gs j.succ) fun j => hg j.succ]
      cases ts with
      | nil => exact (e1C x (List.ofFn_succ (f := f)) fun _ => rfl).symm
      | cons t' ts' =>
        have h1 : evalType1Word x (List.ofFn fun b => f b.succ)
            (fun j => gs (j.cast (by simp)).succ) =
            evalType1Word x (f 1 :: List.ofFn fun b => f b.succ.succ)
              (fun j => gs (j.cast (by simp)).succ) :=
          e1C x (List.ofFn_succ (f := fun b => f b.succ)) fun _ => rfl
        have h2 : evalType1Word x (List.ofFn f) (fun j => gs (j.cast (by simp))) =
            evalType1Word x (f 0 :: f 1 :: List.ofFn fun b => f b.succ.succ)
              (fun j => gs (j.cast (by simp))) :=
          e1C x (by rw [List.ofFn_succ, List.ofFn_succ]; rfl) fun _ => rfl
        exact (congrArg ((f 0).eval x * ·) (congrArg (gs ⟨0, Nat.succ_pos _⟩ * ·) h1)).trans h2.symm
  exact hch hs _ g hahs
private lemma evCh_fac1 {M : Type} [Monoid M] [Finite M] {n : ℕ} (a : Fin n → M) (x : M) : ∀ (hs :
  List (Fin n)) (L R : Fin (hs.length + 1) → M) (e₁ e₂ : Fin (hs.length + 1) → PExp), T1Hld
  (List.ofFn e₁) (List.ofFn e₂) M → eCh a hs (fun b => L b * (e₁ b).eval x * R b) = eCh a hs (fun
  b => L b * (e₂ b).eval x * R b) := by
  intro hs L R e₁ e₂ h12
  have haux : ∀ (ts : List (Fin n)) (Lt Rt : Fin (ts.length + 1) → M) (f : Fin (ts.length + 1) →
    PExp), eCh a ts (fun b => Lt b * (f b).eval x * Rt b) = Lt 0 * evalType1Word x (List.ofFn f)
    (fun j =>
            let j0 : Fin ts.length := j.cast (by simp)
            Rt j0.castSucc * a (ts[j0.1]'j0.2) * Lt j0.succ) *
          Rt (Fin.last ts.length) := by
    intro ts; induction ts with
    | nil => intro Lt Rt f; dsimp only [eCh, List.ofFn_succ, List.ofFn_zero, evalType1Word]; rfl
    | cons t ts ih =>
      intro Lt Rt f; simp only [eCh]
      rw [ih (fun k => Lt k.succ) (fun k => Rt k.succ) (fun k => f k.succ)]
      cases ts with
      | nil =>
        change Lt 0 * (f 0).eval x * Rt 0 * (a t * (Lt 1 * (f 1).eval x * Rt 1)) = Lt 0 * ((f
          0).eval x * ((Rt 0 * a t * Lt 1) * (f 1).eval x)) * Rt 1
        simp only [mul_assoc]
      | cons t₂ ts' =>
        have hr : evalType1Word x (List.ofFn f)
              (fun j => let j0 : Fin (t :: t₂ :: ts').length := j.cast (by simp)
                Rt j0.castSucc * a ((t :: t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ) =
            (f 0).eval x * ((Rt 0 * a t * Lt 1) * evalType1Word x (List.ofFn fun k => f k.succ)
                (fun j => let j0 : Fin (t₂ :: ts').length := j.cast (by simp)
                  Rt j0.succ.castSucc * a ((t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ.succ)) := by
          have hfn : List.ofFn f = f 0 :: f 1 :: List.ofFn (fun k : Fin (ts'.length + 1) => f
              k.succ.succ) :=
            List.ext_getElem (by simp) fun q _ _ => by rcases q with _ | _ | q <;> simp [Fin.succ]
          have hfn2 : List.ofFn (fun k => f k.succ) = f 1 :: List.ofFn (fun k : Fin (ts'.length + 1)
              => f k.succ.succ) :=
            List.ext_getElem (by simp) fun q _ _ => by rcases q with _ | q <;> simp [Fin.succ]
          have h1 := e1C x hfn
            (g := fun j => let j0 : Fin (t :: t₂ :: ts').length := j.cast (by simp)
              Rt j0.castSucc * a ((t :: t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ)
            (h := fun j => let j0 : Fin (t :: t₂ :: ts').length := j.cast (by simp)
              Rt j0.castSucc * a ((t :: t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ) (fun _ => rfl)
          have h2 := e1C x hfn2.symm
            (g := fun j => let j0 : Fin (t₂ :: ts').length := j.cast (by simp)
              Rt j0.succ.castSucc * a ((t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ.succ)
            (h := fun j => let j0 : Fin (t₂ :: ts').length := j.cast (by simp)
              Rt j0.succ.castSucc * a ((t₂ :: ts')[j0.1]'j0.2) * Lt j0.succ.succ) (fun _ => rfl)
          exact h1.trans (congrArg _ (congrArg _ h2))
        rw [hr]; simp only [mul_assoc]; rfl
  rw [haux hs L R e₁, haux hs L R e₂]; refine congrArg (· * R (Fin.last _)) (congrArg (L 0 * ·) ?_)
  exact (h12.2 x _).trans (e1C x rfl fun _ => rfl)
private lemma epS {M : Type*} [Monoid M] [Finite M] {n : ℕ} (a : Fin n → M) (l₁ l₂ : List (Fin
  n)) (f : Fin n → PExp) : ePw a (l₁ ++ l₂) f = ePw a l₁ f * ePw a l₂ f := by
  simp [ePw, List.map_append, List.prod_append]
private lemma ecS {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) : ∀ (hs : List (Fin n)) (g :
  Fin (hs.length + 1) → M) (b : Fin (hs.length + 1)), eCh a hs g = ((List.ofFn fun t : Fin b.1 =>
          g ⟨t.1, by omega⟩ * a (hs[t.1]'(by omega))).prod) *
        (g b * (List.ofFn fun t : Fin (hs.length - b.1) =>
            a (hs[b.1 + t.1]'(by omega)) * g ⟨b.1 + 1 + t.1, by omega⟩).prod)
  | [], g, b => by have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.2); subst hb; simp [eCh]
  | h :: hs, g, b => by
    refine Fin.cases ?_ (fun b₀ => ?_) b
    · simp only [eCh, Fin.val_zero, List.ofFn_zero, List.prod_nil, one_mul, List.length_cons,
      Nat.sub_zero, zero_add]
      congr 1; rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        List.prod_cons, mul_assoc]
      congr 1; have h0 := ecS a hs (fun k => g k.succ) 0
      simp only [Fin.val_zero, List.ofFn_zero, List.prod_nil, one_mul, Nat.sub_zero, zero_add] at h0
      rw [h0]; rfl
    · simp only [eCh, Fin.val_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ecS a hs (fun k => g k.succ) b₀, List.ofFn_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        List.prod_cons, mul_assoc]
      congr 2; refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
      refine congrArg List.prod (List.ext_getElem (by simp) fun k hk1 hk2 => ?_)
      simp only [List.getElem_ofFn]; have hidx : b₀.1 + 1 + k = b₀.1 + k + 1 := by omega
      have hget : (h :: hs)[b₀.1 + 1 + k]'(by simp at hk2 ⊢; omega) =
          hs[b₀.1 + k]'(by simp at hk1; omega) := by simp [hidx]
      dsimp only [Fin.cast]; rw [hget]; congr 2; exact Fin.ext (by dsimp; omega)
private lemma evCh_ctx {M : Type*} [Monoid M] {n : ℕ} (a : Fin n → M) (hs : List (Fin n)) (g₁ g₂ :
  Fin (hs.length + 1) → M) (b : Fin (hs.length + 1)) (hother : ∀ b' ≠ b, g₁ b' = g₂ b') (hhere : ∀ P
  S, (∀ b' < b, ∀ x, HFc x (g₁ b') → HFc x P) → (∀ b', b < b' → ∀ x, HFc x (g₁ b') → HFc
  x S) → P * g₁ b * S = P * g₂ b * S) : eCh a hs g₁ = eCh a hs g₂ := by
  have hfm : ∀ {m} (f : Fin m → M) (t : Fin m) {z}, HFc z (f t) → HFc z (List.ofFn f).prod :=
    fun {_} f t {_} hz => by
    rcases List.append_of_mem (List.mem_ofFn.mpr ⟨t, rfl⟩) with ⟨l, r, hr⟩
    rw [hr, List.prod_append, List.prod_cons]; exact fmR _ (fmL hz _)
  rw [ecS a hs g₁ b, ecS a hs g₂ b,
    show (List.ofFn fun t : Fin b.1 => g₂ ⟨t.1, by omega⟩ * a (hs[t.1]'(by omega))) =
      (List.ofFn fun t : Fin b.1 => g₁ ⟨t.1, by omega⟩ * a (hs[t.1]'(by omega))) from
      congrArg List.ofFn (funext fun t => by rw [hother _ (Fin.ne_of_lt t.2)]),
    show (List.ofFn fun t : Fin (hs.length - b.1) => a (hs[b.1 + t.1]'(by omega)) *
        g₂ ⟨b.1 + 1 + t.1, by omega⟩) =
      (List.ofFn fun t : Fin (hs.length - b.1) => a (hs[b.1 + t.1]'(by omega)) *
        g₁ ⟨b.1 + 1 + t.1, by omega⟩) from
      congrArg List.ofFn (funext fun t => by rw [hother _ fun e => by
        have := congrArg Fin.val e; dsimp at this; omega]), ← mul_assoc, ← mul_assoc]
  exact hhere _ _ (fun b' hb' _ hx => hfm _ ⟨b'.1, hb'⟩ (fmL hx _)) (fun b' hb' _ hx => by
      have : HFc _ (a (hs[b.1 + (b'.1 - b.1 - 1)]'(by omega)) *
          g₁ ⟨b.1 + 1 + (b'.1 - b.1 - 1), by omega⟩) :=
        fmR _ (by convert hx using 2; exact Fin.ext (by dsimp; omega))
      exact hfm _ ⟨b'.1 - b.1 - 1, by omega⟩ this)
private lemma feP {M : Type*} [Monoid M] [Finite M] {n : ℕ} (a : Fin n → M) {ls : List (Fin
  n)} {f : Fin n → PExp} {i : Fin n} (hi : i ∈ ls) (hfi : f i ≠ .fin 0) :
    HFc (a i) (ePw a ls f) := by
  rcases List.append_of_mem hi with ⟨l₁, l₂, rfl⟩; rw [epS]
  change HFc (a i) (_ * ((f i).eval (a i) * _))
  exact fmR _ (fmL (fEx hfi (a i)) _)
private lemma first_nonzero_fin {r : ℕ} (f : Fin (r + 1) → PExp) (hge2 : Tot2 (List.ofFn f)) : ∃ b₀
  : Fin (r + 1), f b₀ ≠ .fin 0 ∧ ∀ b < b₀, f b = .fin 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < r + 1, f ⟨k, hk⟩ ≠ .fin 0 := by
    by_contra hall; simp only [not_exists, not_not] at hall
    have h0 : sEx (List.ofFn f) = .fin 0 := (sumProfExp_eq_fin_zero _).mpr fun e he => by
        rcases List.mem_ofFn.mp he with ⟨b, rfl⟩; exact hall b.1 b.2
    rcases (t2S _).mp hge2 with ⟨m, hm, h1⟩ | ⟨α, h1⟩
    · rw [h0] at h1; cases h1; omega
    · rw [h0] at h1; cases h1
  let k₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk₀, hne⟩; refine ⟨⟨k₀, hk₀⟩, hne, fun b hb => ?_⟩
  by_contra hnb; exact Nat.find_min hex hb ⟨b.2, hnb⟩
private lemma new_ge2L {r : ℕ} (f : Fin (r + 1) → PExp) (hge2 : Tot2 (List.ofFn f)) (b₀ : Fin (r +
  1)) (hprev : ∀ b < b₀, f b = .fin 0) : (∃ b, b₀ < b ∧ f b ≠ .fin 0) ∨ (∃ m, 2 ≤ m ∧ f b₀ = .fin m)
  ∨ (∃ α, f b₀ = .inf α) := by
  by_cases hlat : ∃ b, b₀ < b ∧ f b ≠ .fin 0
  · exact Or.inl hlat
  · right
    have hafter : ∀ b, b₀ < b → f b = .fin 0 := fun b hb => by
      by_contra hne; exact hlat ⟨b, hb, hne⟩
    have hother : ∀ b ≠ b₀, f b = .fin 0 := fun b hne => by
      rcases lt_trichotomy b b₀ with h1 | rfl | h2
      · exact hprev b h1
      · exact (hne rfl).elim
      · exact hafter b h2
    have hsum : sEx (List.ofFn f) = f b₀ := by
      have : ∀ (ls : List (Fin (r + 1))), ls.Nodup → sEx (ls.map f) = if b₀ ∈ ls then f b₀ else
        .fin 0 := by
        intro ls hnd; induction ls with
        | nil => simp [sEx]
        | cons c ls ih =>
          rcases List.nodup_cons.mp hnd with ⟨hc, hnd'⟩
          simp only [List.map_cons, sEx, ih hnd', List.mem_cons]; by_cases hcb : c = b₀
          · subst hcb; simp only [hc, ↓reduceIte, or_false]; cases f c <;> simp [ProfiniteExp.add]
          · rw [hother c hcb]; have hne' : b₀ ≠ c := Ne.symm hcb; by_cases hb : b₀ ∈ ls
            · simp only [hne', hb, or_true, ↓reduceIte]; cases f b₀ <;> simp [ProfiniteExp.add]
            · simp [hne', hb, ProfiniteExp.add]
      have h1 := this (List.finRange (r + 1)) (List.nodup_finRange _)
      rw [if_pos (List.mem_finRange b₀)] at h1
      have hmap : (List.finRange (r + 1)).map f = List.ofFn f := List.ext_getElem (by simp) fun _ _
        _ => by rw [List.getElem_map, List.getElem_finRange, List.getElem_ofFn]; rfl
      rwa [hmap] at h1
    rcases (t2S _).mp hge2 with ⟨m, hm, h1⟩ | ⟨α, h1⟩
    · rw [hsum] at h1; exact Or.inl ⟨m, hm, h1⟩
    · rw [hsum] at h1; exact Or.inr ⟨α, h1⟩
private lemma cfg_upd {n : ℕ} {hs : List (Fin n)} {Rep : Fin n → Prop} (cfg : BCg hs Rep) {i :
  Fin n} (hi : Rep i) (e₂ : Fin (hs.length + 1) → PExp) (he₂_ge2 : Tot2 (List.ofFn e₂)) : ∃ cfg' :
  BCg hs Rep, (∀ b, cfg'.exp b i = e₂ b) ∧ (∀ j ≠ i, ∀ b, cfg'.exp b j = cfg.exp b j) ∧ ∀ (M :
  Type) [Monoid M] [Finite M], SatSt M → T1Hld (List.ofFn fun b => cfg.exp b i) (List.ofFn e₂) M → ∀
  a : Fin n → M, cfg.eval a = cfg'.eval a := by
  rcases cfg.rep_first i hi with ⟨b₁, _, hbn₁, hbo₁, hlt₁, hgt₁⟩
  rcases first_nonzero_fin e₂ he₂_ge2 with ⟨b₂, he₂_ne, hlt₂⟩
  let exp' : Fin (hs.length + 1) → Fin n → PExp := fun b j =>
    if j = i then e₂ b else cfg.exp b j
  let er : List (Fin n) → List (Fin n) := List.filter (nBl i)
  have hme : ∀ {ls j}, j ∈ er ls ↔ j ∈ ls ∧ j ≠ i := by simp [er, nBl]
  have hid : ∀ {ls}, i ∉ ls → er ls = ls := fun hni =>
    List.filter_eq_self.mpr fun j hj => if_pos fun e : j = i => hni (e ▸ hj)
  have hspl : ∀ {ls}, ls.Nodup → i ∈ ls → ∃ u v, ls = u ++ i :: v ∧ er ls = u ++ v := fun hnd hm =>
      by
    rcases List.append_of_mem hm with ⟨u, v, rfl⟩; rcases List.nodup_append.mp hnd with ⟨_, hic, hd⟩
    exact ⟨u, v, rfl, by
      have h1 : er u = u := hid fun h => hd i h i List.mem_cons_self rfl
      have h2 : er v = v := hid (List.nodup_cons.mp hic).1; dsimp only [er] at h1 h2 ⊢
      rw [List.filter_append, h1, List.filter_cons_of_neg (by simp [nBl]), h2]⟩
  let bo' : Fin (hs.length + 1) → List (Fin n) := fun b =>
    if b₂ < b then (if b₁ < b then cfg.bo b else er (cfg.bo b) ++ [i]) else er (cfg.bo b)
  let bn' : Fin (hs.length + 1) → List (Fin n) := fun b =>
    if b = b₂ then (if b = b₁ then cfg.bn b else i :: er (cfg.bn b)) else er (cfg.bn b)
  let cfg' : BCg hs Rep :=
    { bo := bo', bn := bn', exp := exp'
      bo_nodup := fun b => by
        dsimp only [bo']; split_ifs
        · exact cfg.bo_nodup b
        · exact List.nodup_append.mpr ⟨(cfg.bo_nodup b).filter _, List.nodup_singleton i, fun j hj k
          hk e => (hme.mp hj).2 (List.mem_singleton.mp hk ▸ e)⟩
        · exact (cfg.bo_nodup b).filter _
      bn_nodup := fun b => by
        dsimp only [bn']; split_ifs
        · exact cfg.bn_nodup b
        · exact List.nodup_cons.mpr ⟨fun h => (hme.mp h).2 rfl, (cfg.bn_nodup b).filter _⟩
        · exact (cfg.bn_nodup b).filter _
      non_rep := fun j hnr b => by
        have hji : j ≠ i := fun e => hnr (e ▸ hi)
        rcases cfg.non_rep j hnr b with ⟨h1, h2, h3⟩
        exact ⟨by dsimp [bo']; split_ifs <;> simp [hme, h1, hji],
          by dsimp [bn']; split_ifs <;> simp [hme, h2, hji], by simp [exp', hji, h3]⟩
      rep_ge2 := fun j hr => by
        by_cases e : j = i
        · subst e; simpa [exp'] using he₂_ge2
        · simpa [exp', e] using cfg.rep_ge2 j hr
      rep_first := fun j hr => by
        by_cases e : j = i
        · subst e; refine ⟨b₂, by simp [exp', he₂_ne],
            by dsimp [bn']; rw [if_pos rfl]; split_ifs with h <;> [exact h ▸ hbn₁; simp],
            by simp [bo', hme],
            fun b hb => ⟨by simp [bo', not_lt_of_gt hb, hme],
              by simp [bn', ne_of_lt hb, hme], by simp [exp', hlt₂ b hb]⟩,
            fun b hb => ⟨by dsimp [bo']; rw [if_pos hb]; split_ifs with h <;>
              [exact (hgt₁ b h).1; simp], by simp [bn', ne_of_gt hb, hme]⟩⟩
        · rcases cfg.rep_first j hr with ⟨b₀, h0, hn0, ho0, hl0, hg0⟩
          exact ⟨b₀, by simp [exp', e, h0],
            by dsimp [bn']; split_ifs <;> simp [hme, hn0, e],
            by dsimp [bo']; split_ifs <;> simp [hme, ho0, e],
            fun b hb => ⟨by dsimp [bo']; split_ifs <;> simp [hme, (hl0 b hb).1, e],
              by dsimp [bn']; split_ifs <;> simp [hme, (hl0 b hb).2.1, e],
              by simp [exp', e, (hl0 b hb).2.2]⟩,
            fun b hb => ⟨by dsimp [bo']; split_ifs <;> simp [hme, (hg0 b hb).1, e],
              by dsimp [bn']; split_ifs <;> simp [hme, (hg0 b hb).2, e]⟩⟩ }
  refine ⟨cfg', fun b => by simp [cfg', exp'], fun j hj b => by simp [cfg', exp', hj],
    fun M _ _ hM h12 a => ?_⟩
  have hce : ∀ ls b, i ∉ ls → ePw a ls (cfg.exp b) = ePw a ls (exp' b) := fun ls b hni =>
    congrArg List.prod (List.map_congr_left fun j hj => by
      simp [exp', show j ≠ i from fun e => hni (e ▸ hj)])
  have hni_er : ∀ ls, i ∉ er ls := fun ls h => (hme.mp h).2 rfl
  rcases hspl (cfg.bn_nodup b₁) hbn₁ with ⟨p₁, p₂, hp, hpe⟩
  have hq : ∀ b, b₁ < b → ∃ u v, cfg.bo b = u ++ i :: v ∧ er (cfg.bo b) = u ++ v := fun b hb => hspl
    (cfg.bo_nodup b) (hgt₁ b hb).1
  let q₁ : ∀ b, b₁ < b → List (Fin n) := fun b hb => (hq b hb).choose
  let q₂ : ∀ b, b₁ < b → List (Fin n) := fun b hb => Classical.choose ((hq b hb).choose_spec)
  have hqs : ∀ b (hb : b₁ < b), cfg.bo b = q₁ b hb ++ i :: q₂ b hb ∧ er (cfg.bo b) = q₁ b hb ++ q₂ b
    hb := fun b hb => Classical.choose_spec ((hq b hb).choose_spec)
  let ev := fun b ls => ePw a ls (exp' b)
  let Lb : Fin (hs.length + 1) → M := fun b =>
    if h : b₁ < b then ev b (q₁ b h)
    else if b = b₁ then ev b (er (cfg.bo b)) * ev b p₁ else ev b (er (cfg.bo b))
  let Rb : Fin (hs.length + 1) → M := fun b =>
    if h : b₁ < b then ev b (q₂ b h) * ev b (er (cfg.bn b))
    else if b = b₁ then ev b p₂ else ev b (er (cfg.bn b))
  have heq1 : cfg.eval a = eCh a hs fun b => Lb b * (cfg.exp b i).eval (a i) * Rb b := congrArg
    (eCh a hs) <| funext fun b => by
      rcases lt_trichotomy b₁ b with hb | rfl | hb
      · rcases hqs b hb with ⟨h1, h2⟩; have hni : i ∉ er (cfg.bo b) := hni_er _
        rw [h2, List.mem_append, not_or] at hni
        simp only [Lb, Rb, dif_pos hb, ev, ← hce _ b hni.1, ← hce _ b hni.2, ← hce _ b (hni_er _)]
        rw [h1, hid (hgt₁ b hb).2, epS]; simp [ePw, mul_assoc]
      · have hni : i ∉ er (cfg.bn b₁) := hni_er _; rw [hpe, List.mem_append, not_or] at hni
        simp only [Lb, Rb, dif_neg (lt_irrefl _), ↓reduceIte, ev, ← hce _ b₁ (hni_er _), ← hce _ b₁
          hni.1, ← hce _ b₁ hni.2]
        rw [hp, hid hbo₁, epS]; simp [ePw, mul_assoc]
      · rcases hlt₁ b hb with ⟨ho, hn, h0⟩
        simp only [Lb, Rb, dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb), ev, ← hce _ b (hni_er
          _), h0, ProfiniteExp.eval, pow_zero, mul_one]
        rw [hid ho, hid hn]
  rw [heq1, evCh_fac1 a (a i) hs Lb Rb _ e₂ h12]; let g₁ := fun b => Lb b * (e₂ b).eval (a i) * Rb b
  let g₂ := fun b => ev b (bo' b) * ev b (bn' b)
  have hsame : ∀ b, (b₂ < b₁ → b ≠ b₁) → (b₁ < b₂ → b ≠ b₂) → g₁ b = g₂ b := fun b hA hB => by
    dsimp only [g₁, g₂, Lb, Rb, bo', bn', ev]; rcases lt_trichotomy b₁ b with hb | rfl | hb
    · rw [dif_pos hb]; rcases hqs b hb with ⟨h1, h2⟩; by_cases h2b : b₂ < b
      · rw [dif_pos hb, if_pos h2b, if_pos hb, if_neg (ne_of_gt h2b), h1, epS]
        simp [ePw, exp', mul_assoc]
      · have hne : b ≠ b₂ := fun e => hB (e ▸ hb) e
        have hlt : b < b₂ := lt_of_le_of_ne (not_lt.mp h2b) hne
        rw [dif_pos hb, if_neg h2b, if_neg hne, hlt₂ b hlt, h2, epS]
        simp [ProfiniteExp.eval, mul_assoc]
    · rw [dif_neg (lt_irrefl _), if_pos rfl]; rcases lt_trichotomy b₂ b₁ with h | rfl | h
      · exact (hA h rfl).elim
      · rw [dif_neg (lt_irrefl _), if_pos rfl, if_neg (lt_irrefl _), if_pos rfl, if_pos rfl, hp,
        epS]; simp [ePw, exp', mul_assoc]
      · simp [not_lt_of_gt h, ne_of_lt h, hlt₂ b₁ h, ProfiniteExp.eval, hpe, epS, mul_assoc]
    · rw [dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb)]
      rcases lt_trichotomy b₂ b with h | rfl | h
      · rw [dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb), if_pos h, if_neg (not_lt_of_gt hb),
        if_neg (ne_of_gt h), epS]; simp [ePw, exp', mul_assoc]
      · rw [dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb), if_neg (lt_irrefl _), if_pos rfl,
        if_neg (ne_of_lt hb)]; simp [ePw, exp', mul_assoc]
      · rw [dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb), if_neg (not_lt_of_gt h), if_neg
        (ne_of_lt h), hlt₂ b h]; simp [ProfiniteExp.eval]
  have hfg : ∀ b j, j ≠ i → exp' b j ≠ .fin 0 → (j ∈ cfg.bo b ∨ j ∈ cfg.bn b) → HFc (a j) (g₁ b)
    := fun b j hji hne hmem => by
    have hfl : ∀ {ls}, j ∈ ls → HFc (a j) (ev b ls) := fun hm => feP a hm hne
    have hje : ∀ {ls}, j ∈ ls → j ∈ er ls := fun hm => hme.mpr ⟨hm, hji⟩
    dsimp only [g₁, Lb, Rb]; rcases lt_trichotomy b₁ b with hb | rfl | hb
    · rw [dif_pos hb, dif_pos hb]; rcases hmem with ho | hn
      · rcases List.mem_append.mp ((hqs b hb).2 ▸ hje ho) with h1 | h2
        · exact fmL (fmL (hfl h1) _) _
        · exact fmR _ (fmL (hfl h2) _)
      · exact fmR _ (fmR _ (hfl (hje hn)))
    · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), if_pos rfl, if_pos rfl]
      rcases hmem with ho | hn
      · exact fmL (fmL (fmL (hfl (hje ho)) _) _) _
      · rcases List.mem_append.mp (hpe ▸ hje hn) with h1 | h2
        · exact fmL (fmL (fmR _ (hfl h1)) _) _
        · exact fmR _ (hfl h2)
    · rw [dif_neg (not_lt_of_gt hb), dif_neg (not_lt_of_gt hb), if_neg (ne_of_lt hb), if_neg
      (ne_of_lt hb)]
      exact hmem.elim (fun ho => fmL (fmL (hfl (hje ho)) _) _) (fun hn => fmR _ (hfl
        (hje hn)))
  have hfi : ∀ b, e₂ b ≠ .fin 0 → HFc (a i) (g₁ b) := fun b hne =>
    fmL (fmR _ (fEx hne _)) _
  have hj_rep : ∀ b j, (j ∈ cfg.bo b ∨ j ∈ cfg.bn b) → Rep j := fun b j hm =>
    Classical.byContradiction fun hnr =>
      hm.elim (cfg.non_rep j hnr b).1 (cfg.non_rep j hnr b).2.1
  rcases lt_trichotomy b₂ b₁ with hlt | heq | hgt
  · refine evCh_ctx a hs g₁ g₂ b₁ (fun b hb => hsame b (fun _ => hb) (fun h => absurd h
    (not_lt_of_gt hlt))) fun P S hP hS => ?_
    have hiP : HFc (a i) P := hP b₂ hlt _ (hfi b₂ he₂_ne)
    have hpull : ∀ ls L, (∀ j ∈ ls, j ∈ p₁) → (P * L) * (ev b₁ ls * (e₂ b₁).eval (a i)) * (ev b₁ p₂
      * S) = (P * L) * ((e₂ b₁).eval (a i) * ev b₁ ls) * (ev b₁ p₂ * S) := fun ls => by
      induction ls with
      | nil => intro _ _; simp [ev, ePw]
      | cons j ls ih =>
        intro L hls; have hjp : j ∈ p₁ := hls j List.mem_cons_self
        have hjbn : j ∈ cfg.bn b₁ := hp ▸ List.mem_append_left _ hjp
        have hji : j ≠ i := (hme.mp (hpe.symm ▸ List.mem_append_left _ hjp)).2
        have hrj : Rep j := hj_rep b₁ j (Or.inr hjbn)
        rcases cfg.rep_first j hrj with ⟨b₀, _, _, _, hl0, hg0⟩
        have hb₀ : b₀ = b₁ := le_antisymm (not_lt.mp fun h => (hl0 b₁ h).2.1 hjbn) (not_lt.mp fun h
          => (hg0 b₁ h).2 hjbn)
        subst hb₀
        have hjc : HFc (a j) (ev b₀ ls * (ev b₀ p₂ * S)) ∨ (∃ m, 2 ≤ m ∧ exp' b₀ j = .fin m) ∨ (∃
          α, exp' b₀ j = .inf α) := by
          rcases new_ge2L (fun b => cfg.exp b j) (cfg.rep_ge2 j hrj) b₀ (fun b hb => (hl0 b hb).2.2)
            with ⟨b', hb', hne⟩ | h2
          · exact Or.inl (fmR _ (fmR _ (hS b' hb' _ (hfg b' j hji (by simpa [exp', hji]
            using hne) (Or.inl (hg0 b' hb').1)))))
          · simpa [exp', hji] using Or.inr h2
        have h1 := ih (L * (exp' b₀ j).eval (a j)) fun k hk => hls k (List.mem_cons_of_mem j hk)
        have h2 := sNP hM (fmL hiP L) (exp' b₀ j) (e₂ b₀) hjc
        dsimp only [ev, ePw] at h1 h2 ⊢; have hl1 := congrArg (fun t => t) h1
        change (P * L) * (((exp' b₀ j).eval (a j) * ev b₀ ls) * (e₂ b₀).eval (a i)) * (ev b₀ p₂ * S)
          = (P * L) * ((e₂ b₀).eval (a i) * ((exp' b₀ j).eval (a j) * ev b₀ ls)) * (ev b₀ p₂ * S)
        calc (P * L) * (((exp' b₀ j).eval (a j) * ev b₀ ls) * (e₂ b₀).eval (a i)) * (ev b₀ p₂ * S)
            = (P * (L * (exp' b₀ j).eval (a j))) * (ev b₀ ls * (e₂ b₀).eval (a i)) * (ev b₀ p₂ * S)
                := by simp [mul_assoc]
          _ = (P * L) * ((exp' b₀ j).eval (a j) * (e₂ b₀).eval (a i)) * (ev b₀ ls * (ev b₀ p₂ * S))
              := by
                rw [ih (L * (exp' b₀ j).eval (a j)) fun k hk => hls k (List.mem_cons_of_mem j hk)];
                    simp [mul_assoc]
          _ = _ := by dsimp only [ev, ePw] at h2 ⊢; rw [h2]; simp only [mul_assoc]
    dsimp only [g₁, g₂, Lb, Rb, bo', bn']
    simp only [dif_neg (lt_irrefl b₁), ↓reduceIte, if_pos hlt, if_neg (ne_of_gt hlt), hpe,
      epS, ev]
    simpa [ev, ePw, exp', mul_assoc] using hpull p₁ (ev b₁ (er (cfg.bo b₁))) fun _ h => h
  · exact congrArg (eCh a hs) (funext fun b =>
      hsame b (fun h => absurd (heq ▸ h) (lt_irrefl _)) (fun h => absurd (heq ▸ h) (lt_irrefl _)))
  · refine evCh_ctx a hs g₁ g₂ b₂ (fun b hb => hsame b (fun h => absurd h (not_lt_of_gt hgt)) (fun _
    => hb)) fun P S hP hS => ?_
    have hic : HFc (a i) S ∨ (∃ m, 2 ≤ m ∧ e₂ b₂ = .fin m) ∨ (∃ α, e₂ b₂ = .inf α) := (new_ge2L
      e₂ he₂_ge2 b₂ hlt₂).imp (fun ⟨b', hb', hne⟩ => hS b' hb' _ (hfi b' hne)) id
    have hpush : ∀ ls L, (∀ j ∈ ls, j ∈ q₂ b₂ hgt) → (P * L) * ((e₂ b₂).eval (a i) * ev b₂ ls) * (ev
      b₂ (er (cfg.bn b₂)) * S) = (P * L) * (ev b₂ ls * (e₂ b₂).eval (a i)) * (ev b₂ (er (cfg.bn b₂))
      * S) := fun ls => by
      induction ls with
      | nil => intro _ _; simp [ev, ePw]
      | cons j ls ih =>
        intro L hls; have hjq : j ∈ q₂ b₂ hgt := hls j List.mem_cons_self
        have hji : j ≠ i := (hme.mp ((hqs b₂ hgt).2.symm ▸ List.mem_append_right _ hjq)).2
        have hjbo : j ∈ cfg.bo b₂ := (hqs b₂ hgt).1 ▸ List.mem_append_right _ (List.mem_cons_of_mem
            i hjq)
        rcases cfg.rep_first j (hj_rep b₂ j (Or.inl hjbo)) with ⟨b₀, h0, hn0, ho0, hl0, _⟩
        have hb₀ : b₀ < b₂ := lt_of_le_of_ne (not_lt.mp fun h => (hl0 b₂ h).1 hjbo) fun e => ho0 (e
          ▸ hjbo)
        have hjP : HFc (a j) (P * L) := fmL (hP b₀ hb₀ _ (hfg b₀ j hji (by simpa [exp', hji]
          using h0) (Or.inr hn0))) L
        have h1 := sNP hM (L := P * L) (R := ev b₂ ls * (ev b₂ (er (cfg.bn b₂)) * S)) hjP (e₂
          b₂) (exp' b₂ j) (hic.imp (fun h => fmR _ (fmR _ h)) id)
        have h2 := ih (L * (exp' b₂ j).eval (a j)) fun k hk => hls k (List.mem_cons_of_mem j hk)
        change (P * L) * ((e₂ b₂).eval (a i) * ((exp' b₂ j).eval (a j) * ev b₂ ls)) * (ev b₂ (er
          (cfg.bn b₂)) * S) = (P * L) * (((exp' b₂ j).eval (a j) * ev b₂ ls) * (e₂ b₂).eval (a i)) *
          (ev b₂ (er (cfg.bn b₂)) * S)
        calc (P * L) * ((e₂ b₂).eval (a i) * ((exp' b₂ j).eval (a j) * ev b₂ ls)) * (ev b₂ (er
            (cfg.bn b₂)) * S)
            = (P * L) * ((e₂ b₂).eval (a i) * (exp' b₂ j).eval (a j)) * (ev b₂ ls * (ev b₂ (er
                (cfg.bn b₂)) * S)) := by simp only [mul_assoc]
          _ = (P * (L * (exp' b₂ j).eval (a j))) * ((e₂ b₂).eval (a i) * ev b₂ ls) * (ev b₂ (er
              (cfg.bn b₂)) * S) := by rw [h1]; simp only [mul_assoc]
          _ = _ := by rw [h2]; simp only [mul_assoc]
    dsimp only [g₁, g₂, Lb, Rb, bo', bn']
    simp only [dif_pos hgt, if_neg (lt_irrefl b₂), ↓reduceIte, if_neg (ne_of_gt hgt), (hqs b₂
      hgt).2, epS, ev]
    simpa [ev, ePw, exp', mul_assoc] using hpush (q₂ b₂ hgt) (ev b₂ (q₁ b₂ hgt)) fun _ h => h
private lemma evPow_perm {M : Type*} [Monoid M] [Finite M] {n : ℕ} (hMs : SatSt M) (a : Fin n → M)
  (f : Fin n → PExp) : ∀ (l₁ l₂ : List (Fin n)) (L R : M), l₁.Nodup → l₂.Nodup → (∀ j, j ∈ l₁ ↔ j ∈
  l₂) → (∀ j₁ ∈ l₁, ∀ j₂ ∈ l₁, j₁ ≠ j₂ → HTw (a j₁) (a j₂) L) → L * ePw a l₁ f * R = L * ePw
  a l₂ f * R := by
  intro l₁ l₂; induction l₁ generalizing l₂ with
  | nil =>
    intro L R _ _ hmem _; cases l₂ with
    | nil => rfl
    | cons y _ => exact absurd ((hmem y).mpr List.mem_cons_self) List.not_mem_nil
  | cons x xs ih =>
    intro L R hnd₁ hnd₂ hmem hL; rcases List.nodup_cons.mp hnd₁ with ⟨hx_not, hnd_xs⟩
    have hx₂ : x ∈ l₂ := (hmem x).mp List.mem_cons_self
    rcases List.append_of_mem hx₂ with ⟨p₁, p₂, rfl⟩; have hnd_p : (p₁ ++ p₂).Nodup := by
      rcases List.nodup_append.mp hnd₂ with ⟨hp1, hxp2, hdis⟩
      exact List.nodup_append.mpr ⟨hp1, (List.nodup_cons.mp hxp2).2, fun u hu v hv => hdis u hu v
        (List.mem_cons_of_mem x hv)⟩
    have hx_np1 : x ∉ p₁ := fun h =>
      (List.nodup_append.mp hnd₂).2.2 x h x List.mem_cons_self rfl
    have hx_np2 : x ∉ p₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd₂).2.1).1
    have hmem' : ∀ j, j ∈ xs ↔ j ∈ p₁ ++ p₂ := fun j => by
      have h := hmem j; simp only [List.mem_cons, List.mem_append] at h ⊢; constructor
      · intro hj; have hne : j ≠ x := fun e => hx_not (e ▸ hj)
        rcases h.mp (Or.inr hj) with h1 | rfl | h2
        · exact Or.inl h1
        · exact (hne rfl).elim
        · exact Or.inr h2
      · intro hj; have hne : j ≠ x := by rintro rfl; exact hj.elim hx_np1 hx_np2
        rcases h.mpr (hj.elim Or.inl (fun h2 => Or.inr (Or.inr h2))) with rfl | h'
        · exact (hne rfl).elim
        · exact h'
    have hrec := ih (p₁ ++ p₂) (L * (f x).eval (a x)) R hnd_xs hnd_p hmem' (fun j₁ hj₁ j₂ hj₂ hne =>
      tmR (hL j₁ (List.mem_cons_of_mem x hj₁) j₂ (List.mem_cons_of_mem x hj₂) hne) _)
    have hpush : ∀ (L₀ : M) (ys : List (Fin n)), (∀ j ∈ ys, HTw (a x) (a j) L₀) → L₀ * ((f
      x).eval (a x) * ePw a ys f) * (ePw a p₂ f * R) = L₀ * (ePw a ys f * (f x).eval (a x)) *
      (ePw a p₂ f * R) := by
      intro L₀ ys hyL; induction ys generalizing L₀ with
      | nil => simp [ePw]
      | cons y ys ihy =>
        have hsw := star_comm_ll_prof hMs (ePw a ys f * (ePw a p₂ f * R)) (hyL y
          List.mem_cons_self) (f x) (f y)
        have hr := ihy (L₀ * (f y).eval (a y)) (fun j hj => tmR (hyL j (List.mem_cons_of_mem y
          hj)) _)
        change L₀ * ((f x).eval (a x) * ((f y).eval (a y) * ePw a ys f)) * _ = L₀ * (((f y).eval
          (a y) * ePw a ys f) * (f x).eval (a x)) * _
        calc L₀ * ((f x).eval (a x) * ((f y).eval (a y) * ePw a ys f)) * _
            = L₀ * ((f x).eval (a x) * (f y).eval (a y)) * (ePw a ys f * (ePw a p₂ f * R)) := by
              simp only [mul_assoc]
          _ = (L₀ * (f y).eval (a y)) * ((f x).eval (a x) * ePw a ys f) *
                (ePw a p₂ f * R) := by rw [hsw]; simp only [mul_assoc]
          _ = _ := by rw [hr]; simp only [mul_assoc]
    have hp := hpush L p₁ (fun j hj =>
      have hjx : j ∈ xs := (hmem' j).mpr (List.mem_append_left _ hj)
      hL x List.mem_cons_self j (List.mem_cons_of_mem x hjx) (fun e => hx_not (e ▸ hjx)))
    rw [epS] at hrec ⊢
    change L * ((f x).eval (a x) * ePw a xs f) * R = L * (ePw a p₁ f * ((f x).eval (a x) * ePw
      a p₂ f)) * R
    calc L * ((f x).eval (a x) * ePw a xs f) * R
        = (L * (f x).eval (a x)) * ePw a xs f * R := by simp only [mul_assoc]
      _ = L * ((f x).eval (a x) * ePw a p₁ f) *
            (ePw a p₂ f * R) := by rw [hrec]; simp only [mul_assoc]
      _ = _ := by rw [hp]; simp only [mul_assoc]
private lemma prod_evT2 {M : Type*} [Monoid M] [Finite M] (x y : M) : ∀ (d : ℕ) (p_mid : M) (ht rt :
  Fin d → M) (eu ev : Fin d → PExp), p_mid * (List.ofFn fun t : Fin d =>
        ht t * ((eu t).eval x * (ev t).eval y * rt t)).prod =
      evalType2Tail x y (List.ofFn fun t : Fin d => (eu t, ev t)) (fun j =>
          let j0 : Fin d := j.cast (by simp)
          (if _ : j0.1 = 0 then p_mid else rt ⟨j0.1 - 1, by omega⟩) * ht j0) *
      (if hd : d = 0 then p_mid else rt ⟨d - 1, by omega⟩)
  | 0, p_mid, _, _, _, _ => by
      rw [List.ofFn_zero, List.prod_nil, mul_one, dif_pos rfl]; exact (one_mul p_mid).symm
  | d + 1, p_mid, ht, rt, eu, ev => by
    rw [List.ofFn_succ, List.prod_cons, dif_neg (Nat.succ_ne_zero d)]
    have hih := prod_evT2 x y d (rt 0) (fun k => ht k.succ) (fun k => rt k.succ) (fun k => eu
      k.succ) (fun k => ev k.succ)
    have h1 : p_mid * (ht 0 * ((eu 0).eval x * (ev 0).eval y * rt 0) * (List.ofFn fun i : Fin d =>
          ht i.succ * ((eu i.succ).eval x * (ev i.succ).eval y * rt i.succ)).prod) =
        (p_mid * ht 0) * ((eu 0).eval x * ((ev 0).eval y * (rt 0 * (List.ofFn fun i : Fin d =>
            ht i.succ * ((eu i.succ).eval x * (ev i.succ).eval y * rt i.succ)).prod))) := by
      simp only [mul_assoc]
    rw [h1, hih]
    have hlast : (if hd : d = 0 then rt 0 else rt (⟨d - 1, by omega⟩ : Fin d).succ) =
        rt ⟨d, Nat.lt_succ_self d⟩ := by
      split_ifs with hd
      · subst hd; rfl
      · exact congrArg rt (Fin.ext (by dsimp; omega))
    rw [hlast]
    have hrhs : evalType2Tail x y (List.ofFn fun t : Fin (d + 1) => (eu t, ev t)) (fun j =>
          let j0 : Fin (d + 1) := j.cast (by simp)
          (if _ : j0.1 = 0 then p_mid else rt ⟨j0.1 - 1, by omega⟩) * ht j0) =
        ((if _ : (0 : ℕ) = 0 then p_mid else rt ⟨0 - 1, by omega⟩) * ht 0) *
          ((eu 0).eval x * ((ev 0).eval y * evalType2Tail x y (List.ofFn fun t : Fin d => (eu
            t.succ, ev t.succ)) (fun j =>
                let j0 : Fin (d + 1) := (j.cast (by simp)).succ
                (if _ : j0.1 = 0 then p_mid else rt ⟨j0.1 - 1, by omega⟩) * ht j0))) := by
      have hfn : (List.ofFn fun t : Fin (d + 1) => (eu t, ev t)) = (eu 0, ev 0) :: List.ofFn (fun t
        : Fin d => (eu t.succ, ev t.succ)) :=
        List.ext_getElem (by simp) fun q _ _ => by rcases q with _ | q <;> simp
      have hc : ∀ (l₁ l₂ : List (PExp × PExp)) (hl : l₁ = l₂) (g : Fin l₁.length → M), evalType2Tail
        x y l₁ g = evalType2Tail x y l₂ (fun j => g (j.cast (by rw [hl]))) := by
        rintro l _ rfl _; rfl
      exact (hc _ _ hfn _).trans rfl
    rw [hrhs, dif_pos rfl]
    have htl_c : evalType2Tail x y (List.ofFn fun t : Fin d => (eu t.succ, ev t.succ))
        (fun j => let j0 : Fin d := j.cast (by simp)
          (if _ : j0.1 = 0 then rt 0 else rt (⟨j0.1 - 1, by omega⟩ : Fin d).succ) * ht j0.succ) =
        evalType2Tail x y (List.ofFn fun t : Fin d => (eu t.succ, ev t.succ))
        (fun j => let j0 : Fin (d + 1) := (j.cast (by simp)).succ
          (if _ : j0.1 = 0 then p_mid else rt ⟨j0.1 - 1, by omega⟩) * ht j0) :=
      e2C x y _ fun j => by
        dsimp only [Fin.val_succ, Fin.val_cast]; rw [dif_neg (Nat.succ_ne_zero _)]; cases d with
        | zero => exact Fin.elim0 j
        | succ d' =>
          by_cases hj0 : j.1 = 0
          · rw [dif_pos hj0]; exact congrArg₂ (· * ·) (congrArg rt (Fin.ext (by dsimp; omega))) rfl
          · rw [dif_neg hj0]; exact congrArg₂ (· * ·) (congrArg rt (Fin.ext (by dsimp; omega))) rfl
    simp only [mul_assoc]; exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg (· * _)
        htl_c))))
private lemma bIn {α : Type*} (P : List α → Prop) (l₂ : List α) (hnd₂ : l₂.Nodup) (hstep : ∀ (p₁
  p₂ : List α) (u v : α), u ≠ v → (p₁ ++ u :: v :: p₂).Nodup → (∀ j, j ∈ p₁ ++ u :: v :: p₂ ↔ j ∈
  l₂) → (∃ a b c, l₂ = a ++ v :: b ++ u :: c) → P (p₁ ++ v :: u :: p₂) → P (p₁ ++ u :: v :: p₂))
  (hbase : P l₂) : ∀ l₁ : List α, l₁.Nodup → (∀ j, j ∈ l₁ ↔ j ∈ l₂) → P l₁ := by
  have hgen : ∀ (pre suf : List α), pre ++ suf = l₂ → ∀ rest : List α, (pre ++ rest).Nodup → (∀ j, j
    ∈ pre ++ rest ↔ j ∈ l₂) → P (pre ++ rest) := by
    intro pre suf; induction suf generalizing pre with
    | nil =>
      intro hps rest hnd hmem; rw [List.append_nil] at hps; subst hps; cases rest with
      | nil => simpa using hbase
      | cons r rs =>
        have hr : r ∈ pre := (hmem r).mp (by simp)
        exact absurd rfl ((List.nodup_append.mp hnd).2.2 r hr r List.mem_cons_self)
    | cons v suf ih =>
      intro hps rest hnd hmem; have hv_rest : v ∈ rest := by
        have hv2 : v ∈ l₂ := hps ▸ by simp
        rcases List.mem_append.mp ((hmem v).mpr hv2) with hvp | hvr
        · have hnd_l2 : (pre ++ v :: suf).Nodup := hps ▸ hnd₂
          exact absurd rfl ((List.nodup_append.mp hnd_l2).2.2 v hvp v List.mem_cons_self)
        · exact hvr
      rcases List.append_of_mem hv_rest with ⟨q₁, q₂, rfl⟩
      induction q₁ using List.reverseRecOn generalizing q₂ with
      | nil =>
        have h1 := ih (pre ++ [v]) (by simp [← hps]) q₂ (by simpa using hnd) (by simpa [siL]
          using hmem)
        simpa using h1
      | append_singleton qs u ihq =>
        have hshape : pre ++ ((qs ++ [u]) ++ v :: q₂) = (pre ++ qs) ++ u :: v :: q₂ := by simp
        have hshape' : pre ++ (qs ++ v :: u :: q₂) = (pre ++ qs) ++ v :: u :: q₂ := by simp
        rw [hshape] at hnd hmem ⊢; have hnd' : (pre ++ (qs ++ v :: u :: q₂)).Nodup := by
          rw [hshape']; exact hnd.perm (List.Perm.append_left _ (List.Perm.swap v u q₂))
        have hmem' : ∀ j, j ∈ pre ++ (qs ++ v :: u :: q₂) ↔ j ∈ l₂ := fun j => by
          rw [hshape', ← hmem j]; simp [or_left_comm]
        have hnext : P ((pre ++ qs) ++ v :: u :: q₂) := by
          exact hshape' ▸ ihq (u :: q₂) hnd' hmem' (by simp)
        have huv : u ≠ v := by
          rcases List.nodup_append.mp hnd with ⟨_, huvq, _⟩; intro e; subst e
          exact (List.nodup_cons.mp huvq).1 List.mem_cons_self
        have hu_suf : u ∈ suf := by
          have hu2 : u ∈ pre ++ v :: suf := hps ▸ (hmem u).mp (by simp)
          rcases List.mem_append.mp hu2 with hup | huvs
          · exact absurd rfl ((List.nodup_append.mp hnd).2.2 u (List.mem_append_left _ hup) u
            List.mem_cons_self)
          · exact (List.mem_cons.mp huvs).resolve_left huv
        rcases List.append_of_mem hu_suf with ⟨s₁, s₂, rfl⟩
        exact hstep (pre ++ qs) q₂ u v huv hnd hmem
          ⟨pre, s₁, s₂, by simp [← hps]⟩ hnext
  intro l₁ hnd₁ hmem₁
  simpa using hgen [] l₂ rfl l₁ (by simpa using hnd₁) (by simpa [siL] using hmem₁)
private lemma ndB (W : MonPV) (hW : W.IsSub leePV) (hng : ¬ W.Satisfies grpId) (hnc : ¬
  W.Satisfies commIdentity.toPseudoidentity) (hni1 : ¬ W.Satisfies (idxCd 1).toPseudoidentity) : ∃
  (γ₀ γ₁ : ZHat) (B₁ : Finset T1Cd) (B₂ : Finset T2Cd), W.Satisfies (perId γ₀) ∧ W.Satisfies (cenId
  γ₁) ∧ (∀ c ∈ B₁, W.Satisfies c.toPseudoidentity) ∧ (∀ c ∈ B₂, c.IsValid ∧ W.Satisfies
  c.toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  starIdentity1.toPseudoidentity.Holds M ∧ starIdentity2.toPseudoidentity.Holds M ∧ (perId γ₀).Holds
  M ∧ (cenId γ₁).Holds M ∧ (∀ c ∈ B₁, c.toPseudoidentity.Holds M) ∧ (∀ c ∈ B₂,
  c.toPseudoidentity.Holds M) := by
  classical
  rcases exists_finite_type1_basis W with ⟨γ₀, γ₁, B₁, hW₀, hW₁, hWB₁, hB₁_imp⟩
  rcases exists_finite_type2_basis W with ⟨B₂, hWB₂, hB₂_imp⟩
  let Good : (N : Type) → [Monoid N] → [Finite N] → Prop := fun N _ _ =>
    starIdentity1.toPseudoidentity.Holds N ∧ starIdentity2.toPseudoidentity.Holds N ∧
    (perId γ₀).Holds N ∧ (cenId γ₁).Holds N ∧
    (∀ c ∈ B₁, c.toPseudoidentity.Holds N) ∧ (∀ c ∈ B₂, c.toPseudoidentity.Holds N)
  have hWg : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → Good N := fun N _ _ hN =>
    let hs := (hSI N).mpr (hW N hN)
    ⟨hs.1, hs.2, hW₀ N hN, hW₁ N hN, fun c hc => hWB₁ c hc N hN, fun c hc => (hWB₂ c hc).2 N hN⟩
  refine ⟨γ₀, γ₁, B₁, B₂, hW₀, hW₁, hWB₁, hWB₂, fun M _ _ => ⟨hWg M, fun hGM => ?_⟩⟩
  refine (reiterman_iff W M).mpr fun p hpW a => ?_
  rcases op_toNF p.lhs with ⟨nf₁, hnf₁⟩; rcases op_toNF p.rhs with ⟨nf₂, hnf₂⟩
  have hiso : ∀ (i : Fin p.arity) (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, (nf₁.totExp
    i).eval x = (nf₂.totExp i).eval x := fun i N _ _ hN x => by
    have h := hpW N hN (fun j => if j = i then x else 1)
    change p.lhs.eval N _ = p.rhs.eval N _ at h
    rwa [hnf₁ N (hW N hN), hnf₂ N (hW N hN), evTmpl_1, evTmpl_1] at h
  let eKind : PExp → Fin 3 := fun E => match E with
    | .fin 0 => 0 | .fin 1 => 1 | .fin (_ + 2) | .inf _ => 2
  have hkind_eq : ∀ E₁ E₂ : PExp, (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, E₁.eval x
    = E₂.eval x) → eKind E₁ = eKind E₂ := by
    have hlt : ∀ U V : PExp, eKind U < eKind V → ¬ (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀
      x : N, U.eval x = V.eval x) := by
      intro U V h heq; cases U with
      | inf _ => simp only [eKind] at h; omega
      | fin ku =>
        rcases ku with _ | _ | ku
        · exact hng fun N _ _ hN => gE1 (E := V)
            (fun h0 => by simp [h0, eKind] at h) (fun x => by simpa [ProfiniteExp.eval] using (heq N
                hN x).symm)
        · refine hni1 fun N _ _ hN => ?_
          cases V with
          | fin kv =>
            have hkv : 2 ≤ kv := by rcases kv with _ | _ | kv <;> simp [eKind] at h; omega
            exact (iFl (a := 1) (b := kv) hkv (heq N hN)).1
          | inf β => exact (iFi (a := 1) (β := β) (heq N hN)).1
        · simp only [eKind] at h; omega
    intro E₁ E₂ heq; rcases lt_trichotomy (eKind E₁) (eKind E₂) with h | h | h
    · exact (hlt E₁ E₂ h heq).elim
    · exact h
    · exact (hlt E₂ E₁ h fun N _ _ hN x => (heq N hN x).symm).elim
  have hnf_kind : ∀ (nf : PNF p.arity) (i : Fin p.arity), (i ∈ nf.tmpl.simples ↔ eKind (nf.totExp
    i) = 1) ∧ ((∃ b, i ∈ nf.tmpl.blockNew b) ↔ eKind (nf.totExp i) = 2) := fun nf i => by
    dsimp only [PNF.totExp]; split_ifs with his
    · exact ⟨by simp [his, eKind], by
        exact ⟨fun ⟨b, hb⟩ => ((nf.new_first b i hb).1 (nf.exp_simple b i his)).elim,
          fun h => nomatch h⟩⟩
    · by_cases hr : ∃ b, i ∈ nf.tmpl.blockNew b
      · have h2 : eKind (sEx (List.ofFn fun b => nf.exp b i)) = 2 := by
          rcases (t2S _).mp (nf_rep2 nf hr) with
            ⟨m, hm, hm'⟩ | ⟨α, hα⟩
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩; rw [hm']
          · rw [hα]
        rw [h2]; exact ⟨by simp [his], by simp [hr]⟩
      · have h0 : sEx (List.ofFn fun b => nf.exp b i) = .fin 0 := by
          have hall : ∀ b, nf.exp b i = .fin 0 := fun b => nf.exp_outside b i
            (fun ho => let ⟨b', _, h'⟩ := (nf.old_iff b i).mp ho; hr ⟨b', h'⟩)
            (fun hn => hr ⟨b, hn⟩)
          have : ∀ k, sEx (List.replicate k (.fin 0)) = .fin 0 := fun k => by
            induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, sEx, ih,
                ProfiniteExp.add]
          rw [show (List.ofFn fun b => nf.exp b i) = List.replicate (nf.tmpl.simples.length + 1)
            (.fin 0) from List.ext_getElem (by simp) fun k hk _ => by
              simp only [List.length_ofFn] at hk; rw [List.getElem_ofFn, List.getElem_replicate,
                  hall ⟨k, hk⟩]]
          exact this _
        rw [h0]; exact ⟨by simp [his, eKind], by simp [hr, eKind]⟩
  have hsimp_iff : ∀ i, i ∈ nf₁.tmpl.simples ↔ i ∈ nf₂.tmpl.simples := fun i =>
    (hnf_kind nf₁ i).1.trans ((hkind_eq _ _ (hiso i)) ▸ (hnf_kind nf₂ i).1.symm)
  have hrep_iff : ∀ i, (∃ b, i ∈ nf₁.tmpl.blockNew b) ↔ (∃ b, i ∈ nf₂.tmpl.blockNew b) := fun i =>
    (hnf_kind nf₁ i).2.trans ((hkind_eq _ _ (hiso i)) ▸ (hnf_kind nf₂ i).2.symm)
  have hsimp_eq : nf₁.tmpl.simples = nf₂.tmpl.simples := Classical.byContradiction fun hne => by
    rcases ex_invNd nf₁.tmpl.simples_nodup nf₂.tmpl.simples_nodup hsimp_iff hne with ⟨u, v, huv, h1,
      h2⟩
    have hev2 : ∀ {N : Type} [Monoid N] [Finite N] (nf : PNF p.arity) (f : Fin p.arity → N), (∀
      j, j ∉ nf.tmpl.simples → f j = 1) → evTmpl nf.tmpl nf.exp f = (nf.tmpl.simples.map f).prod :=
      fun nf f hf => by
      have h1b : ∀ b, ePw f (nf.tmpl.blockOld b) (nf.exp b) * ePw f (nf.tmpl.blockNew b) (nf.exp
        b) = 1 := fun b => by
        have hl : ∀ ls : List (Fin p.arity), (∀ j ∈ ls, nf.exp b j ≠ .fin 0 → j ∉ nf.tmpl.simples) →
          ePw f ls (nf.exp b) = 1 := by
          intro ls h; induction ls with
          | nil => rfl
          | cons j ls ih =>
            change (nf.exp b j).eval (f j) * ePw f ls (nf.exp b) = 1
            rw [ih fun k hk => h k (List.mem_cons_of_mem _ hk), mul_one]
            by_cases he : nf.exp b j = .fin 0
            · simp [he, ProfiniteExp.eval]
            · rw [hf j (h j List.mem_cons_self he), ProfiniteExp.ev_one]
        rw [hl _ fun j _ he hs => he (nf.exp_simple b j hs), hl _ fun j _ he hs => he (nf.exp_simple
          b j hs), one_mul]
      have hch : ∀ ts : List (Fin p.arity), eCh f ts (fun _ => 1) = (ts.map f).prod := fun ts => by
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          change 1 * (f t * eCh f ts fun _ => 1) = f t * (ts.map f).prod; rw [one_mul, ih]
      change eCh f nf.tmpl.simples (fun b => ePw f (nf.tmpl.blockOld b) (nf.exp b) * ePw f
          (nf.tmpl.blockNew b) (nf.exp b)) = _
      rw [funext h1b, hch]
    have hsp : ∀ {N : Type} [Monoid N] {ls : List (Fin p.arity)} {s t : Fin p.arity} (x y : N),
      ls.Nodup → (∃ a b c, ls = a ++ s :: b ++ t :: c) → s ≠ t → (ls.map fun j => if j = s then x
      else if j = t then y else 1).prod = x * y :=
      fun x y hnd h hst => (pPr hnd _ (fun _ _ hs ht => by simp [hs, ht]) h).trans
        (by simp [hst.symm])
    refine hnc fun N _ _ hN => (hC0 N).mpr fun x y => ?_
    let f : Fin p.arity → N := fun j => if j = u then x else if j = v then y else 1
    have hf1 : ∀ j, j ∉ nf₁.tmpl.simples → f j = 1 := fun j hj => by
      have hu : u ∈ nf₁.tmpl.simples := by rcases h1 with ⟨_, _, _, e⟩; simp [e]
      have hv : v ∈ nf₁.tmpl.simples := by rcases h1 with ⟨_, _, _, e⟩; simp [e]
      simp [f, show j ≠ u from fun e => hj (e ▸ hu), show j ≠ v from fun e => hj (e ▸ hv)]
    have hp := hpW N hN f; change p.lhs.eval N f = p.rhs.eval N f at hp
    rw [hnf₁ N (hW N hN), hnf₂ N (hW N hN), hev2 nf₁ f hf1, hev2 nf₂ f fun j hj => hf1 j (mt
      (hsimp_iff j).mp hj), hsp x y nf₁.tmpl.simples_nodup h1 huv] at hp
    have hr := hsp y x nf₂.tmpl.simples_nodup h2 huv.symm
    have hfe : (fun j => if j = v then y else if j = u then x else 1) = f := funext fun j => by
      by_cases h1 : j = u <;> by_cases h2 : j = v <;> simp [f, h1, h2, huv, Ne.symm huv]
    rwa [hfe, ← hp] at hr
  let hs := nf₁.tmpl.simples
  have hhs_nd : hs.Nodup := nf₁.tmpl.simples_nodup
  let Rep : Fin p.arity → Prop := fun i => ∃ b, i ∈ nf₁.tmpl.blockNew b
  have hdisj : ∀ j, Rep j → j ∉ hs := fun j ⟨b, hb⟩ h =>
    (nf₁.new_first b j hb).1 (nf₁.exp_simple b j h)
  let cfg₁ : BCg hs Rep := nfToBlockConfig nf₁
  let castB : Fin (hs.length + 1) → Fin (nf₂.tmpl.simples.length + 1) := Fin.cast (by dsimp [hs]; rw
      [hsimp_eq])
  let cfg₂ : BCg hs Rep :=
    { bo := fun b => nf₂.tmpl.blockOld (castB b), bn := fun b => nf₂.tmpl.blockNew (castB b)
      exp := fun b => nf₂.exp (castB b)
      bo_nodup := fun b => nf₂.tmpl.old_nodup _, bn_nodup := fun b => nf₂.tmpl.new_nodup _
      non_rep := fun i hnr b => (nfToBlockConfig nf₂).non_rep i (mt (hrep_iff i).mpr hnr) (castB b)
      rep_ge2 := fun i hr => by
        have h := (nfToBlockConfig nf₂).rep_ge2 i ((hrep_iff i).mp hr)
        have hl : (List.ofFn fun b : Fin (hs.length + 1) => nf₂.exp (castB b) i) = List.ofFn (fun b
          => nf₂.exp b i) := List.ext_getElem (by
            simp only [List.length_ofFn]; dsimp [hs]; rw [hsimp_eq]) fun k _ _ => by
            simp only [List.getElem_ofFn]; exact congrArg (nf₂.exp · i) (Fin.ext rfl)
        rw [hl]; exact h
      rep_first := fun i hr => by
        rcases (nfToBlockConfig nf₂).rep_first i ((hrep_iff i).mp hr) with ⟨b₀, h1, h2, h3, h4, h5⟩
        exact ⟨b₀.cast (by dsimp [hs]; rw [← hsimp_eq]), h1, h2, h3, fun b hb => h4 (castB b) hb,
          fun b hb => h5 (castB b) hb⟩ }
  have hcfg₂_ev : ∀ {N : Type} [Monoid N] [Finite N] (f : Fin p.arity → N), evTmpl nf₂.tmpl nf₂.exp
    f = cfg₂.eval f := by
    intro N _ _ f; dsimp only [evTmpl, BCg.eval, cfg₂, castB, hs]
    generalize nf₂.tmpl.blockOld = bo, nf₂.tmpl.blockNew = bn, nf₂.exp = ex
    have hcc : ∀ (s₁ s₂ : List (Fin p.arity)) (he : s₁ = s₂) (g : Fin (s₂.length + 1) → N), eCh f
      s₁ (fun b => g (b.cast (by rw [he]))) =
        eCh f s₂ g := by rintro s _ rfl _; rfl
    exact (hcc hs nf₂.tmpl.simples hsimp_eq _).symm
  have hstep3 : ∀ ls : List (Fin p.arity), ls.Nodup → (∀ i ∈ ls, Rep i) → ∃ cfg : BCg hs Rep, (∀
    i ∈ ls, ∀ b, cfg.exp b i = cfg₂.exp b i) ∧ ∀ (N : Type) [Monoid N] [Finite N], Good N → ∀ f :
    Fin p.arity → N, cfg₁.eval f = cfg.eval f := by
    intro ls; induction ls with
    | nil => intro _ _; exact ⟨cfg₁, And.intro (fun _ h _ => nomatch h) (fun _ _ _ _ _ => rfl)⟩
    | cons i ls ih =>
      intro hnd hls; rcases List.nodup_cons.mp hnd with ⟨hin, hnd'⟩
      rcases ih hnd' (fun j hj => hls j (List.mem_cons_of_mem _ hj)) with ⟨c₀, hc₀, hev₀⟩
      have hi : Rep i := hls i List.mem_cons_self
      have ht1W : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → T1Hld (List.ofFn fun b => c₀.exp b
        i) (List.ofFn fun b => cfg₂.exp b i) N := fun N _ _ hN => ⟨by simp, fun x g => by
          let g0 : Fin hs.length → N := fun t => g ⟨t.1, by simp⟩
          rcases cfg_ev1 hhs_nd hdisj c₀ hi x g0 with ⟨f, hfi, hfs, hfo, he1⟩
          rcases cfg_ev1 hhs_nd hdisj cfg₂ hi x g0 with ⟨f₂, hf2i, hf2s, hf2o, he2⟩
          have hfeq : f = f₂ := funext fun j => by
            by_cases hji : j = i; · rw [hji, hfi, hf2i]
            by_cases hjh : j ∈ hs
            · rcases List.mem_iff_getElem.mp hjh with ⟨k, hk, rfl⟩
              exact (hfs ⟨k, hk⟩).trans (hf2s ⟨k, hk⟩).symm
            · exact (hfo j hji hjh).trans (hf2o j hji hjh).symm
          subst hfeq; have hp := hpW N hN f; change p.lhs.eval N f = p.rhs.eval N f at hp
          rw [hnf₁ N (hW N hN), hnf₂ N (hW N hN), hcfg₂_ev] at hp
          have h0 := he1.symm.trans ((hev₀ N (hWg N hN) f).symm.trans (hp.trans he2))
          exact (e1C x rfl fun _ => rfl).trans (h0.trans (e1C x rfl fun _ => rfl))⟩
      rcases cfg_upd c₀ hi (fun b => cfg₂.exp b i) (cfg₂.rep_ge2 i hi) with ⟨c₁, hci, hco, hupd⟩
      refine ⟨c₁, fun j hj b => (List.mem_cons.mp hj).elim (fun e => e ▸ hci b) (fun h => (hco j
        (fun e => hin (e ▸ h)) b).trans (hc₀ j h b)), fun N _ _ hGN f => ?_⟩
      exact (hev₀ N hGN f).trans (hupd N ((hSI N).mp ⟨hGN.1, hGN.2.1⟩) (hB₁_imp _ _
        (List.ofFn_eq_nil_iff.not.mpr (Nat.succ_ne_zero _)) ht1W N hGN.2.2.1 hGN.2.2.2.1
        hGN.2.2.2.2.1) f)
  rcases hstep3 ((List.finRange p.arity).filter fun i => if Rep i then true else false)
    ((List.nodup_finRange _).filter _) (fun i hi => by
      have h := (List.mem_filter.mp hi).2; by_cases hr : Rep i; · exact hr
      · simp [hr] at h) with ⟨cfg, hce, hcfg_ev⟩
  have hexp : cfg.exp = cfg₂.exp := funext fun b => funext fun i => by
    by_cases hr : Rep i
    · exact hce i (List.mem_filter.mpr ⟨List.mem_finRange i, if_pos hr⟩) b
    · exact (cfg.non_rep i hr b).2.2.trans (cfg₂.non_rep i hr b).2.2.symm
  have hbn_iff : ∀ (c : BCg hs Rep), c.exp = cfg₂.exp → ∀ b j, j ∈ c.bn b ↔ Rep j ∧ cfg₂.exp b j
    ≠ .fin 0 ∧ ∀ b' < b, cfg₂.exp b' j = .fin 0 := by
    intro c hc b j; refine ⟨fun hj => ?_, fun ⟨hr, hne, hpr⟩ => ?_⟩
    · have hr : Rep j := Classical.byContradiction fun hnr => (c.non_rep j hnr b).2.1 hj
      rcases c.rep_first j hr with ⟨b₀, h1, _, _, h4, h5⟩
      have : b₀ = b := Classical.byContradiction fun hne => (lt_or_gt_of_ne hne).elim (fun h => (h5
        b h).2 hj) (fun h => (h4 b h).2.1 hj)
      subst this; rw [← hc]; exact ⟨hr, h1, fun b' hb' => (h4 b' hb').2.2⟩
    · rcases c.rep_first j hr with ⟨b₀, h1, h2, _, h4, _⟩; rw [hc] at h1 h4
      have : b₀ = b := Classical.byContradiction fun hne' => (lt_or_gt_of_ne hne').elim (fun h => h1
        (hpr b₀ h)) (fun h => hne (h4 b h).2.2)
      exact this ▸ h2
  have hbo_iff : ∀ (c : BCg hs Rep), c.exp = cfg₂.exp → ∀ b j, j ∈ c.bo b ↔ ∃ b' < b, j ∈ cfg₂.bn
    b' := fun c hc b j => by
    refine ⟨fun hj => ?_, fun ⟨b', hb', hbn'⟩ => ?_⟩
    · have hr : Rep j := Classical.byContradiction fun hnr => (c.non_rep j hnr b).1 hj
      rcases c.rep_first j hr with ⟨b₀, h1, _, h3, h4, _⟩
      have hlt : b₀ < b := lt_of_not_ge fun hge => (lt_or_eq_of_le hge).elim (fun h => (h4 b h).1
        hj) (fun h => h3 (h ▸ hj))
      exact ⟨b₀, hlt, (hbn_iff cfg₂ rfl b₀ j).mpr ⟨hr, hc ▸ h1, fun k hk => hc ▸ (h4 k hk).2.2⟩⟩
    · rcases (hbn_iff cfg₂ rfl b' j).mp hbn' with ⟨hr, hne, hpr⟩
      rcases c.rep_first j hr with ⟨b₀, h1, _, _, h4, h5⟩; rw [hc] at h1 h4
      have : b₀ = b' := Classical.byContradiction fun e => (lt_or_gt_of_ne e).elim (fun h => h1 (hpr
        b₀ h)) (fun h => hne (h4 b' h).2.2)
      exact (h5 b (this ▸ hb')).1
  have h2_list : ∀ {N : Type} [Monoid N] [Finite N] (f : Fin p.arity → N) (ls : List (Fin p.arity))
    (ex : Fin p.arity → PExp) {j₁ j₂}, j₁ ∈ ls → j₂ ∈ ls → j₁ ≠ j₂ → ex j₁ ≠ .fin 0 → ex j₂ ≠ .fin 0
    → HTw (f j₁) (f j₂) (ePw f ls ex) := by
    intro N _ _ f ls ex j₁ j₂ h1 h2 h12 e1 e2; induction ls with
    | nil => cases h1
    | cons k ls ih =>
      dsimp only [ePw]
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact (h12 rfl).elim
      · exact tLR (fEx e1 _) (feP f h2' e2)
      · exact twS (tLR (fEx e2 _) (feP f h1' e1))
      · exact tmL _ (ih h1' h2')
  have h2_ofFn : ∀ {N : Type} [Monoid N] {m : ℕ} {x y : N} (tm : Fin m → N) (t₁ t₂ : Fin m), (t₁ =
    t₂ → HTw x y (tm t₁)) → (t₁ ≠ t₂ → HFc x (tm t₁) ∧ HFc y (tm t₂)) → HTw x y
    (List.ofFn tm).prod := fun {N} _ {m x y} tm t₁ t₂ heq hne => by
    have hlt : ∀ {u v : N} {a b : Fin m}, a.1 < b.1 → HFc u (tm a) → HFc v (tm b) → HTw u v
      (List.ofFn tm).prod := fun {u v a b} h ha hb => by
      have hfm : ∀ {z : N} {ls : List N} {q : N}, q ∈ ls → HFc z q → HFc z ls.prod := by
        intro _ _ _ hq hz; rcases List.append_of_mem hq with ⟨l, r, rfl⟩
        rw [List.prod_append, List.prod_cons]; exact fmR _ (fmL hz _)
      rw [← List.take_append_drop (a.1 + 1) (List.ofFn tm), List.prod_append]
      exact tLR
        (hfm (List.mem_take_iff_getElem.mpr ⟨a.1, by simp [a.2], by simp⟩) ha)
        (hfm (List.mem_drop_iff_getElem.mpr ⟨b.1 - (a.1 + 1), by simp; omega,
          by simp [show a.1 + 1 + (b.1 - (a.1 + 1)) = b.1 by omega]⟩) hb)
    rcases lt_trichotomy t₁.1 t₂.1 with h | h | h
    · rcases hne fun e => ne_of_lt h (congrArg Fin.val e) with ⟨hx, hy⟩; exact hlt h hx hy
    · cases Fin.ext h; rcases List.append_of_mem (List.mem_ofFn.mpr ⟨t₁, rfl⟩) with ⟨l, r, hr⟩
      rw [hr, List.prod_append, List.prod_cons]; exact tmL _ (tmR (heq rfl) _)
    · rcases hne fun e => ne_of_gt h (congrArg Fin.val e) with ⟨hx, hy⟩
      exact twS (hlt h hy hx)
  have h2_pref : ∀ {N : Type} [Monoid N] [Finite N] (f : Fin p.arity → N) (boF bnF : Fin (hs.length
    + 1) → List (Fin p.arity)) (hbn : ∀ k j, j ∈ bnF k ↔ j ∈ cfg₂.bn k) (m : ℕ) (hm : m ≤ hs.length
    + 1) {b₁ b₂ : Fin (hs.length + 1)}, b₁.1 < m → b₂.1 < m → ∀ {j₁ j₂}, j₁ ∈ bnF b₁ → j₂ ∈ bnF b₂ →
    j₁ ≠ j₂ → HTw (f j₁) (f j₂) (List.ofFn fun t : Fin m =>
          (ePw f (boF ⟨t.1, by omega⟩) (cfg₂.exp ⟨t.1, by omega⟩) *
            ePw f (bnF ⟨t.1, by omega⟩) (cfg₂.exp ⟨t.1, by omega⟩)) *
          (if ht : t.1 < hs.length then f hs[t.1] else 1)).prod := by
    intro N _ _ f boF bnF hbn m hm b₁ b₂ hb1 hb2 j₁ j₂ hj1 hj2 h12
    have e1 := ((hbn_iff cfg₂ rfl b₁ j₁).mp ((hbn b₁ j₁).mp hj1)).2.1
    have e2 := ((hbn_iff cfg₂ rfl b₂ j₂).mp ((hbn b₂ j₂).mp hj2)).2.1
    refine h2_ofFn _ ⟨b₁.1, hb1⟩ ⟨b₂.1, hb2⟩ (fun he => ?_) (fun _ => ⟨?_, ?_⟩)
    · have hbe : b₁ = b₂ := Fin.ext (by simpa using congrArg Fin.val he); subst hbe
      exact tmR (tmL _ (h2_list f _ _ hj1 hj2 h12 e1 e2)) _
    · exact fmL (fmR _ (feP f hj1 e1)) _
    · exact fmL (fmR _ (feP f hj2 e2)) _
  have hpE : ∀ {N : Type} [Monoid N] (f : Fin p.arity → N) (g : Fin (hs.length + 1) → N) (bk :
    Fin (hs.length + 1)),
      (List.ofFn fun t : Fin bk.1 => g ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))) =
      (List.ofFn fun t : Fin bk.1 => g ⟨t.1, by omega⟩ *
        (if ht : t.1 < hs.length then f hs[t.1] else 1)) :=
    fun f g bk => List.ext_getElem (by simp) fun k hk _ => by
      simp [show k < hs.length by simp at hk; omega]
  have halign_bo : ∀ {N : Type} [Monoid N] [Finite N], SatSt N → ∀ f : Fin p.arity → N, cfg.eval f =
    eCh f hs fun b =>
        ePw f (cfg₂.bo b) (cfg₂.exp b) * ePw f (cfg.bn b) (cfg₂.exp b) := by
    intro N _ _ hNs f; dsimp only [BCg.eval]; rw [hexp]
    let gm : ℕ → Fin (hs.length + 1) → N := fun m b =>
      ePw f (if b.1 < m then cfg₂.bo b else cfg.bo b) (cfg₂.exp b) * ePw f (cfg.bn b) (cfg₂.exp
        b)
    suffices ∀ m ≤ hs.length + 1, eCh f hs (gm m) = eCh f hs (gm 0) by
      simpa only [gm, Nat.not_lt_zero, Fin.is_lt, ↓reduceIte] using (this _ (le_refl _)).symm
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; refine Eq.trans ?_ (ih (Nat.le_of_succ_le hm))
      let bk : Fin (hs.length + 1) := ⟨m, hm⟩
      rw [ecS f hs (gm (m + 1)) bk, ecS f hs (gm m) bk]
      have ho : ∀ k : Fin (hs.length + 1), k ≠ bk → gm (m + 1) k = gm m k := fun k hk => by
        have : (k.1 < m + 1) ↔ (k.1 < m) := ⟨fun h => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun
          e => hk (Fin.ext e), Nat.lt_succ_of_lt⟩
        simp only [gm, this]
      have hpr : (List.ofFn fun t : Fin bk.1 => gm (m + 1) ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega)))
          =
          (List.ofFn fun t : Fin bk.1 => gm m ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))) :=
        congrArg List.ofFn (funext fun t => by rw [ho ⟨t.1, by omega⟩ fun e => by
          have := congrArg Fin.val e; dsimp [bk] at this; omega])
      have hsf : (List.ofFn fun t : Fin (hs.length - bk.1) =>
          f (hs[bk.1 + t.1]'(by omega)) * gm (m + 1) ⟨bk.1 + 1 + t.1, by omega⟩) =
          (List.ofFn fun t : Fin (hs.length - bk.1) =>
          f (hs[bk.1 + t.1]'(by omega)) * gm m ⟨bk.1 + 1 + t.1, by omega⟩) :=
        congrArg List.ofFn (funext fun t => by rw [ho ⟨bk.1 + 1 + t.1, by omega⟩ fun e => by
          have := congrArg Fin.val e; dsimp [bk] at this; omega])
      rw [hpr, hsf]; dsimp only [gm]
      simp only [show bk.1 < m + 1 from Nat.lt_succ_self m, show ¬ bk.1 < m from lt_irrefl m,
          ↓reduceIte]
      have hpm := (evPow_perm hNs f (cfg₂.exp bk) (cfg.bo bk) (cfg₂.bo bk)
        (List.ofFn fun t : Fin bk.1 => gm m ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))).prod
        (ePw f (cfg.bn bk) (cfg₂.exp bk) * (List.ofFn fun t : Fin (hs.length - bk.1) =>
            f (hs[bk.1 + t.1]'(by omega)) * gm m ⟨bk.1 + 1 + t.1, by omega⟩).prod)
        (cfg.bo_nodup bk) (cfg₂.bo_nodup bk)
        (fun j => (hbo_iff cfg hexp bk j).trans (hbo_iff cfg₂ rfl bk j).symm)
        (fun j₁ h1 j₂ h2 h12 => by
          have ⟨b₁, hb1, hn1⟩ := (hbo_iff cfg hexp bk j₁).mp h1
          rcases (hbo_iff cfg hexp bk j₂).mp h2 with ⟨b₂, hb2, hn2⟩; rw [hpE f (gm m) bk]
          have hcb : ∀ k j, j ∈ cfg.bn k ↔ j ∈ cfg₂.bn k := fun k j =>
            (hbn_iff cfg hexp k j).trans (hbn_iff cfg₂ rfl k j).symm
          exact h2_pref f (fun b => if b.1 < m then cfg₂.bo b else cfg.bo b) cfg.bn hcb bk.1
            (Nat.le_of_lt bk.2) hb1 hb2 (by rwa [hcb]) (by rwa [hcb]) h12)).symm
      dsimp only [gm] at hpm; simpa only [mul_assoc] using hpm
  have hsT : ∀ {N : Type} [Monoid N] [Finite N], SatSt N → ∀ (bk : Fin (hs.length + 1))
    (curBn : Fin (hs.length + 1) → List (Fin p.arity)), (∀ k j, j ∈ curBn k ↔ j ∈ cfg₂.bn k) → ∀ {u
    v : Fin p.arity}, u ≠ v → u ∈ cfg₂.bn bk → v ∈ cfg₂.bn bk → ∀ (f : Fin p.arity → N) (p_mid : N),
          let d := hs.length - bk.1
          let g : Fin (hs.length + 1) → N := fun k =>
            ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (curBn k) (cfg₂.exp k)
          let rem : Fin d → List (Fin p.arity) := fun t =>
            (cfg₂.bo ⟨bk.1 + 1 + t.1, by omega⟩).filter fun j =>
              if j = u ∨ j = v then false else true
          let rt : Fin d → N := fun t =>
            let k : Fin (hs.length + 1) := ⟨bk.1 + 1 + t.1, by omega⟩
            ePw f (rem t) (cfg₂.exp k) * ePw f (curBn k) (cfg₂.exp k)
          let hfn : Fin d → N := fun j =>
            (if hj : j.1 = 0 then p_mid else rt ⟨j.1 - 1, by omega⟩) * f (hs[bk.1 + j.1]'(by omega))
          let suf : N := if hd : d = 0 then p_mid else rt ⟨d - 1, by omega⟩
          let rest := List.ofFn fun t : Fin d =>
            (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u, cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)
          let pref := (List.ofFn fun t : Fin bk.1 =>
            g ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))).prod *
            ePw f (cfg₂.bo bk) (cfg₂.exp bk)
          ∀ (p₁ mid : N), HTw (f u) (f v) (p₁ * (mid * p_mid)) → (∀ j₁ ∈ curBn bk, ∀ j₂ ∈ curBn
            bk, j₁ ≠ j₂ → HTw (f j₁) (f j₂) (p₁ * (mid * p_mid))) → pref * (p₁ * (mid * p_mid)) *
            (List.ofFn fun t : Fin d =>
              f (hs[bk.1 + t.1]'(by omega)) * g ⟨bk.1 + 1 + t.1, by omega⟩).prod =
            pref * p₁ * (mid * evalType2Tail (f u) (f v) rest (fun j => hfn (j.cast
              (List.length_ofFn ..)))) * suf := by
    intro N _ _ hNs bk curBn hcm u v huv hub hvb f p_mid d g rem rt hfn suf rest pref p₁ mid huv2
        hbk2
    have hperm : ∀ (m : ℕ) (hm : m ≤ d) (L : N), HTw (f u) (f v) L → (∀ b₁ b₂ : Fin (hs.length +
      1), b₁.1 < bk.1 + 1 + (d - m) → b₂.1 < bk.1 + 1 + (d - m) → ∀ j₁ ∈ curBn b₁, ∀ j₂ ∈ curBn b₂,
      j₁ ≠ j₂ → HTw (f j₁) (f j₂) L) → L * (List.ofFn fun s : Fin m =>
          f (hs[bk.1 + (d - m + s.1)]'(by omega)) * g ⟨bk.1 + 1 + (d - m + s.1), by omega⟩).prod =
        L * (List.ofFn fun s : Fin m =>
          let t : Fin d := ⟨d - m + s.1, by omega⟩
          let k : Fin (hs.length + 1) := ⟨bk.1 + 1 + t.1, by omega⟩
          f (hs[bk.1 + t.1]'(by omega)) * ((cfg₂.exp k u).eval (f u) * (cfg₂.exp k v).eval (f v) *
            rt t)).prod := by
      intro m; induction m with
      | zero => intro _ _ _ _; rfl
      | succ m ih =>
        intro hm L hLuv hLp; let t0 : Fin d := ⟨d - (m + 1), by omega⟩
        let k0 : Fin (hs.length + 1) := ⟨bk.1 + 1 + t0.1, by omega⟩
        have hu_o : u ∈ cfg₂.bo k0 := (hbo_iff cfg₂ rfl k0 u).mpr ⟨bk, show bk.1 < bk.1 + 1 + t0.1
            by omega, hub⟩
        have hv_o : v ∈ cfg₂.bo k0 := (hbo_iff cfg₂ rfl k0 v).mpr ⟨bk, show bk.1 < bk.1 + 1 + t0.1
            by omega, hvb⟩
        have hmr : ∀ {j}, j ∈ rem t0 ↔ j ∈ cfg₂.bo k0 ∧ j ≠ u ∧ j ≠ v := fun {j} => by
          change j ∈ (cfg₂.bo k0).filter _ ↔ _; rw [List.mem_filter]; by_cases h1 : j = u <;>
              by_cases h2 : j = v <;> [simp [h1]; simp [h1]; simp [h2]; simp [h1, h2]]
        have hnd_r : (u :: v :: rem t0).Nodup := List.nodup_cons.mpr ⟨by simp [huv, hmr],
          List.nodup_cons.mpr ⟨by simp [hmr], (cfg₂.bo_nodup k0).filter _⟩⟩
        have hsame : ∀ j, j ∈ cfg₂.bo k0 ↔ j ∈ u :: v :: rem t0 := fun j => by
          simp only [List.mem_cons, hmr]
          by_cases h1 : j = u <;> by_cases h2 : j = v <;> simp [h1, h2, hu_o, hv_o]
        have hpm := evPow_perm hNs f (cfg₂.exp k0) (cfg₂.bo k0) (u :: v :: rem t0) (L * f (hs[bk.1 +
          t0.1]'(by omega))) (ePw f (curBn k0) (cfg₂.exp k0)) (cfg₂.bo_nodup k0) hnd_r hsame fun
          j₁ h1 j₂ h2 h12 => by
            rcases (hbo_iff cfg₂ rfl k0 j₁).mp h1 with ⟨b₁, hb1, hn1⟩
            rcases (hbo_iff cfg₂ rfl k0 j₂).mp h2 with ⟨b₂, hb2, hn2⟩
            exact tmR (hLp b₁ b₂ hb1 hb2 j₁ ((hcm _ _).mpr hn1) j₂ ((hcm _ _).mpr hn2) h12) _
        have hhd : L * (f (hs[bk.1 + t0.1]'(by omega)) * g k0) = L * (f (hs[bk.1 + t0.1]'(by omega))
          * ((cfg₂.exp k0 u).eval (f u) * (cfg₂.exp k0 v).eval (f v) * rt t0)) := by
          dsimp only [g, rt, ePw] at hpm ⊢; simp only [List.map_cons, List.prod_cons, mul_assoc]
              at hpm ⊢; exact hpm
        have h2f : ∀ {x y z : N}, HTw x y z → HFc x z := by
          rintro x y _ (⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩)
          · exact ⟨a, b * y * c, by simp [mul_assoc]⟩
          · exact ⟨a * y * b, c, by simp [mul_assoc]⟩
        have hfacL : ∀ b' : Fin (hs.length + 1), b'.1 < k0.1 → ∀ j ∈ curBn b', HFc (f j) L := fun
          b' hb' j hj => if h : j = u then h ▸ h2f hLuv else h2f (hLp b' bk hb'
            (by have := t0.2; omega) j hj u ((hcm _ _).mpr hub) h)
        let stp := f (hs[bk.1 + t0.1]'(by omega)) *
          ((cfg₂.exp k0 u).eval (f u) * (cfg₂.exp k0 v).eval (f v) * rt t0)
        have hrec := ih (Nat.le_of_succ_le hm) (L * stp) (tmR hLuv _) fun b₁ b₂ hb1 hb2 j₁ hj1
          j₂ hj2 h12 => by
            have hkf : ∀ j ∈ curBn k0, HFc (f j) stp := fun j hj =>
              fmR _ (fmR _ (fmR _ (feP f hj ((hbn_iff cfg₂ rfl k0 j).mp ((hcm _
                _).mp hj)).2.1)))
            have hlt' : ∀ {b : Fin (hs.length + 1)}, b.1 < bk.1 + 1 + (d - m) → b ≠ k0 → b.1 < k0.1
              := fun hb hn => Nat.lt_of_le_of_ne (by dsimp [k0, t0]; omega) fun e => hn (Fin.ext e)
            by_cases h1 : b₁ = k0 <;> by_cases h2 : b₂ = k0
            · subst h1 h2; exact tmL _ (tmL _ (tmL _ (tmL _ (h2_list f _ _ hj1
              hj2 h12 ((hbn_iff cfg₂ rfl k0 j₁).mp ((hcm _ _).mp hj1)).2.1 ((hbn_iff cfg₂ rfl k0
              j₂).mp ((hcm _ _).mp hj2)).2.1))))
            · exact twS (tLR (hfacL b₂ (hlt' hb2 h2) j₂ hj2) (hkf j₁ (h1 ▸ hj1)))
            · exact tLR (hfacL b₁ (hlt' hb1 h1) j₁ hj1) (hkf j₂ (h2 ▸ hj2))
            · exact tmR (hLp b₁ b₂ (hlt' hb1 h1) (hlt' hb2 h2) j₁ hj1 j₂ hj2 h12) _
        rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]; simp only [Fin.val_zero, add_zero]
        dsimp only [t0, k0] at hhd
        rw [hhd, show (List.ofFn fun s : Fin m => f (hs[bk.1 + (d - (m + 1) + s.succ.1)]'(by omega))
            *
            g ⟨bk.1 + 1 + (d - (m + 1) + s.succ.1), by omega⟩) =
          (List.ofFn fun s : Fin m => f (hs[bk.1 + (d - m + s.1)]'(by omega)) *
            g ⟨bk.1 + 1 + (d - m + s.1), by omega⟩) from List.ext_getElem (by simp) fun s _ _ => by
              simp [show d - (m + 1) + (s + 1) = d - m + s by omega],
          hrec]
        conv_rhs => rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
        simp only [Fin.val_zero, add_zero]
        refine congrArg (_ * ·) (congrArg List.prod (List.ext_getElem (by simp) fun s _ _ => by
          simp only [List.getElem_ofFn, Fin.val_succ,
            show d - (m + 1) + (s + 1) = d - m + s by omega]))
    have h2f : ∀ {x y z : N}, HTw x y z → HFc x z := by
      rintro x y _ (⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩)
      · exact ⟨a, b * y * c, by simp [mul_assoc]⟩
      · exact ⟨a * y * b, c, by simp [mul_assoc]⟩
    have hfbk : ∀ j ∈ curBn bk, HFc (f j) (p₁ * (mid * p_mid)) := fun j hj =>
      if h : j = u then h ▸ h2f huv2 else h2f (hbk2 j hj u ((hcm _ _).mpr hub) h)
    have hfpre : ∀ b' : Fin (hs.length + 1), b'.1 < bk.1 → ∀ j ∈ curBn b', HFc (f j) pref := fun
      b' hb' j hj => by
        let pf : Fin bk.1 → N := fun t => g ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))
        rcases List.append_of_mem (List.mem_ofFn.mpr ⟨⟨b'.1, hb'⟩, rfl⟩ : _ ∈ List.ofFn pf)
          with ⟨l, r, hr⟩
        refine fmL ?_ _
        rw [hr, List.prod_append, List.prod_cons]
        exact fmR _ (fmL (fmL (fmR _ (feP f hj ((hbn_iff cfg₂ rfl b' j).mp
          ((hcm _ _).mp hj)).2.1)) _) _)
    have hp0 := hperm d le_rfl (pref * (p₁ * (mid * p_mid))) (tmL _ huv2) fun b₁ b₂ hb1 hb2 j₁
      hj1 j₂ hj2 h12 => by
        have hl : ∀ {b : Fin (hs.length + 1)}, b.1 < bk.1 + 1 + (d - d) → b ≠ bk → b.1 < bk.1 := fun
          hb hn => Nat.lt_of_le_of_ne (by omega) fun e => hn (Fin.ext e)
        by_cases h1 : b₁ = bk <;> by_cases h2 : b₂ = bk
        · exact tmL _ (hbk2 j₁ (h1 ▸ hj1) j₂ (h2 ▸ hj2) h12)
        · exact twS (tLR (hfpre b₂ (hl hb2 h2) j₂ hj2) (hfbk j₁ (h1 ▸ hj1)))
        · exact tLR (hfpre b₁ (hl hb1 h1) j₁ hj1) (hfbk j₂ (h2 ▸ hj2))
        · refine tmR (tmR ?_ _) _; rw [hpE f g bk]
          exact h2_pref f cfg₂.bo curBn hcm bk.1 (le_of_lt bk.2) (hl hb1 h1) (hl hb2 h2) hj1 hj2 h12
    have hp0' : pref * (p₁ * (mid * p_mid)) * (List.ofFn fun s : Fin d =>
        f (hs[bk.1 + s.1]'(by omega)) * g ⟨bk.1 + 1 + s.1, by omega⟩).prod =
        pref * (p₁ * (mid * p_mid)) * (List.ofFn fun t : Fin d =>
          let k : Fin (hs.length + 1) := ⟨bk.1 + 1 + t.1, by omega⟩
          f (hs[bk.1 + t.1]'(by omega)) * ((cfg₂.exp k u).eval (f u) * (cfg₂.exp k v).eval (f v) *
            rt t)).prod := by
      convert hp0 using 3 <;> exact List.ext_getElem (by simp) fun s _ _ => by simp
    have hpt := prod_evT2 (f u) (f v) d p_mid (fun t => f (hs[bk.1 + t.1]'(by omega)))
      rt (fun t => cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u)
      (fun t => cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)
    rw [hp0', show pref * (p₁ * (mid * p_mid)) * (List.ofFn fun t : Fin d =>
          f (hs[bk.1 + t.1]'(by omega)) * ((cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u).eval (f u) *
            (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v).eval (f v) * rt t)).prod =
        pref * p₁ * mid * (p_mid * (List.ofFn fun t : Fin d =>
          f (hs[bk.1 + t.1]'(by omega)) * ((cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u).eval (f u) *
            (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v).eval (f v) * rt t)).prod) by simp only
                [mul_assoc],
      hpt]; simp only [mul_assoc]; rfl
  have hxT : ∀ (M' : Type) [Monoid M'] [Finite M'], Good M' → ∀ (bk : Fin (hs.length + 1))
    (curBn : Fin (hs.length + 1) → List (Fin p.arity)), (∀ k, (curBn k).Nodup) → (∀ k j, j ∈ curBn k
    ↔ j ∈ cfg₂.bn k) → (∀ (K : Type) [Monoid K] [Finite K], W.Mem K → ∀ f : Fin p.arity → K, eCh f
    hs (fun k => ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (curBn k) (cfg₂.exp k)) = cfg₂.eval f) →
    ∀ {u v : Fin p.arity}, u ≠ v → (∃ a b c, curBn bk = a ++ u :: b ++ v :: c) → (∃ a b c, cfg₂.bn
    bk = a ++ v :: b ++ u :: c) → T2Hld (cfg₂.exp bk u) (cfg₂.exp bk v) (List.ofFn fun t : Fin
    (hs.length - bk.1) =>
              (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u, cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)) M' :=
                  by
    intro M' _ _ hGM' bk curBn hnd_c hcm heqW u v huv h1 h2
    have hub : u ∈ cfg₂.bn bk := by rcases h2 with ⟨_, _, _, e⟩; simp [e]
    have hvb : v ∈ cfg₂.bn bk := by rcases h2 with ⟨_, _, _, e⟩; simp [e]
    have hus := (hbn_iff cfg₂ rfl bk u).mp hub; have hvs := (hbn_iff cfg₂ rfl bk v).mp hvb
    have htail2 : ∀ w : Fin p.arity, Rep w → (∀ b' < bk, cfg₂.exp b' w = .fin 0) → Tot2 (cfg₂.exp bk
      w :: List.ofFn fun t : Fin (hs.length - bk.1) =>
          cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ w) := fun w hr hpr => by
      have hsp : (List.ofFn fun k : Fin (hs.length + 1) => cfg₂.exp k w) =
          (List.ofFn fun t : Fin bk.1 => cfg₂.exp ⟨t.1, by omega⟩ w) ++
          (cfg₂.exp bk w :: List.ofFn fun t : Fin (hs.length - bk.1) =>
            cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ w) :=
        List.ext_getElem (by simp; omega) fun m hm _ => by
          simp only [List.length_ofFn] at hm; rw [List.getElem_ofFn]
          by_cases h1 : m < bk.1; · simp [List.getElem_append_left, h1]
          · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_ofFn]
            rcases Nat.eq_zero_or_pos (m - bk.1) with h0 | hp
            · simp [show m = bk.1 by omega]
            · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hp
              simp [hq, add_comm 1 q, show bk.1 + 1 + q = m by omega]
      have hz : ∀ zs ys, (∀ z ∈ zs, z = ProfiniteExp.fin 0) → sEx (zs ++ ys) = sEx ys :=
        fun zs ys h => by induction zs with
          | nil => rfl
          | cons z zs ih =>
            simp only [List.cons_append, sEx, h z List.mem_cons_self, ih fun q hq => h q
              (List.mem_cons_of_mem _ hq)]
            cases sEx ys <;> simp [ProfiniteExp.add]
      rw [t2S, ← hz (List.ofFn fun t : Fin bk.1 => cfg₂.exp ⟨t.1, by omega⟩ w)
        _ fun _ h => by rcases List.mem_ofFn.mp h with ⟨t, rfl⟩; exact hpr _ t.2,
        ← hsp, ← t2S]
      exact cfg₂.rep_ge2 w hr
    have hW2 : ∀ (K : Type) [Monoid K] [Finite K], W.Mem K → T2Hld (cfg₂.exp bk u) (cfg₂.exp bk v)
      (List.ofFn fun t : Fin (hs.length - bk.1) =>
            (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u, cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)) K := by
      intro K _ _ hWK x y gs; let d := hs.length - bk.1
      let f : Fin p.arity → K := fun z => if z = u then x else if z = v then y else
        match hs.idxOf? z with
        | some k => if hk : bk.1 ≤ k ∧ k < hs.length
            then gs ((⟨k - bk.1, by omega⟩ : Fin d).cast (List.length_ofFn ..).symm) else 1
        | none => 1
      have hfu : f u = x := if_pos rfl; have hfv : f v = y := by simp [f, huv.symm]
      have hfo : ∀ z, z ∉ hs → z ≠ u → z ≠ v → f z = 1 := fun z hzh hzu hzv => by
        simp [f, hzu, hzv, List.idxOf?_eq_none_iff.mpr hzh]
      have hfs : ∀ k (hk : k < hs.length), f hs[k] = if hbk : bk.1 ≤ k
          then gs ((⟨k - bk.1, by omega⟩ : Fin d).cast (List.length_ofFn ..).symm) else 1 := by
        intro k hk
        have hidx : hs.idxOf? hs[k] = some k := List.idxOf?_eq_some_iff.mpr ⟨hk, rfl, fun q hq he =>
          not_lt_of_ge (le_of_eq ((List.Nodup.getElem_inj_iff hhs_nd).mp he.symm)) hq⟩
        have hnu : hs[k] ≠ u := fun e => hdisj u hus.1 (e ▸ List.getElem_mem hk)
        have hnv : hs[k] ≠ v := fun e => hdisj v hvs.1 (e ▸ List.getElem_mem hk)
        simp [f, hnu, hnv, hidx, hk]
      have hone_l : ∀ (k : Fin (hs.length + 1)) (ls : List (Fin p.arity)), (∀ j ∈ ls, Rep j ∧ j ≠ u
        ∧ j ≠ v) → ePw f ls (cfg₂.exp k) = 1 := by
        intro k ls hl; induction ls with
        | nil => rfl
        | cons j ls ih =>
          rcases hl j List.mem_cons_self with ⟨hr, hju, hjv⟩
          change (cfg₂.exp k j).eval (f j) * ePw f ls (cfg₂.exp k) = 1
          rw [hfo j (hdisj j hr) hju hjv, ProfiniteExp.ev_one, one_mul, ih fun q hq => hl q
            (List.mem_cons_of_mem _ hq)]
      have hside : ∀ (bnF : Fin (hs.length + 1) → List (Fin p.arity)), (∀ k, (bnF k).Nodup) → (∀ k
        j, j ∈ bnF k ↔ j ∈ cfg₂.bn k) → ∀ {s t : Fin p.arity}, ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) →
        (∃ a b c, bnF bk = a ++ s :: b ++ t :: c) → eCh f hs (fun k => ePw f (cfg₂.bo k)
        (cfg₂.exp k) * ePw f (bnF k) (cfg₂.exp k)) = (cfg₂.exp bk s).eval (f s) * (cfg₂.exp bk
        t).eval (f t) * evalType2Tail x y (List.ofFn fun t : Fin d =>
              (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u, cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)) gs :=
                  by
        intro bnF hndF hcmF s t hst ⟨aa, bb, cc, hbk⟩
        let gF : Fin (hs.length + 1) → K := fun k =>
          ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (bnF k) (cfg₂.exp k)
        have hbo_1 : ∀ k : Fin (hs.length + 1), k ≤ bk → ePw f (cfg₂.bo k) (cfg₂.exp k) = 1 := fun
          k hk =>
          hone_l k _ fun j hj => by
            rcases (hbo_iff cfg₂ rfl k j).mp hj with ⟨b', hb', hbn'⟩
            have hlt := lt_of_lt_of_le hb' hk
            exact ⟨((hbn_iff cfg₂ rfl b' j).mp hbn').1, fun e => ((hbn_iff cfg₂ rfl b' u).mp (e ▸
              hbn')).2.1 (hus.2.2 b' hlt), fun e => ((hbn_iff cfg₂ rfl b' v).mp (e ▸ hbn')).2.1
              (hvs.2.2 b' hlt)⟩
        have hbn_1 : ∀ k : Fin (hs.length + 1), k ≠ bk → ePw f (bnF k) (cfg₂.exp k) = 1 := fun k
          hk =>
          hone_l k _ fun j hj => by
            have hj' := (hbn_iff cfg₂ rfl k j).mp ((hcmF k j).mp hj)
            refine ⟨hj'.1, fun e => hk ?_, fun e => hk ?_⟩
            · subst e; exact Classical.byContradiction fun h => (lt_or_gt_of_ne h).elim (fun hl =>
              hj'.2.1 (hus.2.2 k hl)) (fun hg => hus.2.1 (hj'.2.2 bk hg))
            · subst e; exact Classical.byContradiction fun h => (lt_or_gt_of_ne h).elim (fun hl =>
              hj'.2.1 (hvs.2.2 k hl)) (fun hg => hvs.2.1 (hj'.2.2 bk hg))
        have hpre_1 : (List.ofFn fun q : Fin bk.1 =>
            gF ⟨q.1, by omega⟩ * f (hs[q.1]'(by omega))).prod *
            ePw f (cfg₂.bo bk) (cfg₂.exp bk) = 1 := by
          rw [hbo_1 bk (le_refl bk), mul_one]
          have : (List.ofFn fun q : Fin bk.1 => gF ⟨q.1, by omega⟩ * f (hs[q.1]'(by omega))) =
              List.replicate bk.1 1 := List.ext_getElem (by simp) fun q hq _ => by
            have hlt : q < bk.1 := by simpa using hq
            simp [gF, hbo_1 ⟨q, by omega⟩ (le_of_lt hlt), hbn_1 ⟨q, by omega⟩
              (fun e => ne_of_lt hlt (congrArg Fin.val e)), hfs q (by omega), not_le_of_gt hlt]
          rw [this, List.prod_replicate, one_pow]
        have hmid_eq : ePw f (bnF bk) (cfg₂.exp bk) = 1 * ((cfg₂.exp bk s).eval (f s) * (cfg₂.exp
          bk t).eval (f t) * 1) := by
          simpa only [ePw, one_mul, mul_one] using pPr (hndF bk)
            (fun j => (cfg₂.exp bk j).eval (f
            j)) (fun j hjb hjs hjt => by
              have hr := ((hbn_iff cfg₂ rfl bk j).mp ((hcmF bk j).mp hjb)).1
              rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rw [hfo j (hdisj j hr) (by assumption) (by assumption), ProfiniteExp.ev_one])
            ⟨aa, bb, cc, hbk⟩
        have hrt_1 : ∀ q : Fin d,
            let k : Fin (hs.length + 1) := ⟨bk.1 + 1 + q.1, by omega⟩
            ePw f ((cfg₂.bo k).filter fun j => if j = u ∨ j = v then false else true) (cfg₂.exp k)
              * ePw f (bnF k) (cfg₂.exp k) = 1 := fun q => by
          intro k; rw [hbn_1 k (fun e => by have := congrArg Fin.val e; dsimp [k] at this; omega),
            hone_l k _ fun j hj => by
              rcases List.mem_filter.mp hj with ⟨hj1, hj2⟩
              have h : ¬ (j = u ∨ j = v) := fun ho => by simp [ho] at hj2
              rcases (hbo_iff cfg₂ rfl k j).mp hj1 with ⟨b', _, hbn'⟩
              exact ⟨((hbn_iff cfg₂ rfl b' j).mp hbn').1, fun e => h (Or.inl e), fun e => h (Or.inr
                e)⟩, mul_one]
        have hsw := hsT (hW K hWK) bk bnF hcmF huv hub hvb f 1 1 ((cfg₂.exp bk s).eval (f s)
          * (cfg₂.exp bk t).eval (f t)) (by
            simp only [one_mul, mul_one]; rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact tLR (fEx hus.2.1 _) (fEx hvs.2.1 _)
            · exact twS (tLR (fEx hvs.2.1 _) (fEx hus.2.1 _)))
          (fun j₁ hj1 j₂ hj2 h12 => by
            rw [← hmid_eq]
            exact h2_list f _ _ hj1 hj2 h12 ((hbn_iff cfg₂ rfl bk j₁).mp ((hcmF _ _).mp hj1)).2.1
              ((hbn_iff cfg₂ rfl bk j₂).mp ((hcmF _ _).mp hj2)).2.1)
        rw [ecS f hs gF bk]
        have hgF_bk : gF bk = ePw f (cfg₂.bo bk) (cfg₂.exp bk) * ePw f (bnF bk) (cfg₂.exp bk) :=
          rfl
        rw [hgF_bk, hmid_eq, ← mul_assoc, ← mul_assoc _ (ePw f (cfg₂.bo bk) _), hpre_1]
        have h1a : (1 : K) * (1 * ((cfg₂.exp bk s).eval (f s) * (cfg₂.exp bk t).eval (f t) * 1)) =
            1 * (1 * (((cfg₂.exp bk s).eval (f s) * (cfg₂.exp bk t).eval (f t)) * 1)) := by simp
                only [mul_assoc]
        dsimp only at hsw; rw [hpre_1] at hsw; rw [h1a]; refine hsw.trans ?_
        have hsuf1 : (if hd : d = 0 then (1 : K) else
            ePw f ((cfg₂.bo ⟨bk.1 + 1 + (d - 1), by omega⟩).filter
              fun j => if j = u ∨ j = v then false else true) (cfg₂.exp ⟨bk.1 + 1 + (d - 1), by
                  omega⟩) *
            ePw f (bnF ⟨bk.1 + 1 + (d - 1), by omega⟩)
              (cfg₂.exp ⟨bk.1 + 1 + (d - 1), by omega⟩)) = 1 := by
          by_cases hd : d = 0
          · simp [hd]
          · rw [dif_neg hd]; exact hrt_1 ⟨d - 1, by omega⟩
        rw [hsuf1]; simp only [hfu, hfv, one_mul, mul_one, mul_assoc]
        refine congrArg _ (congrArg _ (e2C x y _ fun j => ?_))
        dsimp only [Fin.val_cast]
        have hjd : j.1 < d := by have := j.2; simpa using this
        have hrt' : (if hj : j.1 = 0 then (1 : K) else
            let kj : Fin (hs.length + 1) := ⟨bk.1 + 1 + (j.1 - 1), by omega⟩
            ePw f ((cfg₂.bo kj).filter fun q => if q = u ∨ q = v then false else true)
              (cfg₂.exp kj) * ePw f (bnF kj) (cfg₂.exp kj)) = 1 := by
          by_cases h0 : j.1 = 0
          · rw [dif_pos h0]
          · rw [dif_neg h0]; exact hrt_1 ⟨j.1 - 1, by omega⟩
        rw [hrt', one_mul, hfs (bk.1 + j.1) (by omega), dif_pos (Nat.le_add_right _ _)]
        exact congrArg gs (Fin.ext (by dsimp; omega))
      have heq := heqW K hWK f; dsimp only [BCg.eval] at heq
      rw [hside curBn hnd_c hcm (Or.inl ⟨rfl, rfl⟩) h1, hside cfg₂.bn cfg₂.bn_nodup (fun _ _ =>
        Iff.rfl) (Or.inr ⟨rfl, rfl⟩) h2] at heq
      simpa only [hfu, hfv] using heq
    have hmp1 : (List.ofFn fun t : Fin (hs.length - bk.1) => (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u,
        cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)).map Prod.fst =
        List.ofFn fun t : Fin (hs.length - bk.1) => cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    have hmp2 : (List.ofFn fun t : Fin (hs.length - bk.1) => (cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ u,
        cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v)).map Prod.snd =
        List.ofFn fun t : Fin (hs.length - bk.1) => cfg₂.exp ⟨bk.1 + 1 + t.1, by omega⟩ v :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    exact hB₂_imp _ _ _ hus.2.1 hvs.2.1 (hmp1.symm ▸ htail2 u hus.1 hus.2.2) (by
      rw [hmp2];
      exact htail2 v hvs.1 hvs.2.2) hW2 hW M' ((hSI M').mp ⟨hGM'.1, hGM'.2.1⟩) hGM'.2.2.2.2.2
  have halign_bn : ∀ m ≤ hs.length + 1, ∀ (N : Type) [Monoid N] [Finite N], Good N → ∀ f : Fin
    p.arity → N, eCh f hs (fun b => ePw f (cfg₂.bo b) (cfg₂.exp b) * ePw f (if b.1 < m then
    cfg₂.bn b else cfg.bn b) (cfg₂.exp b)) = eCh f hs (fun b => ePw f (cfg₂.bo b) (cfg₂.exp b) *
    ePw f (cfg.bn b) (cfg₂.exp b)) := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _; simp
    | succ m ih =>
      intro hm; let bk : Fin (hs.length + 1) := ⟨m, hm⟩
      let mkBn : List (Fin p.arity) → Fin (hs.length + 1) → List (Fin p.arity) :=
        fun l b => if b = bk then l else if b.1 < m then cfg₂.bn b else cfg.bn b
      let evBn : ∀ {N : Type} [Monoid N] [Finite N], (Fin p.arity → N) → List (Fin p.arity) → N :=
        fun f l => eCh f hs fun b =>
          ePw f (cfg₂.bo b) (cfg₂.exp b) * ePw f (mkBn l b) (cfg₂.exp b)
      have hcb : ∀ k j, j ∈ cfg.bn k ↔ j ∈ cfg₂.bn k := fun k j =>
        (hbn_iff cfg hexp k j).trans (hbn_iff cfg₂ rfl k j).symm
      have hbub : ∀ l : List (Fin p.arity), l.Nodup → (∀ j, j ∈ l ↔ j ∈ cfg₂.bn bk) → (∀ (N : Type)
        [Monoid N] [Finite N], Good N → ∀ f : Fin p.arity → N, evBn f l = evBn f (cfg.bn bk)) → ∀ (N
        : Type) [Monoid N] [Finite N], Good N → ∀ f : Fin p.arity → N, evBn f (cfg₂.bn bk) = evBn f
        (cfg.bn bk) := bIn _ (cfg₂.bn bk) (cfg₂.bn_nodup bk) (fun p₁ p₂ u v huv hnd_l hmem_l
        hinv hnext hreach => hnext fun N _ _ hGN f => by
            let pBn := mkBn (p₁ ++ u :: v :: p₂); let cBn := mkBn (p₁ ++ v :: u :: p₂)
            have hpb : pBn bk = p₁ ++ u :: v :: p₂ := if_pos rfl
            have hcb' : cBn bk = p₁ ++ v :: u :: p₂ := if_pos rfl
            have hnd_p : ∀ k, (pBn k).Nodup := fun k => by
              dsimp only [pBn, mkBn]; split_ifs; · exact hnd_l
              · exact cfg₂.bn_nodup k
              · exact cfg.bn_nodup k
            have hcm_p : ∀ k j, j ∈ pBn k ↔ j ∈ cfg₂.bn k := fun k j => by
              dsimp only [pBn, mkBn]; split_ifs with hk
              · exact hk ▸ hmem_l j
              · exact Iff.rfl
              · exact hcb k j
            have heqW : ∀ (K : Type) [Monoid K] [Finite K], W.Mem K → ∀ f' : Fin p.arity → K, evBn
              f' (p₁ ++ u :: v :: p₂) = cfg₂.eval f' := fun K _ _ hWK f' => by
              have hGK := hWg K hWK
              have hR : mkBn (cfg.bn bk) = fun b => if b.1 < m then cfg₂.bn b else cfg.bn b := by
                funext b; dsimp only [mkBn]; split_ifs with hb hlt
                · exact absurd (hb ▸ hlt) (lt_irrefl _)
                · exact hb ▸ rfl
                · rfl
                · rfl
              have hp := hpW K hWK f'; change p.lhs.eval K f' = p.rhs.eval K f' at hp
              rw [hnf₁ K (hW K hWK), hnf₂ K (hW K hWK), hcfg₂_ev] at hp
              refine (hreach K hGK f').trans ?_
              dsimp only [evBn]; rw [hR, ih (Nat.le_of_succ_le hm) K hGK f', ← halign_bo (hW K hWK)
                f', ← hcfg_ev K hGK f']; exact hp
            have hub : u ∈ cfg₂.bn bk := (hmem_l u).mp (by simp)
            have hvb : v ∈ cfg₂.bn bk := (hmem_l v).mp (by simp)
            have hNs := (hSI N).mp ⟨hGN.1, hGN.2.1⟩
            have ht2 := hxT N hGN bk pBn hnd_p hcm_p heqW huv
              ⟨p₁, [], p₂, by simpa using hpb⟩ hinv
            refine Eq.trans ?_ (hreach N hGN f)
            have hsw_one : ∀ (s t : Fin p.arity), p₁ ++ s :: t :: p₂ = p₁ ++ u :: v :: p₂ ∨ p₁ ++ s
              :: t :: p₂ = p₁ ++ v :: u :: p₂ → ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) →
                let gP : Fin (hs.length + 1) → N := fun k =>
                  ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (pBn k) (cfg₂.exp k)
                (∀ j₁ ∈ pBn bk, ∀ j₂ ∈ pBn bk, j₁ ≠ j₂ → HTw (f j₁) (f j₂) (ePw f p₁ (cfg₂.exp
                  bk) * (((cfg₂.exp bk s).eval (f s) * (cfg₂.exp bk t).eval (f t)) * ePw f p₂
                  (cfg₂.exp bk)))) ∧
                HTw (f u) (f v) (ePw f p₁ (cfg₂.exp bk) * (((cfg₂.exp bk s).eval (f s) *
                  (cfg₂.exp bk t).eval (f t)) * ePw f p₂ (cfg₂.exp bk))) := by
              intro s t _ hst _
              have heq_l : ePw f (p₁ ++ s :: t :: p₂) (cfg₂.exp bk) = ePw f p₁ (cfg₂.exp bk) *
                (((cfg₂.exp bk s).eval (f s) * (cfg₂.exp bk t).eval (f t)) * ePw f p₂ (cfg₂.exp
                bk)) := by
                rw [epS]; change ePw f p₁ _ * ((cfg₂.exp bk s).eval (f s) * ((cfg₂.exp bk
                    t).eval (f t) * ePw f p₂ _)) = _; simp only [mul_assoc]
              have hms : ∀ j ∈ pBn bk, j ∈ p₁ ++ s :: t :: p₂ := fun j hj => by
                rw [hpb] at hj; rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hj
                · simp only [List.mem_append, List.mem_cons] at hj ⊢
                  exact hj.elim Or.inl fun h => Or.inr (h.elim (fun e => Or.inr (Or.inl e)) fun h'
                    => h'.elim Or.inl (fun m => Or.inr (Or.inr m)))
              have hall : ∀ j₁ ∈ pBn bk, ∀ j₂ ∈ pBn bk, j₁ ≠ j₂ → HTw (f j₁) (f j₂) (ePw f (p₁
                ++ s :: t :: p₂) (cfg₂.exp bk)) := fun j₁ h1 j₂ h2 h12 => h2_list f _ _ (hms j₁ h1)
                (hms j₂ h2) h12 ((hbn_iff cfg₂ rfl bk j₁).mp ((hcm_p _ _).mp h1)).2.1 ((hbn_iff cfg₂
                rfl bk j₂).mp ((hcm_p _ _).mp h2)).2.1
              rw [← heq_l]; exact ⟨hall, hall u ((hcm_p _ _).mpr hub) v ((hcm_p _ _).mpr hvb) huv⟩
            have h1 := hsT hNs bk pBn hcm_p huv hub hvb f (ePw f p₂ (cfg₂.exp bk)) (ePw f
              p₁ (cfg₂.exp bk)) ((cfg₂.exp bk v).eval (f v) * (cfg₂.exp bk u).eval (f u)) (hsw_one v
              u (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)).2 (hsw_one v u (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)).1
            have h2 := hsT hNs bk pBn hcm_p huv hub hvb f (ePw f p₂ (cfg₂.exp bk)) (ePw f
              p₁ (cfg₂.exp bk)) ((cfg₂.exp bk u).eval (f u) * (cfg₂.exp bk v).eval (f v)) (hsw_one u
              v (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)).2 (hsw_one u v (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)).1
            let gP : Fin (hs.length + 1) → N := fun k =>
              ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (pBn k) (cfg₂.exp k)
            let gC : Fin (hs.length + 1) → N := fun k =>
              ePw f (cfg₂.bo k) (cfg₂.exp k) * ePw f (cBn k) (cfg₂.exp k)
            have ho : ∀ k ≠ bk, gC k = gP k := fun k hk => by
              have : cBn k = pBn k := (if_neg hk).trans (if_neg hk).symm
              dsimp only [gC, gP]; rw [this]
            change eCh f hs gC = eCh f hs gP; rw [ecS f hs gC bk, ecS f hs gP bk]
            have hpr : (List.ofFn fun t : Fin bk.1 => gC ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))) =
                (List.ofFn fun t : Fin bk.1 => gP ⟨t.1, by omega⟩ * f (hs[t.1]'(by omega))) :=
              congrArg List.ofFn (funext fun t => by rw [ho ⟨t.1, by omega⟩ fun e => by
                have := congrArg Fin.val e; dsimp [bk] at this; omega])
            have hsf : (List.ofFn fun t : Fin (hs.length - bk.1) =>
                f (hs[bk.1 + t.1]'(by omega)) * gC ⟨bk.1 + 1 + t.1, by omega⟩) =
                (List.ofFn fun t : Fin (hs.length - bk.1) =>
                f (hs[bk.1 + t.1]'(by omega)) * gP ⟨bk.1 + 1 + t.1, by omega⟩) :=
              congrArg List.ofFn (funext fun t => by rw [ho ⟨bk.1 + 1 + t.1, by omega⟩ fun e => by
                have := congrArg Fin.val e; dsimp [bk] at this; omega])
            have hgC : gC bk = ePw f (cfg₂.bo bk) (cfg₂.exp bk) * (ePw f p₁ (cfg₂.exp bk) *
              (((cfg₂.exp bk v).eval (f v) * (cfg₂.exp bk u).eval (f u)) * ePw f p₂ (cfg₂.exp
              bk))) := by
              dsimp only [gC]; rw [hcb', epS]; change _ * (_ * ((cfg₂.exp bk v).eval (f v) *
                  ((cfg₂.exp bk u).eval (f u) * ePw f p₂ _))) = _; simp only [mul_assoc]
            have hgP : gP bk = ePw f (cfg₂.bo bk) (cfg₂.exp bk) * (ePw f p₁ (cfg₂.exp bk) *
              (((cfg₂.exp bk u).eval (f u) * (cfg₂.exp bk v).eval (f v)) * ePw f p₂ (cfg₂.exp
              bk))) := by
              dsimp only [gP]; rw [hpb, epS]; change _ * (_ * ((cfg₂.exp bk u).eval (f u) *
                  ((cfg₂.exp bk v).eval (f v) * ePw f p₂ _))) = _; simp only [mul_assoc]
            rw [hpr, hsf, hgC, hgP]
            have h3 := (ht2 (f u) (f v) fun j =>
              (if hj : j.1 = 0 then ePw f p₂ (cfg₂.exp bk) else
                let k : Fin (hs.length + 1) :=
                  ⟨bk.1 + 1 + (j.1 - 1), by have := j.2; simp at this; omega⟩
                ePw f ((cfg₂.bo k).filter fun q => if q = u ∨ q = v then false else true)
                  (cfg₂.exp k) * ePw f (pBn k) (cfg₂.exp k)) *
              f (hs[bk.1 + j.1]'(by have := j.2; simp at this; omega))).symm
            have h3' := congrArg (· * (if hd : hs.length - bk.1 = 0 then
                ePw f p₂ (cfg₂.exp bk)
              else
                let k : Fin (hs.length + 1) := ⟨bk.1 + 1 + (hs.length - bk.1 - 1), by omega⟩
                ePw f ((cfg₂.bo k).filter fun q => if q = u ∨ q = v then false else true)
                  (cfg₂.exp k) * ePw f (pBn k) (cfg₂.exp k))) h3
            simp only [mul_assoc] at h3'
            have hme := (h1.trans (by
              simp only [mul_assoc]
              exact congrArg _ (congrArg _ (congrArg _ h3')))).trans h2.symm
            dsimp only [gP] at hme ⊢; simpa only [mul_assoc] using hme)
          (fun h => h)
      intro N _ _ hGN f
      have hL : mkBn (cfg₂.bn bk) = fun b => if b.1 < m + 1 then cfg₂.bn b else cfg.bn b := by
        funext b; dsimp only [mkBn]; by_cases hb : b = bk
        · rw [hb, if_pos rfl, if_pos (show bk.1 < m + 1 by dsimp [bk]; omega)]
        · rw [if_neg hb]; by_cases h1 : b.1 < m
          · rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
          · rw [if_neg h1, if_neg fun h2 => hb (Fin.ext (by dsimp [bk]; omega))]
      have hR : mkBn (cfg.bn bk) = fun b => if b.1 < m then cfg₂.bn b else cfg.bn b := by
        funext b; dsimp only [mkBn]; split_ifs with hb h1
        · exact absurd (hb ▸ h1) (lt_irrefl _)
        · exact hb ▸ rfl
        · rfl
        · rfl
      have h0 := hbub (cfg.bn bk) (cfg.bn_nodup bk) (hcb bk) (fun _ _ _ _ _ => rfl) N hGN f
      dsimp only [evBn] at h0; rw [hL, hR] at h0; exact h0.trans (ih (Nat.le_of_succ_le hm) N hGN f)
  have hMs := (hSI M).mp ⟨hGM.1, hGM.2.1⟩
  have hfin := (halign_bn (hs.length + 1) (le_refl _) M hGM a).symm
  simp only [Fin.is_lt, ↓reduceIte] at hfin; change p.lhs.eval M a = p.rhs.eval M a
  rw [hnf₁ M hMs, hnf₂ M hMs, hcfg₂_ev]
  exact (hcfg_ev M hGM a).trans ((halign_bo hMs a).trans hfin)

/-- Explicit structured finite pseudoidentity basis theorem for every subpseudovariety `W` of
Lee's pseudovariety `V_fin = [[x h x y t y = x h y x t y, x h y t x y = x h y t y x]]`: either
`W` is commutative and defined by `x y = y x`, one period pseudoidentity `x^{ω+γ₀} = x^ω`, and at
most one index-collapse identity `x^m = x^{ω+m}`; or `W` is defined by `(*)`, a single period
pseudoidentity `x^{ω+γ₀} = x^ω`, a single group-centrality pseudoidentity `x^{ω+γ₁} h x^ω = x^ω h
x^{ω+γ₁}`, and finite sets `B₁ : Finset Type1OmegaZCode` and `B₂ : Finset Type2OmegaCode` of
countable `ωℤ`- and `ω`-pseudoidentities. -/
theorem explicit_subpseudovariety_basis (W : MonoidPseudovariety) (hW : W.IsSub leePseudovariety) :
  (∃ (γ₀ : ProfiniteInt) (optM : Option ℕ), W.Satisfies commIdentity.toPseudoidentity ∧ W.Satisfies
  (periodPseudoidentity γ₀) ∧ (∀ m, optM = some m → W.Satisfies (indexCollapseCode
  m).toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  commIdentity.toPseudoidentity.Holds M ∧ (periodPseudoidentity γ₀).Holds M ∧ (∀ m, optM = some m →
  (indexCollapseCode m).toPseudoidentity.Holds M)) ∨ (∃ (γ₀ γ₁ : ProfiniteInt) (B₁ : Finset
  Type1OmegaZCode) (B₂ : Finset Type2OmegaCode), W.Satisfies (periodPseudoidentity γ₀) ∧ W.Satisfies
  (centralPseudoidentity γ₁) ∧ (∀ c ∈ B₁, W.Satisfies c.toPseudoidentity) ∧ (∀ c ∈ B₂, c.IsValid ∧
  W.Satisfies c.toPseudoidentity) ∧ ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔
  starIdentity1.toPseudoidentity.Holds M ∧ starIdentity2.toPseudoidentity.Holds M ∧
  (periodPseudoidentity γ₀).Holds M ∧ (centralPseudoidentity γ₁).Holds M ∧ (∀ c ∈ B₁,
  c.toPseudoidentity.Holds M) ∧ (∀ c ∈ B₂, c.toPseudoidentity.Holds M)) := by
  classical
  by_cases hcomm : W.Satisfies commIdentity.toPseudoidentity
  · rcases cmB W hcomm with ⟨γ₀, optM, h₀, hopt, hiff⟩
    exact Or.inl ⟨γ₀, optM, hcomm, h₀, hopt, hiff⟩
  · by_cases hgrp : W.Satisfies grpId
    · exact (hcomm fun N _ _ hWN => (hC0 N).mpr (cSG (hW N hWN) (hgrp N
      hWN))).elim
    · right; by_cases hidx1 : W.Satisfies (idxCd 1).toPseudoidentity
      · rcases i1B W hW hgrp hcomm hidx1 with ⟨γ₀, h₀, hiff⟩
        refine ⟨γ₀, 0, {idxCd 1}, ∅, h₀, fun N _ _ _ => (hCI 0 N).mpr fun _ _ => rfl, fun c hc
          => (Finset.mem_singleton.mp hc) ▸ hidx1, fun _ hc => (Finset.notMem_empty _ hc).elim, fun
          M _ _ => (hiff M).trans ?_⟩
        have hc0 : (cenId 0).Holds M := (by simpa using (hCI 0 M).mpr fun _ _ => rfl)
        simp only [hc0, Finset.mem_singleton, forall_eq, Finset.notMem_empty, false_implies,
            implies_true, and_true, true_and]; tauto
      · exact ndB W hW hgrp hcomm hidx1

/-- Main affirmative answer to MathOverflow 183044 (E W H Lee, 2014). -/
theorem every_subpseudovariety_isFinitelyBased (W : MonoidPseudovariety) (hW : W.IsSub
  leePseudovariety) : W.IsFinitelyBased := by
  classical
  rcases explicit_subpseudovariety_basis W hW with
    ⟨γ₀, optM, _, _, _, hiff⟩ | ⟨γ₀, γ₁, B₁, B₂, _, _, _, _, hiff⟩
  · cases optM with
    | none =>
      refine ⟨{commIdentity.toPseudoidentity, perId γ₀}, fun M _ _ => ?_⟩
      rw [hiff M]; simp
    | some m =>
      refine ⟨{commIdentity.toPseudoidentity, perId γ₀, (idxCd m).toPseudoidentity}, fun M _ _ =>
        ?_⟩
      rw [hiff M]; simp
  · let B : Finset PsId :=
      ({starIdentity1.toPseudoidentity, starIdentity2.toPseudoidentity, perId γ₀, cenId γ₁} ∪
        B₁.image Type1OmegaZCode.toPseudoidentity) ∪ B₂.image Type2OmegaCode.toPseudoidentity
    refine ⟨B, fun M _ _ => ?_⟩
    rw [hiff M]
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ q hq
      rcases hq with ((rfl | rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5 c hc
      · exact h6 c hc
    · intro hall
      refine ⟨hall _ (by simp), hall _ (by simp), hall _ (by simp), hall _ (by simp), fun c hc =>
        hall _ (Or.inl (Or.inr ⟨c, hc, rfl⟩)), fun c hc => hall _ (Or.inr ⟨c, hc, rfl⟩)⟩
private lemma ex_smEqv.{u} (M : Type u) [Monoid M] [Finite M] : ∃ (M₀ : Type) (_ : Monoid M₀) (_ :
  Finite M₀), Nonempty (M ≃* M₀) := by
  cases nonempty_fintype M; let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let inst : Monoid (Fin (Fintype.card M)) :=
    { one := e 1
      mul := fun x y => e (e.symm x * e.symm y)
      mul_assoc := fun x y z => by
        change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) = e (e.symm x * e.symm (e (e.symm y *
          e.symm z)))
        simp only [Equiv.symm_apply_apply, mul_assoc]
      one_mul := fun x => by
        change e (e.symm (e 1) * e.symm x) = x
        simp only [Equiv.symm_apply_apply, one_mul, Equiv.apply_symm_apply]
      mul_one := fun x => by
        change e (e.symm x * e.symm (e 1)) = x
        simp only [Equiv.symm_apply_apply, mul_one, Equiv.apply_symm_apply]
      npow := fun k x => e (e.symm x ^ k)
      npow_zero := fun _ => by change e (e.symm _ ^ 0) = e 1; rw [pow_zero]
      npow_succ := fun k x => by
        change e (e.symm x ^ (k + 1)) = e (e.symm (e (e.symm x ^ k)) * e.symm x)
        simp only [Equiv.symm_apply_apply, pow_succ] }
  refine ⟨Fin (Fintype.card M), inst, inferInstance, ?_⟩
  exact ⟨@MulEquiv.mk M (Fin (Fintype.card M)) _ inst.toMul e fun x y => by
    change e (x * y) = e (e.symm (e x) * e.symm (e y)); simp only [Equiv.symm_apply_apply]⟩

/-- Satisfaction of a `Pseudoidentity` on a finite monoid `M : Type u` in any universe `u`. -/
def Pseudoidentity.HoldsUniv.{u} (p : Pseudoidentity) (M : Type u) [Monoid M] [Finite M] : Prop := ∀
  (M₀ : Type) [Monoid M₀] [Finite M₀], (M ≃* M₀) → p.Holds M₀

/-- Universe-polymorphic hereditary finite basability of Lee's pseudovariety. -/
theorem every_subpseudovariety_isFinitelyBased_univ.{u} (C : ∀ (M : Type u) [Monoid M] [Finite M],
  Prop) (hunit : C PUnit.{u + 1}) (hsub : ∀ {M N : Type u} [Monoid M] [Finite M] [Monoid N] [Finite
  N] (f : M →* N), Function.Injective f → C N → C M) (hquot : ∀ {M N : Type u} [Monoid M] [Finite M]
  [Monoid N] [Finite N] (f : M →* N), Function.Surjective f → C M → C N) (hprod : ∀ {M N : Type u}
  [Monoid M] [Finite M] [Monoid N] [Finite N], C M → C N → C (M × N)) (hstar : ∀ (M : Type u)
  [Monoid M] [Finite M], C M → SatisfiesStar M) : ∃ B : Finset Pseudoidentity, ∀ (M : Type u)
  [Monoid M] [Finite M], C M ↔ ∀ p ∈ B, p.HoldsUniv M := by
  let liftM : ∀ (M₀ : Type) [Monoid M₀], Monoid (ULift.{u} M₀) := fun M₀ _ =>
    { one := ⟨1⟩
      mul := fun x y => ⟨x.down * y.down⟩
      mul_assoc := fun x y z => congrArg ULift.up (mul_assoc x.down y.down z.down)
      one_mul := fun x => congrArg ULift.up (one_mul x.down)
      mul_one := fun x => congrArg ULift.up (mul_one x.down)
      npow := fun k x => ⟨x.down ^ k⟩
      npow_zero := fun x => congrArg ULift.up (pow_zero x.down)
      npow_succ := fun k x => congrArg ULift.up (pow_succ x.down k) }
  let W : MonPV :=
    { Mem := fun M₀ _ _ => @C (ULift.{u} M₀) (liftM M₀) inferInstance
      unit_mem := by
        let _ : Monoid (ULift.{u} PUnit) := liftM PUnit
        exact hsub { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl }
          (fun a b _ => by cases a; cases b; rfl) hunit
      submonoid_mem := fun {M₀ N₀} _ _ _ _ f hf hN => by
        let _ : Monoid (ULift.{u} M₀) := liftM M₀
        let _ : Monoid (ULift.{u} N₀) := liftM N₀
        exact hsub { toFun := fun x => ULift.up (f x.down)
                     map_one' := congrArg ULift.up f.map_one
                     map_mul' := fun x y => congrArg ULift.up (f.map_mul x.down y.down) }
          (fun x y h => congrArg ULift.up (hf (congrArg ULift.down h))) hN
      quotient_mem := fun {M₀ N₀} _ _ _ _ f hf hM => by
        let _ : Monoid (ULift.{u} M₀) := liftM M₀
        let _ : Monoid (ULift.{u} N₀) := liftM N₀
        exact hquot { toFun := fun x => ULift.up (f x.down)
                      map_one' := congrArg ULift.up f.map_one
                      map_mul' := fun x y => congrArg ULift.up (f.map_mul x.down y.down) }
          (fun y => let ⟨x, hx⟩ := hf y.down; ⟨⟨x⟩, congrArg ULift.up hx⟩) hM
      prod_mem := fun {M₀ N₀} _ _ _ _ hM hN => by
        let _ : Monoid (ULift.{u} M₀) := liftM M₀
        let _ : Monoid (ULift.{u} N₀) := liftM N₀
        let _ : Monoid (ULift.{u} (M₀ × N₀)) := liftM (M₀ × N₀)
        let g : ULift.{u} (M₀ × N₀) →* ULift.{u} M₀ × ULift.{u} N₀ :=
          ⟨⟨fun z => (⟨z.down.1⟩, ⟨z.down.2⟩), rfl⟩, fun _ _ => rfl⟩
        exact hsub g (fun x y h => congrArg ULift.up (Prod.ext (congrArg (fun p :
          ULift M₀ × ULift N₀ => p.1.down) h) (congrArg (fun p : ULift M₀ × ULift N₀ => p.2.down)
          h))) (hprod hM hN) }
  have hW : W.IsSub leePV := fun M₀ _ _ hM₀ => by
    let _ : Monoid (ULift.{u} M₀) := liftM M₀
    have hs := hstar (ULift.{u} M₀) hM₀
    exact ⟨fun x h y t => congrArg ULift.down (hs.1 ⟨x⟩ ⟨h⟩ ⟨y⟩ ⟨t⟩), fun x h y t => congrArg
      ULift.down (hs.2 ⟨x⟩ ⟨h⟩ ⟨y⟩ ⟨t⟩)⟩
  rcases every_subpseudovariety_isFinitelyBased W hW with ⟨B, hB⟩; refine ⟨B, fun M _ _ => ?_⟩
  rcases ex_smEqv M with ⟨M₀, instM₀, finM₀, ⟨e⟩⟩; let _ : Monoid (ULift.{u} M₀) := liftM M₀
  have hCM : C M ↔ W.Mem M₀ := by
    let f : M →* ULift.{u} M₀ :=
      { toFun := fun x => ULift.up (e x)
        map_one' := congrArg ULift.up (map_one e)
        map_mul' := fun x y => congrArg ULift.up (map_mul e x y) }
    have hfinj : Function.Injective f := fun x y h => e.injective (congrArg ULift.down h)
    have hfsurj : Function.Surjective f := fun y => ⟨e.symm y.down, congrArg ULift.up
      (e.apply_symm_apply y.down)⟩
    exact ⟨hquot f hfsurj, hsub f hfinj⟩
  rw [hCM, hB M₀]; refine ⟨fun h p hp N₀ _ _ eN => ?_, fun h p hp => h p hp M₀ e⟩
  let iso : M₀ ≃* N₀ := e.symm.trans eN
  intro a; have := h p hp (iso.symm ∘ a)
  change p.lhs.eval M₀ (iso.symm ∘ a) = p.rhs.eval M₀ (iso.symm ∘ a) at this
  have h1 := congrArg iso.toMonoidHom this; rw [p.lhs.map_hom, p.rhs.map_hom] at h1
  have hcomp : (iso.toMonoidHom : M₀ → N₀) ∘ (iso.symm ∘ a) = a := funext fun i =>
    iso.apply_symm_apply (a i)
  rwa [hcomp] at h1

/-- First-order pure `ω`-terms in `n` variables over the signature `{1, *, (·)^ω}`. -/
inductive PureOmegaTerm (n : ℕ) : Type
  | one : PureOmegaTerm n
  | var : Fin n → PureOmegaTerm n
  | mul : PureOmegaTerm n → PureOmegaTerm n → PureOmegaTerm n
  | omega : PureOmegaTerm n → PureOmegaTerm n
private abbrev POmTm := PureOmegaTerm
/-- Evaluation of a `PureOmegaTerm` on a finite monoid `M`. -/
noncomputable def PureOmegaTerm.eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) :
  PureOmegaTerm n → M
  | .one => 1
  | .var i => a i
  | .mul s t => s.eval a * t.eval a
  | .omega s => omegaPow 0 (s.eval a)

/-- A pure `ω`-identity `lhs = rhs` in the signature `{1, *, (·)^ω}`. -/
structure PureOmegaIdentity where
  /-- Common arity of both sides. -/
  arity : ℕ
  /-- Left-hand side pure `ω`-term. -/
  lhs : PureOmegaTerm arity
  /-- Right-hand side pure `ω`-term. -/
  rhs : PureOmegaTerm arity
private abbrev POmId := PureOmegaIdentity
/-- Satisfaction of a `PureOmegaIdentity` on a finite monoid `M`. -/
def PureOmegaIdentity.Holds (p : PureOmegaIdentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a :
  Fin p.arity → M, p.lhs.eval a = p.rhs.eval a

/-- Finite basability by pure `ω`-identities in `{1, *, (·)^ω}`. -/
def MonoidPseudovariety.IsPureOmegaFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B₀ : Finset
  PureOmegaIdentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B₀, p.Holds M

/-- First-order `ω`-terms in `n` variables over the binary `ω`-signature `{1, *, (·)^ω, (·)^{ω -
1}}`. -/
inductive OmegaTerm (n : ℕ) : Type
  | one : OmegaTerm n
  | var : Fin n → OmegaTerm n
  | mul : OmegaTerm n → OmegaTerm n → OmegaTerm n
  | omega : OmegaTerm n → OmegaTerm n
  | omegaInv : OmegaTerm n → OmegaTerm n
private abbrev OmTm := OmegaTerm
/-- Evaluation of an `OmegaTerm` on a finite monoid `M`. -/
noncomputable def OmegaTerm.eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) :
  OmegaTerm n → M
  | .one => 1
  | .var i => a i
  | .mul s t => s.eval a * t.eval a
  | .omega s => omegaPow 0 (s.eval a)
  | .omegaInv s => omegaPow (-1) (s.eval a)

/-- An `ω`-identity `lhs = rhs` in the signature `{1, *, (·)^ω, (·)^{ω - 1}}`. -/
structure OmegaIdentity where
  /-- Common arity of both sides. -/
  arity : ℕ
  /-- Left-hand side `ω`-term. -/
  lhs : OmegaTerm arity
  /-- Right-hand side `ω`-term. -/
  rhs : OmegaTerm arity
private abbrev OmId := OmegaIdentity
/-- Satisfaction of an `OmegaIdentity` on a finite monoid `M`. -/
def OmegaIdentity.Holds (p : OmegaIdentity) (M : Type) [Monoid M] [Finite M] : Prop := ∀ a : Fin
  p.arity → M, p.lhs.eval a = p.rhs.eval a

/-- Finite basability by `ω`-identities in `{1, *, (·)^ω, (·)^{ω - 1}}`. -/
def MonoidPseudovariety.IsOmegaFinitelyBased (W : MonoidPseudovariety) : Prop := ∃ B₀ : Finset
  OmegaIdentity, ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B₀, p.Holds M

/-- The period ideal `J_per(W) ≤ ℤ̂` is topologically generated by an ordinary integer `d ∈ ℕ`. -/
def MonoidPseudovariety.HasIntGeneratedPeriod (W : MonoidPseudovariety) : Prop := ∃ d : ℕ, ∀ γ :
  ProfiniteInt, W.Satisfies (periodPseudoidentity γ) ↔ ∀ m (hm : 0 < m), m ∣ d → γ.res m hm = 0

/-- The central-shift ideal `J_cen(W) ≤ ℤ̂` is topologically generated by an integer `d ∈ ℕ`. -/
def MonoidPseudovariety.HasIntGeneratedCentral (W : MonoidPseudovariety) : Prop := ∃ d : ℕ, ∀ γ :
  ProfiniteInt, W.Satisfies (centralPseudoidentity γ) ↔ ∀ m (hm : 0 < m), m ∣ d → γ.res m hm = 0
private def PureOmegaTerm.toOmega {n : ℕ} : POmTm n → OmTm n
  | .one => .one
  | .var i => .var i
  | .mul s t => .mul s.toOmega t.toOmega
  | .omega s => .omega s.toOmega
private def PureOmegaIdentity.toOmega (p : POmId) : OmId := ⟨p.arity, p.lhs.toOmega, p.rhs.toOmega⟩
private lemma pOm_toOmE {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) : ∀ t : POmTm n,
  t.toOmega.eval a = t.eval a
  | .one | .var _ => rfl
  | .mul s t => congrArg₂ (· * ·) (pOm_toOmE a s) (pOm_toOmE a t)
  | .omega s => congrArg (omegaPow 0) (pOm_toOmE a s)
private lemma pOH (p : POmId) (M : Type) [Monoid M] [Finite M] : p.toOmega.Holds M ↔ p.Holds M
  := forall_congr' fun a => Iff.of_eq (congrArg₂ Eq (pOm_toOmE a p.lhs) (pOm_toOmE a p.rhs))
private def PureOmegaTerm.ofWord {n : ℕ} : List (Fin n) → POmTm n
  | [] => .one
  | i :: ws => .mul (.var i) (ofWord ws)
private def PureOmegaIdentity.ofMonoid (p : MonoidIdentity) : POmId := ⟨p.arity, .ofWord p.lhs,
  .ofWord p.rhs⟩
private lemma pMH (p : MonoidIdentity) (M : Type) [Monoid M] [Finite M] :
  (PureOmegaIdentity.ofMonoid p).Holds M ↔ p.toPseudoidentity.Holds M := by
  have hw : ∀ (w : List (Fin p.arity)) (a : Fin p.arity → M), (PureOmegaTerm.ofWord w).eval a =
    (w.map a).prod := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons i ws ih => intro a; exact congrArg (a i * ·) (ih a)
  exact forall_congr' fun a => Iff.of_eq (congrArg₂ Eq (hw p.lhs a) (hw p.rhs a))
private def PureOmegaTerm.pow {n : ℕ} (t : POmTm n) : ℕ → POmTm n
  | 0 => .one
  | k + 1 => .mul (t.pow k) t
private lemma pureOmega_pow_eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) (t : POmTm
  n) : ∀ k : ℕ, (t.pow k).eval a = t.eval a ^ k
  | 0 => (pow_zero _).symm
  | k + 1 => by simp only [PureOmegaTerm.pow, PureOmegaTerm.eval, pureOmega_pow_eval a t k,
      pow_succ]
private def PureOmegaTerm.ren {a b : ℕ} (σ : Fin a → Fin b) : POmTm a → POmTm b
  | .one => .one
  | .var i => .var (σ i)
  | .mul s t => .mul (s.ren σ) (t.ren σ)
  | .omega s => .omega (s.ren σ)
private lemma pureOmega_ren_eval {a b : ℕ} {M : Type} [Monoid M] [Finite M] (σ : Fin a → Fin b) (f :
  Fin b → M) : ∀ t : POmTm a, (t.ren σ).eval f = t.eval (f ∘ σ)
  | .one | .var _ => rfl
  | .mul s t => congrArg₂ (· * ·) (pureOmega_ren_eval σ f s) (pureOmega_ren_eval σ f t)
  | .omega s => congrArg (omegaPow 0) (pureOmega_ren_eval σ f s)
private def aperiodicPureOmega : POmId := ⟨1, .mul (.omega (.var 0)) (.var 0), .omega (.var 0)⟩
private lemma hApOm_iff (M : Type) [Monoid M] [Finite M] : aperiodicPureOmega.Holds M ↔ (perId
  1).Holds M := by
  rw [hPI]; refine ⟨fun h x => ?_, fun h a => ?_⟩
  · have h0 : omegaPow 0 x * x ^ 1 = omegaPow 0 x := by rw [pow_one]; exact h (fun _ => x)
    rwa [opK 0 1 x, zero_add, Nat.cast_one] at h0
  · have h0 := h (a ⟨0, Nat.one_pos⟩)
    rw [← Nat.cast_one, ← zero_add ((1 : ℕ) : ZHat), ← opK 0 1, pow_one] at h0; exact h0
private lemma isAperiodic_iff_period_one (M : Type) [Monoid M] [Finite M] : IsAperiodicMonoid M ↔
  (perId 1).Holds M := by
  rw [hPI]; refine ⟨fun h x => ?_, fun h x => ?_⟩
  · rcases h x with ⟨k, hk⟩
    have hper : ∀ r ≥ max k 1, x ^ (r + 1) = x ^ r := fun r hr => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left k 1) hr)
      rw [show k + d + 1 = (k + 1) + d by omega, pow_add x (k + 1) d, ← hk, ← pow_add]
    rw [← Nat.cast_one, ← zero_add ((1 : ℕ) : ZHat), ← opK 0 1, pow_one, opP 0 x
      Nat.one_pos hper (le_refl _) (Nat.modEq_one), ← pow_succ, hper _ (le_refl _)]
  · rcases ProfiniteExp.ex_pow (.inf 0) x with ⟨k, hk, heq⟩
    refine ⟨k, ?_⟩; dsimp only [ProfiniteExp.eval] at heq
    rw [pow_succ, ← heq, show omegaPow 0 x * x = omegaPow 0 x * x ^ 1 by rw [pow_one], opK 0 1
        x, zero_add, Nat.cast_one, h x]
private def OmegaTerm.pow {n : ℕ} (t : OmTm n) : ℕ → OmTm n
  | 0 => .one
  | k + 1 => .mul (t.pow k) t
private lemma omegaTerm_pow_eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) (t : OmTm
  n) : ∀ k : ℕ, (t.pow k).eval a = t.eval a ^ k
  | 0 => (pow_zero _).symm
  | k + 1 => by simp only [OmegaTerm.pow, OmegaTerm.eval, omegaTerm_pow_eval a t k, pow_succ]
private def OmegaTerm.omegaZ {n : ℕ} (i : Fin n) : ℤ → OmTm n
  | .ofNat k => .mul (.omega (.var i)) ((OmegaTerm.var i).pow k)
  | .negSucc k => (OmegaTerm.omegaInv (.var i)).pow (k + 1)
private lemma omT_ozE {n : ℕ} {M : Type} [Monoid M] [Finite M] (a : Fin n → M) (i : Fin n) (d : ℤ) :
  (OmegaTerm.omegaZ i d).eval a = omegaPow (d : ZHat) (a i) := by
  cases d with
  | ofNat k =>
    simp only [OmegaTerm.omegaZ, OmegaTerm.eval, omegaTerm_pow_eval, opK 0 k (a i), zero_add,
      Int.ofNat_eq_natCast, Int.cast_natCast]
  | negSucc k =>
    rw [OmegaTerm.omegaZ, omegaTerm_pow_eval]; dsimp only [OmegaTerm.eval]; induction k with
    | zero => rw [pow_one]; congr 1; exact ProfiniteInt.ext (funext fun d => funext fun hd => by
        simp [rzn, rz1])
    | succ k ih =>
      rw [pow_succ, ih, opM]
      exact congrArg (omegaPow · (a i)) (by
        rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_add]
        exact congrArg Int.cast (by omega : Int.negSucc k + (-1 : ℤ) = Int.negSucc (k + 1)))
private def OmegaTerm.ren {a b : ℕ} (σ : Fin a → Fin b) : OmTm a → OmTm b
  | .one => .one
  | .var i => .var (σ i)
  | .mul s t => .mul (s.ren σ) (t.ren σ)
  | .omega s => .omega (s.ren σ)
  | .omegaInv s => .omegaInv (s.ren σ)
private lemma omT_ren {a b : ℕ} {M : Type} [Monoid M] [Finite M] (σ : Fin a → Fin b) (f : Fin b → M)
  : ∀ t : OmTm a, (t.ren σ).eval f = t.eval (f ∘ σ)
  | .one | .var _ => rfl
  | .mul s t => congrArg₂ (· * ·) (omT_ren σ f s) (omT_ren σ f t)
  | .omega s => congrArg (omegaPow 0) (omT_ren σ f s)
  | .omegaInv s => congrArg (omegaPow (-1)) (omT_ren σ f s)
private def OmegaTerm.purify {n : ℕ} : OmTm n → POmTm n
  | .one => .one
  | .var i => .var i
  | .mul s t => .mul s.purify t.purify
  | .omega s => .omega s.purify
  | .omegaInv s => .omega s.purify
private lemma purify_eval {n : ℕ} {M : Type} [Monoid M] [Finite M] (hap : (perId 1).Holds M) (a :
  Fin n → M) : ∀ t : OmTm n, t.purify.eval a = t.eval a
  | .one | .var _ => rfl
  | .mul s t => congrArg₂ (· * ·) (purify_eval hap a s) (purify_eval hap a t)
  | .omega s => congrArg (omegaPow 0) (purify_eval hap a s)
  | .omegaInv s => by
    dsimp only [OmegaTerm.purify, PureOmegaTerm.eval, OmegaTerm.eval]; rw [purify_eval hap a s]
    have h1 := (hPI 1 M).mp hap (s.eval a)
    calc omegaPow 0 (s.eval a)
        = omegaPow 1 (s.eval a) * omegaPow (-1) (s.eval a) := by rw [opM, add_neg_cancel]
      _ = omegaPow (-1) (s.eval a) := by rw [h1, opM, zero_add]
private def omegaType1Term : ∀ es : List OmegaZExp, OmTm (es.length - 1 + 1)
  | [] => .one
  | [e] => match e with | .fin m => (OmegaTerm.var 0).pow m | .inf d => .omegaZ 0 d
  | e :: e₂ :: es =>
    let hd := match e with | .fin m => (OmegaTerm.var 0).pow m | .inf d => .omegaZ 0 d
    let σ : Fin ((e₂ :: es).length - 1 + 1) → Fin ((e :: e₂ :: es).length - 1 + 1) :=
      fun j => if hj : j.1 = 0 then 0 else ⟨j.1 + 1, by simp at hj ⊢; omega⟩
    .mul hd (.mul (.var ⟨1, by simp⟩) ((omegaType1Term (e₂ :: es)).ren σ))
private def Type1OmegaZCode.toOmega (c : T1Cd) : OmId := ⟨c.lhs.length - 1 + 1, omegaType1Term
  c.lhs, (omegaType1Term c.rhs).ren (Fin.cast (by rw [c.len_eq]))⟩
private def Type1OmegaZCode.toPureOmega (c : T1Cd) : POmId := ⟨c.toOmega.arity,
  c.toOmega.lhs.purify, c.toOmega.rhs.purify⟩
private lemma t1O (c : T1Cd) (M : Type) [Monoid M] [Finite M] : c.toOmega.Holds M ↔
  c.toPseudoidentity.Holds M := by
  have hexp : ∀ {k : ℕ} (i : Fin k) (e : OmegaZExp) (f : Fin k → M),
      (match e with | .fin m => (OmegaTerm.var i).pow m | .inf d => OmegaTerm.omegaZ i d).eval f =
        e.toProf.eval (f i) := fun i e f => by
    cases e <;> simp only [omegaTerm_pow_eval, omT_ozE, OmegaTerm.eval, OmegaZExp.toProf,
      ProfiniteExp.eval]
  have hch : ∀ (es : List OmegaZExp) (f : Fin (es.length - 1 + 1) → M), (omegaType1Term es).eval f =
    evalType1Word (f 0) (es.map OmegaZExp.toProf)
        (fun j => f ⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩) := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      cases es with
      | nil => intro f; exact hexp 0 e f
      | cons e₂ es =>
        intro f; refine (congrArg₂ (· * ·) (hexp 0 e f) (congrArg (f ⟨1, by simp⟩ * ·)
          ((omT_ren _ f _).trans (ih _)))).trans ?_
        dsimp only [List.map, evalType1Word]
        refine congrArg _ (congrArg _ (e1C _ rfl fun j => congrArg f ?_))
        dsimp only [Function.comp]; rw [dif_neg (Nat.succ_ne_zero _)]; rfl
  rw [Type1OmegaZCode.h_iff]; refine ⟨fun h => ⟨by simp [c.len_eq], fun x hs => ?_⟩, fun h f => ?_⟩
  · let f : Fin (c.lhs.length - 1 + 1) → M := Fin.cases x (fun j => hs (j.cast (by simp)))
    have hf := h f; dsimp only [Type1OmegaZCode.toOmega] at hf; rw [omT_ren, hch, hch] at hf
    exact (e1C x rfl (g := hs) (fun _ => rfl)).trans (hf.trans (e1C x rfl (h := fun j =>
      hs (j.cast (by simp [c.len_eq]))) (fun _ => rfl)))
  · dsimp only [Type1OmegaZCode.toOmega] at f ⊢; rw [omT_ren, hch, hch]
    exact (h.2 (f 0) fun j => f ⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩).trans
      (e1C (f 0) rfl fun _ => rfl)
private lemma t1_pOmH (c : T1Cd) {M : Type} [Monoid M] [Finite M] (hap : (perId 1).Holds M) :
  c.toPureOmega.Holds M ↔ c.toPseudoidentity.Holds M := (forall_congr' fun a => by
    exact Iff.of_eq (congrArg₂ Eq (purify_eval hap a c.toOmega.lhs) (purify_eval hap a
      c.toOmega.rhs))).trans
    (t1O c M)
private def pureWithTopTerm {n : ℕ} (i : Fin n) : WithTop ℕ → POmTm n
  | ⊤ => .omega (.var i)
  | (m : ℕ) => (PureOmegaTerm.var i).pow m
private def pureType2Tail : ∀ rs : List (WithTop ℕ × WithTop ℕ), POmTm (rs.length + 2)
  | [] => .one
  | p :: rs =>
    let σ : Fin (rs.length + 2) → Fin ((p :: rs).length + 2) := fun j =>
      if _ : j.1 < 2 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by have := j.2; simp at this ⊢⟩
    .mul (.var ⟨2, by simp⟩) (.mul (pureWithTopTerm ⟨0, by simp⟩ p.1)
      (.mul (pureWithTopTerm ⟨1, by simp⟩ p.2) ((pureType2Tail rs).ren σ)))
private def Type2OmegaCode.toPureOmega (c : T2Cd) : POmId :=
  let x0 := pureWithTopTerm (n := c.rest.length + 2) ⟨0, by omega⟩ c.e0
  let y0 := pureWithTopTerm (n := c.rest.length + 2) ⟨1, by omega⟩ c.f0
  ⟨c.rest.length + 2, .mul (.mul x0 y0) (pureType2Tail c.rest), .mul (.mul y0 x0) (pureType2Tail
    c.rest)⟩
private lemma t2_pOmH (c : T2Cd) (M : Type) [Monoid M] [Finite M] : c.toPureOmega.Holds M ↔
  c.toPseudoidentity.Holds M := by
  have hexp : ∀ {k : ℕ} (i : Fin k) (e : WithTop ℕ) (f : Fin k → M), (pureWithTopTerm i e).eval f =
    (withTopToProf e).eval (f i) := fun i e f => by
    cases e with
    | top => rfl
    | coe m => exact pureOmega_pow_eval f (PureOmegaTerm.var i) m
  have htl : ∀ (rs : List (WithTop ℕ × WithTop ℕ)) (f : Fin (rs.length + 2) → M),
      (pureType2Tail rs).eval f = evalType2Tail (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
        (rs.map fun p => (withTopToProf p.1, withTopToProf p.2))
        (fun j => f ⟨j.1 + 2, by have := j.2; simp at this; omega⟩) := by
    intro rs; induction rs with
    | nil => intro _; rfl
    | cons p rs ih =>
      intro f; simp only [pureType2Tail, PureOmegaTerm.eval, hexp, pureOmega_ren_eval, ih,
        evalType2Tail_map_cons]
      refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (e2C _ _ _ fun
        j => congrArg f ?_)))
      dsimp only [Function.comp]; rw [dif_neg (by omega)]; exact Fin.ext rfl
  rw [Type2OmegaCode.h_iff]; refine ⟨fun h x y hs => ?_, fun h f => ?_⟩
  · let f : Fin (c.rest.length + 2) → M := fun i =>
      if h0 : i.1 = 0 then x else if h1 : i.1 = 1 then y else hs ⟨i.1 - 2, by simp; omega⟩
    have hf := h f; dsimp only [Type2OmegaCode.toPureOmega] at hf
    simp only [PureOmegaTerm.eval, hexp, htl] at hf; simpa [f] using hf
  · dsimp only [Type2OmegaCode.toPureOmega] at f ⊢
    simp only [PureOmegaTerm.eval, hexp, htl]; exact h (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) _

/-- Every aperiodic subpseudovariety `W ≤ V_fin ∩ Ap` has a finite basis of pure `ω`-identities
in the signature `{1, *, (·)^ω}`. -/
theorem aperiodic_subpseudovariety_isPureOmegaFinitelyBased (W : MonoidPseudovariety) (hW : W.IsSub
  leeAperiodicPseudovariety) : W.IsPureOmegaFinitelyBased := by
  classical
  have hWap : W.Satisfies (perId 1) := fun M _ _ hWM =>
    (isAperiodic_iff_period_one M).mp (hW M hWM).2
  have hper : ∀ (γ : ZHat) (M : Type) [Monoid M] [Finite M], (perId 1).Holds M → (perId γ).Holds M
    := fun γ M _ _ h1 => by
    rw [hPI] at h1 ⊢; intro x; have h0 := (op0 1 x).mp (h1 x)
    let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
    have hd1 : elemPeriod x = 1 := Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 _).mp (by
      rw [rz1] at h0; simpa using h0))
    have hss : Subsingleton (ZMod (elemPeriod x)) := hd1 ▸ inferInstance
    exact (op0 γ x).mpr (@Subsingleton.elim _ hss _ _)
  rcases explicit_subpseudovariety_basis W (fun M _ _ h => (hW M h).1) with
    ⟨γ₀, optM, _, _, _, hiff⟩ | ⟨γ₀, γ₁, B₁, B₂, _, _, _, _, hiff⟩
  · cases optM with
    | none =>
      refine ⟨{.ofMonoid comId, aperiodicPureOmega}, fun M _ _ => ?_⟩
      simp only [hiff M, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        pMH, hApOm_iff, reduceCtorEq, false_implies, implies_true, and_true]
      exact ⟨fun ⟨hc, h0⟩ => ⟨hc, hWap M ((hiff M).mpr ⟨hc, h0, fun _ h => by cases h⟩)⟩,
        fun ⟨hc, h1⟩ => ⟨hc, hper γ₀ M h1⟩⟩
    | some m =>
      refine ⟨{(idxCd m).toPureOmega, .ofMonoid comId, aperiodicPureOmega}, fun M _ _ => ?_⟩
      simp only [hiff M, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        pMH, hApOm_iff, Option.some.injEq, forall_eq']
      exact ⟨fun ⟨hc, h0, hm⟩ =>
          have h1 := hWap M ((hiff M).mpr ⟨hc, h0, fun _ e => by cases e; exact hm⟩)
          ⟨(t1_pOmH _ h1).mpr hm, hc, h1⟩,
        fun ⟨hm, hc, h1⟩ => ⟨hc, hper γ₀ M h1, (t1_pOmH _ h1).mp hm⟩⟩
  · let B₀ : Finset POmId :=
      ({.ofMonoid stId1, .ofMonoid stId2, aperiodicPureOmega} ∪ B₁.image
        Type1OmegaZCode.toPureOmega) ∪ B₂.image Type2OmegaCode.toPureOmega
    refine ⟨B₀, fun M _ _ => ⟨fun hWM p hp => ?_, fun hall => ?_⟩⟩
    · have h1 := hWap M hWM; rcases (hiff M).mp hWM with ⟨hs1, hs2, _, _, hb1, hb2⟩
      simp only [B₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image] at hp
      rcases hp with ((rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
      · exact (pMH _ M).mpr hs1
      · exact (pMH _ M).mpr hs2
      · exact (hApOm_iff M).mpr h1
      · exact (t1_pOmH c h1).mpr (hb1 c hc)
      · exact (t2_pOmH c M).mpr (hb2 c hc)
    · have h1 := (hApOm_iff M).mp (hall _ (by simp [B₀]))
      exact (hiff M).mpr ⟨(pMH _ M).mp (hall _ (by simp [B₀])), (pMH _ M).mp (hall _ (by
        simp [B₀])), hper γ₀ M h1, per_cen (hper γ₁ M h1), fun c hc => (t1_pOmH c h1).mp (hall _ (by
           simp only [B₀, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨c, hc, rfl⟩))),
         fun c hc => (t2_pOmH c M).mp (hall _ (by
           simp only [B₀, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨c, hc, rfl⟩))⟩
private def periodOmega (d : ℕ) : OmId := ⟨1, .omegaZ 0 (d : ℤ), .omega (.var 0)⟩
private def centralOmega (d : ℕ) : OmId := ⟨2, .mul (.omegaZ 0 (d : ℤ)) (.mul (.var 1) (.omega (.var
  0))), .mul (.omega (.var 0)) (.mul (.var 1) (.omegaZ 0 (d : ℤ)))⟩
private lemma pPH (d : ℕ) (M : Type) [Monoid M] [Finite M] : (periodOmega d).Holds M ↔
  (perId (d : ZHat)).Holds M := by
  rw [hPI]; refine ⟨fun h x => ?_, fun h a => ?_⟩
  · have h0 := h (fun _ => x); dsimp only [periodOmega, OmegaTerm.eval] at h0
    rwa [omT_ozE, Int.cast_natCast] at h0
  · dsimp only [periodOmega] at a ⊢; dsimp only [OmegaTerm.eval]
    rw [omT_ozE, Int.cast_natCast]; exact h (a 0)
private lemma centralOmega_holds (d : ℕ) (M : Type) [Monoid M] [Finite M] : (centralOmega d).Holds M
  ↔ (cenId (d : ZHat)).Holds M := by
  rw [hCI]; refine ⟨fun h x y => ?_, fun h a => ?_⟩
  · have h0 := h (fun i => if i.1 = 0 then x else y)
    dsimp only [centralOmega, OmegaTerm.eval] at h0
    simpa only [omT_ozE, Int.cast_natCast, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] using
      h0
  · dsimp only [centralOmega] at a ⊢; simpa only [OmegaTerm.eval, omT_ozE, Int.cast_natCast] using h
      (a 0) (a 1)
private lemma dvd_fGcd {α : Type*} (S : Finset α) (f : α → ℕ) (m : ℕ) : m ∣ S.fold Nat.gcd 0 f ↔ ∀ x
  ∈ S, m ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.fold_insert ha, Nat.dvd_gcd_iff, ih]
private lemma omegaTerm_cycGrp {n : ℕ} : ∀ t : OmTm n, ∃ c : Fin n → ℤ, ∀ (m : ℕ) [NeZero m] (a :
  Fin n → CG m), (t.eval a).val = ∑ i, (c i : ZMod m) * (a i).val
  | .one => ⟨0, fun _ _ _ => by simp; rfl⟩
  | .var i => ⟨fun j => if j = i then 1 else 0, fun _ _ a => by simp [OmegaTerm.eval]⟩
  | .mul s t =>
    let ⟨cs, hs⟩ := omegaTerm_cycGrp s; let ⟨ct, ht⟩ := omegaTerm_cycGrp t
    ⟨cs + ct, fun m _ a => by
      change (s.eval a).val + (t.eval a).val = _
      simp [hs m a, ht m a, add_mul, Finset.sum_add_distrib]⟩
  | .omega s => ⟨0, fun m _ a => by
      have hm := NeZero.pos m
      have hper : ∀ r ≥ 1, s.eval a ^ (r + m) = s.eval a ^ r := fun r _ =>
        by suffices (s.eval a ^ (r + m)).val = (s.eval a ^ r).val from match s.eval a ^ (r + m),
            s.eval a ^ r, this with | ⟨_⟩, ⟨_⟩, rfl => rfl; rw [cyP m (s.eval a) (r + m),
            cyP m (s.eval a) r]; simp [Nat.cast_add]
      have he := opP 0 (s.eval a) hm hper hm (by change m % m = (0 : ZMod m).val % m; simp
        [ZMod.val_zero])
      change (omegaPow 0 (s.eval a)).val = _; rw [he, cyP]; simp⟩
  | .omegaInv s =>
    let ⟨cs, hs⟩ := omegaTerm_cycGrp s
    ⟨-cs, fun m _ a => by
      have hm := NeZero.pos m; have h1 : (omegaPow 1 (s.eval a)).val = (s.eval a).val := by
        have hper : ∀ r ≥ 1, s.eval a ^ (r + m) = s.eval a ^ r := fun r _ =>
          by suffices (s.eval a ^ (r + m)).val = (s.eval a ^ r).val from match s.eval a ^ (r + m),
              s.eval a ^ r, this with | ⟨_⟩, ⟨_⟩, rfl => rfl; rw [cyP m (s.eval a) (r + m),
              cyP m (s.eval a) r]; simp [Nat.cast_add]
        rw [opP 1 (s.eval a) hm hper (by omega : 1 ≤ m + 1) (by
              change (m + 1) % m = ((1 : ZHat).res m hm).val % m
              rw [Nat.add_mod_left]; change 1 % m = (1 : ZMod m).val % m
              rw [ZMod.val_one_eq_one_mod, Nat.mod_mod]), cyP]; simp
      have h0 : (omegaPow 0 (s.eval a)).val = 0 := by
        have h := congrArg CG.val (oId (s.eval a))
        have h' : (omegaPow 0 (s.eval a)).val + (omegaPow 0 (s.eval a)).val = (omegaPow 0 (s.eval
            a)).val := h
        exact add_eq_right.mp h'
      have hsum : (omegaPow (-1) (s.eval a)).val + (s.eval a).val = 0 := by
        rw [← h1, ← h0]; exact congrArg CG.val ((opM (-1) 1 (s.eval a)).trans (by rw
          [neg_add_cancel]))
      change (omegaPow (-1) (s.eval a)).val = _
      rw [eq_neg_of_add_eq_zero_left hsum, hs m a, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp⟩
private inductive CMR (m : ℕ) : Type
  | one : CMR m
  | grp : ZMod m → CMR m
  | mid : ZMod m → CMR m
  | zero : CMR m
private instance (m : ℕ) [NeZero m] : Finite (CMR m) := Finite.of_surjective
    (fun s : Bool × (Unit ⊕ ZMod m) => match s with
      | (false, .inl ()) => .one | (false, .inr a) => .grp a
      | (true, .inr a) => .mid a | (true, .inl ()) => .zero)
    (fun x => match x with
      | .one => ⟨(false, .inl ()), rfl⟩ | .grp a => ⟨(false, .inr a), rfl⟩
      | .mid a => ⟨(true, .inr a), rfl⟩ | .zero => ⟨(true, .inl ()), rfl⟩)
private def cMl {m : ℕ} : CMR m → CMR m → CMR m
  | .one, y => y
  | x, .one => x
  | .grp a, .grp b => .grp (a + b)
  | .grp a, .mid s => .mid (a + s)
  | .mid s, .grp _ => .mid s
  | _, _ => .zero
private instance (m : ℕ) : Monoid (CMR m) where
  one := .one
  mul := cMl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> first | rfl | exact congrArg _ (add_assoc _ _ _)
private def cGr {m : ℕ} : CMR m → ℕ
  | .one | .grp _ => 0
  | .mid _ => 1
  | .zero => 2
private lemma cgM {m : ℕ} (x y : CMR m) :
    cGr (x * y) = min 2 (cGr x + cGr y) := by cases x <;> cases y <;> rfl
private lemma cenR_st (m : ℕ) : SatSt (CMR m) := by
  refine ⟨fun x h y t => ?_, fun x h y t => ?_⟩ <;>
    cases x <;> cases y <;> cases h <;> cases t <;>
    first | rfl | (dsimp only [HMul.hMul, Mul.mul, cMl]; congr 1; abel)
private lemma cPw {m : ℕ} (x : CMR m) : ∀ k : ℕ, 1 ≤ k →
    x ^ k = match x with
      | .one => .one | .grp a => .grp ((k : ZMod m) * a)
      | .mid s => if k = 1 then .mid s else .zero | .zero => .zero
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | 1, _ => by cases x <;> simp
  | k + 2, _ => by
    rw [pow_succ, cPw x (k + 1) (by omega)]; cases x with
    | one | zero => rfl
    | grp _ => change cMl (.grp _) (.grp _) = _; simp [cMl, Nat.cast_succ, add_mul, one_mul]
    | mid _ => dsimp only; split_ifs with h1 h2 <;> first | omega | rfl
private lemma cOP {m : ℕ} (hm : 0 < m) [NeZero m] (α : ZHat)
    (x : CMR m) : omegaPow α x = match x with
      | .one => .one | .grp a => .grp (α.res m hm * a) | .mid _ | .zero => .zero := by
  cases x with
  | one => exact op1 α
  | grp a =>
    have hper : ∀ r ≥ 1, (CMR.grp a) ^ (r + m) = (CMR.grp a) ^ r := fun r hr => by
      rw [cPw _ _ (by omega), cPw _ _ hr]; simp [Nat.cast_add]
    dsimp only; rw [opP α (CMR.grp a) hm hper (by omega : 1 ≤ m + (α.res m hm).val) (by
      change (m + _) % m = _; rw [Nat.add_mod_left]), cPw _ _ (by omega)]
    simp [Nat.cast_add]
  | mid s =>
    rcases ProfiniteExp.ex_pow (.inf α) (CMR.mid s) with ⟨k, hk, heq⟩
    exact heq.trans (by rw [cPw _ k (by omega)]; dsimp; rw [if_neg (by omega)])
  | zero =>
    rcases ProfiniteExp.ex_pow (.inf α) (CMR.zero : CMR m) with ⟨k, hk, heq⟩
    exact heq.trans (cPw _ k (by omega))
private lemma cenR_cen {m : ℕ} (hm : 0 < m) [NeZero m] (γ : ZHat) : (cenId γ).Holds (CMR m) ↔
  γ.res m hm = 0 := by
  rw [hCI]; refine ⟨fun h => ?_, fun h0 x y => ?_⟩
  · have h1 := h (.grp 1) (.mid 0); simp only [cOP hm, rz0, mul_one] at h1
    simpa using CMR.mid.inj h1
  · cases x <;> cases y <;> simp only [cOP hm, h0, rz0, zero_mul]
private inductive CenSh (n : ℕ) : Type
  | one : CenSh n
  | grp : (Fin n → ℤ) → CenSh n
  | mid : Fin n → (Fin n → ℤ) → CenSh n
  | zero : CenSh n
private def cenShapeMul {n : ℕ} : CenSh n → CenSh n → CenSh n
  | .one, y => y | x, .one => x
  | .grp a, .grp b => .grp (a + b)
  | .grp a, .mid k b => .mid k (a + b)
  | .mid k a, .grp _ => .mid k a
  | _, _ => .zero
private def cSh {n : ℕ} (τ : Fin n → Fin 4) : OmTm n → CenSh n
  | .one => .one
  | .var i => if τ i = 0 then .one else if τ i = 1 then .grp (fun j => if j = i then 1 else 0)
      else if τ i = 2 then .mid i 0 else .zero
  | .mul s t => cenShapeMul (cSh τ s) (cSh τ t)
  | .omega s => match cSh τ s with
      | .one => .one | .grp _ => .grp 0 | .mid _ _ | .zero => .zero
  | .omegaInv s => match cSh τ s with
      | .one => .one | .grp a => .grp (-a) | .mid _ _ | .zero => .zero
private def CenSh.realize {n m : ℕ} (v : Fin n → ZMod m) : CenSh n → CMR m
  | .one => .one
  | .grp c => .grp (∑ i, (c i : ZMod m) * v i)
  | .mid k c => .mid (v k + ∑ i, (c i : ZMod m) * v i)
  | .zero => .zero
private lemma cenSh_sp {n m : ℕ} (hm : 0 < m) [NeZero m] (τ : Fin n → Fin 4) (v : Fin n → ZMod m) (t
  : OmTm n) : t.eval (fun i => if τ i = 0 then .one else if τ i = 1 then .grp (v i) else if τ i = 2
  then .mid (v i) else .zero) = (cSh τ t).realize v := by
  induction t with
  | one => rfl
  | var i => dsimp only [OmegaTerm.eval, cSh]; split_ifs <;> simp [CenSh.realize]
  | mul s u ihs ihu =>
    simp only [OmegaTerm.eval, ihs, ihu, cSh]
    cases cSh τ s <;> cases cSh τ u <;> first | rfl |
      (have hsm : ∀ a b : Fin n → ℤ, (∑ i, (a i : ZMod m) * v i) + ∑ i, (b i : ZMod m) * v i = ∑ i,
        (((a + b) i : ℤ) : ZMod m) * v i := fun a b => by
         rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
       first
       | exact congrArg CMR.grp (hsm _ _)
       | exact congrArg CMR.mid ((add_assoc _ _ _).trans (congrArg (_ + ·) (hsm _ _)))
       | exact congrArg CMR.mid ((add_left_comm _ _ _).trans (congrArg (_ + ·) (hsm _ _))))
  | omega s ihs =>
    simp only [OmegaTerm.eval, ihs, cSh]
    cases cSh τ s <;> simp [CenSh.realize, cOP hm, rz0]
  | omegaInv s ihs =>
    simp only [OmegaTerm.eval, ihs, cSh]
    cases cSh τ s <;> simp [CenSh.realize, cOP hm, rzn,
      rz1, Finset.sum_neg_distrib]
private lemma omId_dvd (p : OmId)
    (h1 : let _ : NeZero 1 := ⟨one_ne_zero⟩; p.Holds (CMR 1)) :
    ∃ d : ℕ, ∀ m (_ : 0 < m) [NeZero m], p.Holds (CMR m) ↔ m ∣ d := by
  classical
  have hlin : ∀ (m : ℕ) [NeZero m] (c₁ c₂ : Fin p.arity → ℤ), (∀ v : Fin p.arity → ZMod m, ∑ i, (c₁
    i : ZMod m) * v i = ∑ i, (c₂ i : ZMod m) * v i) ↔ m ∣ Finset.univ.fold Nat.gcd 0 (fun i => (c₁ i
    - c₂ i).natAbs) := fun m _ c₁ c₂ => by
    have hz : ∀ z : ℤ, (z : ZMod m) = 0 ↔ m ∣ z.natAbs := fun z => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    rw [dvd_fGcd]; refine ⟨fun h i _ => ?_, fun h v => Finset.sum_congr rfl fun i _ => ?_⟩
    · have hi : (c₁ i : ZMod m) = c₂ i := by
        simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          using h (fun j => if j = i then 1 else 0)
      exact (hz _).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hi)
    · have hi : (c₁ i : ZMod m) = (c₂ i : ZMod m) := sub_eq_zero.mp (by
        rw [← Int.cast_sub]; exact (hz (c₁ i - c₂ i)).mpr (h i (Finset.mem_univ i)))
      rw [hi]
  have hmid_ok : ∀ (τ : Fin p.arity → Fin 4) (u : OmTm p.arity) (k : Fin p.arity) (c : Fin p.arity →
    ℤ), cSh τ u = .mid k c → τ k = 2 ∧ ∀ j, τ j = 2 → c j = 0 := by
    have hgrp : ∀ (τ : Fin p.arity → Fin 4) (w : OmTm p.arity) (c : Fin p.arity → ℤ), cSh τ w =
      .grp c → ∀ j, τ j = 2 → c j = 0 := by
      intro τ w; induction w with
      | one => intro _ h; cases h
      | var i =>
        intro c h j hj; dsimp only [cSh] at h; split_ifs at h with h0 h1; cases h
        exact if_neg fun e => by rw [e, h1] at hj; cases hj
      | mul w₁ w₂ i1 i2 =>
        intro c h j hj; dsimp only [cSh] at h
        cases hw1 : cSh τ w₁ <;> cases hw2 : cSh τ w₂ <;>
          rw [hw1, hw2] at h <;> cases h
        · exact i2 _ hw2 j hj
        · exact i1 _ hw1 j hj
        · simp [i1 _ hw1 j hj, i2 _ hw2 j hj]
      | omega w₁ =>
        intro c h _ _; dsimp only [cSh] at h
        cases hw : cSh τ w₁ <;> rw [hw] at h <;> cases h; rfl
      | omegaInv w₁ i1 =>
        intro c h j hj; dsimp only [cSh] at h
        cases hw : cSh τ w₁ <;> rw [hw] at h <;> cases h; simp [i1 _ hw j hj]
    intro τ u; induction u with
    | one => intro _ _ h; cases h
    | var i =>
      intro k c h; dsimp only [cSh] at h; split_ifs at h; cases h
      exact ⟨by assumption, fun _ _ => rfl⟩
    | mul u₁ u₂ i1 i2 =>
      intro k c h; dsimp only [cSh] at h
      cases hu1 : cSh τ u₁ <;> cases hu2 : cSh τ u₂ <;>
        rw [hu1, hu2] at h <;> cases h
      · exact i2 _ _ hu2
      · exact ⟨(i2 _ _ hu2).1, fun j hj => by simp [hgrp τ u₁ _ hu1 j hj, (i2 _ _ hu2).2 j hj]⟩
      · exact i1 _ _ hu1
      · exact i1 _ _ hu1
    | omega u₁ | omegaInv u₁ =>
      intro _ _ h; dsimp only [cSh] at h; cases hu : cSh τ u₁ <;> rw [hu] at h <;> cases h
  let shMod : (Fin p.arity → Fin 4) → ℕ := fun τ =>
    match cSh τ p.lhs, cSh τ p.rhs with
    | .grp c₁, .grp c₂ => Finset.univ.fold Nat.gcd 0 (fun i => (c₁ i - c₂ i).natAbs)
    | .mid k₁ c₁, .mid k₂ c₂ =>
      if k₁ = k₂ then Finset.univ.fold Nat.gcd 0 (fun i => (c₁ i - c₂ i).natAbs) else 1
    | _, _ => 0
  have hτ : ∀ (τ : Fin p.arity → Fin 4) (m : ℕ) (hm : 0 < m) [NeZero m], (∀ v : Fin p.arity → ZMod
    m, (cSh τ p.lhs).realize v = (cSh τ p.rhs).realize v) ↔ m ∣ shMod τ := by
    intro τ m hm _
    have h1τ : let _ : NeZero 1 := ⟨one_ne_zero⟩
        (cSh τ p.lhs).realize (0 : Fin p.arity → ZMod 1) =
        (cSh τ p.rhs).realize 0 := by
      let _ : NeZero 1 := ⟨one_ne_zero⟩
      rw [← cenSh_sp Nat.one_pos τ 0 p.lhs, ← cenSh_sp Nat.one_pos τ 0 p.rhs]; exact h1 _
    dsimp only [shMod]
    cases hl : cSh τ p.lhs <;> cases hr : cSh τ p.rhs <;>
      rw [hl, hr] at h1τ <;> dsimp only [CenSh.realize] at h1τ ⊢
    · exact ⟨fun _ => dvd_zero m, fun _ _ => rfl⟩
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · exact (forall_congr' fun _ => Iff.of_eq (CMR.grp.injEq _ _)).trans (hlin m _ _)
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · rename_i k₁ c₁ k₂ c₂; by_cases hk : k₁ = k₂
      · subst hk; rw [if_pos rfl]
        exact (forall_congr' fun _ => (Iff.of_eq (CMR.mid.injEq _ _)).trans (add_right_inj
            _)).trans (hlin m _ _)
      · rw [if_neg hk]; refine ⟨fun h => ?_, fun hm1 => ?_⟩
        · have h0 := h 0; have h1v := h (fun j => if j = k₁ then 1 else 0)
          clear h0; have h1v' := CMR.mid.inj h1v
          simp only [↓reduceIte, Ne.symm hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, (hmid_ok τ p.lhs k₁ c₁ hl).2 k₁ (hmid_ok τ p.lhs k₁ c₁ hl).1, (hmid_ok
            τ p.rhs k₂ c₂ hr).2 k₁ (hmid_ok τ p.lhs k₁ c₁ hl).1, Int.cast_zero, add_zero] at h1v'
          exact (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h1v')
        · have hss : Subsingleton (ZMod m) := (Nat.dvd_one.mp hm1) ▸ inferInstance
          exact fun _ => congrArg CMR.mid (@Subsingleton.elim _ hss _ _)
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · cases h1τ
    · exact ⟨fun _ => dvd_zero m, fun _ _ => rfl⟩
  refine ⟨Finset.univ.fold Nat.gcd 0 shMod, fun m hm _ => ?_⟩
  rw [dvd_fGcd]; refine ⟨fun hp τ _ => (hτ τ m hm).mp fun v => ?_, fun hall a => ?_⟩
  · rw [← cenSh_sp hm τ v p.lhs, ← cenSh_sp hm τ v p.rhs]; exact hp _
  · let τ : Fin p.arity → Fin 4 := fun i =>
      match a i with | .one => 0 | .grp _ => 1 | .mid _ => 2 | .zero => 3
    let v : Fin p.arity → ZMod m := fun i =>
      match a i with | .grp b | .mid b => b | _ => 0
    have ha : (fun i => if τ i = 0 then CMR.one else if τ i = 1 then .grp (v i) else if τ i = 2
      then .mid (v i) else .zero) = a := funext fun i => by
      rcases hi : a i with _ | b | b | _ <;> simp [τ, v, hi]
    rw [← ha, cenSh_sp hm τ v, cenSh_sp hm τ v]
    exact (hτ τ m hm).mpr (hall τ (Finset.mem_univ τ)) v
private lemma intG_pos {J : ZHat → Prop} {η : ZHat} (hiff : ∀ γ, J γ ↔ ∀ m (hm : 0 < m), η.res m hm
  = 0 → γ.res m hm = 0) {D : ℕ} (hD : 0 < D) (hJD : J (D : ZHat)) : ∃ d : ℕ, ∀ γ, J γ ↔ ∀ m (hm : 0
  < m), m ∣ d → γ.res m hm = 0 := by
  let r := (η.res D hD).val; let d := Nat.gcd D r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hD; have hηd : η.res d hd_pos = 0 := by
    let _ : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
    rw [← ZMod.natCast_zmod_val (η.res d hd_pos), ZMod.natCast_eq_zero_iff]
    exact (Nat.ModEq.dvd_iff (η.compat_val hd_pos hD (Nat.gcd_dvd_left D r)) dvd_rfl).mp
        (Nat.gcd_dvd_right D r)
  refine ⟨d, fun γ => (hiff γ).trans ⟨fun h m hm hmd => ?_, fun h m hm hηm => ?_⟩⟩
  · let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩; let _ : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
    rw [← γ.compat hm hd_pos hmd, h d hd_pos hηd, map_zero]
  · let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
    have hmD : m ∣ D := (ZMod.natCast_eq_zero_iff D m).mp ((hiff D).mp hJD m hm hηm)
    have hmr : m ∣ r := Nat.dvd_of_mod_eq_zero (by
      have hc := η.compat_val hm hD hmD; rwa [hηm, ZMod.val_zero] at hc)
    exact h m hm (Nat.dvd_gcd hmD hmr)
private lemma res_dvd_imp {d : ℕ} {γ : ZHat} (h : ∀ m (hm : 0 < m), m ∣ d → γ.res m hm = 0) (k : ℕ)
  (hk : 0 < k) : ((d : ZHat).res k hk) = 0 → γ.res k hk = 0 := fun hd => by
  let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
  exact h k hk ((ZMod.natCast_eq_zero_iff d k).mp hd)

/-- Unconditional characterization of `ω`-finitely based subpseudovarieties of `V_fin`. -/
theorem isOmegaFinitelyBased_iff (W : MonoidPseudovariety) (hW : W.IsSub leePseudovariety) :
  W.IsOmegaFinitelyBased ↔ W.HasIntGeneratedPeriod ∧ W.HasIntGeneratedCentral := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨B₀, hB₀⟩
    have hcyc_mod : ∀ p : OmId, ∃ d : ℕ, ∀ m [NeZero m], p.Holds (CG m) ↔ m ∣ d := by
      intro p; rcases omegaTerm_cycGrp p.lhs with ⟨c₁, h₁⟩; rcases omegaTerm_cycGrp p.rhs with ⟨c₂,
          h₂⟩
      refine ⟨Finset.univ.fold Nat.gcd 0 (fun i => (c₁ i - c₂ i).natAbs), fun m _ => ?_⟩
      have hz : ∀ z : ℤ, (z : ZMod m) = 0 ↔ m ∣ z.natAbs := fun z => by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      rw [dvd_fGcd]; refine ⟨fun h i _ => ?_, fun h a => congrArg CG.mk ?_⟩
      · have hi := congrArg CG.val (h (fun j => ⟨if j = i then 1 else 0⟩))
        simp only [h₁, h₂, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hi
        exact (hz _).mp (by rw [Int.cast_sub, sub_eq_zero]; exact hi)
      · rw [h₁, h₂]; refine Finset.sum_congr rfl fun i _ => ?_
        have : (c₁ i : ZMod m) = c₂ i := sub_eq_zero.mp (by
          rw [← Int.cast_sub]; exact (hz (c₁ i - c₂ i)).mpr (h i (Finset.mem_univ i)))
        rw [this]
    choose cPer hcPer using hcyc_mod; let d₀ : ℕ := B₀.fold Nat.gcd 0 cPer
    have hcyc_mem : ∀ m [NeZero m], W.Mem (CG m) ↔ m ∣ d₀ := fun m _ => by
      rw [hB₀ (CG m), dvd_fGcd]; exact forall₂_congr fun p _ => hcPer p m
    have hper_int : W.HasIntGeneratedPeriod := ⟨d₀, fun γ => ⟨fun hγ m hm hmd => by
        let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
        have h := congrArg CG.val ((hPI γ _).mp (hγ _ ((hcyc_mem m).mpr hmd)) ⟨1⟩)
        simpa [cyc_omP m hm, rz0] using h,
      fun hall M _ _ hWM => (hPI γ M).mpr fun x => by
        let k := elemPeriod x; have hk := epP x; let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
        exact (op0 γ x).mpr (hall k hk ((hcyc_mem k).mp (cyM W hWM x)))⟩⟩
    refine ⟨hper_int, ?_⟩
    have hcen_one : W.Satisfies (cenId 1) → W.HasIntGeneratedCentral := fun hc1 =>
      ⟨1, fun γ => ⟨fun _ m hm h1 => by
          have hss : Subsingleton (ZMod m) := (Nat.dvd_one.mp h1) ▸ inferInstance
          exact @Subsingleton.elim _ hss _ _,
        fun _ M _ _ hWM => (hCI γ M).mpr fun x h => by
          let c := cenPer x h; let _ : NeZero c := ⟨Nat.ne_of_gt (cpP x h)⟩
          have h0 := (cCI x h 1).mp ((hCI 1 M).mp (hc1 M hWM) x h)
          have hc1' : c = 1 := Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 c).mp (by simpa
              [rz1] using h0))
          have hss : Subsingleton (ZMod c) := hc1' ▸ inferInstance
          exact (cCI x h γ).mpr (@Subsingleton.elim _ hss _ _)⟩⟩
    by_cases hcomm : W.Satisfies commIdentity.toPseudoidentity
    · exact hcen_one fun M _ _ hWM => (hCI 1 M).mpr fun x h => by
        have hc := (hC0 M).mp (hcomm M hWM)
        rw [← mul_assoc, hc (omegaPow 1 x) h, mul_assoc, ← mul_assoc (omegaPow 0 x), hc (omegaPow 0
          x) h, mul_assoc, opM, opM, add_comm]
    by_cases hgrp : W.Satisfies grpId
    · exact (hcomm fun M _ _ hWM => (hC0 M).mpr (cSG (hW M hWM) (hgrp M
      hWM))).elim
    by_cases hidx1 : W.Satisfies (idxCd 1).toPseudoidentity
    · refine hcen_one fun M _ _ hWM => (hCI 1 M).mpr fun x h => ?_
      have hMs := hW M hWM; have hi : ∀ z : M, z = omegaPow 1 z := fun z => by
        simpa using (hII 1 M).mp (hidx1 M hWM) z
      have h0l : ∀ z : M, z * omegaPow (-1) z = omegaPow 0 z := fun z => by
        conv_lhs => lhs; rw [hi z]
        rw [opM, add_neg_cancel]
      have h0r : ∀ z : M, omegaPow (-1) z * z = omegaPow 0 z := fun z => by
        conv_lhs => rhs; rw [hi z]
        rw [opM, neg_add_cancel]
      have h0ml : ∀ z : M, omegaPow 0 z * z = z := fun z => by
        conv_lhs => rhs; rw [hi z]
        rw [opM, zero_add, ← hi z]
      have h0mr : ∀ z : M, z * omegaPow 0 z = z := fun z => by
        conv_lhs => lhs; rw [hi z]
        rw [opM, add_zero, ← hi z]
      have h1 := hMs.1 x (omegaPow (-1) x) h (omegaPow (-1) h)
      have hl : x * omegaPow (-1) x * x * h * omegaPow (-1) h * h = x * h := by
        rw [h0l x, h0ml x, show x * h * omegaPow (-1) h * h = x * (h * (omegaPow (-1) h * h)) by
          simp [mul_assoc], h0r h, h0mr h]
      have hr : x * omegaPow (-1) x * h * x * omegaPow (-1) h * h = omegaPow 0 x * h * x := by
        rw [h0l x, show omegaPow 0 x * h * x * omegaPow (-1) h * h =
          (omegaPow 0 x * h) * (x * omegaPow 0 h) by simp [mul_assoc, h0r h]]
        have hsw := star_comm_ll_prof hMs (L := omegaPow 0 x * h) (1 : M) (tLR (fEx (E :=
          .inf 0) (by simp) x) (fac_self h)) (.inf 1) (.inf 0)
        simp only [ProfiniteExp.eval, ← hi x, mul_one] at hsw
        rw [hsw, ← mul_assoc (omegaPow 0 x * h), mul_assoc (omegaPow 0 x) h, h0mr h]
      rw [hl, hr] at h1
      rw [← hi x, show x * (h * omegaPow 0 x) = omegaPow 0 x * (x * h) * omegaPow 0 x by
        simp only [← mul_assoc, h0ml x], h1]
      simp only [← mul_assoc, oId]; simp only [mul_assoc, h0mr x]
    rcases ndB W hW hgrp hcomm hidx1 with
      ⟨γ₀, γ₁, B₁, B₂, hW₀, hW₁, hWB₁, hWB₂, hiff⟩
    rcases exists_principal_central W with ⟨η, hWη, hη_imp⟩
    have hcen_iff : ∀ γ, W.Satisfies (cenId γ) ↔ ∀ m (hm : 0 < m), η.res m hm = 0 → γ.res m hm = 0
      := fun γ =>
      ⟨fun hγ m hm hηm => by
        let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
        have hM : (cenId γ).Holds (CMR m) := hη_imp γ hγ (CMR m) ((cenR_cen hm η).mpr hηm)
        exact (cenR_cen hm γ).mp hM,
       fun hall M _ _ hWM => (hCI γ M).mpr fun x h =>
        (cCI x h γ).mpr (hall _ _ ((cCI x h η).mp ((hCI η M).mp (hWη M hWM) x h)))⟩
    by_cases hd₀_pos : 0 < d₀
    · refine intG_pos hcen_iff hd₀_pos fun N _ _ hWN =>
        per_cen ((hPI _ N).mpr fun x => ?_)
      let _ : NeZero (elemPeriod x) := ⟨Nat.ne_of_gt (epP x)⟩
      exact (op0 _ x).mpr ((ZMod.natCast_eq_zero_iff d₀ _).mpr ((hcyc_mem _).mp (cyM W hWN
        x)))
    have hd₀_zero : d₀ = 0 := by omega
    let zRho : OmegaZExp → ℤ := fun e => match e with | .fin k => k | .inf z => z
    let zSum : List OmegaZExp → ℤ := fun l => (l.map zRho).sum
    have hzSum : ∀ l : List OmegaZExp, rSm (l.map OmegaZExp.toProf) = (zSum l : ZHat) :=
      fun l => by induction l with
        | nil => simp [rSm, zSum]
        | cons e ls ih =>
          change e.toProf.rho + rSm (ls.map OmegaZExp.toProf) = _
          rw [ih]; cases e <;> simp [zSum, zRho, OmegaZExp.toProf, ProfiniteExp.rho]
    by_cases hexD : ∃ c ∈ B₁, ∃ t : ℕ, zSum (c.lhs.take t) ≠ zSum (c.rhs.take t)
    · rcases hexD with ⟨c, hc, t, hne⟩
      refine intG_pos hcen_iff (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) fun M _ _ hWM => (hCI
        _ M).mpr fun x h => ?_
      have h1 := (t1_perCen M ((Type1OmegaZCode.h_iff c M).mp (hWB₁ c hc M hWM))).2 t
      simp only [← List.map_take, hzSum, ← Int.cast_sub] at h1
      let k := cenPer x h; let _ : NeZero k := ⟨Nat.ne_of_gt (cpP x h)⟩
      have h0 := (cCI x h _).mp ((hCI _ M).mp h1 x h)
      rw [rzi, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.dvd_natAbs,
        Int.natCast_dvd_natCast] at h0
      exact (cCI x h _).mpr ((ZMod.natCast_eq_zero_iff _ k).mpr h0)
    have hγ₀ : γ₀ = 0 := ProfiniteInt.ext <| funext fun m => funext fun hm => by
      let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
      simpa [cyc_omP m hm, rz0] using congrArg CG.val ((hPI γ₀ _).mp (hW₀ _
        ((hcyc_mem m).mpr (hd₀_zero ▸ Nat.dvd_zero m))) ⟨1⟩)
    have hgr_ge2 : ∀ {m : ℕ} (hm : 0 < m) [NeZero m] (z : CMR m), 1 ≤ cGr z → ∀ es : List PExp,
      Tot2 es → 2 ≤ (es.map fun e => cGr (e.eval z)).sum := by
      intro m hm _ z hz es htot
      have hfin : ∀ k : ℕ, min 2 k ≤ cGr ((ProfiniteExp.fin k).eval z) := fun k => by
        rcases k with _ | k; · simp
        change min 2 (k + 1) ≤ cGr (z ^ (k + 1)); rw [cPw z _ (Nat.succ_pos k)]
        cases z <;> simp [cGr] at hz ⊢; split_ifs <;> dsimp [cGr] <;> omega
      rcases htot with ⟨e, he, α, rfl⟩ | hsum
      · have h2 : cGr ((ProfiniteExp.inf α).eval z) = 2 := by
          change cGr (omegaPow α z) = 2; rw [cOP hm]; cases z <;> simp [cGr] at hz ⊢
        simpa [h2] using List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f :=
          fun e : PExp => cGr (e.eval z)) he)
      · have hbd : ∀ us : List PExp,
            min 2 (us.map fun u => match u with | .fin k => k | .inf _ => 0).sum ≤
              (us.map fun u => cGr (u.eval z)).sum := fun us => by
          induction us with
          | nil => simp
          | cons u us ih =>
            cases u with
            | fin k => simp only [List.map_cons, List.sum_cons] at ih ⊢; have := hfin k; omega
            | inf _ => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
        have hsum' : 2 ≤ (es.map fun u => match u with | .fin k => k | .inf _ => 0).sum := hsum
        exact le_trans (by omega) (hbd es)
    have hgr_z : ∀ {m : ℕ} {z : CMR m}, 2 ≤ cGr z → z = .zero := fun {m z} h => by
      cases z <;> simp [cGr] at h ⊢
    have hcenR_B2 : ∀ m (hm : 0 < m) [NeZero m], ∀ c ∈ B₂, c.toPseudoidentity.Holds (CMR m) := fun
      m hm _ c hc => by
      rcases (hWB₂ c hc).1 with ⟨_, _, hx2, hy2⟩; rw [Type2OmegaCode.h_iff]; intro x y hs
      have htl : ∀ (rs : List (PExp × PExp)) (g : Fin rs.length → CMR m), min 2 (rs.map fun p =>
        cGr (p.1.eval x)).sum ≤ cGr (evalType2Tail x y rs g) ∧ min 2 (rs.map fun p => cGr
        (p.2.eval y)).sum ≤ cGr (evalType2Tail x y rs g) :=
        fun rs => by induction rs with
          | nil => intro _; simp
          | cons _ _ ih =>
            intro g; have := ih fun j => g j.succ
            simp only [evalType2Tail, cgM, List.map_cons, List.sum_cons]; omega
      by_cases hgx : 1 ≤ cGr x
      · have h0 := hgr_ge2 hm x hgx _ hx2; have h1 := (htl _ hs).1
        simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h0 h1
        have hge : 2 ≤ cGr ((withTopToProf c.e0).eval x) +
            cGr (evalType2Tail x y (c.rest.map fun p =>
              (withTopToProf p.1, withTopToProf p.2)) hs) := by omega
        change (withTopToProf c.e0).eval x * (withTopToProf c.f0).eval y * _ =
          (withTopToProf c.f0).eval y * (withTopToProf c.e0).eval x * _
        exact (hgr_z (by simp only [cgM]; omega)).trans
          (hgr_z (by simp only [cgM]; omega)).symm
      · by_cases hgy : 1 ≤ cGr y
        · have h0 := hgr_ge2 hm y hgy _ hy2; have h2 := (htl _ hs).2
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h0 h2
          have hge : 2 ≤ cGr ((withTopToProf c.f0).eval y) +
              cGr (evalType2Tail x y (c.rest.map fun p =>
                (withTopToProf p.1, withTopToProf p.2)) hs) := by omega
          change (withTopToProf c.e0).eval x * (withTopToProf c.f0).eval y * _ =
            (withTopToProf c.f0).eval y * (withTopToProf c.e0).eval x * _
          exact (hgr_z (by simp only [cgM]; omega)).trans
            (hgr_z (by simp only [cgM]; omega)).symm
        · have hog : ∀ u : CMR m, ¬ 1 ≤ cGr u → ∀ w : WithTop ℕ, cGr ((withTopToProf w).eval
          u) = 0 := fun u hu w => by
            cases u <;> simp [cGr] at hu
            · change cGr ((withTopToProf w).eval 1) = 0; rw [ProfiniteExp.ev_one]; rfl
            · cases w with
              | top => simp [withTopToProf, ProfiniteExp.eval, cOP hm, cGr]
              | coe k => rcases k with _ | k; · rfl
                         change cGr (_ ^ (k + 1)) = 0; rw [cPw _ _ (Nat.succ_pos k)]; rfl
          have h1 := hog x hgx c.e0; have h2 := hog y hgy c.f0; refine congrArg (· * _) ?_
          cases hx : (withTopToProf c.e0).eval x <;> cases hy : (withTopToProf c.f0).eval y <;>
            simp [hx, hy, cGr] at h1 h2 <;> simp [HMul.hMul, Mul.mul, cMl, add_comm]
    have hcenR_B1 : ∀ m (hm : 0 < m) [NeZero m], ∀ c ∈ B₁, c.toPseudoidentity.Holds (CMR m) := fun
      m hm _ c hc => by
      have htk : ∀ t, zSum (c.lhs.take t) = zSum (c.rhs.take t) := fun t =>
        Classical.byContradiction fun h => hexD ⟨c, hc, t, h⟩
      have hzr : ∀ k (hk : k < c.lhs.length), zRho c.lhs[k] = zRho (c.rhs[k]'(c.len_eq ▸ hk)) := fun
        k hk => by
          have h1 := htk k; have h2 := htk (k + 1)
          simp only [zSum, List.take_succ_eq_append_getElem hk, List.take_succ_eq_append_getElem
            (c.len_eq ▸ hk), List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton] at h1 h2; omega
      have hnot2 : ∀ (u v : List OmegaZExp), (∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N,
        (sEx (u.map OmegaZExp.toProf)).eval x = (sEx (v.map OmegaZExp.toProf)).eval x) → Tot2
        (u.map OmegaZExp.toProf) → Tot2 (v.map OmegaZExp.toProf) := by
        intro u v heq hu; by_contra hv; rw [t2S] at hu hv
        cases hsv : sEx (v.map OmegaZExp.toProf) with
        | inf α => exact hv (Or.inr ⟨α, hsv⟩)
        | fin k =>
          rcases k with _ | _ | k
          · exact hgrp fun N _ _ hN x => by
              let x0 : N := x (0 : Fin 1)
              have h := heq N hN (omegaPow 0 x0); rw [hsv] at h
              rcases hu with ⟨q, hq, hs⟩ | ⟨α, hs⟩
              · rw [hs] at h; dsimp only [ProfiniteExp.eval] at h
                have hqp : ∀ r : ℕ, 1 ≤ r → omegaPow 0 x0 ^ r = omegaPow 0 x0 := by
                  intro r hr; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
                  induction t with
                  | zero => exact pow_one _
                  | succ t ih => rw [← add_assoc, pow_succ, ih (by omega), oId]
                rw [hqp q (by omega)] at h
                change (omegaAddOp 0).eval N x = 1; rw [oEv 0 N x]; rwa [pow_zero] at h
              · rw [hs] at h; dsimp only [ProfiniteExp.eval] at h
                rw [opC, zero_mul] at h
                change (omegaAddOp 0).eval N x = 1; rw [oEv 0 N x]; rwa [pow_zero] at h
          · exact hidx1 fun N _ _ hN => by
              have h : ∀ x : N, x ^ 1 = (sEx (u.map OmegaZExp.toProf)).eval x := fun x => by
                simpa [hsv, ProfiniteExp.eval] using (heq N hN x).symm
              rcases hu with ⟨q, hq, hs⟩ | ⟨α, hs⟩
              · exact (iFl (by omega : 1 < q) fun x => by
                  simpa [hs, ProfiniteExp.eval] using h x).1
              · exact (iFi (β := α) fun x => by
                  simpa [hs, ProfiniteExp.eval] using h x).1
          · exact hv (Or.inl ⟨k + 2, by omega, hsv⟩)
      have hsum1 : ∀ (N : Type) [Monoid N] [Finite N], W.Mem N → ∀ x : N, (sEx (c.lhs.map
        OmegaZExp.toProf)).eval x = (sEx (c.rhs.map OmegaZExp.toProf)).eval x := fun N _ _ hWN x
        => by
        have he1 : ∀ es : List PExp, evalType1Word x es (fun _ => 1) = (sEx es).eval x := fun es
          => by
          induction es with
          | nil => simp [evalType1Word, sEx, ProfiniteExp.eval]
          | cons e es ih => cases es with
            | nil => cases e <;> simp [evalType1Word, sEx, ProfiniteExp.add, ProfiniteExp.eval]
            | cons d es' =>
              change e.eval x * (1 * evalType1Word x (d :: es') fun _ => 1) = _
              rw [one_mul, ih]; exact (ProfiniteExp.ev_add e _ x).symm
        simpa [he1] using ((Type1OmegaZCode.h_iff c N).mp (hWB₁ c hc N hWN)).2 x (fun _ => 1)
      by_cases h2L : Tot2 (c.lhs.map OmegaZExp.toProf)
      · have h2R := hnot2 c.lhs c.rhs hsum1 h2L
        rw [Type1OmegaZCode.h_iff]; refine ⟨by simp [c.len_eq], fun x hs => ?_⟩
        by_cases hgx : 1 ≤ cGr x
        · have hk : ∀ (es : List PExp) (g : Fin (es.length - 1) → CMR m), Tot2 es →
              evalType1Word x es g = .zero := fun es g ht => by
            have hlb : ∀ (us : List PExp) (gu : Fin (us.length - 1) → CMR m), min 2 (us.map fun u
              => cGr (u.eval x)).sum ≤ cGr (evalType1Word x us gu) :=
              fun us => by induction us with
                | nil => intro _; simp
                | cons u us ih => intro gu; cases us with
                  | nil => simp [evalType1Word, cGr]
                  | cons d us' =>
                    have := ih fun j => gu ⟨j.1 + 1, by have := j.2; simp at this ⊢⟩
                    change _ ≤ cGr (u.eval x * (gu ⟨0, by simp⟩ *
                      evalType1Word x (d :: us') fun j => gu ⟨j.1 + 1, by
                        have := j.2; simp at this ⊢⟩))
                    simp only [List.map_cons, List.sum_cons, cgM] at this ⊢; omega
            have := hgr_ge2 hm x hgx es ht; have := hlb es g; exact hgr_z (by omega)
          rw [hk _ _ h2L, hk _ _ h2R]
        · cases x with
          | mid _ | zero => simp [cGr] at hgx
          | one =>
            have h1w : ∀ (l₁ l₂ : List PExp) (hl : l₁.length = l₂.length) (g : Fin (l₁.length - 1) →
              CMR m), evalType1Word .one l₁ g = evalType1Word .one l₂ fun j => g (j.cast (by rw
              [hl])) := fun l₁ => by
              induction l₁ with
              | nil => intro l₂ hl _; cases l₂ <;> cases hl; rfl
              | cons e₁ s₁ ih =>
                intro l₂ hl g; cases l₂ with | nil => cases hl | cons e₂ s₂ =>
                cases s₁ <;> cases s₂ <;> first | cases hl | skip
                · exact (ProfiniteExp.ev_one e₁).trans (ProfiniteExp.ev_one e₂).symm
                · change e₁.eval 1 * (g ⟨0, by simp⟩ * _) = e₂.eval 1 * (g ⟨0, by simp⟩ * _)
                  rw [ProfiniteExp.ev_one, ProfiniteExp.ev_one, one_mul, one_mul]
                  exact congrArg _ (ih _ (Nat.succ.inj hl)
                    fun j => g ⟨j.1 + 1, by have := j.2; simp at this ⊢⟩)
            exact h1w _ _ (by simp [c.len_eq]) hs
          | grp a =>
            have hge : ∀ e : OmegaZExp, CMR.grp 0 * e.toProf.eval (.grp a) = .grp ((zRho e : ZMod
              m) * a) := fun e => by
              cases e with
              | fin k => rcases k with _ | k; · simp [OmegaZExp.toProf, ProfiniteExp.eval, zRho]
                         change CMR.grp 0 * _ ^ (k + 1) = _; rw [cPw _ _ (Nat.succ_pos k)]
                         simp [HMul.hMul, Mul.mul, cMl, zRho]
              | inf z => simp only [OmegaZExp.toProf, ProfiniteExp.eval, cOP hm, zRho]
                         change CMR.grp (0 + _) = _; rw [zero_add, rzi]
            have hm0 : ∀ (u : ZMod m) (v w : CMR m), CMR.grp u * (v * w) = CMR.grp u * (v *
              (CMR.grp 0 * w)) := fun u v w => by
              cases v <;> cases w <;> first | rfl |
                (dsimp [HMul.hMul, Mul.mul, cMl]; congr 1;
                  abel)
            have hg0 : ∀ (l₁ l₂ : List OmegaZExp) (hl : l₁.length = l₂.length), (∀ k (hk : k <
              l₁.length), zRho l₁[k] = zRho (l₂[k]'(hl ▸ hk))) → ∀ g : Fin ((l₁.map
              OmegaZExp.toProf).length - 1) → CMR m, CMR.grp 0 * evalType1Word (.grp a) (l₁.map
              OmegaZExp.toProf) g = CMR.grp 0 * evalType1Word (.grp a) (l₂.map OmegaZExp.toProf)
              (fun j => g (j.cast (by simp [hl]))) := fun l₁ => by
              induction l₁ with
              | nil => intro l₂ hl _ _; cases l₂ <;> cases hl; rfl
              | cons e₁ s₁ ih =>
                intro l₂ hl hz g; cases l₂ with | nil => cases hl | cons e₂ s₂ =>
                have he : zRho e₁ = zRho e₂ := hz 0 (Nat.succ_pos _)
                cases s₁ <;> cases s₂ <;> first | cases hl | skip
                · dsimp only [List.map, evalType1Word]; rw [hge, hge, he]
                · dsimp only [List.map, evalType1Word]
                  simp only [← mul_assoc]; rw [hge e₁, hge e₂, he]; simp only [mul_assoc]
                  have hi := ih _ (Nat.succ.inj hl)
                    (fun k hk => hz (k + 1) (Nat.succ_lt_succ hk)) fun j => g j.succ
                  dsimp only [List.map] at hi
                  rw [hm0, hi, ← hm0]
                  exact congrArg _ (congrArg₂ (· * ·) rfl (e1C _ rfl fun _ => rfl))
            have hst : ∀ (es : List PExp) (g : Fin (es.length - 1) → CMR m), Tot2 es → CMR.grp 0
              * evalType1Word (.grp a) es g = evalType1Word (.grp a) es g := fun es g ht => by
              have hne : evalType1Word (.grp a) es g ≠ .one := by
                have hex : ∃ e ∈ es, e ≠ .fin 0 := ht.elim
                  (fun ⟨e, he, _, h⟩ => ⟨e, he, fun h0 => nomatch h.symm.trans h0⟩) fun hs =>
                  Classical.byContradiction fun hn => by
                    have h0 : (es.map fun E => match E with | .fin m => m | .inf _ => 0).sum = 0 :=
                      List.sum_eq_zero fun _ hx => by
                        rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
                        rw [Classical.not_not.mp fun h => hn ⟨e, he, h⟩]
                    have hs' : 2 ≤ (es.map fun E => match E with | .fin m => m | .inf _ => 0).sum :=
                      hs
                    omega
                have hm1 : ∀ u v : CMR m, u * v = .one → u = .one ∧ v = .one := fun u v h => by
                  cases u <;> cases v <;> cases h; exact ⟨rfl, rfl⟩
                clear ht; induction es with
                | nil => rcases hex with ⟨_, h, _⟩; cases h
                | cons e es ih =>
                  rcases hex with ⟨u, hu, hu0⟩; intro h1
                  have he1 : ∀ q : PExp, q ≠ .fin 0 → q.eval (CMR.grp a) ≠ .one :=
                    fun q hq => by cases q with
                      | fin k => change _ ^ k ≠ _; rw [cPw _ _ (Nat.pos_of_ne_zero
                          fun h => hq (h ▸ rfl))]; simp
                      | inf _ => simp [ProfiniteExp.eval, cOP hm]
                  cases es with
                  | nil => rcases List.mem_singleton.mp hu with rfl; exact he1 u hu0 h1
                  | cons _ _ =>
                    exact (List.mem_cons.mp hu).elim
                      (fun r => he1 u hu0 (r ▸ (hm1 _ _ h1).1))
                      (fun h' => ih _ ⟨u, h', hu0⟩ (hm1 _ _ (hm1 _ _ h1).2).2)
              cases hw : evalType1Word (.grp a) es g <;>
                [exact (hne hw).elim; simp [HMul.hMul, Mul.mul, cMl];
                 simp [HMul.hMul, Mul.mul, cMl]; rfl]
            simpa only [hst _ _ h2L, hst _ _ h2R] using hg0 c.lhs c.rhs c.len_eq hzr hs
      · have h2R : ¬ Tot2 (c.rhs.map OmegaZExp.toProf) := fun hr => h2L (hnot2 c.rhs c.lhs (fun N _
        _ h x => (hsum1 N h x).symm) hr)
        have h01 : ∀ ls : List OmegaZExp, ¬ Tot2 (ls.map OmegaZExp.toProf) → ∀ k (hk : k <
          ls.length), ls[k] = .fin 0 ∨ ls[k] = .fin 1 := fun ls hn k hk => by
          have hm' := List.mem_map_of_mem (f := OmegaZExp.toProf) (List.getElem_mem hk)
          cases he : ls[k] with
          | inf z => exact (hn (Or.inl ⟨.inf z,
              List.mem_map.mpr ⟨.inf z, he ▸ List.getElem_mem hk, rfl⟩, z, rfl⟩)).elim
          | fin q =>
            rcases q with _ | _ | q
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hn (Or.inr (le_trans (by omega : 2 ≤ q + 2) (List.single_le_sum (fun _ _ =>
              Nat.zero_le _) _ (List.mem_map_of_mem
                  (f := fun E : PExp => match E with | .fin k => k | .inf _ => 0)
                  (he ▸ hm')))))).elim
        have hlr : c.lhs = c.rhs := List.ext_getElem c.len_eq fun k h1 h2 => by
          have hz := hzr k h1
          rcases h01 c.lhs h2L k h1 with e1 | e1 <;> rcases h01 c.rhs h2R k h2 with e2 | e2 <;>
            rw [e1, e2] at hz ⊢ <;> simp [zRho] at hz ⊢
        rw [Type1OmegaZCode.h_iff, hlr]; exact ⟨rfl, fun _ _ => rfl⟩
    have hcmem : ∀ m (hm : 0 < m) [NeZero m], W.Mem (CMR m) ↔ γ₁.res m hm = 0 := by
      intro m hm _; rw [hiff (CMR m), cenR_cen hm γ₁, hγ₀]
      have hs := (hSI _).mpr (cenR_st m)
      exact ⟨fun h => h.2.2.2.1, fun h => ⟨hs.1, hs.2, (hPI 0 _).mpr fun _ => rfl, h, hcenR_B1
        m hm, hcenR_B2 m hm⟩⟩
    have hc1 : let _ : NeZero 1 := ⟨one_ne_zero⟩; W.Mem (CMR 1) := by
      let _ : NeZero 1 := ⟨one_ne_zero⟩; exact (hcmem 1 Nat.one_pos).mpr (Subsingleton.elim _ _)
    choose pMod hpMod using fun q : {p // p ∈ B₀} =>
      omId_dvd q.1 (by let _ : NeZero 1 := ⟨one_ne_zero⟩; exact (hB₀ _).mp hc1 q.1 q.2)
    let d₁ : ℕ := Finset.univ.fold Nat.gcd 0 pMod
    have hγ₁ : ∀ m (hm : 0 < m), γ₁.res m hm = 0 ↔ m ∣ d₁ := fun m hm => by
      let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
      rw [← hcmem m hm, hB₀ (CMR m), dvd_fGcd]
      exact ⟨fun h q _ => (hpMod q m hm).mp (h q.1 q.2), fun h p hp => (hpMod ⟨p, hp⟩ m hm).mpr (h
        ⟨p, hp⟩ (Finset.mem_univ _))⟩
    exact ⟨d₁, fun γ => ⟨fun hγ m hm hmd => by
        let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
        exact (cenR_cen hm γ).mp (hγ _ ((hcmem m hm).mpr ((hγ₁ m hm).mpr hmd))),
      fun hall M _ _ hWM => (hCI γ M).mpr fun x h =>
        (cCI x h γ).mpr (hall _ _ ((hγ₁ _ _).mp ((cCI x h γ₁).mp ((hCI γ₁ M).mp (hW₁
          M hWM) x h))))⟩⟩
  · rintro ⟨⟨d₀, hd₀⟩, ⟨d₁, hd₁⟩⟩
    have hd₀W : W.Satisfies (perId (d₀ : ZHat)) := (hd₀ d₀).mpr fun m hm h =>
      by let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩; exact (ZMod.natCast_eq_zero_iff d₀ m).mpr h
    have hd₁W : W.Satisfies (cenId (d₁ : ZHat)) := (hd₁ d₁).mpr fun m hm h =>
      by let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩; exact (ZMod.natCast_eq_zero_iff d₁ m).mpr h
    have hi₀ : ∀ γ, W.Satisfies (perId γ) → ∀ (M : Type) [Monoid M] [Finite M], (perId (d₀ :
      ZHat)).Holds M → (perId γ).Holds M := fun γ hγ M _ _ hM => (hPI γ M).mpr fun x =>
        (op0 γ x).mpr (res_dvd_imp ((hd₀ γ).mp hγ) _ _ ((op0 _ x).mp ((hPI _ M).mp hM
          x)))
    have hi₁ : ∀ γ, W.Satisfies (cenId γ) → ∀ (M : Type) [Monoid M] [Finite M], (cenId (d₁ :
      ZHat)).Holds M → (cenId γ).Holds M := fun γ hγ M _ _ hM => (hCI γ M).mpr fun x h =>
        (cCI x h γ).mpr (res_dvd_imp ((hd₁ γ).mp hγ) _ _ ((cCI x h _).mp ((hCI _
          M).mp hM x h)))
    rcases explicit_subpseudovariety_basis W hW with
      ⟨γ₀, optM, _, hW₀, _, hiff⟩ | ⟨γ₀, γ₁, B₁, B₂, hW₀, hW₁, _, _, hiff⟩
    · cases optM with
      | none =>
        refine ⟨{(PureOmegaIdentity.ofMonoid comId).toOmega, periodOmega d₀}, fun M _ _ => ?_⟩
        simp only [hiff M, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          pOH, pMH, pPH, reduceCtorEq, false_implies, implies_true,
          and_true]
        exact ⟨fun ⟨hc, h0⟩ => ⟨hc, hd₀W M ((hiff M).mpr ⟨hc, h0, fun _ h => by cases h⟩)⟩,
          fun ⟨hc, hd⟩ => ⟨hc, hi₀ γ₀ hW₀ M hd⟩⟩
      | some m =>
        refine ⟨{(idxCd m).toOmega, (PureOmegaIdentity.ofMonoid comId).toOmega, periodOmega d₀}, fun
          M _ _ => ?_⟩
        simp only [hiff M, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          t1O, pOH, pMH, pPH, Option.some.injEq, forall_eq']
        exact ⟨fun ⟨hc, h0, hm⟩ => ⟨hm, hc, hd₀W M ((hiff M).mpr ⟨hc, h0,
            fun _ e => by cases e; exact hm⟩)⟩,
          fun ⟨hm, hc, hd⟩ => ⟨hc, hi₀ γ₀ hW₀ M hd, hm⟩⟩
    · let B₀ : Finset OmId :=
        ({(PureOmegaIdentity.ofMonoid stId1).toOmega, (PureOmegaIdentity.ofMonoid stId2).toOmega,
          periodOmega d₀, centralOmega d₁} ∪ B₁.image Type1OmegaZCode.toOmega) ∪ B₂.image (fun c =>
          c.toPureOmega.toOmega)
      refine ⟨B₀, fun M _ _ => ⟨fun hWM p hp => ?_, fun hall => ?_⟩⟩
      · rcases (hiff M).mp hWM with ⟨hs1, hs2, _, _, hb1, hb2⟩
        simp only [B₀, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
          at hp
        rcases hp with ((rfl | rfl | rfl | rfl) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
        · exact (pOH _ M).mpr ((pMH _ M).mpr hs1)
        · exact (pOH _ M).mpr ((pMH _ M).mpr hs2)
        · exact (pPH d₀ M).mpr (hd₀W M hWM)
        · exact (centralOmega_holds d₁ M).mpr (hd₁W M hWM)
        · exact (t1O c M).mpr (hb1 c hc)
        · exact (pOH _ M).mpr ((t2_pOmH c M).mpr (hb2 c hc))
      · exact (hiff M).mpr ⟨(pMH _ M).mp ((pOH _ M).mp (hall _ (by simp [B₀]))),
        (pMH _ M).mp ((pOH _ M).mp (hall _ (by simp [B₀]))), hi₀ γ₀ hW₀ M
        ((pPH d₀ M).mp (hall _ (by simp [B₀]))), hi₁ γ₁ hW₁ M ((centralOmega_holds d₁
        M).mp (hall _ (by simp [B₀]))), fun c hc => (t1O c M).mp (hall _ (by
             simp only [B₀, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨c, hc,
                 rfl⟩))),
           fun c hc => (t2_pOmH c M).mp ((pOH _ M).mp (hall _ (by
             simp only [B₀, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨c, hc, rfl⟩)))⟩

/-- The alternating witness word `w_r = [0, 1, 0, 2, ..., 0, r, 0]` on `Fin (r + 1)`. -/
def sigmaRhsWord (r : ℕ) : List (Fin (r + 1)) := 0 :: List.flatMap (fun t : Fin r => [⟨t.1 + 1,
  Nat.succ_lt_succ t.2⟩, 0]) (List.finRange r)

/-- The `(r + 1)`-variable monoid identity `σ_r : x h_1 x ... -/
def sigmaIdentity (r : ℕ) : MonoidIdentity where
  arity := r + 1
  lhs := sigmaRhsWord r
  rhs := 0 :: sigmaRhsWord r

/-- The aperiodic subpseudovariety `U_r = V_fin ∩ Ap ∩ [[σ_r]]` (`r ≥ 1`). -/
def subpseudovarietySigma (r : ℕ) : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M ∧ (sigmaIdentity r).Holds M
  unit_mem := ⟨leePseudovariety.unit_mem, leeAperiodicPseudovariety.unit_mem.2, fun _ => rfl⟩
  submonoid_mem f hf hN :=
    let p := (sigmaIdentity r).toPseudoidentity
    let h0 := leeAperiodicPseudovariety.submonoid_mem f hf ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => hf ((p.lhs.map_hom f a).trans ((hN.2.2 (f ∘ a)).trans (p.rhs.map_hom f
        a).symm))⟩
  quotient_mem f hf hM :=
    let p := (sigmaIdentity r).toPseudoidentity
    let h0 := leeAperiodicPseudovariety.quotient_mem f hf ⟨hM.1, hM.2.1⟩
    ⟨h0.1, h0.2, fun b =>
      let a := fun i => open scoped Classical in Classical.choose (hf (b i))
      let ha : f ∘ a = b := funext fun i => open scoped Classical in Classical.choose_spec (hf (b
          i))
      ha ▸ (p.lhs.map_hom f a).symm.trans ((congrArg f (hM.2.2 a)).trans (p.rhs.map_hom f a))⟩
  prod_mem hM hN :=
    let p := (sigmaIdentity r).toPseudoidentity
    let π₁ : _ →* _ := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
    let π₂ : _ →* _ := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩
    let h0 := leeAperiodicPseudovariety.prod_mem ⟨hM.1, hM.2.1⟩ ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => Prod.ext ((p.lhs.map_hom π₁ a).trans ((hM.2.2 (π₁ ∘ a)).trans
      (p.rhs.map_hom π₁ a).symm)) ((p.lhs.map_hom π₂ a).trans ((hN.2.2 (π₂ ∘ a)).trans
      (p.rhs.map_hom π₂ a).symm))⟩
private inductive RsI (r : ℕ) : Type
  | one : RsI r
  | xatom : RsI r
  | seg (i j : ℕ) (h : i ≤ j ∧ j < 2 * r + 1 ∧ (i = j → i % 2 = 1)) : RsI r
  | zero : RsI r
private instance (r : ℕ) : Finite (RsI r) :=
  let enc : RsI r → Fin 4 × Fin (2 * r + 1) × Fin (2 * r + 1) := fun z => match z with
    | .one => (0, 0, 0) | .xatom => (1, 0, 0) | .zero => (2, 0, 0)
    | .seg i j h => (3, ⟨i, by omega⟩, ⟨j, h.2.1⟩)
  Finite.of_injective enc fun a b he => by
    have ht := congrArg (fun p => p.1.1) he
    cases a <;> cases b <;> dsimp only [enc] at ht he <;> first | rfl | omega | skip
    have h1 := congrArg (fun p => p.2.1.1) he; have h2 := congrArg (fun p => p.2.2.1) he
    dsimp only at h1 h2; subst h1; subst h2; rfl
private def rMl {r : ℕ} : RsI r → RsI r → RsI r
  | .one, y => y
  | x, .one => x
  | .xatom, .seg i j h => if hi : i % 2 = 1 then .seg (i - 1) j ⟨by omega, h.2.1, by omega⟩ else
      .zero
  | .seg i j h, .xatom => if hj : j % 2 = 1 then .seg i (j + 1) ⟨by omega, by omega, by omega⟩ else
      .zero
  | .seg i j h₁, .seg k l h₂ =>
      if hjk : j + 1 = k then .seg i l ⟨by omega, h₂.2.1, by omega⟩ else .zero
  | _, _ => .zero
private instance (r : ℕ) : Monoid (RsI r) where
  one := .one
  mul := rMl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> dsimp only [HMul.hMul, Mul.mul, rMl] <;>
      repeat (first | rfl | split_ifs | dsimp only [rMl] | omega)
private def rLn {r : ℕ} : RsI r → ℕ
  | .one | .zero => 0
  | .xatom => 1
  | .seg i j _ => j - i + 1
private lemma rAd {r : ℕ} {u v : RsI r} (h : u * v ≠ .zero) : rLn (u * v) = rLn u +
  rLn v := by
  cases u <;> cases v <;> dsimp only [HMul.hMul, Mul.mul, rMl] at h ⊢ <;>
    (repeat split_ifs at h ⊢) <;> dsimp only [rLn] <;> first | exact (h rfl).elim | omega
private lemma reesInt_seg_bounds {r : ℕ} : ∀ (l : List (RsI r)) {i j h}, l.prod = RsI.seg i j h
  → ∀ {a b ha}, RsI.seg a b ha ∈ l → i ≤ a ∧ b ≤ j
  | [], _, _, _, he, _, _, _, hm => by cases hm
  | u :: us, i, j, h, he, a, b, ha, hm => by
    rw [List.prod_cons] at he
    have hv : us.prod ≠ .zero := fun h0 => by rw [h0] at he; cases u <;> cases he
    rcases List.mem_cons.mp hm with rfl | hm'
    · cases hp : us.prod <;> rw [hp] at he <;>
        dsimp only [HMul.hMul, Mul.mul, rMl] at he <;>
        (repeat split_ifs at he) <;> cases he <;> omega
    · cases hp : us.prod with
      | zero => exact (hv hp).elim
      | one | xatom =>
        have h1x : ∀ ws : List (RsI r), ws.prod = .one ∨ ws.prod = .xatom → ∀ w ∈ ws, w = .one ∨ w
          = .xatom := by
          intro ws; induction ws with
          | nil => intro _ _ h; cases h
          | cons w ws iw =>
            intro h1 z hz; rw [List.prod_cons] at h1
            have hstep : (w = .one ∨ w = .xatom) ∧ (ws.prod = .one ∨ ws.prod = .xatom) := by
              cases w <;> cases hwp : ws.prod <;> rw [hwp] at h1 <;>
                dsimp only [HMul.hMul, Mul.mul, rMl] at h1 <;>
                (repeat split_ifs at h1) <;> rcases h1 with h1 | h1 <;> cases h1 <;> simp
            exact (List.mem_cons.mp hz).elim (fun e => e ▸ hstep.1) (iw hstep.2 z)
        rcases h1x us (by simp [hp]) _ hm' with h1 | h1 <;> cases h1
      | seg k l hkl =>
        rcases reesInt_seg_bounds us hp hm' with ⟨h1, h2⟩
        cases u <;> rw [hp] at he <;> dsimp only [HMul.hMul, Mul.mul, rMl] at he <;>
          (repeat split_ifs at he) <;> cases he <;> omega
private lemma rees_ndp {r : ℕ} {i j h} {l₁ l₂ l₃ : List (RsI r)} : (l₁ ++ RsI.seg i j h :: l₂ ++
  RsI.seg i j h :: l₃).prod = .zero := by
  by_contra hnz; cases hp : (l₁ ++ RsI.seg i j h :: l₂ ++ RsI.seg i j h :: l₃).prod with
  | zero => exact hnz hp
  | one | xatom =>
    have hge : ∀ ws : List (RsI r), ws.prod ≠ .zero → (ws.map rLn).sum = rLn ws.prod := by
      intro ws; induction ws with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro h0; rw [List.prod_cons] at h0 ⊢; rw [List.map_cons, List.sum_cons, rAd h0, ih fun
          hz => h0 (by rw [hz]; cases w <;> rfl)]
    have hs := hge _ hnz; rw [hp] at hs
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, rLn] at hs; omega
  | seg a b hab =>
    rw [List.append_assoc, List.cons_append, List.prod_append, List.prod_cons] at hp
    have hnz_r : ∀ u v : RsI r, v = .zero → u * v = .zero := fun u _ hv => by
      subst hv; cases u <;> rfl
    cases hq : (l₂ ++ RsI.seg i j h :: l₃).prod with
    | zero => rw [hq, hnz_r _ _ rfl, hnz_r _ _ rfl] at hp; cases hp
    | one =>
      have : RsI.seg i j h ∈ l₂ ++ RsI.seg i j h :: l₃ := List.mem_append_right l₂
        List.mem_cons_self
      have h1 : ∀ ws : List (RsI r), ws.prod = .one → ∀ w ∈ ws, w = .one := by
        intro ws; induction ws with
        | nil => intro _ _ hm; cases hm
        | cons w ws iw =>
          intro he z hz; rw [List.prod_cons] at he; have hs : w = .one ∧ ws.prod = .one := by
            cases w <;> cases hwp : ws.prod <;> rw [hwp] at he <;>
              dsimp only [HMul.hMul, Mul.mul, rMl] at he <;>
              (repeat split_ifs at he) <;> cases he; exact ⟨rfl, rfl⟩
          exact (List.mem_cons.mp hz).elim (· ▸ hs.1) (iw hs.2 z)
      cases h1 _ hq _ this
    | xatom =>
      have hl : ∀ ws : List (RsI r), ws.prod ≠ .zero → (ws.map rLn).sum = rLn ws.prod :=
          by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons w ws iw =>
          intro h0; rw [List.prod_cons] at h0 ⊢
          rw [rAd h0, List.map_cons, List.sum_cons, iw fun hz => h0 (hnz_r _ _ hz)]
      have hs := hl _ (by rw [hq]; intro hc; cases hc)
      rw [hq, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hs
      dsimp only [rLn] at hs; exfalso
      have h1x : ∀ ws : List (RsI r), ws.prod = .one ∨ ws.prod = .xatom → ∀ w ∈ ws, w = .one ∨ w =
        .xatom := by
        intro ws; induction ws with
        | nil => intro _ _ hm; cases hm
        | cons w ws iw =>
          intro h1 z hz; rw [List.prod_cons] at h1
          have hst : (w = .one ∨ w = .xatom) ∧ (ws.prod = .one ∨ ws.prod = .xatom) := by
            cases w <;> cases hwp : ws.prod <;> rw [hwp] at h1 <;>
              dsimp only [HMul.hMul, Mul.mul, rMl] at h1 <;>
              (repeat split_ifs at h1) <;> rcases h1 with h1 | h1 <;> cases h1 <;> simp
          exact (List.mem_cons.mp hz).elim (· ▸ hst.1) (iw hst.2 z)
      rcases h1x _ (Or.inr hq) _ (List.mem_append_right l₂ List.mem_cons_self) with hc | hc <;>
          cases hc
    | seg k l hkl =>
      have hkl' := reesInt_seg_bounds _ hq (List.mem_append_right l₂ List.mem_cons_self)
      rw [hq] at hp; dsimp only [HMul.hMul, Mul.mul, rMl] at hp; split_ifs at hp with hjk
      · omega
      · change l₁.prod * .zero = _ at hp; rw [hnz_r _ _ rfl] at hp; cases hp
private lemma rees_ap (r : ℕ) : leeAperiodicPseudovariety.Mem (RsI r) := by
  have hzero_l : ∀ z : RsI r, .zero * z = .zero := fun z => by cases z <;> rfl
  have hzero_r : ∀ z : RsI r, z * .zero = .zero := fun z => by cases z <;> rfl
  have hkill : ∀ (x y h t : RsI r), x ≠ .one → y ≠ .one → x * h * x * y * t * y = .zero ∧ x * h *
    y * x * t * y = .zero ∧ x * h * y * t * x * y = .zero ∧ x * h * y * t * y * x = .zero := fun x y
    h t hx hy => by
    cases x with
    | one => exact (hx rfl).elim
    | zero => simp [hzero_l]
    | seg i j hij =>
      exact ⟨by simpa [mul_assoc] using (rees_ndp (l₁ := []) (l₂ := [h]) (l₃ := [y, t, y]) (h :=
        hij)), by simpa [mul_assoc] using (rees_ndp (l₁ := []) (l₂ := [h, y]) (l₃ := [t, y]) (h :=
        hij)), by simpa [mul_assoc] using (rees_ndp (l₁ := []) (l₂ := [h, y, t]) (l₃ := [y]) (h :=
        hij)), by simpa [mul_assoc] using (rees_ndp (l₁ := []) (l₂ := [h, y, t, y]) (l₃ := []) (h :=
        hij))⟩
    | xatom =>
      cases y with
      | one => exact (hy rfl).elim
      | zero => simp [hzero_l, hzero_r]
      | xatom =>
        have hxx : (RsI.xatom : RsI r) * .xatom = .zero := rfl
        simp [mul_assoc, hxx, hzero_l, hzero_r]
      | seg k l hkl =>
        exact ⟨by simpa [mul_assoc] using (rees_ndp (l₁ := [.xatom, h, .xatom]) (l₂ := [t]) (l₃ :=
          []) (h := hkl)), by simpa [mul_assoc] using (rees_ndp (l₁ := [.xatom, h]) (l₂ := [.xatom,
          t]) (l₃ := []) (h := hkl)), by simpa [mul_assoc] using (rees_ndp (l₁ := [.xatom, h]) (l₂
          := [t, .xatom]) (l₃ := []) (h := hkl)), by simpa [mul_assoc] using (rees_ndp (l₁ :=
          [.xatom, h]) (l₂ := [t]) (l₃ := [.xatom]) (h := hkl))⟩
  refine ⟨⟨fun x h y t => ?_, fun x h y t => ?_⟩, fun x => ⟨2, ?_⟩⟩
  · by_cases hx : x = .one; · subst hx; simp only [show RsI.one = (1 : RsI r) from rfl, one_mul,
      mul_one]
    by_cases hy : y = .one; · subst hy; simp only [show RsI.one = (1 : RsI r) from rfl, mul_one]
    rw [(hkill x y h t hx hy).1, (hkill x y h t hx hy).2.1]
  · by_cases hx : x = .one; · subst hx; simp only [show RsI.one = (1 : RsI r) from rfl, one_mul,
      mul_one]
    by_cases hy : y = .one; · subst hy; simp only [show RsI.one = (1 : RsI r) from rfl, mul_one]
    rw [(hkill x y h t hx hy).2.2.1, (hkill x y h t hx hy).2.2.2]
  · have hsq : x ≠ .one → x * x = .zero := fun hx => by
      cases x <;> first | exact (hx rfl).elim | rfl |
        (dsimp [HMul.hMul, Mul.mul, rMl]; rw [dif_neg (by omega)])
    by_cases hx : x = .one; · subst hx; change RsI.one ^ 2 = RsI.one ^ 3; rfl
    rw [show x ^ 2 = x * x from sq x, show x ^ 3 = (x * x) * x from by rw [pow_succ, sq], hsq hx,
        hzero_l]

/-- No uniform finite arity bound exists for pseudoidentity bases of subpseudovarieties of
`V_fin`. -/
theorem unbounded_basis_arity (r : ℕ) (hr : 1 ≤ r) : (subpseudovarietySigma r).IsSub
  leeAperiodicPseudovariety ∧ (subpseudovarietySigma r).IsPureOmegaFinitelyBased ∧ ¬ ∃ S : Set
  Pseudoidentity, (∀ p ∈ S, p.arity ≤ r) ∧ ∀ (M : Type) [Monoid M] [Finite M],
  leeAperiodicPseudovariety.Mem M → ((subpseudovarietySigma r).Mem M ↔ ∀ p ∈ S, p.Holds M) := by
  have hsub : (subpseudovarietySigma r).IsSub leeAP := fun _ _ _ h => ⟨h.1, h.2.1⟩
  refine ⟨hsub, aperiodic_subpseudovariety_isPureOmegaFinitelyBased _ hsub, ?_⟩
  rintro ⟨S, har, hiff⟩; have hMr_ap := rees_ap r
  let atom : Fin (r + 1) → RsI r := fun i =>
    if hi : i.1 = 0 then .xatom else .seg (2 * i.1 - 1) (2 * i.1 - 1) ⟨le_refl _, by omega, by
        omega⟩
  have hatom_inj : Function.Injective atom := fun i j he => by
    dsimp only [atom] at he; by_cases h1 : i.1 = 0 <;> by_cases h2 : j.1 = 0 <;>
      simp only [h1, h2, ↓reduceDIte] at he
    · exact Fin.ext (h1.trans h2.symm)
    · cases he
    · cases he
    · have := (RsI.seg.inj he).1; exact Fin.ext (by omega)
  have hwr_eval : ((sigmaRhsWord r).map atom).prod =
      RsI.seg 0 (2 * r) ⟨Nat.zero_le _, by omega, by omega⟩ := by
    have hstep : ∀ m (hm : m ≤ r) (hm1 : 1 ≤ m), RsI.xatom * ((List.flatMap (fun t : Fin m =>
          ([⟨t.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
          (List.finRange m)).map atom).prod =
        RsI.seg 0 (2 * m) ⟨Nat.zero_le _, by omega, fun h => by omega⟩ := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm _
        have hfr : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] :=
          List.ext_getElem (by simp) fun k hk _ => by
            simp only [List.length_finRange] at hk; by_cases hkm : k < m
            · rw [List.getElem_append_left (by
                simp only [List.length_map, List.length_finRange]; exact hkm)]; simp
            · have hke : k = m := by omega
              subst hke; rw [List.getElem_append_right (by simp)]; simp; rfl
        rw [hfr, List.flatMap_append, List.flatMap_map, List.map_append, List.prod_append, ←
            mul_assoc]
        have htl : (([⟨m + 1, Nat.succ_lt_succ hm⟩, (0 : Fin (r + 1))].map atom).prod) =
            RsI.seg (2 * m + 1) (2 * m + 2) ⟨by omega, by omega, by omega⟩ := by
          simp only [List.map, List.prod_cons, List.prod_nil, mul_one, atom, Nat.succ_ne_zero,
            ↓reduceDIte, Fin.val_zero]
          dsimp only [HMul.hMul, Mul.mul, rMl]
          have hodd : (2 * (m + 1) - 1) % 2 = 1 := by omega
          exact (dif_pos hodd).trans (by
          have hseg : ∀ {a₁ b₁ a₂ b₂} (ea : a₁ = a₂) (eb : b₁ = b₂) h₁ h₂, (RsI.seg a₁ b₁ h₁ :
            RsI r) = .seg a₂ b₂ h₂ := by
            rintro _ _ _ _ rfl rfl _ _; rfl
          exact hseg (show 2 * (m + 1) - 1 = 2 * m + 1 by omega) (show 2 * (m + 1) - 1 + 1 = 2 * m +
              2 by omega) _ _)
        cases m with
        | zero =>
          simp only [List.finRange_zero, List.map_nil, List.flatMap_nil, List.prod_nil, mul_one,
            List.flatMap_singleton, Fin.val_last]
          rw [htl]; dsimp only [HMul.hMul, Mul.mul, rMl]; rw [dif_pos rfl]
        | succ m' =>
          have h0 := ih (Nat.le_of_succ_le hm) (Nat.succ_pos m')
          change RsI.xatom * ((List.flatMap (fun t : Fin (m' + 1) =>
              ([⟨t.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
              (List.finRange (m' + 1))).map atom).prod * _ = _
          rw [h0, List.flatMap_singleton]; simp only [Fin.val_last]; rw [htl]
          exact dif_pos (by omega : 2 * (m' + 1) + 1 = 2 * (m' + 1) + 1)
    simpa only [sigmaRhsWord, List.map_cons, List.prod_cons, atom, Fin.val_zero, ↓reduceDIte] using
      hstep r (le_refl r) hr
  have hMr_not : ¬ (subpseudovarietySigma r).Mem (RsI r) := fun hmem => by
    have h := hmem.2.2 atom; dsimp only [sigmaIdentity] at h
    rw [List.map_cons, List.prod_cons, hwr_eval] at h
    have hrhs : atom 0 * RsI.seg 0 (2 * r) ⟨Nat.zero_le _, by omega, by omega⟩ = .zero := rfl
    rw [hrhs] at h; cases h
  refine hMr_not ((hiff (RsI r) hMr_ap).mpr fun p hp b => ?_)
  let Sub : Submonoid (RsI r) := Submonoid.closure (Set.range b)
  have hSub_sigma : (sigmaIdentity r).Holds Sub := fun f => Subtype.ext <| by
    let g : Fin (r + 1) → RsI r := fun i => (f i).1
    have hmap : ∀ w : List (Fin (r + 1)), ((w.map f).prod : Sub).1 = (w.map g).prod := fun w => by
      induction w with | nil => rfl | cons i ws ih => exact congrArg (g i * ·) ih
    change ((sigmaRhsWord r).map f).prod.1 = ((0 :: sigmaRhsWord r).map f).prod.1
    rw [hmap, hmap, List.map_cons, List.prod_cons]
    by_cases hg0 : g 0 = .one; · rw [hg0]; exact (one_mul _).symm
    suffices h0 : ((sigmaRhsWord r).map g).prod = .zero by rw [h0]; cases g 0 <;> rfl
    by_contra hnz
    have hlen_sum : ∀ ws : List (Fin (r + 1)), (ws.map g).prod ≠ .zero → (ws.map fun i => rLn (g
      i)).sum = rLn ((ws.map g).prod) := by
      intro ws; induction ws with
      | nil => intro _; rfl
      | cons i ws ih =>
        intro h0; rw [List.map_cons, List.prod_cons] at h0; change rLn (g i) + _ = rLn (g i
            * (ws.map g).prod); rw [rAd h0]; exact congrArg (_ + ·) (ih fun hz => h0 (by
              rw [hz]; cases g i <;> rfl))
    have hgx : g 0 = .xatom := by
      cases hx : g 0 with
      | one => exact (hg0 hx).elim
      | xatom => rfl
      | zero => exfalso; apply hnz; simp [sigmaRhsWord, hx]; cases ((List.flatMap _ _).map g).prod
          <;> rfl
      | seg i j hij =>
        exfalso; apply hnz; rcases r with _ | r'; · omega
        have hsp : (sigmaRhsWord (r' + 1)).map g = [] ++ g 0 :: [g 1] ++ g 0 :: ((((List.finRange
          (r' + 1)).drop 1).flatMap (fun t => [⟨t.1 + 1, Nat.succ_lt_succ t.2⟩, 0])).map g) := by
          have : List.finRange (r' + 1) = 0 :: (List.finRange (r' + 1)).drop 1 := by
            rw [List.finRange_succ]; rfl
          conv_lhs => unfold sigmaRhsWord; rw [this]
          simp
        rw [hsp, hx]; exact rees_ndp
    have hle_max : rLn (((sigmaRhsWord r).map g).prod) ≤ 2 * r + 1 := by
      cases ((sigmaRhsWord r).map g).prod <;> dsimp [rLn] <;> omega
    have hpos_t : ∀ t : Fin r, 1 ≤ rLn (g ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := fun t => by
      cases ht : g ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ with
      | xatom => exact le_refl 1
      | seg i j _ => dsimp [rLn]; omega
      | zero =>
        exfalso; apply hnz
        have hmem : (⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ : Fin (r + 1)) ∈ sigmaRhsWord r :=
          List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, by simp⟩)
        rcases List.append_of_mem hmem with ⟨u, v, huv⟩
        rw [huv, List.map_append, List.prod_append, List.map_cons, List.prod_cons, ht]
        have : ∀ z : RsI r, .zero * z = .zero := fun z => by cases z <;> rfl
        have : ∀ z : RsI r, z * .zero = .zero := fun z => by cases z <;> rfl
        simp [*]
      | one =>
        exfalso; apply hnz; rcases List.append_of_mem (List.mem_finRange t) with ⟨u, v, huv⟩
        dsimp only [sigmaRhsWord]; rw [huv, List.flatMap_append, List.flatMap_cons, ←
          List.cons_append, List.map_append, List.prod_append]
        have hxx : g 0 * g 0 = .zero := by rw [hgx]; rfl
        have hzl : ∀ z : RsI r, .zero * z = .zero := fun z => by cases z <;> rfl
        have hzr : ∀ z : RsI r, z * .zero = .zero := fun z => by cases z <;> rfl
        have h1m : ∀ z : RsI r, .one * z = z := one_mul; cases u using List.reverseRecOn with
        | nil =>
          simp only [List.flatMap_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            ht, h1m, mul_one, List.map_append, List.prod_append]
          rw [← mul_assoc, hxx, hzl]
        | append_singleton u' a =>
          simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.prod_append,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ht, h1m, mul_one, mul_assoc]
          rw [← mul_assoc (g 0) (g 0), hxx, hzl, hzr, hzr, hzr]
    have hsum_eq := hlen_sum _ hnz
    have hfl_sum : ∀ l : List (Fin r), ((l.flatMap fun t : Fin r => [⟨t.1 + 1, Nat.succ_lt_succ
      t.2⟩, (0 : Fin (r + 1))]).map (fun i => rLn (g i))).sum = (l.map fun t : Fin r => rLn
      (g ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) + 1).sum := by
      intro l; induction l with
      | nil => rfl
      | cons t ls ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp [hgx,
          rLn, add_assoc]
    have hge_lb : ∀ l : List (Fin r), 2 * l.length ≤ (l.map fun t : Fin r => rLn (g ⟨t.1 + 1,
      Nat.succ_lt_succ t.2⟩) + 1).sum := by
      intro l; induction l with
      | nil => simp
      | cons t ls ih => have := hpos_t t; have := ih; simp only [List.map_cons, List.sum_cons,
          List.length_cons]; omega
    have hlen1 : ∀ t : Fin r, rLn (g ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) = 1 := fun t => by
      rcases List.append_of_mem (List.mem_finRange t) with ⟨u, v, huv⟩
      have h1 : (List.map (fun i => rLn (g i)) (sigmaRhsWord r)).sum = 1 + ((List.finRange
        r).map fun s : Fin r =>
            rLn (g ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩) + 1).sum := by
        dsimp only [sigmaRhsWord]; rw [List.map_cons, List.sum_cons, hgx, hfl_sum]; rfl
      rw [huv, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1
      have hlen_uv : u.length + (v.length + 1) = r := by
        simpa [List.length_append] using (congrArg List.length huv).symm
      have := hge_lb u; have := hge_lb v; have := hpos_t t; omega
    have hgt_sh : ∀ m (hm : m ≤ r), 1 ≤ m → g 0 * ((List.flatMap (fun t : Fin m =>
          ([⟨t.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
          (List.finRange m)).map g).prod ≠ .zero →
        ∃ i₀ hj, g 0 * ((List.flatMap (fun t : Fin m =>
          ([⟨t.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
          (List.finRange m)).map g).prod = .seg i₀ (i₀ + 2 * m) hj ∧
          ∀ t : Fin m, ∃ ht, g ⟨t.1 + 1, by omega⟩ = .seg (i₀ + 2 * t.1 + 1) (i₀ + 2 * t.1 + 1) ht
              := by
      intro m; induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm _ h0
        have hfr : List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] :=
          List.ext_getElem (by simp) fun k hk _ => by
            simp only [List.length_finRange] at hk; by_cases hkm : k < m
            · rw [List.getElem_append_left (by
                simp only [List.length_map, List.length_finRange]; exact hkm)]; simp
            · have hke : k = m := by omega
              subst hke; rw [List.getElem_append_right (by simp)]; simp; rfl
        simp only [hfr, List.flatMap_append, List.flatMap_map, List.map_append, List.prod_append, ←
          mul_assoc, List.flatMap_singleton] at h0 ⊢
        simp only [List.map, List.prod_cons, List.prod_nil, mul_one, Fin.val_last] at h0 ⊢
        have hl1 := hlen1 ⟨m, hm⟩
        have hseg_eq : ∀ {a₁ b₁ a₂ b₂} (_ : a₁ = a₂) (_ : b₁ = b₂) h₁ h₂,
            (RsI.seg a₁ b₁ h₁ : RsI r) = .seg a₂ b₂ h₂ := by rintro _ _ _ _ rfl rfl _ _; rfl
        cases hgm : g ⟨m + 1, Nat.succ_lt_succ hm⟩ with
        | one | zero => rw [hgm] at hl1; cases hl1
        | xatom =>
          rw [hgm, hgx] at h0
          have hxx : (RsI.xatom : RsI r) * .xatom = .zero := rfl
          have hmz : ∀ u : RsI r, u * .zero = .zero := fun u => by cases u <;> rfl
          exact (h0 (by rw [hxx, hmz])).elim
        | seg i j hij =>
          rw [hgm] at hl1 h0; dsimp only [rLn] at hl1; have hij' : i = j := by omega
          subst hij'; have hodd : i % 2 = 1 := hij.2.2 rfl; cases m with
          | zero =>
            simp only [List.finRange_zero, List.map_nil, List.flatMap_nil, List.prod_nil, mul_one,
              Nat.zero_add] at h0 ⊢
            have hp : (RsI.xatom : RsI r) * (.seg i i hij * .xatom) = .seg (i - 1) (i + 1) ⟨by
              omega, by
                  by_contra hge; have : i = 2 * r := by omega
                  omega, by omega⟩ := by
              change rMl .xatom (if _ : i % 2 = 1 then _ else _) = _
              rw [dif_pos hodd]; exact dif_pos hodd
            refine ⟨i - 1, ⟨by omega, by omega, by omega⟩, by
              rw [hgm, hgx, hp]; exact hseg_eq rfl (by
                  omega) _ _, fun t =>
              ⟨⟨le_rfl, by omega, by omega⟩, by
                have ht0 : t.1 = 0 := by omega
                simp only [ht0]; rw [hgm]; exact hseg_eq (by omega) (by omega) _ _⟩⟩
          | succ m' =>
            have hpre_nz : g 0 * ((List.flatMap (fun t : Fin (m' + 1) =>
                ([⟨t.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
                (List.finRange (m' + 1))).map g).prod ≠ .zero := fun hz => h0 (by
              have hz' : g 0 * ((List.flatMap (fun a : Fin (m' + 1) =>
                ([⟨a.castSucc.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
                (List.finRange (m' + 1))).map g).prod = .zero := hz
              rw [hz']; cases RsI.seg i i hij * g 0 <;> rfl)
            rcases ih (Nat.le_of_succ_le hm) (Nat.succ_pos m') hpre_nz with ⟨i₀, hj0, hpeq, hprev⟩
            have hpeq' : g 0 * ((List.flatMap (fun a : Fin (m' + 1) =>
                ([⟨a.castSucc.1 + 1, by omega⟩, (0 : Fin (r + 1))] : List (Fin (r + 1))))
                (List.finRange (m' + 1))).map g).prod = .seg i₀ (i₀ + 2 * (m' + 1)) hj0 := hpeq
            rw [hpeq'] at h0; simp only [hgx] at h0
            have h1 : (RsI.seg i i hij : RsI r) * .xatom = .seg i (i + 1) ⟨by omega, by
                  by_contra; have : i = 2 * r := by omega
                  omega, by omega⟩ := dif_pos hodd
            rw [h1] at h0
            change rMl (.seg _ _ _) (.seg _ _ _) ≠ .zero at h0; dsimp only [rMl] at h0
            have hii : i₀ + 2 * (m' + 1) + 1 = i := Classical.byContradiction fun hne => by
              rw [dif_neg hne] at h0; exact h0 rfl
            refine ⟨i₀, ⟨by omega, by omega, by omega⟩, ?_, fun t => ?_⟩
            · rw [hpeq', hgm, hgx, h1]
              exact (dif_pos hii).trans (hseg_eq rfl (by omega) _ _)
            by_cases htm : t.1 < m' + 1
            · exact let ⟨ht, he⟩ := hprev ⟨t.1, htm⟩
                ⟨⟨le_rfl, ht.2.1, fun _ => ht.2.2 rfl⟩, he⟩
            · have hte : t.1 = m' + 1 := by omega
              exact ⟨⟨le_rfl, by omega, by omega⟩, by
                rw [show (⟨t.1 + 1, by omega⟩ : Fin (r + 1)) = ⟨m' + 1 + 1, Nat.succ_lt_succ hm⟩
                  from Fin.ext (by dsimp; omega), hgm]
                exact hseg_eq (by omega) (by omega) _ _⟩
    rcases hgt_sh r le_rfl hr (by simpa [sigmaRhsWord] using hnz) with ⟨i₀, hj0, _, hts⟩
    have hi0 : i₀ = 0 := by have := hj0.2.1; omega
    subst hi0
    have hall_t : ∀ t : Fin r, g ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ = atom t.succ := fun t => by
      rcases hts t with ⟨ht, he⟩
      rw [he]; dsimp only [atom, Fin.val_succ]; rw [dif_neg (Nat.succ_ne_zero _)]
      have : 2 * (t.1 + 1) - 1 = 0 + 2 * t.1 + 1 := by omega
      exact (by generalize_proofs at *; simp [this])
    have hatom_mem : ∀ i : Fin (r + 1), atom i ∈ Sub := fun i => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
      · change RsI.xatom ∈ Sub; rw [← hgx]; exact (f (0 : Fin (r + 1))).2
      · rw [← hall_t t]; exact (f ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩).2
    have hatom_range : ∀ i : Fin (r + 1), atom i ∈ Set.range b := fun i => by
      have hl1 : rLn (atom i) = 1 := by dsimp [atom]; split_ifs <;> simp [rLn]
      have hne1 : atom i ≠ .one := by dsimp [atom]; split_ifs <;> simp
      have hne0 : atom i ≠ .zero := by dsimp [atom]; split_ifs <;> simp
      refine Submonoid.closure_induction (motive := fun z _ => z ≠ .one → z ≠ .zero → rLn z = 1
        → z ∈ Set.range b) (fun _ hx _ _ _ => hx) (fun h => (h rfl).elim) (fun u v _ _ ihu ihv h1 h0
        hl => ?_) (hatom_mem i) hne1 hne0 hl1
      have hadd := rAd h0; rw [hl] at hadd
      have hu0 : u ≠ .zero := fun e => h0 (by rw [e]; cases v <;> rfl)
      have hv0 : v ≠ .zero := fun e => h0 (by rw [e]; cases u <;> rfl)
      by_cases hu1 : u = .one
      · subst hu1; have h1m : RsI.one * v = v := one_mul v
        rw [h1m] at h1 h0 hl ⊢; exact ihv h1 h0 hl
      by_cases hv1 : v = .one
      · subst hv1; have hm1 : u * RsI.one = u := mul_one u
        rw [hm1] at h1 h0 hl ⊢; exact ihu h1 h0 hl
      have : 1 ≤ rLn u := by cases u <;> simp [rLn] at hu0 hu1 ⊢
      have : 1 ≤ rLn v := by cases v <;> simp [rLn] at hv0 hv1 ⊢
      omega
    choose idx hidx using hatom_range
    have hinj : Function.Injective idx := fun i j h =>
      hatom_inj ((hidx i).symm.trans ((congrArg b h).trans (hidx j)))
    have := Fintype.card_le_of_injective idx hinj
    simp only [Fintype.card_fin] at this; have := har p hp; omega
  have hSub_mem : (subpseudovarietySigma r).Mem Sub := ⟨star_inj Sub.subtype Subtype.val_injective
    hMr_ap.1, (leeAperiodicPseudovariety.submonoid_mem Sub.subtype Subtype.val_injective hMr_ap).2,
    hSub_sigma⟩
  let b' : Fin p.arity → Sub := fun i => ⟨b i, Submonoid.subset_closure ⟨i, rfl⟩⟩
  have hpS := congrArg Subtype.val ((hiff Sub ⟨hSub_mem.1, hSub_mem.2.1⟩).mp hSub_mem p hp b')
  change Sub.subtype (p.lhs.eval Sub b') = Sub.subtype (p.rhs.eval Sub b') at hpS
  rwa [p.lhs.map_hom, p.rhs.map_hom] at hpS

/-- The aperiodic subpseudovariety `V_fin ∩ Ap` is pure-`ω`-finitely based yet cannot be defined
within `V_fin` by any (even infinite) set of ordinary monoid identities. -/
theorem aperiodic_not_equational_in_lee : leeAperiodicPseudovariety.IsPureOmegaFinitelyBased ∧ ¬ ∃ S
  : Set MonoidIdentity, ∀ (M : Type) [Monoid M] [Finite M], leePseudovariety.Mem M →
  (leeAperiodicPseudovariety.Mem M ↔ ∀ p ∈ S, p.toPseudoidentity.Holds M) := by
  refine ⟨aperiodic_subpseudovariety_isPureOmegaFinitelyBased _ fun _ _ _ h => h, ?_⟩
  classical
  rintro ⟨S, hiff⟩
  have hTB : ∀ B : ℕ, leeAperiodicPseudovariety.Mem (TN B) := fun B =>
    ⟨⟨fun x h y t => by simp [mul_comm, mul_left_comm],
      fun x h y t => by simp [mul_comm, mul_left_comm]⟩, fun x => ⟨B + 1, by
      by_cases h0 : x.val.1 = 0
      · have hx : x = 1 := congrArg TN.mk (Fin.ext h0); simp [hx]
      · have hlb : ∀ q : ℕ, min (B + 1) q ≤ (x ^ q).val.1 := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [pow_succ]; change _ ≤ min (B + 1) ((x ^ q).val.1 + x.val.1); omega
        have h1 := hlb (B + 1); have h2 := hlb (B + 2)
        have := (x ^ (B + 1)).val.2; have := (x ^ (B + 2)).val.2
        have h1 : ∀ t, x ^ (B + 1 + t) = ⟨⟨min (B + 1) ((B + 1 + t) * x.val.1), by omega⟩⟩ := by
          have hp : ∀ q, (x ^ q).val.1 = min (B + 1) (q * x.val.1) := fun q => by
            induction q with
            | zero => change 0 = _; simp
            | succ q ih => rw [pow_succ]; change min (B + 1) ((x ^ q).val.1 + x.val.1) = _; rw [ih,
                Nat.succ_mul]; omega
          exact fun t => congrArg TN.mk (Fin.ext (hp _))
        rw [h1 0, h1 1]; refine congrArg TN.mk (Fin.ext ?_); dsimp only
        rcases x.val with ⟨_ | xv, _⟩; · simp
        have hle1 : B + 1 ≤ (B + 1 + 0) * (xv + 1) := Nat.le_mul_of_pos_right (B + 1) (Nat.succ_pos
            xv)
        have hle2 : B + 1 ≤ (B + 1 + 1) * (xv + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right
            (B + 2) (Nat.succ_pos xv))
        rw [Nat.min_eq_left hle1, Nat.min_eq_left hle2]⟩⟩
  have hw_cnt : ∀ {n : ℕ} (B : ℕ) (i : Fin n) (w : List (Fin n)), (w.map fun j => @ite _ (j = i)
    (instDecidableEqFin n j i) (truncGen B) 1).prod = truncGen B ^ w.count i := by
    intro n B i w; induction w with
    | nil => simp
    | cons j ws ih =>
      by_cases hji : j = i
      · subst hji; simp [ih, pow_succ, mul_comm]
      · simp [hji, ih]
  let _ : NeZero 2 := ⟨by omega⟩
  have hc2_lee : leePseudovariety.Mem (CG 2) :=
    ⟨fun x h y t => by simp [mul_comm, mul_left_comm],
     fun x h y t => by simp [mul_comm, mul_left_comm]⟩
  have hc2_all : ∀ p ∈ S, p.toPseudoidentity.Holds (CG 2) := fun p hp a => by
    have hcnt : ∀ i : Fin p.arity, p.lhs.count i = p.rhs.count i := fun i => by
      let B := p.lhs.count i + p.rhs.count i
      let fb : Fin p.arity → TN B := fun j => @ite _ (j = i) (instDecidableEqFin _ j i) (truncGen
          B) 1
      have h : (p.lhs.map fb).prod = (p.rhs.map fb).prod := (hiff (TN B) (hTB B).1).mp (hTB B) p
          hp fb
      have hv := congrArg (fun z : TN B => z.val.1) ((hw_cnt B i p.lhs).symm.trans (h.trans
          (hw_cnt B i p.rhs)))
      rw [trG_pow, trG_pow] at hv; omega
    have hperm : p.lhs.Perm p.rhs := List.perm_iff_count.mpr hcnt; exact (hperm.map a).prod_eq
  rcases ((hiff (CG 2) hc2_lee).mpr hc2_all).2 ⟨1⟩ with ⟨k, hk⟩
  have hv := congrArg CG.val hk; simp only [cyP, mul_one, Nat.cast_succ] at hv
  exact one_ne_zero (α := ZMod 2) (add_left_cancel (a := (k : ZMod 2)) (hv.symm.trans (add_zero
      _).symm))

/-- Code for the Type `(1_ℤ)` pure `ω`-identity `x h x^ω = x^2 h x^ω`. -/
def limitSigmaCode : Type1OmegaZCode where
  lhs := [.fin 1, .inf 0]
  rhs := [.fin 2, .inf 0]
  len_eq := rfl
  nonempty := List.cons_ne_nil _ _

/-- The aperiodic subpseudovariety `U_∞ = V_fin ∩ Ap ∩ [[x h x^ω = x^2 h x^ω]]`. -/
noncomputable def limitSigmaPseudovariety : MonoidPseudovariety where
  Mem M _ _ := SatisfiesStar M ∧ IsAperiodicMonoid M ∧ limitSigmaCode.toPseudoidentity.Holds M
  unit_mem := ⟨leePseudovariety.unit_mem, leeAperiodicPseudovariety.unit_mem.2, fun _ =>
    Subsingleton.elim _ _⟩
  submonoid_mem f hf hN :=
    let p := limitSigmaCode.toPseudoidentity
    let h0 := leeAperiodicPseudovariety.submonoid_mem f hf ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => hf ((p.lhs.map_hom f a).trans ((hN.2.2 (f ∘ a)).trans (p.rhs.map_hom f
        a).symm))⟩
  quotient_mem f hf hM :=
    let p := limitSigmaCode.toPseudoidentity
    let h0 := leeAperiodicPseudovariety.quotient_mem f hf ⟨hM.1, hM.2.1⟩
    ⟨h0.1, h0.2, fun b =>
      let a := fun i => open scoped Classical in Classical.choose (hf (b i))
      let ha : f ∘ a = b := funext fun i => open scoped Classical in Classical.choose_spec (hf (b
          i))
      ha ▸ (p.lhs.map_hom f a).symm.trans ((congrArg f (hM.2.2 a)).trans (p.rhs.map_hom f a))⟩
  prod_mem hM hN :=
    let p := limitSigmaCode.toPseudoidentity
    let π₁ : _ →* _ := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
    let π₂ : _ →* _ := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩
    let h0 := leeAperiodicPseudovariety.prod_mem ⟨hM.1, hM.2.1⟩ ⟨hN.1, hN.2.1⟩
    ⟨h0.1, h0.2, fun a => Prod.ext ((p.lhs.map_hom π₁ a).trans ((hM.2.2 (π₁ ∘ a)).trans
      (p.rhs.map_hom π₁ a).symm)) ((p.lhs.map_hom π₂ a).trans ((hN.2.2 (π₂ ∘ a)).trans
      (p.rhs.map_hom π₂ a).symm))⟩
private inductive LM (k : ℕ) : Type
  | xp : Fin (k + 1) → LM k
  | xh : Fin 3 → Fin (k + 1) → LM k
  | zero : LM k
private def mXh (k : ℕ) (mg : Bool) (a b : ℕ) : LM k := .xh ⟨if mg = true then if min k b = k ∧ 1
  ≤ a then 1 else min 2 a else min 2 a,
    by split_ifs <;> omega⟩ ⟨min k b, by omega⟩
private def lMl (k : ℕ) (mg : Bool) : LM k → LM k → LM k
  | .zero, _ | _, .zero | .xh _ _, .xh _ _ => .zero
  | .xp a, .xp b => .xp ⟨min k (a.1 + b.1), by omega⟩
  | .xp a, .xh c d => mXh k mg (a.1 + c.1) d.1
  | .xh c d, .xp b => mXh k mg c.1 (d.1 + b.1)
private structure LW (k : ℕ) (mg : Bool) where
  val : LM k
  ok : mg = true → ∀ c d, val = .xh c d → d.1 = k → c.1 ≤ 1
private instance (k : ℕ) (mg : Bool) : Finite (LW k mg) := Finite.of_surjective
    (fun s : Option (Fin (k + 1) ⊕ Fin 3 × Fin (k + 1)) => match s with
      | none => ⟨.zero, fun _ _ _ h => by cases h⟩
      | some (.inl a) => ⟨.xp a, fun _ _ _ h => by cases h⟩
      | some (.inr (c, d)) => if h : mg = true → d.1 = k → c.1 ≤ 1
          then ⟨.xh c d, fun hm _ _ he => by cases he; exact h hm⟩
          else ⟨.zero, fun _ _ _ he => by cases he⟩)
    (fun ⟨v, ho⟩ => match v, ho with
      | .zero, _ => ⟨none, rfl⟩
      | .xp a, _ => ⟨some (.inl a), rfl⟩
      | .xh c d, ho => ⟨some (.inr (c, d)), by dsimp; rw [dif_pos fun hm hd => ho hm c d rfl hd]⟩)
private lemma mXO (k : ℕ) (mg : Bool) (a b : ℕ) : mg = true → ∀ c d, mXh k mg a b = .xh c d →
  d.1 = k → c.1 ≤ 1 := by
  rintro rfl c d he hd; rcases LM.xh.inj he with ⟨rfl, rfl⟩
  simp only [↓reduceIte] at hd ⊢; split_ifs with h
  · omega
  · have : a = 0 := by omega
    omega
private lemma LW.ext {k : ℕ} {mg : Bool} {u v : LW k mg} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl
private lemma limMul_ok (k : ℕ) (mg : Bool) (u v : LM k) : mg = true → ∀ c d, lMl k mg u v =
  .xh c d → d.1 = k → c.1 ≤ 1 := by
  cases u <;> cases v <;> dsimp only [lMl] <;>
    first | exact mXO k mg _ _ | (intro _ _ _ h; cases h)
private instance instMonLW (k : ℕ) [hk : Fact (2 ≤ k)] (mg : Bool) : Monoid (LW k mg) where
  one := ⟨.xp 0, fun _ _ _ h => by cases h⟩
  mul x y := ⟨lMl k mg x.val y.val, limMul_ok k mg x.val y.val⟩
  one_mul x := LW.ext <| by
    have := hk.out; rcases x with ⟨v, ho⟩; cases v with
    | zero => rfl
    | xp a => exact congrArg LM.xp (Fin.ext (by dsimp; omega))
    | xh c d =>
      change mXh k mg (0 + c.1) d.1 = .xh c d
      dsimp only [mXh]; rw [LM.xh.injEq, Fin.ext_iff, Fin.ext_iff]; refine ⟨?_, by dsimp; omega⟩
      dsimp; split_ifs with h₁ h₂
      · have := ho h₁ c d rfl (by omega); have := c.2; omega
      · have := c.2; omega
      · have := c.2; omega
  mul_one x := LW.ext <| by
    have := hk.out; rcases x with ⟨v, ho⟩; cases v with
    | zero => rfl
    | xp a => exact congrArg LM.xp (Fin.ext (by dsimp; omega))
    | xh c d =>
      change mXh k mg c.1 (d.1 + 0) = .xh c d
      dsimp only [mXh]; rw [LM.xh.injEq, Fin.ext_iff, Fin.ext_iff]; refine ⟨?_, by dsimp; omega⟩
      dsimp; split_ifs with h₁ h₂
      · have := ho h₁ c d rfl (by omega); have := c.2; omega
      · have := c.2; omega
      · have := c.2; omega
  mul_assoc x y z := LW.ext <| by
    have := hk.out
    change lMl k mg (lMl k mg x.val y.val) z.val = lMl k mg x.val (lMl k mg y.val z.val)
    cases x.val <;> cases y.val <;> cases z.val <;> dsimp only [lMl, mXh] <;>
      first | rfl |
        (simp only [LM.xp.injEq, LM.xh.injEq, Fin.ext_iff]
         first | omega | (refine ⟨?_, by omega⟩; split_ifs <;> omega))
private inductive LS : Type
  | xp (s : ℕ) | xh (l r : ℕ) | zero
private def lSM : LS → LS → LS
  | .xp a, .xp b => .xp (a + b)
  | .xp a, .xh l r => .xh (a + l) r
  | .xh l r, .xp b => .xh l (r + b)
  | _, _ => .zero
private def lST (k : ℕ) (mg : Bool) : LS → LM k
  | .xp s => .xp ⟨min k s, by omega⟩
  | .xh l r => mXh k mg l r
  | .zero => .zero
private lemma lM0 (k : ℕ) (hk : 2 ≤ k) (mg : Bool) (u v : LS) : lMl k mg (lST k mg u)
  (lST k mg v) = lST k mg (lSM u v) := by
  cases mg <;> cases u <;> cases v <;> first | rfl |
    (dsimp only [lST, lSM, lMl, mXh]
     first
     | (exact congrArg LM.xp (Fin.ext (by dsimp; omega)))
     | (refine congrArg₂ LM.xh (Fin.ext ?_) (Fin.ext (by dsimp; omega))
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; first | omega | (split_ifs <;>
            omega)))

/-- Strict non-equationality even inside `V_fin ∩ Ap`. -/
theorem subpseudovariety_not_equational_in_aperiodic : limitSigmaPseudovariety.IsSub
  leeAperiodicPseudovariety ∧ limitSigmaPseudovariety.IsPureOmegaFinitelyBased ∧ ¬ ∃ S : Set
  MonoidIdentity, ∀ (M : Type) [Monoid M] [Finite M], leeAperiodicPseudovariety.Mem M →
  (limitSigmaPseudovariety.Mem M ↔ ∀ p ∈ S, p.toPseudoidentity.Holds M) := by
  have hsub : limitSigmaPseudovariety.IsSub leeAP := fun _ _ _ h => ⟨h.1, h.2.1⟩
  refine ⟨hsub, aperiodic_subpseudovariety_isPureOmegaFinitelyBased _ hsub, ?_⟩
  classical
  rintro ⟨S, hiff⟩
  have hpow : ∀ (k : ℕ) [hk : Fact (2 ≤ k)] (mg : Bool) (x : LW k mg) (m : ℕ), 2 ≤ m →
      (x ^ m).val = match x.val with
        | .xp a => .xp ⟨min k (m * a.1), by omega⟩ | _ => .zero := by
    intro k hk mg x m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hmv : ∀ u v : LW k mg, (u * v).val = lMl k mg u.val v.val := fun _ _ => rfl
    induction d with
    | zero => rw [Nat.add_zero, pow_two, hmv]; cases x.val <;> simp [lMl, Nat.two_mul]
    | succ d ih =>
      rw [show 2 + (d + 1) = (2 + d) + 1 by omega, pow_succ, hmv, ih (by omega)]
      cases x.val <;> first | rfl |
        (simp only [lMl, LM.xp.injEq, Fin.ext_iff, Nat.succ_mul]; omega)
  have hω : ∀ (k : ℕ) [hk : Fact (2 ≤ k)] (mg : Bool) (x : LW k mg), omegaPow 0 x = x ^ k := fun k
    hk mg x => by
    have hk2 := hk.out; have hper : ∀ r ≥ k, x ^ (r + 1) = x ^ r := fun r hr => by
      have : (x ^ (r + 1)).val = (x ^ r).val := by
        rw [hpow k mg x (r + 1) (by omega), hpow k mg x r (by omega)]
        cases x.val <;> simp only [LM.xp.injEq, Fin.ext_iff]
        rename_i a; by_cases ha : a.1 = 0; · simp [ha]
        have : k ≤ r * a.1 := le_trans hr (Nat.le_mul_of_pos_right r (by omega))
        have : k ≤ (r + 1) * a.1 := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        omega
      exact (match x ^ (r + 1), x ^ r, this with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
    exact opP 0 x Nat.one_pos hper (le_refl k) Nat.modEq_one
  have hap : ∀ (k : ℕ) [hk : Fact (2 ≤ k)] (mg : Bool), leeAperiodicPseudovariety.Mem (LW k mg) :=
    fun k hk mg => by
    have hk2 := hk.out; have hst : SatSt (LW k mg) := by
      let toS : LW k mg → LS := fun u => match u.val with
        | .xp a => .xp a.1 | .xh c d => .xh c.1 d.1 | .zero => .zero
      have hto : ∀ u : LW k mg, u.val = lST k mg (toS u) := fun ⟨v, ho⟩ => by
        cases v with
        | zero => rfl
        | xp a => exact congrArg LM.xp (Fin.ext (by dsimp; omega))
        | xh c d =>
          dsimp only [toS, lST, mXh]; rw [LM.xh.injEq, Fin.ext_iff, Fin.ext_iff]
          refine ⟨by
            dsimp; split_ifs with h₁ h₂
            · have := ho h₁ c d rfl (by omega); omega
            · have := c.2; omega
            · have := c.2; omega, by dsimp; omega⟩
      have hm2 : ∀ u v : LW k mg, (u * v).val = lMl k mg u.val v.val := fun _ _ => rfl
      have hsm := lM0 k hk2 mg
      have hsym1 : ∀ x h y t : LS, lSM (lSM (lSM (lSM (lSM x h) x) y) t) y =
          lSM (lSM (lSM (lSM (lSM x h) y) x) t) y := by
        intro x h y t; cases x <;> cases h <;> cases y <;> cases t <;>
          dsimp only [lSM] <;> first | rfl | exact congrArg LS.xp (by omega) |
            exact congrArg₂ LS.xh (by omega) (by omega)
      have hsym2 : ∀ x h y t : LS, lSM (lSM (lSM (lSM (lSM x h) y) t) x) y =
          lSM (lSM (lSM (lSM (lSM x h) y) t) y) x := by
        intro x h y t; cases x <;> cases h <;> cases y <;> cases t <;>
          dsimp only [lSM] <;> first | rfl | exact congrArg LS.xp (by omega) |
            exact congrArg₂ LS.xh (by omega) (by omega)
      refine ⟨fun x h y t => LW.ext ?_, fun x h y t => LW.ext ?_⟩
      · simp only [hm2, hto x, hto h, hto y, hto t, hsm]; exact congrArg _ (hsym1 _ _ _ _)
      · simp only [hm2, hto x, hto h, hto y, hto t, hsm]; exact congrArg _ (hsym2 _ _ _ _)
    refine ⟨hst, fun x => ⟨k, ?_⟩⟩
    have : (x ^ k).val = (x ^ (k + 1)).val := by
      rw [hpow k mg x k hk2, hpow k mg x (k + 1) (by omega)]
      cases x.val <;> simp only [LM.xp.injEq, Fin.ext_iff]
      rename_i a; by_cases ha : a.1 = 0; · simp [ha]
      have := Nat.le_mul_of_pos_right k (by omega : 0 < a.1)
      have := Nat.le_mul_of_pos_right (k + 1) (by omega : 0 < a.1); omega
    exact (match x ^ k, x ^ (k + 1), this with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
  have hBk : ∀ (k : ℕ) [hk : Fact (2 ≤ k)], limitSigmaPseudovariety.Mem (LW k true) := by
    intro k hk; have hk2 := hk.out; refine ⟨(hap k true).1, (hap k true).2, ?_⟩
    rw [Type1OmegaZCode.h_iff]; refine ⟨rfl, fun x hs => ?_⟩
    let s0 : LW k true := hs ⟨0, by simp [limitSigmaCode]⟩
    dsimp only [limitSigmaCode, List.map, OmegaZExp.toProf, evalType1Word, ProfiniteExp.eval]
    rw [Int.cast_zero]; change x ^ 1 * (s0 * omegaPow 0 x) = x ^ 2 * (s0 * omegaPow 0 x)
    rw [pow_one]
    suffices (x * (s0 * omegaPow 0 x)).val = (x ^ 2 * (s0 * omegaPow 0 x)).val from
      match x * (s0 * omegaPow 0 x), x ^ 2 * (s0 * omegaPow 0 x), this with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    rw [hω k true x]; change lMl k true x.val (lMl k true s0.val (x ^ k).val) = lMl k true
      (x ^ 2).val (lMl k true s0.val (x ^ k).val)
    rw [hpow k true x k hk2, hpow k true x 2 (le_refl 2)]
    cases x.val with
    | zero => cases s0.val <;> rfl
    | xh _ _ => cases s0.val <;> rfl
    | xp a =>
      cases s0.val with
      | zero => rfl
      | xp b =>
        dsimp only [lMl]; apply congrArg LM.xp; apply Fin.ext; dsimp
        by_cases ha : a.1 = 0; · simp [ha]
        have := Nat.le_mul_of_pos_right k (by omega : 0 < a.1); omega
      | xh c d =>
        simp only [lMl, mXh, LM.xh.injEq, Fin.ext_iff, ↓reduceIte]
        by_cases ha : a.1 = 0; · simp [ha]
        have hkma : min k (k * a.1) = k := min_eq_left (Nat.le_mul_of_pos_right k (by omega))
        simp only [hkma, and_true]; split_ifs <;> omega
  let _ : Fact (2 ≤ 2) := ⟨le_refl 2⟩
  have hA2_mem : limitSigmaPseudovariety.Mem (LW 2 false) :=
    (hiff (LW 2 false) (hap 2 false)).mpr fun p hp a => by
    let sym : Fin p.arity → LS := fun i => match (a i).val with
      | .xp b => .xp b.1 | .xh c d => .xh c.1 d.1 | .zero => .zero
    let evalW : List (Fin p.arity) → LS := fun w => (w.map sym).foldl lSM (.xp 0)
    have hspec : ∀ (k : ℕ) [hk : Fact (2 ≤ k)] (mg : Bool) (b : Fin p.arity → LW k mg), (∀ i, (b
      i).val = lST k mg (sym i)) → ∀ w : List (Fin p.arity), ((w.map b).prod).val = lST k mg
      (evalW w) := by
      intro k hk mg b hb w
      have okS (u : LS) : ∀ h : mg = true, ∀ c d, lST k mg u = .xh c d → d.1 = k → c.1 ≤ 1 := by
        cases u
        · intro _ _ _ h; cases h
        · exact mXO k mg _ _
        · intro _ _ _ h; cases h
      have hgo : ∀ (acc : LS) (ws : List (Fin p.arity)),
          (ws.map b).foldl (· * ·) ⟨lST k mg acc, okS acc⟩ =
          ⟨lST k mg ((ws.map sym).foldl lSM acc), okS _⟩ := by
        intro acc ws; induction ws generalizing acc with
        | nil => rfl
        | cons i ws ih =>
          simp only [List.map_cons, List.foldl_cons]
          have h1 : (⟨lST k mg acc, okS acc⟩ * b i : LW k mg) =
              ⟨lST k mg (lSM acc (sym i)), okS _⟩ := by
            exact LW.ext (by
              change lMl k mg (lST k mg acc) (b i).val = _; rw [hb i, lM0 k hk.out mg])
          rw [h1]; exact ih _
      have hfl : (w.map b).prod = (w.map b).foldl (· * ·) 1 := by
        have : ∀ (ls : List (LW k mg)) (u : LW k mg), ls.foldl (· * ·) u = u * ls.prod := by
          intro ls; induction ls with
          | nil => intro u; simp
          | cons z zs ih => intro u; simp [ih, mul_assoc]
        rw [this, one_mul]
      have h1e : (1 : LW k mg) = ⟨lST k mg (.xp 0), by
          intro _ _ _ h; cases h⟩ := LW.ext (by dsimp [lST]; exact congrArg LM.xp (Fin.ext
              (by simp)))
      rw [hfl, h1e]; exact congrArg LW.val (hgo (.xp 0) w)
    have hbd : ∀ w : List (Fin p.arity), match evalW w with
        | .xp s => s ≤ 2 * w.length | .xh _ r => r ≤ 2 * w.length | .zero => True := fun w => by
      have hs_bd : ∀ i, match sym i with | .xp s => s ≤ 2 | .xh _ r => r ≤ 2 | .zero => True := by
        intro i; dsimp only [sym]; cases (a i).val <;> simp; all_goals omega
      have hgo : ∀ (acc : LS) (ws : List (Fin p.arity)) (B : ℕ),
          (match acc with | .xp s => s ≤ B | .xh _ r => r ≤ B | .zero => True) →
          match (ws.map sym).foldl lSM acc with
          | .xp s => s ≤ B + 2 * ws.length | .xh _ r => r ≤ B + 2 * ws.length | .zero => True := by
        intro acc ws; induction ws generalizing acc with
        | nil => intro B h; simpa using h
        | cons i ws ih =>
          intro B h; have hi := hs_bd i; simp only [List.map_cons, List.foldl_cons,
              List.length_cons]
          have hst : match lSM acc (sym i) with
              | .xp s => s ≤ B + 2 | .xh _ r => r ≤ B + 2 | .zero => True := by
            cases ha' : acc <;> cases hi' : sym i <;> rw [ha'] at h <;> rw [hi'] at hi <;>
              dsimp only [lSM] <;> first | trivial | omega
          have h2 := ih (lSM acc (sym i)) (B + 2) hst
          cases hfl' : (ws.map sym).foldl lSM (lSM acc (sym i)) <;>
            rw [hfl'] at h2 <;> first | trivial | omega
      simpa using hgo (.xp 0) w 0 (le_refl 0)
    let k : ℕ := 2 * (p.lhs.length + p.rhs.length) + 3
    let _ : Fact (2 ≤ k) := ⟨by omega⟩
    let b : Fin p.arity → LW k true := fun i =>
      ⟨lST k true (sym i), by
        cases sym i <;> dsimp only [lST] <;>
          first | exact mXO k true _ _ | (intro _ _ _ h; cases h)⟩
    have hpk := congrArg LW.val ((hiff (LW k true) (hap k true)).mp (hBk k) p hp b)
    change ((p.lhs.map b).prod).val = ((p.rhs.map b).prod).val at hpk
    rw [hspec k true b (fun _ => rfl) p.lhs, hspec k true b (fun _ => rfl) p.rhs] at hpk
    have ha_sym : ∀ i, (a i).val = lST 2 false (sym i) := fun i => by
      dsimp only [sym]; cases (a i).val <;> simp [lST, mXh, Fin.ext_iff] <;> omega
    change (p.lhs.map a).prod = (p.rhs.map a).prod
    suffices hve : ((p.lhs.map a).prod).val = ((p.rhs.map a).prod).val from
      match (p.lhs.map a).prod, (p.rhs.map a).prod, hve with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    let _ : Fact (2 ≤ 2) := ⟨le_refl 2⟩
    refine (@hspec 2 ⟨le_refl 2⟩ false a ha_sym p.lhs).trans (Eq.trans ?_ (@hspec 2 ⟨le_refl 2⟩
        false a ha_sym p.rhs).symm)
    have hbl := hbd p.lhs; have hbr := hbd p.rhs
    cases hl : evalW p.lhs <;> cases hr : evalW p.rhs <;>
      rw [hl] at hbl hpk <;> rw [hr] at hbr hpk <;> first | (cases hpk) | skip
    · simp only [lST, LM.xp.injEq, Fin.ext_iff] at hpk ⊢; dsimp only at hbl hbr; omega
    · simp only [lST, mXh, LM.xh.injEq, Fin.ext_iff, Bool.false_eq_true, ↓reduceIte] at hpk ⊢
      dsimp only at hbl hbr; rcases hpk with ⟨h1, h2⟩; split_ifs at h1 <;> omega
  have hbad := ((Type1OmegaZCode.h_iff limitSigmaCode _).mp hA2_mem.2.2).2
    ⟨.xp 1, fun _ _ _ h => by cases h⟩ (fun _ => ⟨.xh 0 0, fun hm _ _ _ => nomatch hm⟩)
  dsimp only [limitSigmaCode, List.map, OmegaZExp.toProf, evalType1Word, ProfiniteExp.eval] at hbad
  rw [pow_one, Int.cast_zero, hω 2 false] at hbad
  let x1 : LW 2 false := ⟨.xp 1, fun _ _ _ h => by cases h⟩
  let h0 : LW 2 false := ⟨.xh 0 0, fun hm _ _ _ => nomatch hm⟩
  change x1 * (h0 * x1 ^ 2) = x1 ^ 2 * (h0 * x1 ^ 2) at hbad
  have hx2 : (x1 ^ 2).val = .xp 2 := hpow 2 false x1 2 (le_refl 2)
  have hv : lMl 2 false x1.val (lMl 2 false h0.val (x1 ^ 2).val) = lMl 2 false (x1 ^ 2).val
    (lMl 2 false h0.val (x1 ^ 2).val) := congrArg LW.val hbad
  rw [hx2] at hv; dsimp only [x1, h0, lMl] at hv
  have := congrArg Fin.val (LM.xh.inj hv).1; simp at this
private def pOmDep {n : ℕ} : POmTm n → ℕ
  | .one | .var _ => 0 | .mul s t => max (pOmDep s) (pOmDep t) + 1
  | .omega s => pOmDep s + 1
theorem subpseudovariety_lattice_cardinalities : Cardinal.mk (Subpseudovariety leePseudovariety) =
  Cardinal.continuum ∧ Cardinal.mk (Subpseudovariety leeAperiodicPseudovariety) = Cardinal.aleph0 :=
  by
  classical
  have hcomm_st : ∀ {M : Type} [Monoid M], (∀ x y : M, x * y = y * x) → SatSt M :=
    fun hc => ⟨fun x u y t => by simp only [mul_assoc]; rw [← mul_assoc x y, hc x y, mul_assoc],
               fun x u y t => by simp only [mul_assoc]; rw [hc x y]⟩
  constructor
  · apply le_antisymm
    · let emb : Subpseudovariety leePV → Set (ULift.{1} (PFM 0)) :=
        fun W => {s | @MonoidPseudovariety.Mem W.1 (FCr s.down.size) s.down.mon inferInstance}
      have hinj : Function.Injective emb := fun W₁ W₂ he => Subtype.ext (MonoidPseudovariety.ext fun
        M _ _ => by
          rcases sk0 M with ⟨k, inst, ⟨e, hmul⟩⟩; let _ : Monoid (FCr k) := inst
          let f : FCr k →* M :=
            { toFun := e, map_mul' := hmul, map_one' := by
                rcases e.surjective 1 with ⟨u, hu⟩
                have h1 := hmul u 1
                rwa [show inst.mul u 1 = u from inst.mul_one u, hu, one_mul, eq_comm] at h1 }
          let s : ULift.{1} (PFM 0) := ⟨⟨k, inst, Fin.elim0⟩⟩
          have hW : ∀ W : Subpseudovariety leePV, W.1.Mem M ↔ s ∈ emb W := fun W =>
            ⟨W.1.submonoid_mem f e.injective, W.1.quotient_mem f e.surjective⟩
          exact (hW W₁).trans ((Set.ext_iff.mp he s).trans (hW W₂).symm))
      calc Cardinal.mk (Subpseudovariety leePV)
          ≤ Cardinal.mk (Set (ULift.{1} (PFM 0))) := Cardinal.mk_le_of_injective hinj
        _ = 2 ^ Cardinal.mk (ULift.{1} (PFM 0)) := Cardinal.mk_set
        _ ≤ 2 ^ Cardinal.aleph0.{1} := Cardinal.power_le_power_left (by simp : (2 : Cardinal.{1}) ≠
          0) Cardinal.mk_le_aleph0
        _ = Cardinal.continuum.{1} := Cardinal.two_power_aleph0
    · let Primes := ULift.{1} {p : ℕ // Nat.Prime p}
      have hper_one : ∀ {M : Type} [Monoid M] [Finite M], (∀ x : M, omegaPow 0 x = 1) → ∀ (x : M) (m
        : ℕ), x ^ m = 1 ↔ elemPeriod x ∣ m := fun h1 x m => by
        let d := elemPeriod x; let _ : NeZero d := ⟨(epP x).ne'⟩
        have heq : x ^ m = omegaPow (m : ZHat) x := by
          rw [← one_mul (x ^ m), ← h1 x, opK, zero_add]
        rw [heq, ← h1 x, op0, rzk, ZMod.natCast_eq_zero_iff]
      let gp : Set Primes → Subpseudovariety leePV := fun P =>
        ⟨{ Mem := fun M _ _ => (∀ x y : M, x * y = y * x) ∧ (∀ x : M, omegaPow 0 x = 1) ∧ ∀ (p : {q
          : ℕ // Nat.Prime q}) (x : M), p.1 ∣ elemPeriod x → ULift.up p ∈ P
           unit_mem := ⟨fun _ _ => rfl, fun _ => rfl, fun p x hp =>
             absurd (Nat.le_of_dvd Nat.one_pos (by
               have : elemPeriod x ∣ 1 := (hper_one (fun _ => rfl) x 1).mp rfl
               exact dvd_trans hp this)) (not_le_of_gt p.2.one_lt)⟩
           submonoid_mem := fun f hf ⟨hc, h1, hP⟩ =>
             ⟨fun x y => hf (by simp [hc]), fun x => hf (by rw [map_omP, h1, map_one]), fun p x hp
               => hP p (f x) (dvd_trans hp ((hper_one (fun z => hf (by rw [map_omP, h1, map_one])) x
               _).mp (hf (by rw [map_pow, (hper_one h1 (f x) _).mpr dvd_rfl, map_one]))))⟩
           quotient_mem := fun f hf ⟨hc, h1, hP⟩ =>
             ⟨fun x y => by rcases hf x with ⟨a, rfl⟩; rcases hf y with ⟨b, rfl⟩; simp [← map_mul,
                 hc a b],
              fun y => by rcases hf y with ⟨x, rfl⟩; rw [← map_omP, h1, map_one],
              fun p y hp => by
                rcases hf y with ⟨x, rfl⟩
                exact hP p x (dvd_trans hp ((hper_one
                  (fun z => by rcases hf z with ⟨a, rfl⟩; rw [← map_omP, h1, map_one])
                  (f x) _).mp (by rw [← map_pow, (hper_one h1 x _).mpr dvd_rfl, map_one])))⟩
           prod_mem := fun {A B} _ _ _ _ ⟨hc1, ha1, hP1⟩ ⟨hc2, ha2, hP2⟩ =>
             let ha : ∀ z : A × B, omegaPow 0 z = 1 := fun z => Prod.ext
               ((map_omP 0 (MonoidHom.fst A B) z).trans (ha1 z.1))
               ((map_omP 0 (MonoidHom.snd A B) z).trans (ha2 z.2))
             ⟨fun x y => Prod.ext (hc1 x.1 y.1) (hc2 x.2 y.2), ha, fun p x hp => (p.2.dvd_mul.mp
               (dvd_trans hp ((hper_one ha x _).mp (Prod.ext ((hper_one ha1 x.1 _).mpr
               (dvd_mul_right _ _)) ((hper_one ha2 x.2 _).mpr (dvd_mul_left _ _)))))).elim (hP1 p
               x.1) (hP2 p x.2)⟩ },
         fun _ _ _ h => hcomm_st h.1⟩
      have hinj : Function.Injective gp := fun P₁ P₂ he => Set.ext fun ⟨p⟩ => by
        let _ : NeZero p.1 := ⟨p.2.ne_zero⟩
        have hmem : ∀ P : Set Primes, (gp P).1.Mem (CG p.1) ↔ ULift.up p ∈ P := fun P => by
          have hcext : ∀ {u v : CG p.1}, u.val = v.val → u = v | ⟨_⟩, ⟨_⟩, rfl => rfl
          have hc1 : ∀ x : CG p.1, omegaPow 0 x = 1 := fun x =>
            hcext (by rw [cyc_omP p.1 p.2.pos 0 x, rz0, zero_mul]; rfl)
          refine ⟨fun h => h.2.2 p ⟨1⟩ ?_, fun hp => ⟨mul_comm, hc1, fun q x hq => ?_⟩⟩
          · have hnd : ¬ elemPeriod (⟨1⟩ : CG p.1) ∣ 1 := fun hd => p.2.ne_one (by
              have hv := congrArg CG.val ((hper_one hc1 ⟨1⟩ 1).mpr hd)
              rw [pow_one] at hv; exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 p.1).mp (by
                rwa [Nat.cast_one])))
            have hdv : elemPeriod (⟨1⟩ : CG p.1) ∣ p.1 := (hper_one hc1 ⟨1⟩ p.1).mp (hcext
              ((cyP p.1 ⟨1⟩ p.1).trans (by simp; rfl)))
            rcases (Nat.dvd_prime p.2).mp hdv with h1 | hp'
            · exact (hnd (h1 ▸ dvd_rfl)).elim
            · rw [hp']
          · have hdv : elemPeriod x ∣ p.1 := (hper_one hc1 x p.1).mp (hcext ((cyP p.1 x
            p.1).trans (by simp; rfl)))
            have hqp : q = p := Subtype.ext (((Nat.dvd_prime p.2).mp (dvd_trans hq
                hdv)).resolve_left q.2.ne_one)
            exact hqp ▸ hp
        have h1 := hmem P₁; have h2 := hmem P₂; rw [he] at h1; exact h1.symm.trans h2
      have hinf : Infinite {p : ℕ // Nat.Prime p} := Nat.infinite_setOfPred_prime.to_subtype
      have hcard_p : Cardinal.mk Primes = Cardinal.aleph0.{1} := by
        rw [Cardinal.mk_uLift, Cardinal.mk_eq_aleph0, Cardinal.lift_aleph0]
      calc Cardinal.continuum.{1} = 2 ^ Cardinal.mk Primes := by
            rw [hcard_p, Cardinal.two_power_aleph0]
        _ = Cardinal.mk (Set Primes) := Cardinal.mk_set.symm
        _ ≤ Cardinal.mk (Subpseudovariety leePV) := Cardinal.mk_le_of_injective hinj
  · apply le_antisymm
    · have hcnt_t : ∀ n : ℕ, Countable (POmTm n) := fun n => by
        let dep : POmTm n → ℕ := pOmDep
        have hfin : ∀ d : ℕ, Finite {t : POmTm n // dep t ≤ d} := fun d => by
          induction d with
          | zero =>
            refine Finite.of_surjective (fun o : Option (Fin n) => match o with
              | none => (⟨.one, le_rfl⟩ : {t : POmTm n // dep t ≤ 0})
              | some i => ⟨.var i, le_rfl⟩) fun ⟨t, ht⟩ => ?_
            cases t with
            | one => exact ⟨none, rfl⟩
            | var i => exact ⟨some i, rfl⟩
            | mul s u => change max (dep s) (dep u) + 1 ≤ 0 at ht; omega
            | omega s => change dep s + 1 ≤ 0 at ht; omega
          | succ d ih =>
            have hstep : ∀ (P : Type) [Finite P] (g : P → {t : POmTm n // dep t ≤ d}),
              Function.Surjective g → Finite {t : POmTm n // dep t ≤ d + 1} :=
              fun P _ g hg => Finite.of_surjective (fun x : Fin 3 × Option P × Option P => match x
                  with
                | (0, some u, _) => (⟨(g u).1, Nat.le_succ_of_le (g u).2⟩ : {t : POmTm n // dep t ≤
                    d + 1})
                | (1, some u, some v) => ⟨.mul (g u).1 (g v).1, Nat.add_le_add_right (max_le (g u).2
                    (g v).2) 1⟩
                | (2, some u, _) => ⟨.omega (g u).1, Nat.add_le_add_right (g u).2 1⟩
                | _ => ⟨.one, Nat.zero_le _⟩) fun ⟨t, ht⟩ => by
                cases t with
                | one => exact ⟨(0, none, none), rfl⟩
                | var i =>
                  rcases hg ⟨.var i, Nat.zero_le d⟩ with ⟨u, hu⟩
                  exact ⟨(0, some u, none), Subtype.ext (by dsimp; exact congrArg Subtype.val hu)⟩
                | mul s v =>
                  have hs := max_le_iff.mp (Nat.le_of_succ_le_succ ht)
                  rcases hg ⟨s, hs.1⟩ with ⟨u₁, h1⟩; rcases hg ⟨v, hs.2⟩ with ⟨u₂, h2⟩
                  exact ⟨(1, some u₁, some u₂), Subtype.ext (by
                    change PureOmegaTerm.mul (g u₁).1 (g u₂).1 = s.mul v
                    rw [congrArg Subtype.val h1, congrArg Subtype.val h2])⟩
                | omega s =>
                  rcases hg ⟨s, Nat.le_of_succ_le_succ ht⟩ with ⟨u, hu⟩
                  exact ⟨(2, some u, none), Subtype.ext (by
                    change PureOmegaTerm.omega (g u).1 = s.omega; rw [congrArg Subtype.val hu])⟩
            exact @hstep _ ih id Function.surjective_id
        exact Function.Surjective.countable (f := fun s : Σ d : ℕ, {t : POmTm n // dep t ≤ d} =>
          s.2.1) fun t => ⟨⟨dep t, t, le_rfl⟩, rfl⟩
      have _ : Countable POmId := by
        have _ := hcnt_t
        exact Function.Surjective.countable (f := fun s : Σ n : ℕ, POmTm n × POmTm n => (⟨s.1,
          s.2.1, s.2.2⟩ : POmId)) fun ⟨n, l, r⟩ => ⟨⟨n, l, r⟩, rfl⟩
      choose bas hbas using fun W : Subpseudovariety leeAP =>
        aperiodic_subpseudovariety_isPureOmegaFinitelyBased W.1 W.2
      have hinj : Function.Injective (fun W => ULift.up.{1} (bas W)) := fun W₁ W₂ he =>
        Subtype.ext (MonoidPseudovariety.ext fun M _ _ =>
          (hbas W₁ M).trans ((ULift.up.inj he) ▸ (hbas W₂ M).symm))
      exact le_trans (Cardinal.mk_le_of_injective hinj) Cardinal.mk_le_aleph0
    · let nk : ULift.{1} ℕ → Subpseudovariety leeAP := fun ⟨k⟩ =>
        ⟨{ Mem := fun M _ _ => (∀ x y : M, x * y = y * x) ∧ ∀ x : M, x ^ (k + 1) = x ^ (k + 2)
           unit_mem := ⟨fun _ _ => rfl, fun _ => rfl⟩
           submonoid_mem := fun f hf h =>
             ⟨fun x y => hf (by simp [h.1]), fun x => hf (by simp [map_pow, h.2 (f x)])⟩
           quotient_mem := fun f hf h =>
             ⟨fun x y => by rcases hf x with ⟨a, rfl⟩; rcases hf y with ⟨b, rfl⟩; simp [← map_mul,
                 h.1 a b],
              fun y => by rcases hf y with ⟨x, rfl⟩; simp [← map_pow, h.2 x]⟩
           prod_mem := fun h1 h2 =>
             ⟨fun x y => Prod.ext (h1.1 x.1 y.1) (h2.1 x.2 y.2), fun x => Prod.ext (h1.2 x.1) (h2.2
               x.2)⟩ },
         fun _ _ _ h => ⟨hcomm_st h.1, fun x => ⟨k + 1, h.2 x⟩⟩⟩
      have hsep : ∀ {u v : ℕ}, u < v → nk ⟨u⟩ ≠ nk ⟨v⟩ := fun {u v} huv he => by
        have hmem : (nk ⟨v⟩).1.Mem (TN (u + 1)) := ⟨mul_comm, fun x => by
          by_cases h0 : x.val.1 = 0
          · have hx : x = 1 := congrArg TN.mk (Fin.ext h0); simp [hx]
          · have hlb : ∀ q, min (u + 2) q ≤ (x ^ q).val.1 := fun q => by
              induction q with
              | zero => simp
              | succ q ih => rw [pow_succ]; change _ ≤ min (u + 2) ((x ^ q).val.1 + x.val.1); omega
            have h1 : u + 2 ≤ (x ^ (v + 1)).val.1 := le_trans (by omega) (hlb (v + 1))
            have h2 : u + 2 ≤ (x ^ (v + 2)).val.1 := le_trans (by omega) (hlb (v + 2))
            have h3 : (x ^ (v + 1)).val.1 < u + 1 + 2 := (x ^ (v + 1)).val.2
            have h4 : (x ^ (v + 2)).val.1 < u + 1 + 2 := (x ^ (v + 2)).val.2
            have heq : (x ^ (v + 1)).val.1 = (x ^ (v + 2)).val.1 := by omega
            exact (match x ^ (v + 1), x ^ (v + 2), Fin.ext heq with | ⟨_⟩, ⟨_⟩, rfl => rfl)⟩
        rw [← he] at hmem
        have hv := congrArg (fun z : TN (u + 1) => z.val.1) (hmem.2 (truncGen (u + 1)))
        rw [trG_pow, trG_pow] at hv; omega
      have hinj : Function.Injective nk := fun ⟨a⟩ ⟨b⟩ he => by
        rcases lt_trichotomy a b with h | rfl | h
        · exact (hsep h he).elim
        · rfl
        · exact (hsep h he.symm).elim
      calc Cardinal.aleph0.{1} = Cardinal.mk (ULift.{1} ℕ) := by
            rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ ≤ Cardinal.mk (Subpseudovariety leeAP) := Cardinal.mk_le_of_injective hinj

end Mathoverflow183044

open OMA.S_mo_183044 in
theorem OMA.solution : type_of% @OMA.S_mo_183044.main := by
  intro W hW
  classical
  let W₀ : Mathoverflow183044.MonoidPseudovariety :=
    { Mem := fun M _ _ => W.Mem M
      unit_mem := W.unit_mem
      submonoid_mem := W.submonoid_mem
      quotient_mem := W.quotient_mem
      prod_mem := W.prod_mem }
  rcases Mathoverflow183044.every_subpseudovariety_isFinitelyBased W₀ hW with ⟨B, hB⟩
  let toOMA : Mathoverflow183044.Pseudoidentity → Pseudoidentity := fun p =>
    { arity := p.arity
      lhs := { eval := p.lhs.eval, map_hom := p.lhs.map_hom }
      rhs := { eval := p.rhs.eval, map_hom := p.rhs.map_hom } }
  refine ⟨B.image toOMA, fun M _ _ => ?_⟩
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact hB M
