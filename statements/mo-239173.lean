import Mathlib.Init

/-!
# Mayer-Vietoris Long Exact Sequence for Orbifold Homology (`mo-239173`)

Formalizes the Mayer-Vietoris long exact sequence for orbifold homology
(defined as the homology of the classifying $\Delta$-set / diagonal nerve
$B\mathcal{G}$ of a simplicial / $\Delta$-groupoid $\mathcal{G}$, specializing
to the Borel construction $E\Gamma \times_\Gamma X$ for global quotient
orbifolds $[X/\Gamma]$), together with:
1. The general orbifold Mayer-Vietoris short exact sequence of chain complexes
   and long exact sequence in orbifold homology for any saturated open cover
   $\mathcal{G} = \mathcal{G}|_U \cup \mathcal{G}|_V$ and any abelian
   coefficient group $A$;
2. Specialization to global quotient orbifolds $[X/\Gamma]$ and $\Gamma$-invariant
   covers $X = U \cup V$;
3. Explicit separation of orbifold homology from coarse-space homology on the
   $\mathbb{Z}/2$-orbifold point $[\mathrm{pt}/(\mathbb{Z}/2)]$:
   $H_1^{\mathrm{orb}}([\mathrm{pt}/(\mathbb{Z}/2)]; \mathbb{Z}) \cong \mathbb{Z}/2$
   whereas $H_1(\mathrm{pt}; \mathbb{Z}) = 0$;
4. Non-vanishing of the Mayer-Vietoris connecting homomorphism $\partial_1 \ne 0$
   on the orbifold circle $[S^1/(\mathbb{Z}/2)]$.
-/

namespace OMA.S_mo_239173

/-! ## Section 1: Abelian Groups, Chain Complexes, and Homology -/

/-- An abelian group with explicit carrier and group laws. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Subtraction in an `AbGroup`. -/
def abSub (A : AbGroup) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Direct sum of two abelian groups. -/
def prodAb (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  add_assoc p q r := Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add p := Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero p := Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_comm p q := Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)
  add_left_neg p := Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)

/-- The additive group of integers `ℤ`. -/
def intAb : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- A non-negatively graded chain complex of abelian groups. -/
structure ChainComplex where
  grp : Nat → AbGroup
  d : ∀ n : Nat, AbHom (grp (n + 1)) (grp n)
  d_comp_d : ∀ (n : Nat) (x : (grp (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (grp n).zero

/-- A morphism of chain complexes. -/
structure ChainMap (C D : ChainComplex) where
  f : ∀ n : Nat, AbHom (C.grp n) (D.grp n)
  comm : ∀ (n : Nat) (x : (C.grp (n + 1)).Carrier),
    (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

/-- Cycle predicate in degree `n`. -/
def isCycle (C : ChainComplex) : ∀ n : Nat, (C.grp n).Carrier → Prop
  | 0, _ => True
  | n + 1, x => (C.d n).toFun x = (C.grp n).zero

/-- Type of `n`-cycles in a chain complex. -/
abbrev Cycle (C : ChainComplex) (n : Nat) : Type :=
  { x : (C.grp n).Carrier // isCycle C n x }

/-- Homology equivalence relation on `n`-cycles. -/
def Homologous (C : ChainComplex) (n : Nat) (z₁ z₂ : Cycle C n) : Prop :=
  ∃ b : (C.grp (n + 1)).Carrier, (C.d n).toFun b = abSub (C.grp n) z₁.1 z₂.1

/-- The `n`-th homology set `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (C : ChainComplex) (n : Nat) : Type :=
  Quot (Homologous C n)

private def abNegLaws (A : AbGroup) : PLift (
    (∀ a, A.add a (A.neg a) = A.zero) ∧
    (A.neg A.zero = A.zero) ∧
    (∀ a b, A.neg (A.add a b) = A.add (A.neg a) (A.neg b))) := PLift.up <| by
  have hr : ∀ a, A.add a (A.neg a) = A.zero := fun a => by rw [A.add_comm, A.add_left_neg]
  have hz : A.neg A.zero = A.zero := by
    have h := A.add_left_neg A.zero; rw [A.add_zero] at h; exact h
  have ha : ∀ a b, A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := fun a b => by
    have h1 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
          A.add_assoc (A.neg a) b (A.neg b), hr, A.add_zero, hr]
    calc A.neg (A.add a b)
        = A.add (A.neg (A.add a b)) A.zero := (A.add_zero _).symm
      _ = A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) := by rw [h1]
      _ = A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) := (A.add_assoc _ _ _).symm
      _ = A.add A.zero (A.add (A.neg a) (A.neg b)) := by rw [A.add_left_neg]
      _ = A.add (A.neg a) (A.neg b) := A.zero_add _
  exact ⟨hr, hz, ha⟩

private def abHomLaws {A B : AbGroup} (f : AbHom A B) : PLift (
    (f.toFun A.zero = B.zero) ∧ (∀ a, f.toFun (A.neg a) = B.neg (f.toFun a))) := PLift.up <| by
  have h0 : f.toFun A.zero = B.zero := by
    have h : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
      rw [← f.map_add, A.zero_add]
    have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
    exact h2
  have hn : ∀ a, f.toFun (A.neg a) = B.neg (f.toFun a) := fun a => by
    have h : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
      rw [← f.map_add, A.add_left_neg, h0]
    calc f.toFun (A.neg a)
        = B.add (f.toFun (A.neg a)) B.zero := (B.add_zero _).symm
      _ = B.add (f.toFun (A.neg a)) (B.add (f.toFun a) (B.neg (f.toFun a))) := by
            rw [(abNegLaws B).down.1]
      _ = B.add (B.add (f.toFun (A.neg a)) (f.toFun a)) (B.neg (f.toFun a)) := (B.add_assoc _ _ _).symm
      _ = B.add B.zero (B.neg (f.toFun a)) := by rw [h]
      _ = B.neg (f.toFun a) := B.zero_add _
  exact ⟨h0, hn⟩

/-- The `n`-th homology group `H_n(C)` as an `AbGroup`. -/
def homologyAb (C : ChainComplex) (n : Nat) : AbGroup :=
  let hcz : isCycle C n (C.grp n).zero := by
    cases n with
    | zero => trivial
    | succ k => exact (abHomLaws (C.d k)).down.1
  let hca : ∀ {x y : (C.grp n).Carrier}, isCycle C n x → isCycle C n y →
      isCycle C n ((C.grp n).add x y) := by
    intro x y hx hy
    cases n with
    | zero => trivial
    | succ k =>
      change (C.d k).toFun ((C.grp (k + 1)).add x y) = (C.grp k).zero
      rw [(C.d k).map_add, hx, hy, (C.grp k).zero_add]
  let hcn : ∀ {x : (C.grp n).Carrier}, isCycle C n x →
      isCycle C n ((C.grp n).neg x) := by
    intro x hx
    cases n with
    | zero => trivial
    | succ k =>
      change (C.d k).toFun ((C.grp (k + 1)).neg x) = (C.grp k).zero
      rw [(abHomLaws (C.d k)).down.2, hx, (abNegLaws (C.grp k)).down.2.1]
  { Carrier := Homology C n
    zero := Quot.mk (Homologous C n) ⟨(C.grp n).zero, hcz⟩
    add := Quot.lift
      (fun x => Quot.lift
        (fun y => Quot.mk (Homologous C n) ⟨(C.grp n).add x.1 y.1, hca x.2 y.2⟩)
        (fun y₁ y₂ ⟨b, hb⟩ => Quot.sound ⟨b, by
          rw [hb]; dsimp only [abSub]
          rw [(abNegLaws (C.grp n)).down.2.2, (C.grp n).add_comm x.1 y₁.1,
              (C.grp n).add_comm ((C.grp n).neg x.1), (C.grp n).add_assoc,
              ← (C.grp n).add_assoc x.1 ((C.grp n).neg y₂.1),
              (C.grp n).add_comm x.1 ((C.grp n).neg y₂.1),
              (C.grp n).add_assoc ((C.grp n).neg y₂.1),
              (abNegLaws (C.grp n)).down.1, (C.grp n).add_zero]⟩))
      (fun x₁ x₂ ⟨b, hb⟩ => funext fun q => by
        induction q using Quot.ind with
        | _ y =>
          exact Quot.sound ⟨b, by
            rw [hb]; dsimp only [abSub]
            rw [(abNegLaws (C.grp n)).down.2.2, (C.grp n).add_assoc,
                ← (C.grp n).add_assoc y.1 ((C.grp n).neg x₂.1),
                (C.grp n).add_comm y.1 ((C.grp n).neg x₂.1),
                (C.grp n).add_assoc ((C.grp n).neg x₂.1),
                (abNegLaws (C.grp n)).down.1, (C.grp n).add_zero]⟩)
    neg := Quot.lift
      (fun x => Quot.mk (Homologous C n) ⟨(C.grp n).neg x.1, hcn x.2⟩)
      (fun _ _ ⟨b, hb⟩ => Quot.sound ⟨(C.grp (n + 1)).neg b, by
        rw [(abHomLaws (C.d n)).down.2, hb]; dsimp only [abSub]
        rw [(abNegLaws (C.grp n)).down.2.2]⟩)
    add_assoc := fun a b c => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      induction c using Quot.ind with | _ z =>
      exact congrArg (Quot.mk (Homologous C n)) (Subtype.ext ((C.grp n).add_assoc x.1 y.1 z.1))
    zero_add := fun a => by
      induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk (Homologous C n)) (Subtype.ext ((C.grp n).zero_add x.1))
    add_zero := fun a => by
      induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk (Homologous C n)) (Subtype.ext ((C.grp n).add_zero x.1))
    add_comm := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      exact congrArg (Quot.mk (Homologous C n)) (Subtype.ext ((C.grp n).add_comm x.1 y.1))
    add_left_neg := fun a => by
      induction a using Quot.ind with | _ x =>
      exact congrArg (Quot.mk (Homologous C n)) (Subtype.ext ((C.grp n).add_left_neg x.1)) }

/-- Induced homomorphism on `n`-th homology from a chain map. -/
def inducedHomologyHom {C D : ChainComplex} (φ : ChainMap C D) (n : Nat) :
    AbHom (homologyAb C n) (homologyAb D n) :=
  let hcyc : ∀ {x : (C.grp n).Carrier}, isCycle C n x → isCycle D n ((φ.f n).toFun x) := by
    intro x hx
    cases n with
    | zero => trivial
    | succ k =>
      change (D.d k).toFun ((φ.f (k + 1)).toFun x) = (D.grp k).zero
      rw [φ.comm k x, hx, (abHomLaws (φ.f k)).down.1]
  { toFun := Quot.lift
      (fun (z : Cycle C n) =>
        Quot.mk (Homologous D n) ⟨(φ.f n).toFun z.1, hcyc z.2⟩)
      (fun _ _ ⟨b, hb⟩ => Quot.sound ⟨(φ.f (n + 1)).toFun b, by
        rw [φ.comm n b, hb]
        dsimp only [abSub]
        rw [(φ.f n).map_add, (abHomLaws (φ.f n)).down.2]⟩)
    map_add := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      exact congrArg (Quot.mk (Homologous D n)) (Subtype.ext ((φ.f n).map_add x.1 y.1)) }

/-! ## Section 2: Free Chains on Types and $\Delta$-Set Chain Complexes -/

/-- Coefficient of an element `x` in a formal linear combination list `l`. -/
def listCoeff {α : Type} [DecidableEq α] (A : AbGroup)
    (l : List (α × A.Carrier)) (x : α) : A.Carrier :=
  l.foldr (fun p acc => if p.1 = x then A.add p.2 acc else acc) A.zero

/-- Equivalence of formal linear combinations by pointwise coefficients. -/
def listEq {α : Type} [DecidableEq α] (A : AbGroup)
    (l₁ l₂ : List (α × A.Carrier)) : Prop :=
  ∀ x : α, listCoeff A l₁ x = listCoeff A l₂ x

/-- Free `A`-chains on a type `α` with decidable equality. -/
abbrev FreeChain (α : Type) [DecidableEq α] (A : AbGroup) : Type :=
  Quot (listEq (α := α) A)

private def listCoeffLaws {α : Type} [DecidableEq α] (A : AbGroup) : PLift (
    (∀ (l₁ l₂ : List (α × A.Carrier)) (x : α),
      listCoeff A (l₁ ++ l₂) x = A.add (listCoeff A l₁ x) (listCoeff A l₂ x)) ∧
    (∀ (l : List (α × A.Carrier)) (x : α),
      listCoeff A (l.map (fun p => (p.1, A.neg p.2))) x = A.neg (listCoeff A l x))) := PLift.up <| by
  have hcons : ∀ (p : α × A.Carrier) (tl : List (α × A.Carrier)) (x : α),
      listCoeff A (p :: tl) x = if p.1 = x then A.add p.2 (listCoeff A tl x) else listCoeff A tl x :=
    fun _ _ _ => rfl
  have happ : ∀ (l₁ l₂ : List (α × A.Carrier)) (x : α),
      listCoeff A (l₁ ++ l₂) x = A.add (listCoeff A l₁ x) (listCoeff A l₂ x) := by
    intro l₁ l₂ x
    induction l₁ with
    | nil => exact (A.zero_add _).symm
    | cons p tl ih =>
      rw [List.cons_append, hcons, hcons, ih]
      split
      · exact (A.add_assoc _ _ _).symm
      · rfl
  have hneg : ∀ (l : List (α × A.Carrier)) (x : α),
      listCoeff A (l.map (fun p => (p.1, A.neg p.2))) x = A.neg (listCoeff A l x) := by
    intro l x
    induction l with
    | nil => exact (abNegLaws A).down.2.1.symm
    | cons p tl ih =>
      rw [List.map_cons, hcons, hcons, ih]
      split
      · exact ((abNegLaws A).down.2.2 _ _).symm
      · rfl
  exact ⟨happ, hneg⟩

/-- The abelian group of free `A`-chains on `α`. -/
def freeChainAb (α : Type) [DecidableEq α] (A : AbGroup) : AbGroup :=
  let happ := (listCoeffLaws (α := α) A).down.1
  let hneg := (listCoeffLaws (α := α) A).down.2
  { Carrier := FreeChain α A
    zero := Quot.mk (listEq A) []
    add := Quot.lift
      (fun (l₁ : List (α × A.Carrier)) => Quot.lift
        (fun (l₂ : List (α × A.Carrier)) => Quot.mk (listEq A) (l₁ ++ l₂))
        (fun _ _ h₂ => Quot.sound fun x => by rw [happ, happ, h₂ x]))
      (fun _ _ h₁ => funext fun q => by
        induction q using Quot.ind with
        | _ l₂ => exact Quot.sound fun x => by rw [happ, happ, h₁ x])
    neg := Quot.lift
      (fun (l : List (α × A.Carrier)) => Quot.mk (listEq A) (l.map (fun p => (p.1, A.neg p.2))))
      (fun _ _ h => Quot.sound fun x => by rw [hneg, hneg, h x])
    add_assoc := fun a b c => by
      induction a using Quot.ind with | _ l₁ =>
      induction b using Quot.ind with | _ l₂ =>
      induction c using Quot.ind with | _ l₃ =>
      exact Quot.sound fun x => by rw [happ, happ, happ, happ, A.add_assoc]
    zero_add := fun a => by
      induction a using Quot.ind with | _ l =>
      exact Quot.sound fun x => by rw [happ]; exact A.zero_add _
    add_zero := fun a => by
      induction a using Quot.ind with | _ l =>
      exact Quot.sound fun x => by rw [happ]; exact A.add_zero _
    add_comm := fun a b => by
      induction a using Quot.ind with | _ l₁ =>
      induction b using Quot.ind with | _ l₂ =>
      exact Quot.sound fun x => by rw [happ, happ, A.add_comm]
    add_left_neg := fun a => by
      induction a using Quot.ind with | _ l =>
      exact Quot.sound fun x => by rw [happ, hneg, A.add_left_neg]; rfl }

private def pushList {α β : Type} (A : AbGroup) (f : α → β)
    (l : List (α × A.Carrier)) : List (β × A.Carrier) :=
  l.map (fun p => (f p.1, p.2))

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: tl => if a ∈ tl then dedupList tl else a :: dedupList tl

/-- Pushforward homomorphism on free chains induced by `f : α → β`. -/
def mapFreeChain {α β : Type} [DecidableEq α] [DecidableEq β] (A : AbGroup) (f : α → β) :
    AbHom (freeChainAb α A) (freeChainAb β A) :=
  have hmem_dedup : ∀ (l : List α) (x : α), x ∈ dedupList l ↔ x ∈ l := by
    intro l x
    induction l with
    | nil => exact ⟨id, id⟩
    | cons a tl ih =>
      dsimp only [dedupList]
      split
      · rename_i hmem
        constructor
        · intro h; exact List.mem_cons_of_mem a (ih.1 h)
        · intro h
          cases h with
          | head => exact ih.2 hmem
          | tail _ htl => exact ih.2 htl
      · constructor
        · intro h
          cases h with
          | head => exact List.Mem.head _
          | tail _ htl => exact List.mem_cons_of_mem a (ih.1 htl)
        · intro h
          cases h with
          | head => exact List.Mem.head _
          | tail _ htl => exact List.mem_cons_of_mem a (ih.2 htl)
  have hnodup_dedup : ∀ (l : List α), List.Nodup (dedupList l) := by
    intro l
    induction l with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      dsimp only [dedupList]
      split
      · exact ih
      · rename_i hnot
        exact List.nodup_cons.2 ⟨fun h => hnot ((hmem_dedup tl a).1 h), ih⟩
  have hnot_mem : ∀ (y : β) (a : α) (v : A.Carrier) (g : α → A.Carrier) (S : List α), a ∉ S →
      S.foldr (fun x acc => if f x = y then A.add (if a = x then A.add v (g x) else g x) acc else acc) A.zero =
      S.foldr (fun x acc => if f x = y then A.add (g x) acc else acc) A.zero := by
    intro y a v g S hnot
    induction S with
    | nil => rfl
    | cons t ts ih =>
      have hne : a ≠ t := fun he => hnot (he ▸ List.Mem.head _)
      have hnot_ts : a ∉ ts := fun hm => hnot (List.mem_cons_of_mem t hm)
      dsimp only [List.foldr_cons]
      rw [if_neg hne, ih hnot_ts]
  have hupd : ∀ (y : β) (a : α) (v : A.Carrier) (g : α → A.Carrier) (S : List α),
      List.Nodup S → a ∈ S →
      S.foldr (fun x acc => if f x = y then A.add (if a = x then A.add v (g x) else g x) acc else acc) A.zero =
      (if f a = y then A.add v (S.foldr (fun x acc => if f x = y then A.add (g x) acc else acc) A.zero)
       else S.foldr (fun x acc => if f x = y then A.add (g x) acc else acc) A.zero) := by
    intro y a v g S hnd hmem
    induction S with
    | nil => cases hmem
    | cons s tl ih =>
      obtain ⟨hs_not, hnd_tl⟩ := List.nodup_cons.1 hnd
      dsimp only [List.foldr_cons]
      by_cases hsa : a = s
      · subst hsa
        rw [hnot_mem y a v g tl hs_not, if_pos rfl]
        by_cases hfy : f a = y
        · rw [if_pos hfy, if_pos hfy, if_pos hfy, A.add_assoc]
        · rw [if_neg hfy, if_neg hfy, if_neg hfy]
      · have hmem_tl : a ∈ tl := by
          cases hmem with
          | head => exact absurd rfl hsa
          | tail _ htl => exact htl
        rw [if_neg hsa, ih hnd_tl hmem_tl]
        by_cases hfy : f a = y
        · rw [if_pos hfy, if_pos hfy]
          by_cases hfs : f s = y
          · rw [if_pos hfs, if_pos hfs, ← A.add_assoc, A.add_comm (g s) v, A.add_assoc]
          · rw [if_neg hfs, if_neg hfs]
        · rw [if_neg hfy, if_neg hfy]
  have hpush : ∀ (l : List (α × A.Carrier)) (y : β) (S : List α),
      List.Nodup S → (∀ p, p ∈ l → p.1 ∈ S) →
      listCoeff A (pushList A f l) y =
      S.foldr (fun x acc => if f x = y then A.add (listCoeff A l x) acc else acc) A.zero := by
    intro l y S hnd hsub
    induction l with
    | nil =>
      dsimp only [pushList, List.map_nil, listCoeff, List.foldr_nil]
      clear hnd hsub
      induction S with
      | nil => rfl
      | cons s tl ih =>
        dsimp only [List.foldr_cons]
        split
        · rw [A.zero_add, ih]
        · exact ih
    | cons p tl ih =>
      have hsub_tl : ∀ q, q ∈ tl → q.1 ∈ S := fun q hq => hsub q (List.mem_cons_of_mem p hq)
      have hp_mem : p.1 ∈ S := hsub p (List.Mem.head _)
      have hstep := hupd y p.1 p.2 (listCoeff A tl) S hnd hp_mem
      have hcons_eq : S.foldr (fun x acc => if f x = y then A.add (listCoeff A (p :: tl) x) acc else acc) A.zero =
          S.foldr (fun x acc => if f x = y then A.add (if p.1 = x then A.add p.2 (listCoeff A tl x) else listCoeff A tl x) acc else acc) A.zero := rfl
      rw [hcons_eq, hstep, ← ih hsub_tl]
      rfl
  { toFun := Quot.lift
      (fun (l : List (α × A.Carrier)) => Quot.mk (listEq A) (pushList A f l))
      (fun l₁ l₂ h => Quot.sound fun y => by
        let S := dedupList ((l₁ ++ l₂).map Prod.fst)
        have hnd : List.Nodup S := hnodup_dedup _
        have hsub1 : ∀ p, p ∈ l₁ → p.1 ∈ S := fun p hp =>
          (hmem_dedup _ _).2 (List.mem_map.2 ⟨p, List.mem_append_left l₂ hp, rfl⟩)
        have hsub2 : ∀ p, p ∈ l₂ → p.1 ∈ S := fun p hp =>
          (hmem_dedup _ _).2 (List.mem_map.2 ⟨p, List.mem_append_right l₁ hp, rfl⟩)
        rw [hpush l₁ y S hnd hsub1, hpush l₂ y S hnd hsub2]
        have hfun : listCoeff A l₁ = listCoeff A l₂ := funext h
        rw [hfun])
    map_add := fun a b => by
      induction a using Quot.ind with | _ l₁ =>
      induction b using Quot.ind with | _ l₂ =>
      exact Quot.sound fun _ => by dsimp only [pushList]; rw [List.map_append] }

/-- A $\Delta$-set (semi-simplicial set) with decidable equality on simplices. -/
structure DeltaSet where
  Simplex : Nat → Type
  decEq : ∀ n : Nat, DecidableEq (Simplex n)
  face : ∀ {n : Nat}, Fin (n + 2) → Simplex (n + 1) → Simplex n
  face_face : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
      (σ : Simplex (n + 2)),
    face i (face j σ) =
    face ⟨j.1 - 1, by omega⟩ (face ⟨i.1, by omega⟩ σ)

instance instDecEqDeltaSimplex (X : DeltaSet) (n : Nat) : DecidableEq (X.Simplex n) :=
  X.decEq n

/-- A morphism of $\Delta$-sets. -/
structure DeltaMap (X Y : DeltaSet) where
  map : ∀ n : Nat, X.Simplex n → Y.Simplex n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (σ : X.Simplex (n + 1)),
    map n (X.face i σ) = Y.face i (map (n + 1) σ)

/-- Signed face map `(-1)^k · (face k)_*` on free chains. -/
def signedFaceHom (X : DeltaSet) (A : AbGroup) {n : Nat} (i : Fin (n + 2)) :
    AbHom (freeChainAb (X.Simplex (n + 1)) A) (freeChainAb (X.Simplex n) A) where
  toFun c :=
    if i.1 % 2 = 0 then (mapFreeChain A (X.face i)).toFun c
    else (freeChainAb (X.Simplex n) A).neg ((mapFreeChain A (X.face i)).toFun c)
  map_add x y := by
    split
    · exact (mapFreeChain A (X.face i)).map_add x y
    · rw [(mapFreeChain A (X.face i)).map_add x y, (abNegLaws (freeChainAb (X.Simplex n) A)).down.2.2]

/-- Sum of an indexed family of abelian group homomorphisms over `Fin m`. -/
def sumAbHom {G H : AbGroup} : ∀ {m : Nat}, (Fin m → AbHom G H) → AbHom G H
  | 0, _ =>
    { toFun := fun _ => H.zero
      map_add := fun _ _ => (H.zero_add H.zero).symm }
  | m + 1, F =>
    let rest := sumAbHom (m := m) (fun k => F ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
    { toFun := fun x => H.add (rest.toFun x) ((F ⟨m, Nat.lt_succ_self m⟩).toFun x)
      map_add := fun x y => by
        rw [rest.map_add, (F ⟨m, Nat.lt_succ_self m⟩).map_add]
        rw [H.add_assoc, ← H.add_assoc (rest.toFun y), H.add_comm (rest.toFun y),
            H.add_assoc ((F ⟨m, Nat.lt_succ_self m⟩).toFun x), ← H.add_assoc] }

/-- Boundary homomorphism `∂_n = ∑_{i=0}^{n+1} (-1)^i d_i` of a `DeltaSet`. -/
def deltaBoundary (X : DeltaSet) (A : AbGroup) (n : Nat) :
    AbHom (freeChainAb (X.Simplex (n + 1)) A) (freeChainAb (X.Simplex n) A) :=
  sumAbHom (fun i : Fin (n + 2) => signedFaceHom X A i)

private def sumFin {H : AbGroup} : ∀ {m : Nat}, (Fin m → H.Carrier) → H.Carrier
  | 0, _ => H.zero
  | m + 1, f => H.add (sumFin (m := m) (fun k => f ⟨k.1, Nat.lt_succ_of_lt k.2⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

private def sumFinLaws (H : AbGroup) : PLift (
    (∀ {G : AbGroup} {m : Nat} (F : Fin m → AbHom G H) (x : G.Carrier),
      (sumAbHom F).toFun x = sumFin (fun i => (F i).toFun x)) ∧
    (∀ {G : AbGroup} (φ : AbHom G H) {m : Nat} (f : Fin m → G.Carrier),
      φ.toFun (sumFin f) = sumFin (fun i => φ.toFun (f i))) ∧
    (∀ {m : Nat} (f g : Fin m → H.Carrier),
      sumFin (fun i => H.add (f i) (g i)) = H.add (sumFin f) (sumFin g)) ∧
    (∀ {m : Nat}, sumFin (H := H) (m := m) (fun _ => H.zero) = H.zero)) := PLift.up <| by
  have h1 : ∀ {G : AbGroup} {m : Nat} (F : Fin m → AbHom G H) (x : G.Carrier),
      (sumAbHom F).toFun x = sumFin (fun i => (F i).toFun x) := by
    intro G m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro F x
      dsimp only [sumAbHom, sumFin]
      rw [ih]
  have h2 : ∀ {G : AbGroup} (φ : AbHom G H) {m : Nat} (f : Fin m → G.Carrier),
      φ.toFun (sumFin f) = sumFin (fun i => φ.toFun (f i)) := by
    intro G φ m
    induction m with
    | zero => intro _; exact (abHomLaws φ).down.1
    | succ m ih =>
      intro f
      dsimp only [sumFin]
      rw [φ.map_add, ih]
  have h3 : ∀ {m : Nat} (f g : Fin m → H.Carrier),
      sumFin (fun i => H.add (f i) (g i)) = H.add (sumFin f) (sumFin g) := by
    intro m
    induction m with
    | zero => intro _ _; exact (H.zero_add H.zero).symm
    | succ m ih =>
      intro f g
      dsimp only [sumFin]
      rw [ih]
      rw [H.add_assoc, ← H.add_assoc (sumFin (m := m) (fun k => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩)),
          H.add_comm (sumFin (m := m) (fun k => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩)),
          H.add_assoc (f ⟨m, Nat.lt_succ_self m⟩), ← H.add_assoc]
  have h4 : ∀ {m : Nat}, sumFin (H := H) (m := m) (fun _ => H.zero) = H.zero := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => dsimp only [sumFin]; rw [ih, H.zero_add]
  exact ⟨h1, h2, h3, h4⟩

private def mapFreeChainComp {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : AbGroup) (f : α → β) (g : β → γ) (x : FreeChain α A) : PLift (
    (mapFreeChain A g).toFun ((mapFreeChain A f).toFun x) =
    (mapFreeChain A (fun a => g (f a))).toFun x) := PLift.up <| by
  induction x using Quot.ind with | _ l =>
  apply Quot.sound; intro _
  dsimp only [pushList]
  rw [List.map_map]
  rfl

/-- The chain complex `C_•(X; A)` associated to a $\Delta$-set `X` and coefficient group `A`. -/
def deltaChainComplex (X : DeltaSet) (A : AbGroup) : ChainComplex where
  grp n := freeChainAb (X.Simplex n) A
  d n := deltaBoundary X A n
  d_comp_d n x := by
    let H := freeChainAb (X.Simplex n) A
    have htri : ∀ (m : Nat) (F : Fin m → Fin (m + 1) → H.Carrier),
        (∀ (i : Fin m) (j : Fin (m + 1)) (hij : i.1 < j.1),
          H.add (F i j) (F ⟨j.1 - 1, by omega⟩ ⟨i.1, by omega⟩) = H.zero) →
        sumFin (fun i : Fin m => sumFin (fun j : Fin (m + 1) => F i j)) = H.zero := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro F hcancel
        let Fsub : Fin m → Fin (m + 1) → H.Carrier :=
          fun i j => F ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        let col : Fin m → H.Carrier :=
          fun i => F ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        let row : Fin m → H.Carrier :=
          fun j => F ⟨m, Nat.lt_succ_self m⟩ ⟨j.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.2)⟩
        have hsplit : sumFin (fun i : Fin (m + 1) => sumFin (fun j : Fin (m + 2) => F i j)) =
            H.add (sumFin (fun i : Fin m => H.add (sumFin (fun j : Fin (m + 1) => Fsub i j)) (col i)))
                  (H.add (H.add (sumFin row) (F ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))
                         (F ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)) := rfl
        rw [hsplit, (sumFinLaws H).down.2.2.1]
        have hsub_zero : sumFin (fun i : Fin m => sumFin (fun j : Fin (m + 1) => Fsub i j)) = H.zero :=
          ih Fsub (fun i j hij => hcancel ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ hij)
        rw [hsub_zero, H.zero_add]
        have hcorner : H.add (F ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
            (F ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) = H.zero :=
          hcancel ⟨m, Nat.lt_succ_self m⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ (Nat.lt_succ_self m)
        have hpairs : H.add (sumFin col) (sumFin row) = H.zero := by
          rw [← (sumFinLaws H).down.2.2.1]
          have hterm : (fun i : Fin m => H.add (col i) (row i)) = fun _ => H.zero := by
            funext i
            exact hcancel ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
              (Nat.lt_trans i.2 (Nat.lt_succ_self m))
          rw [hterm]
          exact (sumFinLaws H).down.2.2.2
        rw [H.add_assoc (sumFin row), H.add_comm (F ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩),
            hcorner, H.add_zero, hpairs]
    have hcancel : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1),
        H.add
          ((signedFaceHom X A i).toFun ((signedFaceHom X A j).toFun x))
          ((signedFaceHom X A ⟨j.1 - 1, by omega⟩).toFun
            ((signedFaceHom X A ⟨i.1, by omega⟩).toFun x)) = H.zero := by
      intro i j hij
      have hface_eq : (mapFreeChain A (X.face i)).toFun ((mapFreeChain A (X.face j)).toFun x) =
          (mapFreeChain A (X.face ⟨j.1 - 1, by omega⟩)).toFun
            ((mapFreeChain A (X.face ⟨i.1, by omega⟩)).toFun x) := by
        rw [(mapFreeChainComp A (X.face j) (X.face i) x).down,
            (mapFreeChainComp A (X.face ⟨i.1, by omega⟩) (X.face ⟨j.1 - 1, by omega⟩) x).down]
        have hfn : (fun σ => X.face i (X.face j σ)) =
            (fun σ => X.face ⟨j.1 - 1, by omega⟩ (X.face ⟨i.1, by omega⟩ σ)) :=
          funext (X.face_face i j hij)
        rw [hfn]
      have hneg_neg : ∀ u : H.Carrier, H.neg (H.neg u) = u := fun u => by
        calc H.neg (H.neg u)
            = H.add (H.neg (H.neg u)) H.zero := (H.add_zero _).symm
          _ = H.add (H.neg (H.neg u)) (H.add (H.neg u) u) := by rw [H.add_left_neg]
          _ = H.add (H.add (H.neg (H.neg u)) (H.neg u)) u := (H.add_assoc _ _ _).symm
          _ = H.add H.zero u := by rw [H.add_left_neg]
          _ = u := H.zero_add _
      dsimp only [signedFaceHom]
      have hpar : (j.1 - 1) % 2 = 0 ↔ j.1 % 2 ≠ 0 := by omega
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · rw [if_pos hi, if_pos hj, if_neg (fun h => hpar.1 h hj), if_pos hi, hface_eq]
        exact (abNegLaws H).down.1 _
      · rw [if_pos hi, if_neg hj, if_pos (hpar.2 hj), if_pos hi, (abHomLaws _).down.2, hface_eq]
        exact H.add_left_neg _
      · rw [if_neg hi, if_pos hj, if_neg (fun h => hpar.1 h hj), if_neg hi, (abHomLaws _).down.2, hneg_neg, hface_eq]
        exact H.add_left_neg _
      · rw [if_neg hi, if_neg hj, if_pos (hpar.2 hj), if_neg hi, (abHomLaws _).down.2, (abHomLaws _).down.2, hneg_neg, hface_eq]
        exact (abNegLaws H).down.1 _
    dsimp only [deltaBoundary]
    rw [(sumFinLaws H).down.1, (sumFinLaws _).down.1]
    have h2 : sumFin (fun i : Fin (n + 2) =>
        (signedFaceHom X A i).toFun (sumFin (fun j : Fin (n + 3) => (signedFaceHom X A j).toFun x))) =
      sumFin (fun i : Fin (n + 2) => sumFin (fun j : Fin (n + 3) =>
        (signedFaceHom X A i).toFun ((signedFaceHom X A j).toFun x))) := by
      congr 1; funext i; exact (sumFinLaws H).down.2.1 (signedFaceHom X A i) _
    rw [h2]
    exact htri (n + 2) (fun i j => (signedFaceHom X A i).toFun ((signedFaceHom X A j).toFun x)) hcancel

/-- Chain map induced by a morphism of $\Delta$-sets. -/
def deltaChainMap {X Y : DeltaSet} (f : DeltaMap X Y) (A : AbGroup) :
    ChainMap (deltaChainComplex X A) (deltaChainComplex Y A) where
  f n := mapFreeChain A (f.map n)
  comm n x := by
    dsimp only [deltaChainComplex, deltaBoundary]
    have hL := (sumFinLaws (freeChainAb (Y.Simplex n) A)).down.1
      (fun i : Fin (n + 2) => signedFaceHom Y A i) ((mapFreeChain A (f.map (n + 1))).toFun x)
    have hR := (sumFinLaws (freeChainAb (X.Simplex n) A)).down.1
      (fun i : Fin (n + 2) => signedFaceHom X A i) x
    rw [hL, hR, (sumFinLaws (freeChainAb (Y.Simplex n) A)).down.2.1]
    congr 1; funext i
    dsimp only [signedFaceHom]
    split
    · rw [(mapFreeChainComp A (f.map (n + 1)) (Y.face i) x).down,
          (mapFreeChainComp A (X.face i) (f.map n) x).down]
      have hfn : (fun σ => Y.face i (f.map (n + 1) σ)) = (fun σ => f.map n (X.face i σ)) :=
        funext fun σ => (f.map_face i σ).symm
      rw [hfn]
    · rw [(abHomLaws (mapFreeChain A (f.map n))).down.2,
          (mapFreeChainComp A (f.map (n + 1)) (Y.face i) x).down,
          (mapFreeChainComp A (X.face i) (f.map n) x).down]
      have hfn : (fun σ => Y.face i (f.map (n + 1) σ)) = (fun σ => f.map n (X.face i σ)) :=
        funext fun σ => (f.map_face i σ).symm
      rw [hfn]

/-! ## Section 3: $\Delta$-Groupoids (Simplicial Orbifolds) and Classifying Space $B\mathcal{G}$ -/

/-- A small groupoid with decidable equality on objects and morphisms. -/
structure SmallGroupoid where
  Obj : Type
  decObj : DecidableEq Obj
  Mor : Obj → Obj → Type
  decMor : ∀ x y, DecidableEq (Mor x y)
  id : ∀ x, Mor x x
  comp : ∀ {x y z}, Mor x y → Mor y z → Mor x z
  inv : ∀ {x y}, Mor x y → Mor y x
  id_comp : ∀ {x y} (f : Mor x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Mor x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Mor w x) (g : Mor x y) (h : Mor y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Mor x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Mor x y), comp f (inv f) = id x

instance instDecEqSmallGroupoidObj (G : SmallGroupoid) : DecidableEq G.Obj := G.decObj
instance instDecEqSmallGroupoidMor (G : SmallGroupoid) (x y : G.Obj) : DecidableEq (G.Mor x y) := G.decMor x y

/-- A functor between small groupoids. -/
structure GroupoidFunctor (G H : SmallGroupoid) where
  obj : G.Obj → H.Obj
  map : ∀ {x y : G.Obj}, G.Mor x y → H.Mor (obj x) (obj y)
  map_id : ∀ x : G.Obj, map (G.id x) = H.id (obj x)
  map_comp : ∀ {x y z : G.Obj} (f : G.Mor x y) (g : G.Mor y z),
    map (G.comp f g) = H.comp (map f) (map g)

/-- A $\Delta$-groupoid (semi-simplicial object in small groupoids), modeling an orbifold presentation. -/
structure DeltaGroupoid where
  level : Nat → SmallGroupoid
  face : ∀ {n : Nat}, Fin (n + 2) → GroupoidFunctor (level (n + 1)) (level n)
  face_face_obj : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
      (x : (level (n + 2)).Obj),
    (face i).obj ((face j).obj x) =
    (face ⟨j.1 - 1, by omega⟩).obj ((face ⟨i.1, by omega⟩).obj x)
  face_face_mor : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.1 < j.1)
      {x y : (level (n + 2)).Obj} (f : (level (n + 2)).Mor x y),
    HEq ((face i).map ((face j).map f))
        ((face ⟨j.1 - 1, by omega⟩).map ((face ⟨i.1, by omega⟩).map f))

/-- A chain of `n` composable morphisms in `G` starting at `x`. -/
inductive NerveChain (G : SmallGroupoid) : Nat → G.Obj → Type
  | nil (x : G.Obj) : NerveChain G 0 x
  | cons {n : Nat} {x y : G.Obj} (f : G.Mor x y) (rest : NerveChain G n y) : NerveChain G (n + 1) x

/-- An `n`-simplex of the nerve of `G`. -/
def NerveSimplex (G : SmallGroupoid) (n : Nat) : Type :=
  Σ x : G.Obj, NerveChain G n x

private def decEqNerveChain {G : SmallGroupoid} :
    ∀ {n : Nat} {x : G.Obj} (a b : NerveChain G n x), Decidable (a = b)
  | 0, _, .nil _, .nil _ => isTrue rfl
  | n + 1, _, .cons (y := y₁) f₁ r₁, .cons (y := y₂) f₂ r₂ =>
    if hy : y₁ = y₂ then by
      subst hy
      by_cases hf : f₁ = f₂
      · subst hf
        cases decEqNerveChain (n := n) r₁ r₂ with
        | isTrue hr => subst hr; exact isTrue rfl
        | isFalse hr =>
          exact isFalse fun h => by cases h; exact hr rfl
      · exact isFalse fun h => by cases h; exact hf rfl
    else
      isFalse fun h => by cases h; exact hy rfl

instance instDecEqNerveSimplex {G : SmallGroupoid} {n : Nat} :
    DecidableEq (NerveSimplex G n) := fun ⟨x₁, c₁⟩ ⟨x₂, c₂⟩ =>
  if hx : x₁ = x₂ then by
    subst hx
    cases decEqNerveChain c₁ c₂ with
    | isTrue hc => subst hc; exact isTrue rfl
    | isFalse hc => exact isFalse fun h => by cases h; exact hc rfl
  else
    isFalse fun h => by cases h; exact hx rfl

/-- Positive nerve face map `d_{k+1}` preserving the initial vertex `x`. -/
def nerveFacePos {G : SmallGroupoid} :
    ∀ {n : Nat} {x : G.Obj}, Fin (n + 1) → NerveChain G (n + 1) x → NerveChain G n x
  | 0, x, ⟨0, _⟩, .cons _ (.nil _) => .nil x
  | _ + 1, _, ⟨0, _⟩, .cons f (.cons g rest) => .cons (G.comp f g) rest
  | n + 1, _, ⟨k + 1, hk⟩, .cons f rest =>
      .cons f (nerveFacePos (n := n) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ rest)

/-- Nerve face map `d_i : N_{n+1}(G) → N_n(G)`. -/
def nerveFace {G : SmallGroupoid} {n : Nat} :
    Fin (n + 2) → NerveSimplex G (n + 1) → NerveSimplex G n
  | ⟨0, _⟩, ⟨_, .cons _ rest⟩ => ⟨_, rest⟩
  | ⟨k + 1, hk⟩, ⟨x, ch⟩ => ⟨x, nerveFacePos ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ch⟩

/-- Action of a groupoid functor on nerve chains. -/
def mapNerveChain {G H : SmallGroupoid} (F : GroupoidFunctor G H) :
    ∀ {n : Nat} {x : G.Obj}, NerveChain G n x → NerveChain H n (F.obj x)
  | 0, x, .nil _ => .nil (F.obj x)
  | _ + 1, _, .cons f rest => .cons (F.map f) (mapNerveChain F rest)

/-- Action of a groupoid functor on nerve simplices. -/
def mapNerve {G H : SmallGroupoid} (F : GroupoidFunctor G H) {n : Nat}
    (σ : NerveSimplex G n) : NerveSimplex H n :=
  ⟨F.obj σ.1, mapNerveChain F σ.2⟩

private def mapNerveNerveFace {G H : SmallGroupoid} (F : GroupoidFunctor G H)
    {n : Nat} (i : Fin (n + 2)) (σ : NerveSimplex G (n + 1)) : PLift (
    mapNerve F (nerveFace i σ) = nerveFace i (mapNerve F σ)) := PLift.up <| by
  have hpos : ∀ {m : Nat} {x : G.Obj} (k : Fin (m + 1)) (ch : NerveChain G (m + 1) x),
      mapNerveChain F (nerveFacePos k ch) = nerveFacePos k (mapNerveChain F ch) := by
    intro m
    induction m with
    | zero =>
      intro x k ch
      cases k with | mk kv hk =>
      cases kv with
      | zero =>
        cases ch with | cons f rest =>
        cases rest with | nil y => rfl
      | succ _ => exact absurd hk (by omega)
    | succ m ih =>
      intro x k ch
      cases k with | mk kv hk =>
      cases kv with
      | zero =>
        cases ch with | cons f rest =>
        cases rest with | cons g rest2 =>
        change NerveChain.cons (F.map (G.comp f g)) (mapNerveChain F rest2) =
          NerveChain.cons (H.comp (F.map f) (F.map g)) (mapNerveChain F rest2)
        rw [F.map_comp]
      | succ r =>
        cases ch with | cons f rest =>
        change NerveChain.cons (F.map f) (mapNerveChain F (nerveFacePos ⟨r, Nat.lt_of_succ_lt_succ hk⟩ rest)) =
          NerveChain.cons (F.map f) (nerveFacePos ⟨r, Nat.lt_of_succ_lt_succ hk⟩ (mapNerveChain F rest))
        rw [ih ⟨r, Nat.lt_of_succ_lt_succ hk⟩ rest]
  cases i with | mk iv hi =>
  cases iv with
  | zero =>
    cases σ with | mk x ch =>
    cases ch with | cons f rest => rfl
  | succ k =>
    cases σ with | mk x ch =>
    dsimp only [nerveFace, mapNerve]
    rw [hpos ⟨k, Nat.lt_of_succ_lt_succ hi⟩ ch]

private def mapNerveComp {G H K : SmallGroupoid}
    (F : GroupoidFunctor G H) (E : GroupoidFunctor H K) {n : Nat} (σ : NerveSimplex G n) : PLift (
    mapNerve E (mapNerve F σ) =
    mapNerve
      { obj := fun x => E.obj (F.obj x)
        map := fun f => E.map (F.map f)
        map_id := fun x => by rw [F.map_id, E.map_id]
        map_comp := fun f g => by rw [F.map_comp, E.map_comp] } σ) := PLift.up <| by
  let EF : GroupoidFunctor G K :=
    { obj := fun x => E.obj (F.obj x)
      map := fun f => E.map (F.map f)
      map_id := fun x => by rw [F.map_id, E.map_id]
      map_comp := fun f g => by rw [F.map_comp, E.map_comp] }
  have hch : ∀ {k : Nat} {x : G.Obj} (ch : NerveChain G k x),
      mapNerveChain E (mapNerveChain F ch) = mapNerveChain EF ch := by
    intro k
    induction k with
    | zero => intro x ch; cases ch; rfl
    | succ k ih =>
      intro x ch
      cases ch with | cons f rest =>
      exact congrArg (NerveChain.cons (E.map (F.map f))) (ih rest)
  cases σ with | mk x ch =>
  exact congrArg (Sigma.mk (E.obj (F.obj x))) (hch ch)

/-- The classifying $\Delta$-set (diagonal nerve) `B𝒢` of a $\Delta$-groupoid `𝒢`. -/
def classifyingDeltaSet (G : DeltaGroupoid) : DeltaSet where
  Simplex n := NerveSimplex (G.level n) n
  decEq _ := instDecEqNerveSimplex
  face i σ := nerveFace i (mapNerve (G.face i) σ)
  face_face {n} i j hij σ := by
    have hnf_pos : ∀ {H : SmallGroupoid} {m : Nat} {x : H.Obj}
        (a : Fin (m + 1)) (b : Fin (m + 2)) (hab : a.1 < b.1) (ch : NerveChain H (m + 2) x),
        nerveFacePos a (nerveFacePos b ch) =
        nerveFacePos ⟨b.1 - 1, by omega⟩ (nerveFacePos ⟨a.1, by omega⟩ ch) := by
      intro H m
      induction m with
      | zero =>
        intro x a b hab ch
        cases a with | mk av ha =>
        cases b with | mk bv hb =>
        cases av with
        | zero =>
          cases bv with
          | zero => exact absurd hab (Nat.lt_irrefl 0)
          | succ bv' =>
            cases bv' with
            | zero =>
              cases ch with | cons f r1 => cases r1 with | cons g r2 => cases r2 with | nil z => rfl
            | succ _ => exact absurd hb (by omega)
        | succ _ => exact absurd ha (by omega)
      | succ m ih =>
        intro x a b hab ch
        cases a with | mk av ha =>
        cases b with | mk bv hb =>
        cases av with
        | zero =>
          cases bv with
          | zero => exact absurd hab (Nat.lt_irrefl 0)
          | succ bv' =>
            cases bv' with
            | zero =>
              cases ch with | cons f r1 => cases r1 with | cons g r2 => cases r2 with | cons h r3 =>
              change NerveChain.cons (H.comp f (H.comp g h)) r3 =
                NerveChain.cons (H.comp (H.comp f g) h) r3
              rw [H.comp_assoc]
            | succ k =>
              cases ch with | cons f r1 => cases r1 with | cons g r2 => rfl
        | succ r =>
          cases bv with
          | zero => exact absurd hab (Nat.not_lt_zero _)
          | succ bv' =>
            cases bv' with
            | zero => exact absurd (Nat.lt_of_succ_lt_succ hab) (Nat.not_lt_zero _)
            | succ k =>
              cases ch with | cons f rest =>
              have hrec := ih ⟨r, Nat.lt_of_succ_lt_succ ha⟩ ⟨k + 1, Nat.lt_of_succ_lt_succ hb⟩
                (Nat.lt_of_succ_lt_succ hab) rest
              exact congrArg (NerveChain.cons f) hrec
    have hnf : ∀ {H : SmallGroupoid} {m : Nat} (a : Fin (m + 2)) (b : Fin (m + 3))
        (hab : a.1 < b.1) (τ : NerveSimplex H (m + 2)),
        nerveFace a (nerveFace b τ) =
        nerveFace ⟨b.1 - 1, by omega⟩ (nerveFace ⟨a.1, by omega⟩ τ) := by
      intro H m a b hab τ
      cases a with | mk av ha =>
      cases b with | mk bv hb =>
      cases av with
      | zero =>
        cases bv with
        | zero => exact absurd hab (Nat.lt_irrefl 0)
        | succ k =>
          cases k with
          | zero =>
            cases τ with | mk x ch => cases ch with | cons f r1 => cases r1 with | cons g r2 => rfl
          | succ m' =>
            cases τ with | mk x ch => cases ch with | cons f rest => rfl
      | succ r =>
        cases bv with
        | zero => exact absurd hab (Nat.not_lt_zero _)
        | succ k =>
          cases τ with | mk x ch =>
          dsimp only [nerveFace]
          have hpos := hnf_pos ⟨r, Nat.lt_of_succ_lt_succ ha⟩
            ⟨k, Nat.lt_of_succ_lt_succ hb⟩ (Nat.lt_of_succ_lt_succ hab) ch
          cases k with
          | zero => exact absurd (Nat.lt_of_succ_lt_succ hab) (Nat.not_lt_zero _)
          | succ m' => exact congrArg (Sigma.mk x) hpos
    have hcons_heq : ∀ {H : SmallGroupoid} {k : Nat}
        {x₁ x₂ y₁ y₂ : H.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
        {f₁ : H.Mor x₁ y₁} {f₂ : H.Mor x₂ y₂} (_ : HEq f₁ f₂)
        {r₁ : NerveChain H k y₁} {r₂ : NerveChain H k y₂} (_ : HEq r₁ r₂),
        HEq (NerveChain.cons f₁ r₁) (NerveChain.cons f₂ r₂) := by
      intro H k x₁ x₂ y₁ y₂ hx hy f₁ f₂ hf r₁ r₂ hr
      subst hx; subst hy; cases eq_of_heq hf; cases eq_of_heq hr; exact HEq.rfl
    have hmn_ch : ∀ {k : Nat} {x : (G.level (n + 2)).Obj} (ch : NerveChain (G.level (n + 2)) k x),
        HEq (mapNerveChain (G.face i) (mapNerveChain (G.face j) ch))
            (mapNerveChain (G.face ⟨j.1 - 1, by omega⟩) (mapNerveChain (G.face ⟨i.1, by omega⟩) ch)) := by
      intro k
      induction k with
      | zero =>
        intro x ch
        cases ch with | nil _ =>
        dsimp only [mapNerveChain]
        have hx := G.face_face_obj i j hij x
        generalize (G.face i).obj ((G.face j).obj x) = a at hx ⊢
        generalize (G.face ⟨j.1 - 1, by omega⟩).obj ((G.face ⟨i.1, by omega⟩).obj x) = b at hx ⊢
        subst hx; exact HEq.rfl
      | succ k ih =>
        intro x ch
        cases ch with | cons f rest =>
        exact hcons_heq (G.face_face_obj i j hij x) (G.face_face_obj i j hij _)
          (G.face_face_mor i j hij f) (ih rest)
    have hsig : ∀ {α : Type} {P : α → Type} {x₁ x₂ : α} {a₁ : P x₁} {a₂ : P x₂},
        x₁ = x₂ → HEq a₁ a₂ → (⟨x₁, a₁⟩ : Σ x, P x) = ⟨x₂, a₂⟩ := by
      intro _ _ _ _ _ _ hx ha; subst hx; cases eq_of_heq ha; rfl
    have hmn : mapNerve (G.face i) (mapNerve (G.face j) σ) =
        mapNerve (G.face ⟨j.1 - 1, by omega⟩) (mapNerve (G.face ⟨i.1, by omega⟩) σ) :=
      hsig (G.face_face_obj i j hij σ.1) (hmn_ch σ.2)
    rw [(mapNerveNerveFace (G.face i) j _).down, hnf i j hij, hmn,
        ← (mapNerveNerveFace (G.face ⟨j.1 - 1, by omega⟩) ⟨i.1, by omega⟩ _).down]

/-- Orbifold chain complex `C_•^{orb}(𝒢; A) := C_•(B𝒢; A)`. -/
abbrev orbifoldChainComplex (G : DeltaGroupoid) (A : AbGroup) : ChainComplex :=
  deltaChainComplex (classifyingDeltaSet G) A

/-- Orbifold homology `H_n^{orb}(𝒢; A) := H_n(B𝒢; A)`. -/
abbrev orbifoldHomology (G : DeltaGroupoid) (A : AbGroup) (n : Nat) : AbGroup :=
  homologyAb (orbifoldChainComplex G A) n

/-! ## Section 4: Saturated Sub-groupoids and Orbifold Covers -/

/-- A saturated (full, invariant) sub-$\Delta$-groupoid of `G` with decidable membership. -/
structure SaturatedSubgroupoid (G : DeltaGroupoid) where
  mem : ∀ n : Nat, (G.level n).Obj → Bool
  saturated : ∀ (n : Nat) {x y : (G.level n).Obj},
    (G.level n).Mor x y → mem n x = mem n y
  closed_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : (G.level (n + 1)).Obj),
    mem (n + 1) x = true → mem n ((G.face i).obj x) = true

/-- Restriction of a `SmallGroupoid` to a decidable subset of objects. -/
def restrictSmallGroupoid (G : SmallGroupoid) (P : G.Obj → Bool) : SmallGroupoid where
  Obj := { x : G.Obj // P x = true }
  decObj := fun a b =>
    if h : a.1 = b.1 then isTrue (Subtype.ext h) else isFalse fun he => h (congrArg Subtype.val he)
  Mor x y := G.Mor x.1 y.1
  decMor x y := G.decMor x.1 y.1
  id x := G.id x.1
  comp f g := G.comp f g
  inv f := G.inv f
  id_comp f := G.id_comp f
  comp_id f := G.comp_id f
  comp_assoc f g h := G.comp_assoc f g h
  inv_comp f := G.inv_comp f
  comp_inv f := G.comp_inv f

/-- The restricted $\Delta$-groupoid `G|_U` on a saturated sub-groupoid `U`. -/
def restrictDeltaGroupoid (G : DeltaGroupoid) (U : SaturatedSubgroupoid G) : DeltaGroupoid where
  level n := restrictSmallGroupoid (G.level n) (U.mem n)
  face i :=
    { obj := fun x => ⟨(G.face i).obj x.1, U.closed_face i x.1 x.2⟩
      map := fun f => (G.face i).map f
      map_id := fun x => (G.face i).map_id x.1
      map_comp := fun f g => (G.face i).map_comp f g }
  face_face_obj i j hij x := Subtype.ext (G.face_face_obj i j hij x.1)
  face_face_mor {_} i j hij {_ _} f := G.face_face_mor i j hij f

/-- Intersection `U ∩ V` of two saturated sub-groupoids. -/
def interSubgroupoid {G : DeltaGroupoid}
    (U V : SaturatedSubgroupoid G) : SaturatedSubgroupoid G where
  mem n x := U.mem n x && V.mem n x
  saturated n {_ _} f := by rw [U.saturated n f, V.saturated n f]
  closed_face i x h := by
    have hU : U.mem _ x = true := by
      cases h1 : U.mem _ x
      · rw [h1] at h; cases h
      · rfl
    have hV : V.mem _ x = true := by
      cases h2 : V.mem _ x
      · rw [h2, Bool.and_false] at h; cases h
      · rfl
    rw [U.closed_face i x hU, V.closed_face i x hV]; rfl

/-- An orbifold cover of `G` by two saturated sub-groupoids `U, V`. -/
def IsOrbifoldCover (G : DeltaGroupoid) (U V : SaturatedSubgroupoid G) : Prop :=
  ∀ (n : Nat) (x : (G.level n).Obj), U.mem n x = true ∨ V.mem n x = true

/-- Inclusion functor `G|_P ↪ G|_Q` when `P ⊆ Q`. -/
private def inclSmallGroupoid (G : SmallGroupoid) {P Q : G.Obj → Bool}
    (hPQ : ∀ x, P x = true → Q x = true) :
    GroupoidFunctor (restrictSmallGroupoid G P) (restrictSmallGroupoid G Q) where
  obj x := ⟨x.1, hPQ x.1 x.2⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forgetful inclusion functor `G|_U ↪ G`. -/
private def forgetSmallGroupoid (G : SmallGroupoid) (P : G.Obj → Bool) :
    GroupoidFunctor (restrictSmallGroupoid G P) G where
  obj x := x.1
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion `B(G|_U) → B(G)` of classifying $\Delta$-sets. -/
def inclToTotal {G : DeltaGroupoid} (U : SaturatedSubgroupoid G) :
    DeltaMap (classifyingDeltaSet (restrictDeltaGroupoid G U)) (classifyingDeltaSet G) where
  map n σ := mapNerve (forgetSmallGroupoid (G.level n) (U.mem n)) σ
  map_face {n} i σ := by
    exact ((mapNerveNerveFace (forgetSmallGroupoid (G.level n) (U.mem n)) i _).down).trans
      (congrArg (nerveFace i)
        (((mapNerveComp ((restrictDeltaGroupoid G U).face i) (forgetSmallGroupoid (G.level n) (U.mem n)) σ).down).trans
          ((mapNerveComp (forgetSmallGroupoid (G.level (n + 1)) (U.mem (n + 1))) (G.face i) σ).down).symm))

/-- Inclusion `B(G|_{U∩V}) → B(G|_U)` of classifying $\Delta$-sets. -/
def inclInterLeft {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) :
    DeltaMap (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V)))
             (classifyingDeltaSet (restrictDeltaGroupoid G U)) where
  map n σ := mapNerve (inclSmallGroupoid (G.level n) (fun x h => by
    dsimp only [interSubgroupoid] at h
    cases h1 : U.mem n x
    · rw [h1] at h; cases h
    · rfl)) σ
  map_face {n} i σ := by
    exact ((mapNerveNerveFace (inclSmallGroupoid (G.level n) _) i _).down).trans
      (congrArg (nerveFace i)
        (((mapNerveComp ((restrictDeltaGroupoid G (interSubgroupoid U V)).face i)
            (inclSmallGroupoid (G.level n) _) σ).down).trans
          ((mapNerveComp (inclSmallGroupoid (G.level (n + 1)) _)
            ((restrictDeltaGroupoid G U).face i) σ).down).symm))

/-- Inclusion `B(G|_{U∩V}) → B(G|_V)` of classifying $\Delta$-sets. -/
def inclInterRight {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) :
    DeltaMap (classifyingDeltaSet (restrictDeltaGroupoid G (interSubgroupoid U V)))
             (classifyingDeltaSet (restrictDeltaGroupoid G V)) where
  map n σ := mapNerve (inclSmallGroupoid (G.level n) (fun x h => by
    dsimp only [interSubgroupoid] at h
    cases h2 : V.mem n x
    · rw [h2, Bool.and_false] at h; cases h
    · rfl)) σ
  map_face {n} i σ := by
    exact ((mapNerveNerveFace (inclSmallGroupoid (G.level n) _) i _).down).trans
      (congrArg (nerveFace i)
        (((mapNerveComp ((restrictDeltaGroupoid G (interSubgroupoid U V)).face i)
            (inclSmallGroupoid (G.level n) _) σ).down).trans
          ((mapNerveComp (inclSmallGroupoid (G.level (n + 1)) _)
            ((restrictDeltaGroupoid G V).face i) σ).down).symm))

/-- Mayer-Vietoris map `α_n : C_n(U∩V) → C_n(U) ⊕ C_n(V)`, `c ↦ (i_* c, -j_* c)`. -/
def mvChainAlpha {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat) :
    AbHom ((orbifoldChainComplex (restrictDeltaGroupoid G (interSubgroupoid U V)) A).grp n)
          (prodAb ((orbifoldChainComplex (restrictDeltaGroupoid G U) A).grp n)
                  ((orbifoldChainComplex (restrictDeltaGroupoid G V) A).grp n)) where
  toFun c :=
    (((deltaChainMap (inclInterLeft U V) A).f n).toFun c,
     ((orbifoldChainComplex (restrictDeltaGroupoid G V) A).grp n).neg
       (((deltaChainMap (inclInterRight U V) A).f n).toFun c))
  map_add x y := Prod.ext
    (((deltaChainMap (inclInterLeft U V) A).f n).map_add x y)
    (by
      have h := ((deltaChainMap (inclInterRight U V) A).f n).map_add x y
      exact (congrArg ((orbifoldChainComplex (restrictDeltaGroupoid G V) A).grp n).neg h).trans
        ((abNegLaws _).down.2.2 _ _))

/-- Mayer-Vietoris map `β_n : C_n(U) ⊕ C_n(V) → C_n(G)`, `(u, v) ↦ k_* u + l_* v`. -/
def mvChainBeta {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat) :
    AbHom (prodAb ((orbifoldChainComplex (restrictDeltaGroupoid G U) A).grp n)
                  ((orbifoldChainComplex (restrictDeltaGroupoid G V) A).grp n))
          ((orbifoldChainComplex G A).grp n) where
  toFun p :=
    ((orbifoldChainComplex G A).grp n).add
      (((deltaChainMap (inclToTotal U) A).f n).toFun p.1)
      (((deltaChainMap (inclToTotal V) A).f n).toFun p.2)
  map_add p q := by
    let H := (orbifoldChainComplex G A).grp n
    have h1 := ((deltaChainMap (inclToTotal U) A).f n).map_add p.1 q.1
    have h2 := ((deltaChainMap (inclToTotal V) A).f n).map_add p.2 q.2
    change H.add (((deltaChainMap (inclToTotal U) A).f n).toFun _)
                 (((deltaChainMap (inclToTotal V) A).f n).toFun _) = _
    erw [h1, h2]
    rw [H.add_assoc, ← H.add_assoc (((deltaChainMap (inclToTotal U) A).f n).toFun q.1),
        H.add_comm (((deltaChainMap (inclToTotal U) A).f n).toFun q.1),
        H.add_assoc (((deltaChainMap (inclToTotal V) A).f n).toFun p.2), ← H.add_assoc]

/-- Induced Mayer-Vietoris homology map `α_* : H_n(U∩V) → H_n(U) ⊕ H_n(V)`. -/
def mvHomologyAlpha {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat) :
    AbHom (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n)
          (prodAb (orbifoldHomology (restrictDeltaGroupoid G U) A n)
                  (orbifoldHomology (restrictDeltaGroupoid G V) A n)) where
  toFun c :=
    ((inducedHomologyHom (deltaChainMap (inclInterLeft U V) A) n).toFun c,
     (orbifoldHomology (restrictDeltaGroupoid G V) A n).neg
       ((inducedHomologyHom (deltaChainMap (inclInterRight U V) A) n).toFun c))
  map_add x y := Prod.ext
    ((inducedHomologyHom (deltaChainMap (inclInterLeft U V) A) n).map_add x y)
    (by
      have h := (inducedHomologyHom (deltaChainMap (inclInterRight U V) A) n).map_add x y
      exact (congrArg (orbifoldHomology (restrictDeltaGroupoid G V) A n).neg h).trans
        ((abNegLaws _).down.2.2 _ _))

/-- Induced Mayer-Vietoris homology map `β_* : H_n(U) ⊕ H_n(V) → H_n(G)`. -/
def mvHomologyBeta {G : DeltaGroupoid} (U V : SaturatedSubgroupoid G) (A : AbGroup) (n : Nat) :
    AbHom (prodAb (orbifoldHomology (restrictDeltaGroupoid G U) A n)
                  (orbifoldHomology (restrictDeltaGroupoid G V) A n))
          (orbifoldHomology G A n) where
  toFun p :=
    (orbifoldHomology G A n).add
      ((inducedHomologyHom (deltaChainMap (inclToTotal U) A) n).toFun p.1)
      ((inducedHomologyHom (deltaChainMap (inclToTotal V) A) n).toFun p.2)
  map_add p q := by
    let H := orbifoldHomology G A n
    have h1 := (inducedHomologyHom (deltaChainMap (inclToTotal U) A) n).map_add p.1 q.1
    have h2 := (inducedHomologyHom (deltaChainMap (inclToTotal V) A) n).map_add p.2 q.2
    change H.add ((inducedHomologyHom (deltaChainMap (inclToTotal U) A) n).toFun _)
                 ((inducedHomologyHom (deltaChainMap (inclToTotal V) A) n).toFun _) = _
    erw [h1, h2]
    rw [H.add_assoc, ← H.add_assoc ((inducedHomologyHom (deltaChainMap (inclToTotal U) A) n).toFun q.1),
        H.add_comm ((inducedHomologyHom (deltaChainMap (inclToTotal U) A) n).toFun q.1),
        H.add_assoc ((inducedHomologyHom (deltaChainMap (inclToTotal V) A) n).toFun p.2), ← H.add_assoc]

/-! ## Section 5: Global Quotient Orbifolds `[X/Γ]` and Concrete $\mathbb{Z}/2$-Models -/

/-- A small group with decidable equality. -/
structure SmallGroup where
  Carrier : Type
  decEq : DecidableEq Carrier
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  inv_mul : ∀ g, mul (inv g) g = one
  mul_inv : ∀ g, mul g (inv g) = one

instance instDecEqSmallGroup (Γ : SmallGroup) : DecidableEq Γ.Carrier := Γ.decEq

/-- An action of a group `Γ` on a $\Delta$-set `X`. -/
structure DeltaGroupAction (Γ : SmallGroup) where
  X : DeltaSet
  act : ∀ n : Nat, Γ.Carrier → X.Simplex n → X.Simplex n
  act_one : ∀ n x, act n Γ.one x = x
  act_mul : ∀ n g h x, act n (Γ.mul g h) x = act n g (act n h x)
  act_face : ∀ {n : Nat} (i : Fin (n + 2)) (g : Γ.Carrier) (σ : X.Simplex (n + 1)),
    act n g (X.face i σ) = X.face i (act (n + 1) g σ)

/-- Action groupoid `X_n ⋊ Γ` at level `n` of a global quotient orbifold `[X/Γ]`. -/
def actionSmallGroupoid (Γ : SmallGroup) (act : DeltaGroupAction Γ) (n : Nat) : SmallGroupoid where
  Obj := act.X.Simplex n
  decObj := act.X.decEq n
  Mor x y := { g : Γ.Carrier // act.act n g x = y }
  decMor _ _ a b :=
    if h : a.1 = b.1 then isTrue (Subtype.ext h) else isFalse fun he => h (congrArg Subtype.val he)
  id x := ⟨Γ.one, act.act_one n x⟩
  comp f g := ⟨Γ.mul g.1 f.1, by rw [act.act_mul, f.2, g.2]⟩
  inv {x y} f := ⟨Γ.inv f.1, by
    calc act.act n (Γ.inv f.1) y
        = act.act n (Γ.inv f.1) (act.act n f.1 x) := congrArg (act.act n (Γ.inv f.1)) f.2.symm
      _ = act.act n (Γ.mul (Γ.inv f.1) f.1) x := (act.act_mul n (Γ.inv f.1) f.1 x).symm
      _ = act.act n Γ.one x := by rw [Γ.inv_mul]
      _ = x := act.act_one n x⟩
  id_comp f := Subtype.ext (Γ.mul_one f.1)
  comp_id f := Subtype.ext (Γ.one_mul f.1)
  comp_assoc f g h := Subtype.ext (Γ.mul_assoc h.1 g.1 f.1).symm
  inv_comp f := Subtype.ext (Γ.mul_inv f.1)
  comp_inv f := Subtype.ext (Γ.inv_mul f.1)

/-- The action $\Delta$-groupoid modeling the global quotient orbifold `[X/Γ]`. -/
def actionDeltaGroupoid (Γ : SmallGroup) (act : DeltaGroupAction Γ) : DeltaGroupoid where
  level n := actionSmallGroupoid Γ act n
  face {n} i :=
    { obj := act.X.face i
      map := fun {x y} f => ⟨f.1, (act.act_face i f.1 x).trans (congrArg (act.X.face i) f.2)⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  face_face_obj i j hij x := act.X.face_face i j hij x
  face_face_mor {n} i j hij {x y} f := by
    have hsub : ∀ {a₁ a₂ b₁ b₂ : act.X.Simplex n} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (g : Γ.Carrier) (p₁ : act.act n g a₁ = b₁) (p₂ : act.act n g a₂ = b₂),
        HEq (⟨g, p₁⟩ : { g : Γ.Carrier // act.act n g a₁ = b₁ })
            (⟨g, p₂⟩ : { g : Γ.Carrier // act.act n g a₂ = b₂ }) := by
      intro a₁ a₂ b₁ b₂ ha hb g p₁ p₂
      subst ha; subst hb; exact HEq.rfl
    exact hsub (act.X.face_face i j hij x) (act.X.face_face i j hij y) f.1 _ _

/-- A `Γ`-invariant decidable sub-$\Delta$-set of `act.X`. -/
structure InvariantSubDelta {Γ : SmallGroup} (act : DeltaGroupAction Γ) where
  mem : ∀ n : Nat, act.X.Simplex n → Bool
  invariant : ∀ n g x, mem n (act.act n g x) = mem n x
  closed_face : ∀ {n : Nat} (i : Fin (n + 2)) (σ : act.X.Simplex (n + 1)),
    mem (n + 1) σ = true → mem n (act.X.face i σ) = true

/-- The cyclic group `ℤ/2` modeled on `Bool` with `xor`. -/
def z2Group : SmallGroup where
  Carrier := Bool
  decEq := inferInstance
  one := false
  mul := xor
  inv := id
  one_mul g := by cases g <;> rfl
  mul_one g := by cases g <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv_mul g := by cases g <;> rfl
  mul_inv g := by cases g <;> rfl

/-- The point $\Delta$-set `pt` (a single `n`-simplex in every degree `n`). -/
def ptDeltaSet : DeltaSet where
  Simplex _ := PUnit
  decEq _ := inferInstance
  face _ _ := PUnit.unit
  face_face _ _ _ _ := rfl

/-- The trivial `ℤ/2`-action on the point $\Delta$-set, modeling the orbifold point `[pt/(ℤ/2)]`. -/
def ptZ2Action : DeltaGroupAction z2Group where
  X := ptDeltaSet
  act _ _ _ := PUnit.unit
  act_one _ x := by cases x; rfl
  act_mul _ _ _ _ := rfl
  act_face _ _ _ := rfl

/-- The 2-vertex, 2-edge $\Delta$-circle `S¹`: vertices `v₀, v₁`, edges `e₀, e₁` from `v₀` to `v₁`. -/
def circleDeltaSet : DeltaSet where
  Simplex n := match n with | 0 => Bool | 1 => Bool | _ + 2 => PEmpty
  decEq n := by
    cases n with
    | zero => exact inferInstanceAs (DecidableEq Bool)
    | succ k =>
      cases k with
      | zero => exact inferInstanceAs (DecidableEq Bool)
      | succ _ => exact inferInstanceAs (DecidableEq PEmpty)
  face {n} i σ := by
    cases n with
    | zero => exact if i.1 = 0 then true else false
    | succ _ => exact PEmpty.elim σ
  face_face {n} _ _ _ σ := PEmpty.elim σ

/-- Trivial `ℤ/2`-action on `S¹`, modeling the orbifold circle `[S¹/(ℤ/2)] ≃ S¹ × B(ℤ/2)`. -/
def circleZ2Action : DeltaGroupAction z2Group where
  X := circleDeltaSet
  act _ _ σ := σ
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_face _ _ _ := rfl

/-- Open sub-orbifold `U` of `[S¹/(ℤ/2)]` containing both vertices and edge `e₀` (`false`). -/
def circleCoverU : SaturatedSubgroupoid (actionDeltaGroupoid z2Group circleZ2Action) where
  mem n σ := match n with
    | 0 => true
    | 1 => !σ
    | _ + 2 => true
  saturated n {x y} f := by
    have hxy : x = y := f.2
    rw [hxy]
  closed_face {n} _ σ _ := by
    cases n with
    | zero => rfl
    | succ _ => exact PEmpty.elim σ

/-- Open sub-orbifold `V` of `[S¹/(ℤ/2)]` containing both vertices and edge `e₁` (`true`). -/
def circleCoverV : SaturatedSubgroupoid (actionDeltaGroupoid z2Group circleZ2Action) where
  mem n σ := match n with
    | 0 => true
    | 1 => σ
    | _ + 2 => true
  saturated n {x y} f := by
    have hxy : x = y := f.2
    rw [hxy]
  closed_face {n} _ σ _ := by
    cases n with
    | zero => rfl
    | succ _ => exact PEmpty.elim σ

/-! ## Section 6: Main Theorem (`OMA.S_mo_239173.main`) -/

/-- Exactness predicate for the Mayer-Vietoris long exact sequence of an orbifold cover. -/
def IsMayerVietorisLES (G : DeltaGroupoid) (U V : SaturatedSubgroupoid G) (A : AbGroup)
    (conn : ∀ n : Nat,
      AbHom (orbifoldHomology G A (n + 1))
            (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n)) : Prop :=
  (∀ n : Nat, ∀ p : (prodAb (orbifoldHomology (restrictDeltaGroupoid G U) A n)
                            (orbifoldHomology (restrictDeltaGroupoid G V) A n)).Carrier,
    (mvHomologyBeta U V A n).toFun p = (orbifoldHomology G A n).zero ↔
    ∃ c, (mvHomologyAlpha U V A n).toFun c = p) ∧
  (∀ n : Nat, ∀ w : (orbifoldHomology G A (n + 1)).Carrier,
    (conn n).toFun w = (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n).zero ↔
    ∃ p, (mvHomologyBeta U V A (n + 1)).toFun p = w) ∧
  (∀ n : Nat, ∀ c : (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n).Carrier,
    (mvHomologyAlpha U V A n).toFun c =
      (prodAb (orbifoldHomology (restrictDeltaGroupoid G U) A n)
              (orbifoldHomology (restrictDeltaGroupoid G V) A n)).zero ↔
    ∃ w, (conn n).toFun w = c) ∧
  (∀ w : (orbifoldHomology G A 0).Carrier,
    ∃ p, (mvHomologyBeta U V A 0).toFun p = w)

/--
Main theorem for `mo-239173` (*Mayer-Vietoris sequence for orbifolds*):
1. **General Orbifold Mayer-Vietoris Theorem**: For every $\Delta$-groupoid `G`, every saturated
   orbifold cover `U, V`, and every abelian coefficient group `A`, the orbifold chain complexes
   form a short exact sequence in every degree and admit connecting homomorphisms `∂_{n+1}`
   making the Mayer-Vietoris long exact sequence exact everywhere.
2. **Global Quotient Specialization `[X/Γ]`**: Every `Γ`-invariant cover of a `Γ`-$\Delta$-set `X`
   induces a saturated orbifold cover of `actionDeltaGroupoid Γ act` and hence a Mayer-Vietoris
   long exact sequence in Borel/orbifold homology.
3. **Separation from Coarse-Space Homology**: On `[pt/(ℤ/2)]`, the coarse-space homology
   `H_1(pt; ℤ)` is trivial while `H_1^{orb}([pt/(ℤ/2)]; ℤ)` is non-trivial of exact order 2
   (`≅ ℤ/2`).
4. **Non-Trivial Connecting Homomorphism**: On `[S¹/(ℤ/2)]` covered by `circleCoverU, circleCoverV`,
   any connecting homomorphism satisfying the Mayer-Vietoris long exact sequence is non-zero
   in degree 1 (`∃ z, ∂_1(z) ≠ 0`).
-/
theorem main :
    -- Part 1: General orbifold Mayer-Vietoris SES of chains & LES in orbifold homology
    (∀ (G : DeltaGroupoid) (U V : SaturatedSubgroupoid G) (_ : IsOrbifoldCover G U V) (A : AbGroup),
      (∀ n : Nat,
        (∀ c₁ c₂, (mvChainAlpha U V A n).toFun c₁ = (mvChainAlpha U V A n).toFun c₂ → c₁ = c₂) ∧
        (∀ p, (mvChainBeta U V A n).toFun p = ((orbifoldChainComplex G A).grp n).zero ↔
              ∃ c, (mvChainAlpha U V A n).toFun c = p) ∧
        (∀ w, ∃ p, (mvChainBeta U V A n).toFun p = w)) ∧
      ∃ conn : ∀ n : Nat,
        AbHom (orbifoldHomology G A (n + 1))
              (orbifoldHomology (restrictDeltaGroupoid G (interSubgroupoid U V)) A n),
        IsMayerVietorisLES G U V A conn) ∧
    -- Part 2: Global quotient specialization [X/Γ]
    (∀ (Γ : SmallGroup) (act : DeltaGroupAction Γ)
       (U V : InvariantSubDelta act)
       (_ : ∀ n σ, U.mem n σ = true ∨ V.mem n σ = true)
       (A : AbGroup),
      ∃ (sU sV : SaturatedSubgroupoid (actionDeltaGroupoid Γ act)),
        (∀ n σ, sU.mem n σ = U.mem n σ) ∧
        (∀ n σ, sV.mem n σ = V.mem n σ) ∧
        IsOrbifoldCover (actionDeltaGroupoid Γ act) sU sV ∧
        ∃ conn : ∀ n : Nat,
          AbHom (orbifoldHomology (actionDeltaGroupoid Γ act) A (n + 1))
                (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid Γ act)
                  (interSubgroupoid sU sV)) A n),
          IsMayerVietorisLES (actionDeltaGroupoid Γ act) sU sV A conn) ∧
    -- Part 3: Orbifold homology strictly separates from coarse-space homology on [pt/(ℤ/2)]
    ((∀ x : (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).Carrier,
        x = (homologyAb (deltaChainComplex ptDeltaSet intAb) 1).zero) ∧
     (∃ x : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
        x ≠ (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).add x x =
          (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∧
        ∀ y : (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).Carrier,
          y = (orbifoldHomology (actionDeltaGroupoid z2Group ptZ2Action) intAb 1).zero ∨ y = x)) ∧
    -- Part 4: Non-zero connecting homomorphism ∂_1 on [S¹/(ℤ/2)]
    (IsOrbifoldCover (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV ∧
     ∀ conn : ∀ n : Nat,
       AbHom (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb (n + 1))
             (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
               (interSubgroupoid circleCoverU circleCoverV)) intAb n),
       IsMayerVietorisLES (actionDeltaGroupoid z2Group circleZ2Action) circleCoverU circleCoverV intAb conn →
       ∃ z : (orbifoldHomology (actionDeltaGroupoid z2Group circleZ2Action) intAb 1).Carrier,
         (conn 0).toFun z ≠
           (orbifoldHomology (restrictDeltaGroupoid (actionDeltaGroupoid z2Group circleZ2Action)
             (interSubgroupoid circleCoverU circleCoverV)) intAb 0).zero) := by
  sorry

end OMA.S_mo_239173
