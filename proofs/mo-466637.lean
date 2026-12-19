import OMAStatements.S_mo_466637
import Mathlib

/-!
# Disproof of OMA.S_mo_466637 (MathOverflow 466637: Optimal colorings)

Following Hollom and Randall Shaw (arXiv:2511.13709, Theorem 1.5, Section 3.3), we construct a
countable graph G with chromatic number ℵ₀ that admits no optimal coloring.

Vertices of G consist of base vertices (ℕ) together with 2(|e| - 1) gadget vertices for each
finite subset e ⊆ ℕ of size at least 2. Non-edges of G are precisely the pairs belonging to an
outer edge or inner edge of some gadget G_e, making the independent sets of G exactly the
subsets of edges of the gadget hypergraph (plus singletons). Every proper coloring uses at least
|e| - 1 classes on the added vertices of G_e, and if it uses exactly |e| - 1 then those classes
must be the inner edges (covering no base vertex). A finite local recoloring on at most three
gadgets then strictly reduces the number of color classes while keeping the same palette α.
-/

namespace OMA.P_mo_466637

open Cardinal
open scoped Classical

abbrev Edge := { e : Finset ℕ // 2 ≤ e.card }

noncomputable def edgeElem (e : Edge) (j : Fin e.1.card) : ℕ :=
  e.1.orderEmbOfFin rfl j

private lemma edgeElem_injective (e : Edge) : Function.Injective (edgeElem e) :=
  (e.1.orderEmbOfFin rfl).injective

private lemma edgeElem_mem (e : Edge) (j : Fin e.1.card) : edgeElem e j ∈ e.1 :=
  Finset.orderEmbOfFin_mem e.1 rfl j

private lemma mem_edge_iff (e : Edge) (n : ℕ) :
    n ∈ e.1 ↔ ∃ j : Fin e.1.card, edgeElem e j = n := by
  have hr : Set.range (e.1.orderEmbOfFin rfl) = (e.1 : Set ℕ) :=
    Finset.range_orderEmbOfFin e.1 rfl
  constructor
  · intro hn
    have : n ∈ Set.range (e.1.orderEmbOfFin rfl) := hr.symm ▸ hn
    exact this
  · rintro ⟨j, rfl⟩
    exact edgeElem_mem e j

inductive V : Type
  | base (n : ℕ) : V
  | pos (e : Edge) (i : Fin (e.1.card - 1)) : V
  | neg (e : Edge) (i : Fin (e.1.card - 1)) : V
  deriving DecidableEq

private instance : Countable V := by
  let f : V → ℕ ⊕ (Σ e : Edge, Fin (e.1.card - 1) × Bool)
    | .base n => Sum.inl n
    | .pos e i => Sum.inr ⟨e, i, true⟩
    | .neg e i => Sum.inr ⟨e, i, false⟩
  have hf : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq,
      reduceCtorEq] at h
    · exact congrArg V.base h
    · rcases h with ⟨rfl, hi⟩; simp at hi; rw [hi]
    · rcases h with ⟨rfl, hi⟩; simp at hi
    · rcases h with ⟨rfl, hi⟩; simp at hi
    · rcases h with ⟨rfl, hi⟩; simp at hi; rw [hi]
  exact hf.countable

def isAdded (e : Edge) : V → Prop
  | .pos e' _ => e' = e
  | .neg e' _ => e' = e
  | .base _ => False

def InOuter (e : Edge) (j : Fin e.1.card) : V → Prop
  | .base n => n = edgeElem e j
  | .pos e' i => e' = e ∧ i.val = j.val
  | .neg e' i => e' = e ∧ i.val + 1 = j.val

def InInner (e : Edge) (i : Fin (e.1.card - 1)) : V → Prop
  | .pos e' i' => e' = e ∧ i'.val = i.val
  | .neg e' i' => e' = e ∧ i'.val = i.val
  | .base _ => False

def SameHyperedge (x y : V) : Prop :=
  (∃ e j, InOuter e j x ∧ InOuter e j y) ∨ (∃ e i, InInner e i x ∧ InInner e i y)

private lemma sameHyperedge_symm {x y : V} (h : SameHyperedge x y) : SameHyperedge y x := by
  rcases h with ⟨e, j, hx, hy⟩ | ⟨e, i, hx, hy⟩
  · exact Or.inl ⟨e, j, hy, hx⟩
  · exact Or.inr ⟨e, i, hy, hx⟩

def G : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ SameHyperedge x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hs => h.2 (sameHyperedge_symm hs)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma not_adj_of_inOuter {e : Edge} {j : Fin e.1.card} {x y : V}
    (hx : InOuter e j x) (hy : InOuter e j y) : ¬ G.Adj x y :=
  fun h => h.2 (Or.inl ⟨e, j, hx, hy⟩)

private lemma not_adj_of_inInner {e : Edge} {i : Fin (e.1.card - 1)} {x y : V}
    (hx : InInner e i x) (hy : InInner e i y) : ¬ G.Adj x y :=
  fun h => h.2 (Or.inr ⟨e, i, hx, hy⟩)

private lemma base_adj {m n : ℕ} (h : m ≠ n) : G.Adj (V.base m) (V.base n) := by
  refine ⟨fun heq => h (V.base.inj heq), ?_⟩
  rintro (⟨e, j, hm, hn⟩ | ⟨e, i, hm, _⟩)
  · simp [InOuter] at hm hn
    exact h (hm.trans hn.symm)
  · simp [InInner] at hm

private lemma chi_G : OMA.S_mo_466637.chi G = ℵ₀ := by
  apply le_antisymm
  · refine le_trans (csInf_le (OrderBot.bddBelow _) ?_) (Cardinal.mk_le_aleph0 (α := V))
    exact ⟨V, SimpleGraph.Coloring.mk id (fun h => h.1), rfl⟩
  · refine le_csInf ?_ ?_
    · exact ⟨#V, V, SimpleGraph.Coloring.mk id (fun h => h.1), rfl⟩
    · rintro κ ⟨α, c, rfl⟩
      have hinj : Function.Injective (fun n : ℕ => c (V.base n)) := by
        intro m n hmn
        by_contra hne
        exact c.valid (base_adj hne) hmn
      rw [← Cardinal.mk_nat]
      exact Cardinal.mk_le_of_injective hinj

section IndepStructure

private lemma indep_base_unique {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {m n : ℕ} (hm : V.base m ∈ S) (hn : V.base n ∈ S) : m = n := by
  by_contra hne
  exact hS _ hm _ hn (base_adj hne)

private lemma indep_of_pos {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {e : Edge} {i : Fin (e.1.card - 1)} (hi : V.pos e i ∈ S) :
    (∀ y ∈ S, InOuter e ⟨i.val, by have := e.2; omega⟩ y) ∨ (∀ y ∈ S, InInner e i y) := by
  by_cases hneg : V.neg e i ∈ S
  · right
    intro y hy
    have h1 : y = V.pos e i ∨ SameHyperedge (V.pos e i) y := by
      by_contra hc
      push Not at hc
      exact hS _ hi _ hy ⟨hc.1.symm, hc.2⟩
    have h2 : y = V.neg e i ∨ SameHyperedge (V.neg e i) y := by
      by_contra hc
      push Not at hc
      exact hS _ hneg _ hy ⟨hc.1.symm, hc.2⟩
    rcases h1 with rfl | (⟨e1, j1, h1a, h1b⟩ | ⟨e1, i1, h1a, h1b⟩)
    · exact ⟨rfl, rfl⟩
    · simp only [InOuter] at h1a
      rcases h1a with ⟨rfl, hj1⟩
      rcases h2 with rfl | (⟨e2, j2, h2a, h2b⟩ | ⟨e2, i2, h2a, h2b⟩)
      · exact ⟨rfl, rfl⟩
      · simp only [InOuter] at h2a
        rcases h2a with ⟨rfl, hj2⟩
        cases y with
        | base n =>
          simp only [InOuter] at h1b h2b
          have : j1 = j2 := edgeElem_injective e (h1b.symm.trans h2b)
          have : j1.val = j2.val := congrArg Fin.val this
          omega
        | pos e' i' =>
          simp only [InOuter] at h1b h2b
          omega
        | neg e' i' =>
          simp only [InOuter] at h1b h2b
          omega
      · simp only [InInner] at h2a
        rcases h2a with ⟨rfl, hi2⟩
        have : i2 = i := Fin.ext hi2.symm
        exact this ▸ h2b
    · simp only [InInner] at h1a
      rcases h1a with ⟨rfl, hi1⟩
      have : i1 = i := Fin.ext hi1.symm
      exact this ▸ h1b
  · left
    intro y hy
    by_cases hypos : y = V.pos e i
    · subst hypos
      exact ⟨rfl, rfl⟩
    · have hs : SameHyperedge (V.pos e i) y := by
        by_contra hns
        exact hS _ hi _ hy ⟨fun h => hypos h.symm, hns⟩
      rcases hs with ⟨e1, j1, h1a, h1b⟩ | ⟨e1, i1, h1a, h1b⟩
      · simp only [InOuter] at h1a
        rcases h1a with ⟨rfl, hj1⟩
        have hj : j1 = ⟨i.val, by have := e.2; omega⟩ := Fin.ext hj1.symm
        exact hj ▸ h1b
      · simp only [InInner] at h1a
        rcases h1a with ⟨rfl, hi1⟩
        cases y with
        | base _ => simp [InInner] at h1b
        | pos e' i' =>
          simp only [InInner] at h1b
          rcases h1b with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext (hi'.trans hi1.symm)
          subst this
          exact (hypos rfl).elim
        | neg e' i' =>
          simp only [InInner] at h1b
          rcases h1b with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext (hi'.trans hi1.symm)
          subst this
          exact (hneg hy).elim

private lemma indep_of_neg {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {e : Edge} {i : Fin (e.1.card - 1)} (hi : V.neg e i ∈ S) :
    (∀ y ∈ S, InOuter e ⟨i.val + 1, by have := e.2; omega⟩ y) ∨ (∀ y ∈ S, InInner e i y) := by
  by_cases hpos : V.pos e i ∈ S
  · rcases indep_of_pos hS hpos with hout | hinn
    · exfalso
      have := hout _ hi
      simp [InOuter] at this
    · exact Or.inr hinn
  · left
    intro y hy
    by_cases hyneg : y = V.neg e i
    · subst hyneg
      exact ⟨rfl, rfl⟩
    · have hs : SameHyperedge (V.neg e i) y := by
        by_contra hns
        exact hS _ hi _ hy ⟨fun h => hyneg h.symm, hns⟩
      rcases hs with ⟨e1, j1, h1a, h1b⟩ | ⟨e1, i1, h1a, h1b⟩
      · simp only [InOuter] at h1a
        rcases h1a with ⟨rfl, hj1⟩
        have hj : j1 = ⟨i.val + 1, by have := e.2; omega⟩ := Fin.ext hj1.symm
        exact hj ▸ h1b
      · simp only [InInner] at h1a
        rcases h1a with ⟨rfl, hi1⟩
        cases y with
        | base _ => simp [InInner] at h1b
        | pos e' i' =>
          simp only [InInner] at h1b
          rcases h1b with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext (hi'.trans hi1.symm)
          subst this
          exact (hpos hy).elim
        | neg e' i' =>
          simp only [InInner] at h1b
          rcases h1b with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext (hi'.trans hi1.symm)
          subst this
          exact (hyneg rfl).elim

private lemma indep_added_structure {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {e : Edge} {x : V} (hx : x ∈ S) (hxe : isAdded e x) :
    (∃ j : Fin e.1.card, ∀ y ∈ S, InOuter e j y) ∨
    (∃ i : Fin (e.1.card - 1), ∀ y ∈ S, InInner e i y) := by
  cases x with
  | base _ => simp [isAdded] at hxe
  | pos e' i =>
    simp only [isAdded] at hxe
    subst hxe
    rcases indep_of_pos hS hx with hout | hinn
    · exact Or.inl ⟨⟨i.val, by have := e'.2; omega⟩, hout⟩
    · exact Or.inr ⟨i, hinn⟩
  | neg e' i =>
    simp only [isAdded] at hxe
    subst hxe
    rcases indep_of_neg hS hx with hout | hinn
    · exact Or.inl ⟨⟨i.val + 1, by have := e'.2; omega⟩, hout⟩
    · exact Or.inr ⟨i, hinn⟩

private lemma indep_unique_edge {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {e₁ e₂ : Edge} {x y : V} (hx : x ∈ S) (hx1 : isAdded e₁ x) (hy : y ∈ S) (hy2 : isAdded e₂ y) :
    e₁ = e₂ := by
  rcases indep_added_structure hS hx hx1 with ⟨j, hout⟩ | ⟨i, hinn⟩
  · have hyo := hout y hy
    cases y with
    | base _ => simp [isAdded] at hy2
    | pos e' _ => simp [isAdded] at hy2; simp [InOuter] at hyo; exact hyo.1.symm.trans hy2
    | neg e' _ => simp [isAdded] at hy2; simp [InOuter] at hyo; exact hyo.1.symm.trans hy2
  · have hyi := hinn y hy
    cases y with
    | base _ => simp [isAdded] at hy2
    | pos e' _ => simp [isAdded] at hy2; simp [InInner] at hyi; exact hyi.1.symm.trans hy2
    | neg e' _ => simp [isAdded] at hy2; simp [InInner] at hyi; exact hyi.1.symm.trans hy2

private lemma indep_base_mem_edge {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    {e : Edge} {x : V} (hx : x ∈ S) (hxe : isAdded e x) {n : ℕ} (hn : V.base n ∈ S) :
    n ∈ e.1 := by
  rcases indep_added_structure hS hx hxe with ⟨j, hout⟩ | ⟨i, hinn⟩
  · have hno := hout _ hn
    simp only [InOuter] at hno
    rw [hno]
    exact edgeElem_mem e j
  · have hni := hinn _ hn
    simp [InInner] at hni

/-- The finite set of added vertices of gadget G_e. -/
def addedFinset (e : Edge) : Finset V :=
  (Finset.univ.image (fun i : Fin (e.1.card - 1) => V.pos e i)) ∪
  (Finset.univ.image (fun i : Fin (e.1.card - 1) => V.neg e i))

private lemma mem_addedFinset (e : Edge) (x : V) : x ∈ addedFinset e ↔ isAdded e x := by
  simp only [addedFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  cases x with
  | base _ => simp [isAdded]
  | pos e' i =>
    simp only [isAdded, V.pos.injEq, reduceCtorEq, exists_false, or_false]
    constructor
    · rintro ⟨j, rfl, _⟩; rfl
    · rintro rfl; exact ⟨i, rfl, HEq.rfl⟩
  | neg e' i =>
    simp only [isAdded, V.neg.injEq, reduceCtorEq, exists_false, false_or]
    constructor
    · rintro ⟨j, rfl, _⟩; rfl
    · rintro rfl; exact ⟨i, rfl, HEq.rfl⟩

private lemma card_addedFinset (e : Edge) : (addedFinset e).card = 2 * (e.1.card - 1) := by
  rw [addedFinset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
        Finset.card_fin]
    omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨i, rfl⟩
    rcases hx2 with ⟨j, h⟩
    exact V.noConfusion h

private lemma card_inter_added_le_two {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (e : Edge) :
    ((addedFinset e).filter (· ∈ S)).card ≤ 2 := by
  by_cases hne : ((addedFinset e).filter (· ∈ S)).Nonempty
  · rcases hne with ⟨x, hx⟩
    rw [Finset.mem_filter, mem_addedFinset] at hx
    rcases indep_added_structure hS hx.2 hx.1 with ⟨j, hout⟩ | ⟨i, hinn⟩
    · -- At most {pos e j, neg e (j-1)}
      let F : Finset V :=
        (if h1 : j.val < e.1.card - 1 then {V.pos e ⟨j.val, h1⟩} else ∅) ∪
        (if h2 : 0 < j.val then {V.neg e ⟨j.val - 1, by have := j.2; omega⟩} else ∅)
      have hsub : (addedFinset e).filter (· ∈ S) ⊆ F := by
        intro y hy
        rw [Finset.mem_filter, mem_addedFinset] at hy
        have hyo := hout y hy.2
        cases y with
        | base _ => simp [isAdded] at hy
        | pos e' i' =>
          simp only [InOuter] at hyo
          rcases hyo with ⟨rfl, hij⟩
          have h1 : j.val < e'.1.card - 1 := by omega
          simp only [F, Finset.mem_union, dif_pos h1, Finset.mem_singleton]
          left
          congr 1
          exact Fin.ext hij
        | neg e' i' =>
          simp only [InOuter] at hyo
          rcases hyo with ⟨rfl, hij⟩
          have h2 : 0 < j.val := by omega
          simp only [F, Finset.mem_union, dif_pos h2, Finset.mem_singleton]
          right
          congr 1
          exact Fin.ext (by dsimp only at hij ⊢; omega)
      have hF : F.card ≤ 2 := by
        calc F.card
          _ ≤ (if h1 : j.val < e.1.card - 1 then ({V.pos e ⟨j.val, h1⟩} : Finset V) else ∅).card +
              (if h2 : 0 < j.val then ({V.neg e ⟨j.val - 1, by have := j.2; omega⟩} : Finset V) else ∅).card :=
                Finset.card_union_le _ _
          _ ≤ 1 + 1 := by
                apply Nat.add_le_add <;> (split_ifs <;> simp)
          _ = 2 := rfl
      exact (Finset.card_le_card hsub).trans hF
    · -- Subset of {pos e i, neg e i}
      have hsub : (addedFinset e).filter (· ∈ S) ⊆ {V.pos e i, V.neg e i} := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hyi := hinn y hy.2
        cases y with
        | base _ => simp [InInner] at hyi
        | pos e' i' =>
          simp only [InInner] at hyi
          rcases hyi with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext hi'
          subst this
          simp
        | neg e' i' =>
          simp only [InInner] at hyi
          rcases hyi with ⟨rfl, hi'⟩
          have : i' = i := Fin.ext hi'
          subst this
          simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

end IndepStructure

section GadgetClasses

variable {α : Type} (c₀ : G.Coloring α)

private lemma fib_indep {s : Set V} (hs : s ∈ OMA.S_mo_466637.Fib c₀) :
    ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  rcases hs with ⟨_, a, rfl⟩
  intro x hx y hy hadj
  exact c₀.valid hadj (hx.trans hy.symm)

private lemma fib_mem_self (x : V) : c₀ ⁻¹' {c₀ x} ∈ OMA.S_mo_466637.Fib c₀ :=
  ⟨⟨x, rfl⟩, c₀ x, rfl⟩

private lemma fib_eq_of_mem {s : Set V} (hs : s ∈ OMA.S_mo_466637.Fib c₀) {x : V} (hx : x ∈ s) :
    s = c₀ ⁻¹' {c₀ x} := by
  rcases hs with ⟨_, a, rfl⟩
  have hxa : c₀ x = a := hx
  rw [hxa]

/-- The Finset of color classes of c₀ that meet the added vertices of gadget G_e. -/
noncomputable def gadgetClasses (e : Edge) : Finset (Set V) :=
  (addedFinset e).image (fun x => c₀ ⁻¹' {c₀ x})

private lemma mem_gadgetClasses {e : Edge} {s : Set V} :
    s ∈ gadgetClasses c₀ e ↔ s ∈ OMA.S_mo_466637.Fib c₀ ∧ ∃ x ∈ s, isAdded e x := by
  simp only [gadgetClasses, Finset.mem_image, mem_addedFinset]
  constructor
  · rintro ⟨x, hxe, rfl⟩
    exact ⟨fib_mem_self c₀ x, x, rfl, hxe⟩
  · rintro ⟨hs, x, hxs, hxe⟩
    exact ⟨x, hxe, (fib_eq_of_mem c₀ hs hxs).symm⟩

private lemma gadgetClasses_subset_fib (e : Edge) :
    (gadgetClasses c₀ e : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ :=
  fun _ hs => (mem_gadgetClasses c₀).mp hs |>.1

private lemma gadgetClasses_disjoint {e₁ e₂ : Edge} (hne : e₁ ≠ e₂) :
    Disjoint (gadgetClasses c₀ e₁) (gadgetClasses c₀ e₂) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  rcases (mem_gadgetClasses c₀).mp hs1 with ⟨hs, x, hxs, hx1⟩
  rcases (mem_gadgetClasses c₀).mp hs2 with ⟨_, y, hys, hy2⟩
  exact hne (indep_unique_edge (fib_indep c₀ hs) hxs hx1 hys hy2)

private lemma gadgetClasses_card_ge (e : Edge) :
    e.1.card - 1 ≤ (gadgetClasses c₀ e).card := by
  have hsum : (addedFinset e).card =
      ∑ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, gadgetClasses, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨c₀ ⁻¹' {c₀ x}, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_filter] at hx1 hx2
        have h1 : s₁ = c₀ ⁻¹' {c₀ x} := fib_eq_of_mem c₀ (gadgetClasses_subset_fib c₀ e ‹_›) hx1.2
        have h2 : s₂ = c₀ ⁻¹' {c₀ x} := fib_eq_of_mem c₀ (gadgetClasses_subset_fib c₀ e ‹_›) hx2.2
        exact hne (h1.trans h2.symm)
  have hle : ∑ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card ≤
      ∑ _s ∈ gadgetClasses c₀ e, 2 := by
    apply Finset.sum_le_sum
    intro s hs
    exact card_inter_added_le_two (fib_indep c₀ (gadgetClasses_subset_fib c₀ e hs)) e
  rw [Finset.sum_const, smul_eq_mul, ← hsum, card_addedFinset] at hle
  omega

/-- If gadgetClasses c₀ e has exact minimum size |e| - 1, then every class in it is an inner edge
of G_e, so none of them contains any base vertex. -/
private lemma no_base_of_gadgetClasses_card_eq {e : Edge}
    (hcard : (gadgetClasses c₀ e).card = e.1.card - 1) :
    ∀ s ∈ gadgetClasses c₀ e, ∀ n : ℕ, V.base n ∉ s := by
  classical
  -- First show every s ∈ gadgetClasses c₀ e has exact added-intersection size 2
  have hsum : (addedFinset e).card =
      ∑ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, gadgetClasses, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨c₀ ⁻¹' {c₀ x}, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_filter] at hx1 hx2
        have h1 := fib_eq_of_mem c₀ (gadgetClasses_subset_fib c₀ e ‹_›) hx1.2
        have h2 := fib_eq_of_mem c₀ (gadgetClasses_subset_fib c₀ e ‹_›) hx2.2
        exact hne (h1.trans h2.symm)
  have hall2 : ∀ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card = 2 := by
    have hle : ∀ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card ≤ 2 := fun s hs =>
      card_inter_added_le_two (fib_indep c₀ (gadgetClasses_subset_fib c₀ e hs)) e
    have hsum_eq : ∑ s ∈ gadgetClasses c₀ e, ((addedFinset e).filter (· ∈ s)).card =
        ∑ _s ∈ gadgetClasses c₀ e, 2 := by
      rw [← hsum, card_addedFinset, Finset.sum_const, smul_eq_mul, hcard, mul_comm]
    intro s hs
    by_contra hne
    have hlt : ((addedFinset e).filter (· ∈ s)).card < 2 := lt_of_le_of_ne (hle s hs) hne
    have hstrict := Finset.sum_lt_sum hle ⟨s, hs, hlt⟩
    omega
  -- By induction on i < e.1.card - 1, the class of pos e i is contained in InInner e i
  have hinner : ∀ (i : ℕ) (hi : i < e.1.card - 1),
      ∀ y ∈ c₀ ⁻¹' {c₀ (V.pos e ⟨i, hi⟩)}, InInner e ⟨i, hi⟩ y := by
    intro i
    induction i with
    | zero =>
      intro hi
      set s0 := c₀ ⁻¹' {c₀ (V.pos e ⟨0, hi⟩)}
      have hs0_mem : s0 ∈ gadgetClasses c₀ e :=
        (mem_gadgetClasses c₀).mpr ⟨fib_mem_self c₀ _, V.pos e ⟨0, hi⟩, rfl, rfl⟩
      rcases indep_of_pos (fib_indep c₀ (fib_mem_self c₀ _)) (show V.pos e ⟨0, hi⟩ ∈ s0 from rfl) with hout | hinn
      · exfalso
        have hsub : (addedFinset e).filter (· ∈ s0) ⊆ {V.pos e ⟨0, hi⟩} := by
          intro y hy
          rw [Finset.mem_filter, mem_addedFinset] at hy
          have hyo := hout y hy.2
          cases y with
          | base _ => simp [isAdded] at hy
          | pos e' i' =>
            simp only [InOuter] at hyo
            rcases hyo with ⟨rfl, hi'⟩
            simp only [Finset.mem_singleton]
            congr 1
            exact Fin.ext hi'
          | neg e' i' =>
            simp only [InOuter] at hyo
            omega
        have hc := Finset.card_le_card hsub
        rw [hall2 s0 hs0_mem, Finset.card_singleton] at hc
        omega
      · exact hinn
    | succ i ih =>
      intro hi
      set si := c₀ ⁻¹' {c₀ (V.pos e ⟨i + 1, hi⟩)}
      have hsi_mem : si ∈ gadgetClasses c₀ e :=
        (mem_gadgetClasses c₀).mpr ⟨fib_mem_self c₀ _, V.pos e ⟨i + 1, hi⟩, rfl, rfl⟩
      rcases indep_of_pos (fib_indep c₀ (fib_mem_self c₀ _)) (show V.pos e ⟨i + 1, hi⟩ ∈ si from rfl) with hout | hinn
      · exfalso
        -- Then si ∩ addedFinset e has card 2, so it must contain neg e ⟨i, _⟩
        have hprev_lt : i < e.1.card - 1 := by omega
        have hsub : (addedFinset e).filter (· ∈ si) ⊆ {V.pos e ⟨i + 1, hi⟩, V.neg e ⟨i, hprev_lt⟩} := by
          intro y hy
          rw [Finset.mem_filter, mem_addedFinset] at hy
          have hyo := hout y hy.2
          cases y with
          | base _ => simp [isAdded] at hy
          | pos e' i' =>
            simp only [InOuter] at hyo
            rcases hyo with ⟨rfl, hi'⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            left; congr 1; exact Fin.ext hi'
          | neg e' i' =>
            simp only [InOuter] at hyo
            rcases hyo with ⟨rfl, hi'⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            right; congr 1; exact Fin.ext (by dsimp only at hi' ⊢; omega)
        have hneg_in : V.neg e ⟨i, hprev_lt⟩ ∈ si := by
          by_contra hnot
          have hsub1 : (addedFinset e).filter (· ∈ si) ⊆ {V.pos e ⟨i + 1, hi⟩} := by
            intro y hy
            have hy2 := hsub hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy2 ⊢
            rcases hy2 with rfl | rfl
            · rfl
            · exact (hnot (Finset.mem_filter.mp hy).2).elim
          have hc := Finset.card_le_card hsub1
          rw [hall2 si hsi_mem, Finset.card_singleton] at hc
          omega
        -- By IH, the class of pos e ⟨i, hprev_lt⟩ also contains neg e ⟨i, hprev_lt⟩!
        set sprev := c₀ ⁻¹' {c₀ (V.pos e ⟨i, hprev_lt⟩)}
        have hsprev_mem : sprev ∈ gadgetClasses c₀ e :=
          (mem_gadgetClasses c₀).mpr ⟨fib_mem_self c₀ _, V.pos e ⟨i, hprev_lt⟩, rfl, rfl⟩
        have hprev_in : V.neg e ⟨i, hprev_lt⟩ ∈ sprev := by
          by_contra hnot
          have hsub1 : (addedFinset e).filter (· ∈ sprev) ⊆ {V.pos e ⟨i, hprev_lt⟩} := by
            intro y hy
            have hyi := ih hprev_lt y (Finset.mem_filter.mp hy).2
            cases y with
            | base _ => simp [InInner] at hyi
            | pos e' i' =>
              simp only [InInner] at hyi
              rcases hyi with ⟨rfl, hi'⟩
              have : i' = ⟨i, hprev_lt⟩ := Fin.ext hi'
              subst this
              simp
            | neg e' i' =>
              simp only [InInner] at hyi
              rcases hyi with ⟨rfl, hi'⟩
              have : i' = ⟨i, hprev_lt⟩ := Fin.ext hi'
              subst this
              exact (hnot (Finset.mem_filter.mp hy).2).elim
          have hc := Finset.card_le_card hsub1
          rw [hall2 sprev hsprev_mem, Finset.card_singleton] at hc
          omega
        have heq_cls : si = sprev := by
          have h1 := fib_eq_of_mem c₀ (fib_mem_self c₀ _) hneg_in
          have h2 := fib_eq_of_mem c₀ (fib_mem_self c₀ _) hprev_in
          exact h1.trans h2.symm
        have hpos_in_si : V.pos e ⟨i, hprev_lt⟩ ∈ si := heq_cls ▸ (show V.pos e ⟨i, hprev_lt⟩ ∈ sprev from rfl)
        have hout_contra := hout _ hpos_in_si
        simp [InOuter] at hout_contra
      · exact hinn
  -- Now every s ∈ gadgetClasses c₀ e contains some pos e i or neg e i, hence equals the class of pos e i
  intro s hs n hbase
  rcases (mem_gadgetClasses c₀).mp hs with ⟨hs_fib, x, hxs, hxe⟩
  cases x with
  | base _ => simp [isAdded] at hxe
  | pos e' i =>
    simp only [isAdded] at hxe
    subst hxe
    have hs_eq : s = c₀ ⁻¹' {c₀ (V.pos e' i)} := fib_eq_of_mem c₀ hs_fib hxs
    have hmem : V.base n ∈ c₀ ⁻¹' {c₀ (V.pos e' ⟨i.val, i.2⟩)} := by
      rw [← hs_eq]; exact hbase
    have := hinner i.val i.2 (V.base n) hmem
    simp [InInner] at this
  | neg e' i =>
    simp only [isAdded] at hxe
    subst hxe
    set sp := c₀ ⁻¹' {c₀ (V.pos e' i)}
    have hsp_mem : sp ∈ gadgetClasses c₀ e' :=
      (mem_gadgetClasses c₀).mpr ⟨fib_mem_self c₀ _, V.pos e' i, rfl, rfl⟩
    have hneg_in_sp : V.neg e' i ∈ sp := by
      by_contra hnot
      have hsub1 : (addedFinset e').filter (· ∈ sp) ⊆ {V.pos e' i} := by
        intro y hy
        have hyi := hinner i.val i.2 y (Finset.mem_filter.mp hy).2
        cases y with
        | base _ => simp [InInner] at hyi
        | pos e'' i'' =>
          simp only [InInner] at hyi
          rcases hyi with ⟨rfl, hi''⟩
          have : i'' = i := Fin.ext hi''
          subst this
          simp
        | neg e'' i'' =>
          simp only [InInner] at hyi
          rcases hyi with ⟨rfl, hi''⟩
          have : i'' = i := Fin.ext hi''
          subst this
          exact (hnot (Finset.mem_filter.mp hy).2).elim
      have hc := Finset.card_le_card hsub1
      rw [hall2 sp hsp_mem, Finset.card_singleton] at hc
      omega
    have hs_eq : s = sp := (fib_eq_of_mem c₀ hs_fib hxs).trans (fib_eq_of_mem c₀ (fib_mem_self c₀ _) hneg_in_sp).symm
    have hmem : V.base n ∈ c₀ ⁻¹' {c₀ (V.pos e' ⟨i.val, i.2⟩)} := by
      dsimp only [sp] at hs_eq
      rw [← hs_eq]
      exact hbase
    have := hinner i.val i.2 (V.base n) hmem
    simp [InInner] at this

end GadgetClasses

section LocalRecoloring

/-- Master finite-swap lemma: replacing a finite subset OLD ⊆ Fib c₀ by a strictly smaller
finite partition NEW of the exact same vertex union into nonempty independent sets produces
a coloring c with the same palette α and |Fib c \ Fib c₀| < |Fib c₀ \ Fib c|. -/
private lemma not_optimal_of_finite_swap {α : Type} (c₀ : G.Coloring α)
    (OLD NEW : Finset (Set V))
    (hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀)
    (hcard_lt : NEW.card < OLD.card)
    (hNEW_ne : ∀ t ∈ NEW, t.Nonempty)
    (hNEW_indep : ∀ t ∈ NEW, ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y)
    (hNEW_disj : (NEW : Set (Set V)).PairwiseDisjoint id)
    (hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t)) :
    ∃ c : G.Coloring α,
      #↥(OMA.S_mo_466637.Fib c \ OMA.S_mo_466637.Fib c₀) <
      #↥(OMA.S_mo_466637.Fib c₀ \ OMA.S_mo_466637.Fib c) := by
  classical
  -- Choose color col s for each s ∈ OLD
  have hcol_ex : ∀ s : { s // s ∈ OLD }, ∃ a : α, s.1 = c₀ ⁻¹' {a} := fun s =>
    (hOLD_sub s.2).2
  choose col hcol using hcol_ex
  have hcol_inj : Function.Injective col := by
    intro s₁ s₂ heq
    apply Subtype.ext
    rw [hcol s₁, hcol s₂, heq]
  -- Choose an injection ι : NEW → OLD (since NEW.card < OLD.card)
  have hle_card : Fintype.card { t // t ∈ NEW } ≤ Fintype.card { s // s ∈ OLD } := by
    simp only [Fintype.card_coe]
    exact le_of_lt hcard_lt
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle_card
  let ι : { t // t ∈ NEW } → { s // s ∈ OLD } := emb
  have hι_inj : Function.Injective ι := emb.injective
  let newCol : { t // t ∈ NEW } → α := fun t => col (ι t)
  have hnewCol_inj : Function.Injective newCol := hcol_inj.comp hι_inj
  -- Define the recolored function cFun : V → α
  let cFun : V → α := fun x =>
    if h : ∃ t ∈ NEW, x ∈ t then newCol ⟨h.choose, h.choose_spec.1⟩ else c₀ x
  have hcFun_of_mem : ∀ t (ht : t ∈ NEW) {x : V}, x ∈ t → cFun x = newCol ⟨t, ht⟩ := by
    intro t ht x hxt
    have hex : ∃ t' ∈ NEW, x ∈ t' := ⟨t, ht, hxt⟩
    simp only [cFun, dif_pos hex]
    have hteq : hex.choose = t := by
      by_contra hne
      exact Set.disjoint_left.mp (hNEW_disj hex.choose_spec.1 ht hne) hex.choose_spec.2 hxt
    congr 1
    exact Subtype.ext hteq
  have hcFun_not_mem : ∀ {x : V}, x ∉ (⋃ t ∈ NEW, t) → cFun x = c₀ x := by
    intro x hx
    have hnot : ¬ ∃ t ∈ NEW, x ∈ t := by
      simpa [Set.mem_iUnion] using hx
    simp only [cFun, dif_neg hnot]
  have hnewCol_not_outside : ∀ (t : { t // t ∈ NEW }) {x : V},
      x ∉ (⋃ t' ∈ NEW, t') → c₀ x ≠ newCol t := by
    intro t x hx heq
    apply hx
    rw [← hunion, Set.mem_iUnion₂]
    refine ⟨(ι t).1, (ι t).2, ?_⟩
    rw [hcol (ι t)]
    exact heq
  -- Verify cFun is a proper coloring of G
  let c : G.Coloring α := SimpleGraph.Coloring.mk cFun (by
    intro x y hadj heq
    by_cases hx : x ∈ (⋃ t ∈ NEW, t) <;> by_cases hy : y ∈ (⋃ t ∈ NEW, t)
    · rcases Set.mem_iUnion₂.mp hx with ⟨tx, htx, hxtx⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨ty, hty, hyty⟩
      rw [hcFun_of_mem tx htx hxtx, hcFun_of_mem ty hty hyty] at heq
      have hteq : tx = ty := congrArg Subtype.val (hnewCol_inj heq)
      subst hteq
      exact hNEW_indep tx htx x hxtx y hyty hadj
    · rcases Set.mem_iUnion₂.mp hx with ⟨tx, htx, hxtx⟩
      rw [hcFun_of_mem tx htx hxtx, hcFun_not_mem hy] at heq
      exact hnewCol_not_outside ⟨tx, htx⟩ hy heq.symm
    · rcases Set.mem_iUnion₂.mp hy with ⟨ty, hty, hyty⟩
      rw [hcFun_not_mem hx, hcFun_of_mem ty hty hyty] at heq
      exact hnewCol_not_outside ⟨ty, hty⟩ hx heq
    · rw [hcFun_not_mem hx, hcFun_not_mem hy] at heq
      exact c₀.valid hadj heq)
  -- Characterize Fib c = (Fib c₀ \ OLD) ∪ NEW
  have hFib_c : OMA.S_mo_466637.Fib c =
      (OMA.S_mo_466637.Fib c₀ \ (OLD : Set (Set V))) ∪ (NEW : Set (Set V)) := by
    ext s
    constructor
    · rintro ⟨⟨x, hxs⟩, a, rfl⟩
      by_cases hx : x ∈ (⋃ t ∈ NEW, t)
      · right
        rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, hxt⟩
        have ha : newCol ⟨t, ht⟩ = a := by
          have := hcFun_of_mem t ht hxt
          exact this.symm.trans hxs
        have hseq : c ⁻¹' {a} = t := by
          ext y
          constructor
          · intro hy
            by_cases hyu : y ∈ (⋃ t' ∈ NEW, t')
            · rcases Set.mem_iUnion₂.mp hyu with ⟨t', ht', hyt'⟩
              have hcy : c y = newCol ⟨t', ht'⟩ := hcFun_of_mem t' ht' hyt'
              have : newCol ⟨t', ht'⟩ = newCol ⟨t, ht⟩ := hcy.symm.trans (hy.trans ha.symm)
              have hteq : t' = t := congrArg Subtype.val (hnewCol_inj this)
              exact hteq ▸ hyt'
            · exfalso
              have hcy : c y = c₀ y := hcFun_not_mem hyu
              exact hnewCol_not_outside ⟨t, ht⟩ hyu (hcy.symm.trans (hy.trans ha.symm))
          · intro hyt
            exact (hcFun_of_mem t ht hyt).trans ha
        exact hseq.symm ▸ ht
      · left
        have ha : c₀ x = a := (hcFun_not_mem hx).symm.trans hxs
        have hseq : c ⁻¹' {a} = c₀ ⁻¹' {a} := by
          ext y
          constructor
          · intro hy
            by_cases hyu : y ∈ (⋃ t' ∈ NEW, t')
            · exfalso
              rcases Set.mem_iUnion₂.mp hyu with ⟨t', ht', hyt'⟩
              have hcy : c y = newCol ⟨t', ht'⟩ := hcFun_of_mem t' ht' hyt'
              exact hnewCol_not_outside ⟨t', ht'⟩ hx (ha.trans (hy.symm.trans hcy))
            · exact (hcFun_not_mem hyu).symm.trans hy
          · intro hy
            by_cases hyu : y ∈ (⋃ t' ∈ NEW, t')
            · exfalso
              rw [← hunion, Set.mem_iUnion₂] at hyu
              rcases hyu with ⟨s', hs', hys'⟩
              have hs'eq := fib_eq_of_mem c₀ (hOLD_sub hs') hys'
              have hx_in_s' : x ∈ s' := by
                rw [hs'eq]
                exact ha.trans hy.symm
              exact hx (hunion ▸ Set.mem_iUnion₂.mpr ⟨s', hs', hx_in_s'⟩)
            · exact (hcFun_not_mem hyu).trans hy
        refine ⟨⟨⟨x, hxs⟩, a, hseq⟩, ?_⟩
        intro hsOLD
        apply hx
        rw [← hunion, Set.mem_iUnion₂]
        exact ⟨c ⁻¹' {a}, hsOLD, hxs⟩
    · rintro (⟨hs, hsnotOLD⟩ | hsNEW)
      · rcases hs with ⟨⟨x, hxs⟩, a, rfl⟩
        have hxnot : x ∉ (⋃ t ∈ NEW, t) := by
          intro hxu
          rw [← hunion, Set.mem_iUnion₂] at hxu
          rcases hxu with ⟨s', hs', hxs'⟩
          have heq := fib_eq_of_mem c₀ (hOLD_sub hs') hxs'
          have h1 : c₀ ⁻¹' {a} = s' := by
            rw [heq]
            have : c₀ x = a := hxs
            rw [this]
          exact hsnotOLD (h1.symm ▸ hs')
        have hseq : c₀ ⁻¹' {a} = c ⁻¹' {a} := by
          ext y
          constructor
          · intro hy
            have hynot : y ∉ (⋃ t ∈ NEW, t) := by
              intro hyu
              rw [← hunion, Set.mem_iUnion₂] at hyu
              rcases hyu with ⟨s', hs', hys'⟩
              have heq := fib_eq_of_mem c₀ (hOLD_sub hs') hys'
              have : c₀ ⁻¹' {a} = s' := by
                rw [heq]; have : c₀ y = a := hy; rw [this]
              exact hsnotOLD (this.symm ▸ hs')
            exact (hcFun_not_mem hynot).trans hy
          · intro hy
            by_cases hyu : y ∈ (⋃ t ∈ NEW, t)
            · exfalso
              rcases Set.mem_iUnion₂.mp hyu with ⟨t, ht, hyt⟩
              have hcy : c y = newCol ⟨t, ht⟩ := hcFun_of_mem t ht hyt
              have hcx : c₀ x = a := hxs
              exact hnewCol_not_outside ⟨t, ht⟩ hxnot (hcx.trans (hy.symm.trans hcy))
            · exact (hcFun_not_mem hyu).symm.trans hy
        exact ⟨⟨x, hxs⟩, a, hseq⟩
      · refine ⟨hNEW_ne s hsNEW, newCol ⟨s, hsNEW⟩, ?_⟩
        ext y
        constructor
        · intro hys
          exact hcFun_of_mem s hsNEW hys
        · intro hcy
          by_cases hyu : y ∈ (⋃ t ∈ NEW, t)
          · rcases Set.mem_iUnion₂.mp hyu with ⟨t, ht, hyt⟩
            have h1 : newCol ⟨t, ht⟩ = newCol ⟨s, hsNEW⟩ := (hcFun_of_mem t ht hyt).symm.trans hcy
            have hteq : t = s := congrArg Subtype.val (hnewCol_inj h1)
            exact hteq ▸ hyt
          · exfalso
            exact hnewCol_not_outside ⟨s, hsNEW⟩ hyu ((hcFun_not_mem hyu).symm.trans hcy)
  -- Check that NEW is disjoint from Fib c₀ \ OLD
  have hdisj_new : Disjoint (NEW : Set (Set V)) (OMA.S_mo_466637.Fib c₀ \ (OLD : Set (Set V))) := by
    rw [Set.disjoint_left]
    intro t htNEW ⟨htFib, htnotOLD⟩
    rcases hNEW_ne t htNEW with ⟨x, hxt⟩
    have hxu : x ∈ (⋃ s ∈ OLD, s) := hunion ▸ Set.mem_iUnion₂.mpr ⟨t, htNEW, hxt⟩
    rcases Set.mem_iUnion₂.mp hxu with ⟨s, hsOLD, hxs⟩
    have hts : t = s := (fib_eq_of_mem c₀ htFib hxt).trans (fib_eq_of_mem c₀ (hOLD_sub hsOLD) hxs).symm
    exact htnotOLD (hts ▸ hsOLD)
  -- Identify Fib c \ Fib c₀ = NEW \ OLD and Fib c₀ \ Fib c = OLD \ NEW
  have hdiff1 : OMA.S_mo_466637.Fib c \ OMA.S_mo_466637.Fib c₀ = ((NEW \ OLD : Finset (Set V)) : Set (Set V)) := by
    rw [hFib_c]
    ext s
    simp only [Set.mem_diff, Set.mem_union, Finset.coe_sdiff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨_, _⟩ | hsNEW, hnotFib⟩
      · contradiction
      · exact ⟨hsNEW, fun hsOLD => hnotFib (hOLD_sub hsOLD)⟩
    · rintro ⟨hsNEW, hnotOLD⟩
      refine ⟨Or.inr hsNEW, fun hsFib => ?_⟩
      exact Set.disjoint_left.mp hdisj_new hsNEW ⟨hsFib, hnotOLD⟩
  have hdiff2 : OMA.S_mo_466637.Fib c₀ \ OMA.S_mo_466637.Fib c = ((OLD \ NEW : Finset (Set V)) : Set (Set V)) := by
    rw [hFib_c]
    ext s
    constructor
    · rintro ⟨hsFib, hnot⟩
      have hnot1 : s ∉ OMA.S_mo_466637.Fib c₀ \ (OLD : Set (Set V)) := fun h => hnot (Or.inl h)
      have hnot2 : s ∉ (NEW : Set (Set V)) := fun h => hnot (Or.inr h)
      have hsOLD : s ∈ OLD := by
        by_contra hnotOLD
        exact hnot1 ⟨hsFib, hnotOLD⟩
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hsOLD, hnot2⟩)
    · intro hs
      rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hs) with ⟨hsOLD, hnotNEW⟩
      refine ⟨hOLD_sub hsOLD, ?_⟩
      rintro (⟨_, hnotOLD⟩ | hsNEW)
      · exact hnotOLD hsOLD
      · exact hnotNEW hsNEW
  refine ⟨c, ?_⟩
  rw [hdiff1, hdiff2]
  have hmk1 : #↥((NEW \ OLD : Finset (Set V)) : Set (Set V)) = ((NEW \ OLD).card : Cardinal) :=
    Cardinal.mk_coe_finset
  have hmk2 : #↥((OLD \ NEW : Finset (Set V)) : Set (Set V)) = ((OLD \ NEW).card : Cardinal) :=
    Cardinal.mk_coe_finset
  rw [hmk1, hmk2, Nat.cast_lt]
  have h1 := Finset.card_sdiff_add_card_inter NEW OLD
  have h2 := Finset.card_sdiff_add_card_inter OLD NEW
  rw [Finset.inter_comm] at h2
  omega

/-- The |e| - 1 inner edge sets of gadget G_e. -/
noncomputable def innerFinset (e : Edge) : Finset (Set V) :=
  Finset.univ.image (fun i : Fin (e.1.card - 1) => { x : V | InInner e i x })

private lemma innerFinset_card (e : Edge) : (innerFinset e).card = e.1.card - 1 := by
  rw [innerFinset, Finset.card_image_of_injective, Finset.card_fin]
  intro i₁ i₂ h
  dsimp only at h
  have hmem : V.pos e i₁ ∈ { x : V | InInner e i₂ x } := by
    rw [← h]; exact ⟨rfl, rfl⟩
  exact Fin.ext hmem.2

private lemma innerFinset_ne (e : Edge) : ∀ t ∈ innerFinset e, t.Nonempty := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  exact ⟨V.pos e i, ⟨rfl, rfl⟩⟩

private lemma innerFinset_indep (e : Edge) : ∀ t ∈ innerFinset e, ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
  intro x hx y hy
  exact not_adj_of_inInner (i := i) hx hy

private lemma innerFinset_disj (e : Edge) : (innerFinset e : Set (Set V)).PairwiseDisjoint id := by
  intro t₁ ht₁ t₂ ht₂ hne
  rcases Finset.mem_image.mp ht₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp ht₂ with ⟨i₂, _, rfl⟩
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  cases x with
  | base _ => simp [InInner] at hx1
  | pos e' i' =>
    simp only [Set.mem_setOf_eq, InInner] at hx1 hx2
    have : i₁ = i₂ := Fin.ext (hx1.2.symm.trans hx2.2)
    rw [this]
  | neg e' i' =>
    simp only [Set.mem_setOf_eq, InInner] at hx1 hx2
    have : i₁ = i₂ := Fin.ext (hx1.2.symm.trans hx2.2)
    rw [this]

private lemma innerFinset_union (e : Edge) : (⋃ t ∈ innerFinset e, t) = (addedFinset e : Set V) := by
  ext x
  simp only [Set.mem_iUnion, innerFinset, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_coe, mem_addedFinset]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    cases x with
    | base _ => simp [InInner] at hx
    | pos e' _ => exact hx.1
    | neg e' _ => exact hx.1
  · intro hxe
    cases x with
    | base _ => simp [isAdded] at hxe
    | pos e' i =>
      simp only [isAdded] at hxe; subst hxe
      exact ⟨{ y | InInner e' i y }, ⟨i, rfl⟩, ⟨rfl, rfl⟩⟩
    | neg e' i =>
      simp only [isAdded] at hxe; subst hxe
      exact ⟨{ y | InInner e' i y }, ⟨i, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The |e| outer edge sets of gadget G_e, restricted to include base n iff n ∈ B. -/
noncomputable def outerFinset (e : Edge) (B : Set ℕ) : Finset (Set V) :=
  Finset.univ.image (fun j : Fin e.1.card => { x : V | InOuter e j x ∧ ∀ n, x = V.base n → n ∈ B })

private lemma outerFinset_witness (e : Edge) (B : Set ℕ) (j : Fin e.1.card) :
    ∃ x : V, isAdded e x ∧ x ∈ { y : V | InOuter e j y ∧ ∀ n, y = V.base n → n ∈ B } := by
  by_cases hj0 : j.val = 0
  · refine ⟨V.pos e ⟨0, by have := e.2; omega⟩, rfl, ?_, fun _ h => V.noConfusion h⟩
    exact ⟨rfl, hj0.symm⟩
  · refine ⟨V.neg e ⟨j.val - 1, by have := j.2; omega⟩, rfl, ?_, fun _ h => V.noConfusion h⟩
    exact ⟨rfl, by dsimp only; omega⟩

private lemma outerFinset_card (e : Edge) (B : Set ℕ) : (outerFinset e B).card = e.1.card := by
  rw [outerFinset, Finset.card_image_of_injective, Finset.card_fin]
  intro j₁ j₂ h
  dsimp only at h
  obtain ⟨x, hxe, hx1⟩ := outerFinset_witness e B j₁
  have hx2 : x ∈ { y : V | InOuter e j₂ y ∧ ∀ n, y = V.base n → n ∈ B } := by
    rw [← h]; exact hx1
  cases x with
  | base _ => simp [isAdded] at hxe
  | pos e' i =>
    have h1 := hx1.1; have h2 := hx2.1
    simp only [InOuter] at h1 h2
    exact Fin.ext (h1.2.symm.trans h2.2)
  | neg e' i =>
    have h1 := hx1.1; have h2 := hx2.1
    simp only [InOuter] at h1 h2
    exact Fin.ext (h1.2.symm.trans h2.2)

private lemma outerFinset_ne (e : Edge) (B : Set ℕ) : ∀ t ∈ outerFinset e B, t.Nonempty := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  obtain ⟨x, _, hx⟩ := outerFinset_witness e B j
  exact ⟨x, hx⟩

private lemma outerFinset_indep (e : Edge) (B : Set ℕ) :
    ∀ t ∈ outerFinset e B, ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
  intro x hx y hy
  exact not_adj_of_inOuter hx.1 hy.1

private lemma outerFinset_disj (e : Edge) (B : Set ℕ) :
    (outerFinset e B : Set (Set V)).PairwiseDisjoint id := by
  intro t₁ ht₁ t₂ ht₂ hne
  rcases Finset.mem_image.mp ht₁ with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp ht₂ with ⟨j₂, _, rfl⟩
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  have hj : j₁ = j₂ := by
    cases x with
    | base n =>
      exact edgeElem_injective e (hx1.1.symm.trans hx2.1)
    | pos e' i =>
      exact Fin.ext (hx1.1.2.symm.trans hx2.1.2)
    | neg e' i =>
      exact Fin.ext (hx1.1.2.symm.trans hx2.1.2)
  rw [hj]

private lemma outerFinset_union (e : Edge) (B : Set ℕ) :
    (⋃ t ∈ outerFinset e B, t) = (addedFinset e : Set V) ∪ (V.base '' (B ∩ (e.1 : Set ℕ))) := by
  ext x
  simp only [Set.mem_iUnion, outerFinset, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_union, Finset.mem_coe, mem_addedFinset, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hxo, hxB⟩
    cases x with
    | base n =>
      right
      refine ⟨n, ⟨hxB n rfl, ?_⟩, rfl⟩
      simp only [InOuter] at hxo
      rw [hxo]
      exact edgeElem_mem e j
    | pos e' _ => left; exact hxo.1
    | neg e' _ => left; exact hxo.1
  · rintro (hxe | ⟨n, ⟨hnB, hne⟩, rfl⟩)
    · cases x with
      | base _ => simp [isAdded] at hxe
      | pos e' i =>
        simp only [isAdded] at hxe; subst hxe
        refine ⟨_, ⟨⟨i.val, by have := e'.2; omega⟩, rfl⟩, ⟨rfl, rfl⟩, fun _ h => V.noConfusion h⟩
      | neg e' i =>
        simp only [isAdded] at hxe; subst hxe
        refine ⟨_, ⟨⟨i.val + 1, by have := e'.2; omega⟩, rfl⟩, ⟨rfl, rfl⟩, fun _ h => V.noConfusion h⟩
    · rcases (mem_edge_iff e n).mp hne with ⟨j, rfl⟩
      refine ⟨_, ⟨j, rfl⟩, rfl, fun m hm => ?_⟩
      cases hm
      exact hnB

private lemma inner_disj_outer {e₁ e₂ : Edge} (hne : e₁ ≠ e₂) (B : Set ℕ) :
    Disjoint (innerFinset e₁) (outerFinset e₂ B) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨j, _, heq⟩
  have hmem : V.pos e₁ i ∈ { y : V | InOuter e₂ j y ∧ ∀ n, y = V.base n → n ∈ B } :=
    heq ▸ (show InInner e₁ i (V.pos e₁ i) from ⟨rfl, rfl⟩)
  exact hne hmem.1.1

private lemma inner_disj_inner {e₁ e₂ : Edge} (hne : e₁ ≠ e₂) :
    Disjoint (innerFinset e₁) (innerFinset e₂) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rcases Finset.mem_image.mp ht1 with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp ht2 with ⟨i₂, _, heq⟩
  have hmem : V.pos e₁ i₁ ∈ { y : V | InInner e₂ i₂ y } :=
    heq ▸ (show InInner e₁ i₁ (V.pos e₁ i₁) from ⟨rfl, rfl⟩)
  exact hne hmem.1

private lemma gadgetClasses_union_sub {α : Type} (c₀ : G.Coloring α) (e : Edge) :
    (addedFinset e : Set V) ⊆ (⋃ s ∈ gadgetClasses c₀ e, s) ∧
    ∀ x ∈ (⋃ s ∈ gadgetClasses c₀ e, s),
      isAdded e x ∨ ∃ n ∈ e.1, x = V.base n := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe] at hx
    exact Set.mem_iUnion₂.mpr ⟨c₀ ⁻¹' {c₀ x}, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
    rcases (mem_gadgetClasses c₀).mp hs with ⟨hsFib, y, hys, hye⟩
    cases x with
    | base n =>
      right
      exact ⟨n, indep_base_mem_edge (fib_indep c₀ hsFib) hys hye hxs, rfl⟩
    | pos e' i =>
      left
      exact indep_unique_edge (fib_indep c₀ hsFib) hxs rfl hys hye
    | neg e' i =>
      left
      exact indep_unique_edge (fib_indep c₀ hsFib) hxs rfl hys hye

/-- Helper for combining two disjoint Finsets of pairwise-disjoint sets whose vertex unions
are disjoint. -/
private lemma pairwiseDisjoint_union_of_disjoint_biUnion {A B : Finset (Set V)}
    (hA : (A : Set (Set V)).PairwiseDisjoint id)
    (hB : (B : Set (Set V)).PairwiseDisjoint id)
    (hAB : Disjoint (⋃ s ∈ A, s) (⋃ t ∈ B, t)) :
    ((A ∪ B : Finset (Set V)) : Set (Set V)).PairwiseDisjoint id := by
  intro s hs t ht hne
  simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hs ht
  rcases hs with hsA | hsB <;> rcases ht with htA | htB
  · exact hA hsA htA hne
  · exact Set.disjoint_of_subset (Set.subset_biUnion_of_mem hsA) (Set.subset_biUnion_of_mem htB) hAB
  · exact (Set.disjoint_of_subset (Set.subset_biUnion_of_mem htA) (Set.subset_biUnion_of_mem hsB) hAB).symm
  · exact hB hsB htB hne

end LocalRecoloring

theorem main_disproof : ¬ (∀ (V' : Type) (G' : SimpleGraph V'), ∃ (α : Type) (c₀ : G'.Coloring α),
    #α = OMA.S_mo_466637.chi G' ∧ ∀ (β : Type) (c : G'.Coloring β), #β = OMA.S_mo_466637.chi G' →
      #↥(OMA.S_mo_466637.Fib c₀ \ OMA.S_mo_466637.Fib c) ≤
      #↥(OMA.S_mo_466637.Fib c \ OMA.S_mo_466637.Fib c₀)) := by
  classical
  intro hmain
  obtain ⟨α, c₀, hα, hopt⟩ := hmain V G
  -- Helper: to derive False, it suffices to exhibit a finite swap
  have hcontra : ∀ (OLD NEW : Finset (Set V)),
      (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ →
      NEW.card < OLD.card →
      (∀ t ∈ NEW, t.Nonempty) →
      (∀ t ∈ NEW, ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) →
      (NEW : Set (Set V)).PairwiseDisjoint id →
      (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) → False := by
    intro OLD NEW h1 h2 h3 h4 h5 h6
    obtain ⟨c, hlt⟩ := not_optimal_of_finite_swap c₀ OLD NEW h1 h2 h3 h4 h5 h6
    exact not_lt_of_ge (hopt α c hα) hlt
  -- Case 0: Some gadget e has more than |e| classes
  by_cases hbig : ∃ e : Edge, e.1.card < (gadgetClasses c₀ e).card
  · rcases hbig with ⟨e, he⟩
    let OLD := gadgetClasses c₀ e
    let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
    let NEW := outerFinset e B
    have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
      rw [outerFinset_union]
      ext x
      constructor
      · intro hx
        rcases (gadgetClasses_union_sub c₀ e).2 x hx with hadd | ⟨n, hne, rfl⟩
        · exact Or.inl ((mem_addedFinset e x).mpr hadd)
        · exact Or.inr ⟨n, ⟨hx, hne⟩, rfl⟩
      · rintro (hadd | ⟨n, ⟨hnB, _⟩, rfl⟩)
        · exact (gadgetClasses_union_sub c₀ e).1 hadd
        · exact hnB
    exact hcontra OLD NEW (gadgetClasses_subset_fib c₀ e)
      (by rw [outerFinset_card]; exact he)
      (outerFinset_ne e B) (outerFinset_indep e B) (outerFinset_disj e B) hunion
  push Not at hbig
  -- Every non-singleton base vertex n belongs to gadgetClasses c₀ e for some e with |Classes e| = |e|
  have hbase_cover : ∀ n : ℕ, {V.base n} ∉ OMA.S_mo_466637.Fib c₀ →
      ∃ e : Edge, n ∈ e.1 ∧ V.base n ∈ (⋃ s ∈ gadgetClasses c₀ e, s) ∧
        (gadgetClasses c₀ e).card = e.1.card := by
    intro n hns
    set s := c₀ ⁻¹' {c₀ (V.base n)}
    have hsFib : s ∈ OMA.S_mo_466637.Fib c₀ := fib_mem_self c₀ _
    have hex : ∃ y ∈ s, y ≠ V.base n := by
      by_contra hall
      push Not at hall
      apply hns
      have : s = {V.base n} := by
        ext y
        exact ⟨fun hy => hall y hy, fun hy => hy ▸ (show V.base n ∈ s from rfl)⟩
      exact this ▸ hsFib
    rcases hex with ⟨y, hys, hyne⟩
    cases y with
    | base m =>
      exact (hyne (congrArg V.base (indep_base_unique (fib_indep c₀ hsFib) hys rfl))).elim
    | pos e i =>
      have hs_mem : s ∈ gadgetClasses c₀ e := (mem_gadgetClasses c₀).mpr ⟨hsFib, V.pos e i, hys, rfl⟩
      have hne : n ∈ e.1 := indep_base_mem_edge (fib_indep c₀ hsFib) hys rfl rfl
      have hge := gadgetClasses_card_ge c₀ e
      have hle := hbig e
      have hne_min : (gadgetClasses c₀ e).card ≠ e.1.card - 1 := fun heq =>
        no_base_of_gadgetClasses_card_eq c₀ heq s hs_mem n rfl
      exact ⟨e, hne, Set.mem_iUnion₂.mpr ⟨s, hs_mem, rfl⟩, by omega⟩
    | neg e i =>
      have hs_mem : s ∈ gadgetClasses c₀ e := (mem_gadgetClasses c₀).mpr ⟨hsFib, V.neg e i, hys, rfl⟩
      have hne : n ∈ e.1 := indep_base_mem_edge (fib_indep c₀ hsFib) hys rfl rfl
      have hge := gadgetClasses_card_ge c₀ e
      have hle := hbig e
      have hne_min : (gadgetClasses c₀ e).card ≠ e.1.card - 1 := fun heq =>
        no_base_of_gadgetClasses_card_eq c₀ heq s hs_mem n rfl
      exact ⟨e, hne, Set.mem_iUnion₂.mpr ⟨s, hs_mem, rfl⟩, by omega⟩
  -- Helper: {V.base n} is never in gadgetClasses c₀ e
  have hsing_not_in_gc : ∀ n e, ({V.base n} : Set V) ∉ gadgetClasses c₀ e := by
    intro n e hmem
    rcases (mem_gadgetClasses c₀).mp hmem with ⟨_, x, hxs, hxe⟩
    rw [Set.mem_singleton_iff] at hxs
    subst hxs
    simp [isAdded] at hxe
  -- Case 1: At least two distinct singleton base classes
  by_cases htwo : ∃ n₁ n₂ : ℕ, n₁ ≠ n₂ ∧
      {V.base n₁} ∈ OMA.S_mo_466637.Fib c₀ ∧ {V.base n₂} ∈ OMA.S_mo_466637.Fib c₀
  · rcases htwo with ⟨n₁, n₂, hne, hs1, hs2⟩
    let e : Edge := ⟨{n₁, n₂}, by rw [Finset.card_pair hne]⟩
    have hecard : e.1.card = 2 := Finset.card_pair hne
    let OLD : Finset (Set V) := insert {V.base n₁} (insert {V.base n₂} (gadgetClasses c₀ e))
    have hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ := by
      intro s hs
      simp only [OLD, Finset.mem_coe, Finset.mem_insert] at hs
      rcases hs with rfl | rfl | hs
      · exact hs1
      · exact hs2
      · exact gadgetClasses_subset_fib c₀ e hs
    have hOLD_card : 3 ≤ OLD.card := by
      have h1 : ({V.base n₁} : Set V) ≠ {V.base n₂} := by
        intro h
        have : V.base n₁ ∈ ({V.base n₂} : Set V) := h ▸ Set.mem_singleton _
        exact hne (V.base.inj (Set.mem_singleton_iff.mp this))
      have h2 : ({V.base n₁} : Set V) ∉ insert ({V.base n₂} : Set V) (gadgetClasses c₀ e) := by
        simp [h1, hsing_not_in_gc]
      have h3 : ({V.base n₂} : Set V) ∉ gadgetClasses c₀ e := hsing_not_in_gc n₂ e
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3]
      have hge := gadgetClasses_card_ge c₀ e
      omega
    let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
    let NEW := outerFinset e B
    have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
      rw [outerFinset_union]
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
        simp only [OLD, Finset.mem_insert] at hs
        rcases hs with rfl | rfl | hs
        · rw [Set.mem_singleton_iff] at hxs; subst hxs
          exact Or.inr ⟨n₁, ⟨hx, by simp [e]⟩, rfl⟩
        · rw [Set.mem_singleton_iff] at hxs; subst hxs
          exact Or.inr ⟨n₂, ⟨hx, by simp [e]⟩, rfl⟩
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e).2 x hx' with hadd | ⟨n, hne', rfl⟩
          · exact Or.inl ((mem_addedFinset e x).mpr hadd)
          · exact Or.inr ⟨n, ⟨hx, hne'⟩, rfl⟩
      · rintro (hadd | ⟨n, ⟨hnB, _⟩, rfl⟩)
        · have hx' := (gadgetClasses_union_sub c₀ e).1 hadd
          rcases Set.mem_iUnion₂.mp hx' with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
        · exact hnB
    exact hcontra OLD NEW hOLD_sub (by rw [outerFinset_card, hecard]; omega)
      (outerFinset_ne e B) (outerFinset_indep e B) (outerFinset_disj e B) hunion
  -- Case 2: Exactly one singleton base class {V.base n₀}
  by_cases hone : ∃ n₀ : ℕ, {V.base n₀} ∈ OMA.S_mo_466637.Fib c₀
  · rcases hone with ⟨n₀, hs0⟩
    have hother : {V.base (n₀ + 1)} ∉ OMA.S_mo_466637.Fib c₀ := fun h =>
      htwo ⟨n₀, n₀ + 1, by omega, hs0, h⟩
    obtain ⟨e, _, _, he_card⟩ := hbase_cover (n₀ + 1) hother
    by_cases hn0_in : n₀ ∈ e.1
    · -- Subcase 2a: n₀ ∈ e.1
      let OLD := insert ({V.base n₀} : Set V) (gadgetClasses c₀ e)
      have hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ := by
        intro s hs
        simp only [OLD, Finset.mem_coe, Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · exact hs0
        · exact gadgetClasses_subset_fib c₀ e hs
      have hOLD_card : OLD.card = e.1.card + 1 := by
        rw [Finset.card_insert_of_notMem (hsing_not_in_gc n₀ e), he_card]
      let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
      let NEW := outerFinset e B
      have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
        rw [outerFinset_union]
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
          simp only [OLD, Finset.mem_insert] at hs
          rcases hs with rfl | hs
          · rw [Set.mem_singleton_iff] at hxs; subst hxs
            exact Or.inr ⟨n₀, ⟨hx, hn0_in⟩, rfl⟩
          · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
            rcases (gadgetClasses_union_sub c₀ e).2 x hx' with hadd | ⟨n, hne', rfl⟩
            · exact Or.inl ((mem_addedFinset e x).mpr hadd)
            · exact Or.inr ⟨n, ⟨hx, hne'⟩, rfl⟩
        · rintro (hadd | ⟨n, ⟨hnB, _⟩, rfl⟩)
          · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e).1 hadd) with ⟨s, hs, hxs⟩
            exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
          · exact hnB
      exact hcontra OLD NEW hOLD_sub (by rw [outerFinset_card, hOLD_card]; omega)
        (outerFinset_ne e B) (outerFinset_indep e B) (outerFinset_disj e B) hunion
    · -- Subcase 2b: n₀ ∉ e.1, take e' = insert n₀ e.1
      let e' : Edge := ⟨insert n₀ e.1, by rw [Finset.card_insert_of_notMem hn0_in]; have := e.2; omega⟩
      have he'_card : e'.1.card = e.1.card + 1 := Finset.card_insert_of_notMem hn0_in
      have hne_ee' : e ≠ e' := by
        intro h
        have : e.1.card = e'.1.card := congrArg (fun x : Edge => x.1.card) h
        omega
      let OLD := insert ({V.base n₀} : Set V) (gadgetClasses c₀ e ∪ gadgetClasses c₀ e')
      have hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ := by
        intro s hs
        simp only [OLD, Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hs
        rcases hs with rfl | hs | hs
        · exact hs0
        · exact gadgetClasses_subset_fib c₀ e hs
        · exact gadgetClasses_subset_fib c₀ e' hs
      have hOLD_card : 2 * e.1.card + 1 ≤ OLD.card := by
        have hnot : ({V.base n₀} : Set V) ∉ gadgetClasses c₀ e ∪ gadgetClasses c₀ e' := by
          simp [hsing_not_in_gc]
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_union_of_disjoint (gadgetClasses_disjoint c₀ hne_ee'), he_card]
        have hge' := gadgetClasses_card_ge c₀ e'
        omega
      let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
      let NEW := innerFinset e ∪ outerFinset e' B
      have hNEW_card : NEW.card = 2 * e.1.card := by
        rw [Finset.card_union_of_disjoint (inner_disj_outer hne_ee' B),
          innerFinset_card, outerFinset_card, he'_card]
        have := e.2; omega
      have hNEW_disj : (NEW : Set (Set V)).PairwiseDisjoint id := by
        apply pairwiseDisjoint_union_of_disjoint_biUnion (innerFinset_disj e) (outerFinset_disj e' B)
        rw [innerFinset_union, outerFinset_union, Set.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_coe, mem_addedFinset] at hx1
        rcases hx2 with hx2 | ⟨n, _, rfl⟩
        · rw [Finset.mem_coe, mem_addedFinset] at hx2
          cases x with
          | base _ => simp [isAdded] at hx1
          | pos e'' _ => exact hne_ee' (hx1.symm.trans hx2)
          | neg e'' _ => exact hne_ee' (hx1.symm.trans hx2)
        · simp [isAdded] at hx1
      have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
        have hbi : (⋃ t ∈ NEW, t) = (⋃ t ∈ innerFinset e, t) ∪ (⋃ t ∈ outerFinset e' B, t) := by
          ext x; simp [NEW, or_and_right, exists_or]
        rw [hbi, innerFinset_union, outerFinset_union]
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
          simp only [OLD, Finset.mem_insert, Finset.mem_union] at hs
          rcases hs with rfl | hs | hs
          · rw [Set.mem_singleton_iff] at hxs; subst hxs
            exact Or.inr (Or.inr ⟨n₀, ⟨hx, by simp [e']⟩, rfl⟩)
          · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
            rcases (gadgetClasses_union_sub c₀ e).2 x hx' with hadd | ⟨n, hne, rfl⟩
            · exact Or.inl ((mem_addedFinset e x).mpr hadd)
            · exact Or.inr (Or.inr ⟨n, ⟨hx, by simp [e', hne]⟩, rfl⟩)
          · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e', s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
            rcases (gadgetClasses_union_sub c₀ e').2 x hx' with hadd | ⟨n, hne, rfl⟩
            · exact Or.inr (Or.inl ((mem_addedFinset e' x).mpr hadd))
            · exact Or.inr (Or.inr ⟨n, ⟨hx, hne⟩, rfl⟩)
        · rintro (hadd | hadd' | ⟨n, ⟨hnB, _⟩, rfl⟩)
          · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e).1 hadd) with ⟨s, hs, hxs⟩
            exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
          · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e').1 hadd') with ⟨s, hs, hxs⟩
            exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
          · exact hnB
      refine hcontra OLD NEW hOLD_sub (by omega) ?_ ?_ hNEW_disj hunion
      · intro t ht
        rcases Finset.mem_union.mp ht with h | h
        · exact innerFinset_ne e t h
        · exact outerFinset_ne e' B t h
      · intro t ht
        rcases Finset.mem_union.mp ht with h | h
        · exact innerFinset_indep e t h
        · exact outerFinset_indep e' B t h
  -- Case 3: No singleton base classes at all
  push Not at hone
  obtain ⟨e₁, _, _, he1_card⟩ := hbase_cover 0 (hone 0)
  obtain ⟨m, hm_not⟩ := Infinite.exists_notMem_finset e₁.1
  obtain ⟨e₂, hm_in2, _, he2_card⟩ := hbase_cover m (hone m)
  have hne12 : e₁ ≠ e₂ := fun h => hm_not (h ▸ hm_in2)
  by_cases hsub12 : e₁.1 ⊆ e₂.1
  · -- Subcase 3a: e₁.1 ⊆ e₂.1
    let OLD := gadgetClasses c₀ e₁ ∪ gadgetClasses c₀ e₂
    have hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ := by
      intro s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact gadgetClasses_subset_fib c₀ e₁ h
      · exact gadgetClasses_subset_fib c₀ e₂ h
    have hOLD_card : OLD.card = e₁.1.card + e₂.1.card := by
      rw [Finset.card_union_of_disjoint (gadgetClasses_disjoint c₀ hne12), he1_card, he2_card]
    let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
    let NEW := innerFinset e₁ ∪ outerFinset e₂ B
    have hNEW_card : NEW.card = e₁.1.card - 1 + e₂.1.card := by
      rw [Finset.card_union_of_disjoint (inner_disj_outer hne12 B),
        innerFinset_card, outerFinset_card]
    have hNEW_disj : (NEW : Set (Set V)).PairwiseDisjoint id := by
      apply pairwiseDisjoint_union_of_disjoint_biUnion (innerFinset_disj e₁) (outerFinset_disj e₂ B)
      rw [innerFinset_union, outerFinset_union, Set.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_coe, mem_addedFinset] at hx1
      rcases hx2 with hx2 | ⟨n, _, rfl⟩
      · rw [Finset.mem_coe, mem_addedFinset] at hx2
        cases x with
        | base _ => simp [isAdded] at hx1
        | pos e'' _ => exact hne12 (hx1.symm.trans hx2)
        | neg e'' _ => exact hne12 (hx1.symm.trans hx2)
      · simp [isAdded] at hx1
    have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
      have hbi : (⋃ t ∈ NEW, t) = (⋃ t ∈ innerFinset e₁, t) ∪ (⋃ t ∈ outerFinset e₂ B, t) := by
        ext x; simp [NEW, or_and_right, exists_or]
      rw [hbi, innerFinset_union, outerFinset_union]
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
        rcases Finset.mem_union.mp hs with hs | hs
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e₁, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e₁).2 x hx' with hadd | ⟨n, hne, rfl⟩
          · exact Or.inl ((mem_addedFinset e₁ x).mpr hadd)
          · exact Or.inr (Or.inr ⟨n, ⟨hx, hsub12 hne⟩, rfl⟩)
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e₂, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e₂).2 x hx' with hadd | ⟨n, hne, rfl⟩
          · exact Or.inr (Or.inl ((mem_addedFinset e₂ x).mpr hadd))
          · exact Or.inr (Or.inr ⟨n, ⟨hx, hne⟩, rfl⟩)
      · rintro (hadd1 | hadd2 | ⟨n, ⟨hnB, _⟩, rfl⟩)
        · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e₁).1 hadd1) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_union_left _ hs, hxs⟩
        · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e₂).1 hadd2) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_union_right _ hs, hxs⟩
        · exact hnB
    have hlt : NEW.card < OLD.card := by
      have := e₁.2; omega
    refine hcontra OLD NEW hOLD_sub hlt ?_ ?_ hNEW_disj hunion
    · intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact innerFinset_ne e₁ t h
      · exact outerFinset_ne e₂ B t h
    · intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · exact innerFinset_indep e₁ t h
      · exact outerFinset_indep e₂ B t h
  · -- Subcase 3b: neither e₁.1 ⊆ e₂.1 nor e₂.1 ⊆ e₁.1; let e₃ = e₁.1 ∪ e₂.1
    let e₃ : Edge := ⟨e₁.1 ∪ e₂.1, le_trans e₁.2 (Finset.card_le_card Finset.subset_union_left)⟩
    have hne13 : e₁ ≠ e₃ := fun h => hm_not (by
      have : m ∈ e₃.1 := Finset.mem_union_right _ hm_in2
      exact h ▸ this)
    have hne23 : e₂ ≠ e₃ := fun h => hsub12 (by
      intro x hx
      have : x ∈ e₃.1 := Finset.mem_union_left _ hx
      exact h ▸ this)
    let OLD := gadgetClasses c₀ e₁ ∪ gadgetClasses c₀ e₂ ∪ gadgetClasses c₀ e₃
    have hOLD_sub : (OLD : Set (Set V)) ⊆ OMA.S_mo_466637.Fib c₀ := by
      intro s hs
      simp only [OLD, Finset.mem_coe, Finset.mem_union] at hs
      rcases hs with (h | h) | h
      · exact gadgetClasses_subset_fib c₀ e₁ h
      · exact gadgetClasses_subset_fib c₀ e₂ h
      · exact gadgetClasses_subset_fib c₀ e₃ h
    have hOLD_card : e₁.1.card + e₂.1.card + (e₃.1.card - 1) ≤ OLD.card := by
      have hd12 := gadgetClasses_disjoint c₀ hne12
      have hd12_3 : Disjoint (gadgetClasses c₀ e₁ ∪ gadgetClasses c₀ e₂) (gadgetClasses c₀ e₃) :=
        Finset.disjoint_union_left.mpr ⟨gadgetClasses_disjoint c₀ hne13, gadgetClasses_disjoint c₀ hne23⟩
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12, he1_card, he2_card]
      have hge3 := gadgetClasses_card_ge c₀ e₃
      omega
    let B : Set ℕ := { n | V.base n ∈ ⋃ s ∈ OLD, s }
    let NEW := (innerFinset e₁ ∪ innerFinset e₂) ∪ outerFinset e₃ B
    have hNEW_card : NEW.card = (e₁.1.card - 1) + (e₂.1.card - 1) + e₃.1.card := by
      have hd12 := inner_disj_inner hne12
      have hd12_3 : Disjoint (innerFinset e₁ ∪ innerFinset e₂) (outerFinset e₃ B) :=
        Finset.disjoint_union_left.mpr ⟨inner_disj_outer hne13 B, inner_disj_outer hne23 B⟩
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
        innerFinset_card, innerFinset_card, outerFinset_card]
    have hNEW_disj12 : ((innerFinset e₁ ∪ innerFinset e₂ : Finset (Set V)) : Set (Set V)).PairwiseDisjoint id := by
      apply pairwiseDisjoint_union_of_disjoint_biUnion (innerFinset_disj e₁) (innerFinset_disj e₂)
      rw [innerFinset_union, innerFinset_union, Set.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_coe, mem_addedFinset] at hx1 hx2
      cases x with
      | base _ => simp [isAdded] at hx1
      | pos e'' _ => exact hne12 (hx1.symm.trans hx2)
      | neg e'' _ => exact hne12 (hx1.symm.trans hx2)
    have hNEW_disj : (NEW : Set (Set V)).PairwiseDisjoint id := by
      apply pairwiseDisjoint_union_of_disjoint_biUnion hNEW_disj12 (outerFinset_disj e₃ B)
      have hbi : (⋃ t ∈ innerFinset e₁ ∪ innerFinset e₂, t) =
          (addedFinset e₁ : Set V) ∪ (addedFinset e₂ : Set V) := by
        rw [← innerFinset_union e₁, ← innerFinset_union e₂]
        ext x; simp [or_and_right, exists_or]
      rw [hbi, outerFinset_union, Set.disjoint_left]
      intro x hx12 hx3
      rcases hx12 with hx1 | hx2
      · rw [Finset.mem_coe, mem_addedFinset] at hx1
        rcases hx3 with hx3 | ⟨n, _, rfl⟩
        · rw [Finset.mem_coe, mem_addedFinset] at hx3
          cases x with
          | base _ => simp [isAdded] at hx1
          | pos _ _ => exact hne13 (hx1.symm.trans hx3)
          | neg _ _ => exact hne13 (hx1.symm.trans hx3)
        · simp [isAdded] at hx1
      · rw [Finset.mem_coe, mem_addedFinset] at hx2
        rcases hx3 with hx3 | ⟨n, _, rfl⟩
        · rw [Finset.mem_coe, mem_addedFinset] at hx3
          cases x with
          | base _ => simp [isAdded] at hx2
          | pos _ _ => exact hne23 (hx2.symm.trans hx3)
          | neg _ _ => exact hne23 (hx2.symm.trans hx3)
        · simp [isAdded] at hx2
    have hunion : (⋃ s ∈ OLD, s) = (⋃ t ∈ NEW, t) := by
      have hbi : (⋃ t ∈ NEW, t) =
          (⋃ t ∈ innerFinset e₁, t) ∪ (⋃ t ∈ innerFinset e₂, t) ∪ (⋃ t ∈ outerFinset e₃ B, t) := by
        ext x; simp [NEW, or_and_right, exists_or, or_assoc]
      rw [hbi, innerFinset_union, innerFinset_union, outerFinset_union]
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
        simp only [OLD, Finset.mem_union] at hs
        rcases hs with (hs | hs) | hs
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e₁, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e₁).2 x hx' with hadd | ⟨n, hne, rfl⟩
          · exact Or.inl (Or.inl ((mem_addedFinset e₁ x).mpr hadd))
          · exact Or.inr (Or.inr ⟨n, ⟨hx, Finset.mem_union_left _ hne⟩, rfl⟩)
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e₂, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e₂).2 x hx' with hadd | ⟨n, hne, rfl⟩
          · exact Or.inl (Or.inr ((mem_addedFinset e₂ x).mpr hadd))
          · exact Or.inr (Or.inr ⟨n, ⟨hx, Finset.mem_union_right _ hne⟩, rfl⟩)
        · have hx' : x ∈ ⋃ s ∈ gadgetClasses c₀ e₃, s := Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
          rcases (gadgetClasses_union_sub c₀ e₃).2 x hx' with hadd | ⟨n, hne, rfl⟩
          · exact Or.inr (Or.inl ((mem_addedFinset e₃ x).mpr hadd))
          · exact Or.inr (Or.inr ⟨n, ⟨hx, hne⟩, rfl⟩)
      · rintro ((hadd1 | hadd2) | (hadd3 | ⟨n, ⟨hnB, _⟩, rfl⟩))
        · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e₁).1 hadd1) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
        · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e₂).1 hadd2) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
        · rcases Set.mem_iUnion₂.mp ((gadgetClasses_union_sub c₀ e₃).1 hadd3) with ⟨s, hs, hxs⟩
          exact Set.mem_iUnion₂.mpr ⟨s, by simp [OLD, hs], hxs⟩
        · exact hnB
    have hlt : NEW.card < OLD.card := by
      have := e₁.2; have := e₂.2; have := e₃.2; omega
    refine hcontra OLD NEW hOLD_sub hlt ?_ ?_ hNEW_disj hunion
    · intro t ht
      simp only [NEW, Finset.mem_union] at ht
      rcases ht with (h | h) | h
      · exact innerFinset_ne e₁ t h
      · exact innerFinset_ne e₂ t h
      · exact outerFinset_ne e₃ B t h
    · intro t ht
      simp only [NEW, Finset.mem_union] at ht
      rcases ht with (h | h) | h
      · exact innerFinset_indep e₁ t h
      · exact innerFinset_indep e₂ t h
      · exact outerFinset_indep e₃ B t h

end OMA.P_mo_466637

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466637.main) :=
  OMA.P_mo_466637.main_disproof
