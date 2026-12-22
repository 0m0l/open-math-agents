import OMAStatements.S_mo_364657
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# The origin of a labeled self-avoiding walk can change context-freeness

Take a half-infinite ladder with rung lengths 1, 2, 3, and so on. Join the two
bottom vertices to a hub. Missing ordinary labels lead into disjoint trees.
Returning along a tree edge has its own label, so once a self-avoiding walk
enters a tree, it may read every ordinary continuation but can never return.
Use a common label on the two darts going into the hub.

From a bottom vertex, the words up* right+ down* home are exactly
up^n right^(n+1) down^n home. They contradict the context-free pumping lemma.

From the hub, a simple walk cannot read home. A pushdown automaton uses a
virtual ascending phase in which it treats each rung run as a crossing.
It can guess a run whose length certifies an escape into a tree. Otherwise
it guesses the penultimate crossing, marks that level on the height stack,
and checks the descent. A final descent-side rung move must stop strictly
short of the occupied opposite rail, which the same stack checks. The proof
below checks both directions against the graph, including every escape.

The generic grammar pumping theorem and pushdown conversion at the start
are adapted from Google DeepMind formal-papers, PaperLib, commit
91adefe6461210c45db016e24d90cbff62062886. Copyright 2026 the PaperLib
contributors. Local changes include Lean version compatibility and removal
of unused examples and module annotations. The license for those portions
is reproduced at the end of this file.
-/

/- Pumping and pushdown conversion adapted from Google DeepMind formal-papers PaperLib, Apache 2.0. -/



/-!
# Nonterminal Languages, Normal-Form Predicates, Parse Trees, and Pumping

Structural theory for context-free grammars (`ContextFreeGrammar`) on top of Mathlib:

- Nonterminal state languages (`ContextFreeGrammar.languageAt`), essentiality, reachability, and
  reducedness (`ContextFreeGrammar.IsEssentialAt`, `ContextFreeGrammar.IsEssential`,
  `ContextFreeGrammar.IsReachable`, `ContextFreeGrammar.IsReduced`,
  `ContextFreeGrammar.IsReduced.exists_context_derives`), and weak/strict Chomsky normal form
  predicates (`ContextFreeGrammar.IsWeakCNF`, `ContextFreeGrammar.IsCNF`).
- Mutual inductive parse trees and forests (`ContextFreeGrammar.ParseTree`,
  `ContextFreeGrammar.Forest`), equivalence with `ContextFreeGrammar.Derives`, yield-length height
  bounds (`ContextFreeGrammar.ParseTree.yield_length_le`,
  `ContextFreeGrammar.Forest.yield_length_le`), minimal-counterexample pumping decomposition
  (`ContextFreeGrammar.exists_minimal_pumping_decomp`), and Bar-Hillel–Perles–Shamir's pumping
  lemma (`ContextFreeGrammar.pumping_lemma`), illustrated on concrete grammars
  (`sampleCNFGrammar`, `unreducedUnitGrammar`).

## Main declarations

- `ContextFreeGrammar.languageAt`, `ContextFreeGrammar.IsEssentialAt`,
  `ContextFreeGrammar.IsEssential`, `ContextFreeGrammar.IsReachable`,
  `ContextFreeGrammar.IsReduced`, `ContextFreeGrammar.IsReduced.exists_context_derives`,
  `ContextFreeGrammar.IsWeakCNF`, `ContextFreeGrammar.IsCNF`, `ContextFreeGrammar.IsCNF.isWeakCNF`,
  `ContextFreeGrammar.IsCNF.nil_notMem_languageAt`, `ContextFreeGrammar.mem_languageAt_weakCNF_iff`.
- `ContextFreeGrammar.ParseTree`, `ContextFreeGrammar.Forest`,
  `ContextFreeGrammar.derives_singleton_iff_nonempty_parseTree`,
  `ContextFreeGrammar.derives_iff_nonempty_forest`, `ContextFreeGrammar.ParseTree.yield_length_le`,
  `ContextFreeGrammar.Forest.yield_length_le`, `ContextFreeGrammar.exists_minimal_pumping_decomp`,
  `ContextFreeGrammar.pumping_lemma`.
- `ContextFreeGrammar.sampleCNFGrammar`, `ContextFreeGrammar.unreducedUnitGrammar`: concrete
  strict-CNF reduced and non-reduced unit-rule witnesses.
-/

namespace ContextFreeGrammar

variable {T : Type*}

section LanguageAtAndCNF

/-- The language of terminal words derived from a given nonterminal `A` in `g`. -/
def languageAt (g : ContextFreeGrammar T) (A : g.NT) : Language T :=
  { w : List T | g.Derives [.nonterminal A] (w.map .terminal) }

/-- Unfolded definition of `ContextFreeGrammar.languageAt`. -/
theorem languageAt_def (g : ContextFreeGrammar T) (A : g.NT) :
    g.languageAt A = { w : List T | g.Derives [.nonterminal A] (w.map .terminal) } := rfl

/-- Membership characterization for `ContextFreeGrammar.languageAt`. -/
@[simp]
theorem mem_languageAt_iff (g : ContextFreeGrammar T) (A : g.NT) (w : List T) :
    w ∈ g.languageAt A ↔ g.Derives [.nonterminal A] (w.map .terminal) := Iff.rfl

/-- The grammar's overall language equals the language at its initial nonterminal. -/
theorem language_eq_languageAt_initial (g : ContextFreeGrammar T) :
    g.language = g.languageAt g.initial := rfl

/-- A nonterminal `A` of `g` is essential (generating) if `g.languageAt A` is nonempty. -/
def IsEssentialAt (g : ContextFreeGrammar T) (A : g.NT) : Prop := (g.languageAt A).Nonempty

/-- Unfolded definition of `ContextFreeGrammar.IsEssentialAt`. -/
theorem isEssentialAt_def (g : ContextFreeGrammar T) (A : g.NT) :
    g.IsEssentialAt A = (g.languageAt A).Nonempty := rfl

/-- Characterization of `ContextFreeGrammar.IsEssentialAt` by existence of a derived word. -/
theorem isEssentialAt_iff (g : ContextFreeGrammar T) (A : g.NT) :
    g.IsEssentialAt A ↔ ∃ w : List T, w ∈ g.languageAt A := Iff.rfl

/-- A grammar `g` is essential if every nonterminal of `g` derives at least one terminal word. -/
def IsEssential (g : ContextFreeGrammar T) : Prop := ∀ A : g.NT, g.IsEssentialAt A

/-- Unfolded definition of `ContextFreeGrammar.IsEssential`. -/
theorem isEssential_def (g : ContextFreeGrammar T) :
    g.IsEssential = ∀ A : g.NT, g.IsEssentialAt A := rfl

/-- Characterization of `ContextFreeGrammar.IsEssential`. -/
theorem isEssential_iff (g : ContextFreeGrammar T) :
    g.IsEssential ↔ ∀ A : g.NT, g.IsEssentialAt A := Iff.rfl

/-- A nonterminal `A` is reachable in `g` if it appears in some sentential form generated by `g`. -/
def IsReachable (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ s : List (Symbol T g.NT), g.Generates s ∧ .nonterminal A ∈ s

/-- Unfolded definition of `ContextFreeGrammar.IsReachable`. -/
theorem isReachable_def (g : ContextFreeGrammar T) (A : g.NT) :
    g.IsReachable A = ∃ s : List (Symbol T g.NT), g.Generates s ∧ .nonterminal A ∈ s := rfl

/-- Characterization of `ContextFreeGrammar.IsReachable`. -/
theorem isReachable_iff (g : ContextFreeGrammar T) (A : g.NT) :
    g.IsReachable A ↔ ∃ s : List (Symbol T g.NT), g.Generates s ∧ .nonterminal A ∈ s := Iff.rfl

/-- The initial nonterminal of any context-free grammar is reachable. -/
theorem isReachable_initial (g : ContextFreeGrammar T) : g.IsReachable g.initial :=
  ⟨[.nonterminal g.initial], Derives.refl _, List.mem_singleton_self _⟩

/-- Reachability is preserved along derivations from any reachable nonterminal. -/
theorem isReachable_of_derives {g : ContextFreeGrammar T} {B A : g.NT}
    {s : List (Symbol T g.NT)} (hB : g.IsReachable B)
    (hder : g.Derives [.nonterminal B] s) (hA : .nonterminal A ∈ s) : g.IsReachable A := by
  obtain ⟨u, hgen, hBu⟩ := hB; obtain ⟨p, q, rfl⟩ := List.append_of_mem hBu
  exact ⟨p ++ s ++ q, Derives.trans hgen
    (by simpa [List.append_assoc] using (hder.append_left p).append_right q), by simp [hA]⟩

/-- A grammar `g` is reduced if every nonterminal is both essential and reachable. -/
def IsReduced (g : ContextFreeGrammar T) : Prop := g.IsEssential ∧ ∀ A : g.NT, g.IsReachable A

/-- Unfolded definition of `ContextFreeGrammar.IsReduced`. -/
theorem isReduced_def (g : ContextFreeGrammar T) :
    g.IsReduced = (g.IsEssential ∧ ∀ A : g.NT, g.IsReachable A) := rfl

/-- Characterization of `ContextFreeGrammar.IsReduced`. -/
theorem isReduced_iff (g : ContextFreeGrammar T) :
    g.IsReduced ↔ g.IsEssential ∧ ∀ A : g.NT, g.IsReachable A := Iff.rfl

/-- A grammar `g` is in weak Chomsky normal form if every rule output is `[]`, a single terminal,
or two nonterminals. -/
def IsWeakCNF (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.output = [] ∨ (∃ a : T, r.output = [.terminal a]) ∨
    (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C])

/-- Unfolded definition of `ContextFreeGrammar.IsWeakCNF`. -/
theorem isWeakCNF_def (g : ContextFreeGrammar T) :
    g.IsWeakCNF = ∀ r ∈ g.rules, r.output = [] ∨ (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) := rfl

/-- Characterization of `ContextFreeGrammar.IsWeakCNF`. -/
theorem isWeakCNF_iff (g : ContextFreeGrammar T) :
    g.IsWeakCNF ↔ ∀ r ∈ g.rules, r.output = [] ∨ (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) := Iff.rfl

/-- A grammar `g` is in strict Chomsky normal form if every rule output is either a single terminal
or two nonterminals. -/
def IsCNF (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, (∃ a : T, r.output = [.terminal a]) ∨
    (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C])

/-- Unfolded definition of `ContextFreeGrammar.IsCNF`. -/
theorem isCNF_def (g : ContextFreeGrammar T) :
    g.IsCNF = ∀ r ∈ g.rules, (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) := rfl

/-- Characterization of `ContextFreeGrammar.IsCNF`. -/
theorem isCNF_iff (g : ContextFreeGrammar T) :
    g.IsCNF ↔ ∀ r ∈ g.rules, (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B C : g.NT, r.output = [.nonterminal B, .nonterminal C]) := Iff.rfl

/-- Every strict CNF grammar is a weak CNF grammar. -/
theorem IsCNF.isWeakCNF {g : ContextFreeGrammar T} (h : g.IsCNF) : g.IsWeakCNF :=
  fun r hr => Or.inr (h r hr)

/-- A grammar in strict Chomsky normal form cannot derive the empty word from any nonterminal. -/
theorem IsCNF.nil_notMem_languageAt {g : ContextFreeGrammar T} (h : g.IsCNF) (A : g.NT) :
    [] ∉ g.languageAt A := by
  intro hmem
  rw [mem_languageAt_iff, List.map_nil] at hmem
  rcases hmem.eq_or_tail with heq | ⟨_, _, r, hr, hrew⟩
  · exact List.cons_ne_nil _ _ heq.symm
  · obtain ⟨p, q, _, hpq⟩ := hrew.exists_parts
    have hlen := congrArg List.length hpq; simp only [List.length_nil, List.length_append] at hlen
    have hnil : r.output = [] := List.length_eq_zero_iff.mp (by omega)
    rcases h r hr with ⟨a, ha⟩ | ⟨B, C, hBC⟩ <;> simp [hnil] at *

private lemma Derives.of_rule {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma Derives.append {g : ContextFreeGrammar T} {u₁ v₁ u₂ v₂ : List (Symbol T g.NT)}
    (h₁ : g.Derives u₁ v₁) (h₂ : g.Derives u₂ v₂) : g.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

/-- An epsilon rule `⟨A, []⟩ ∈ g.rules` implies `[] ∈ g.languageAt A`. -/
theorem nil_mem_languageAt_of_rule {g : ContextFreeGrammar T} {A : g.NT}
    (hr : ⟨A, []⟩ ∈ g.rules) : [] ∈ g.languageAt A := by
  simpa [mem_languageAt_iff] using Derives.of_rule hr

/-- A terminal rule `⟨A, [.terminal a]⟩ ∈ g.rules` implies `[a] ∈ g.languageAt A`. -/
theorem mem_languageAt_of_terminal_rule {g : ContextFreeGrammar T} {A : g.NT} {a : T}
    (hr : ⟨A, [.terminal a]⟩ ∈ g.rules) : [a] ∈ g.languageAt A := by
  simpa [mem_languageAt_iff] using Derives.of_rule hr

/-- A unit rule `⟨A, [.nonterminal B]⟩ ∈ g.rules` propagates `g.languageAt B`
to `g.languageAt A`. -/
theorem mem_languageAt_of_unit_rule {g : ContextFreeGrammar T} {A B : g.NT} {w : List T}
    (hr : ⟨A, [.nonterminal B]⟩ ∈ g.rules) (hw : w ∈ g.languageAt B) : w ∈ g.languageAt A :=
  (Derives.of_rule hr).trans hw

/-- A binary rule `⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules` concatenates words. -/
theorem mem_languageAt_of_binary_rule {g : ContextFreeGrammar T} {A B C : g.NT} {u v : List T}
    (hr : ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules)
    (hu : u ∈ g.languageAt B) (hv : v ∈ g.languageAt C) : u ++ v ∈ g.languageAt A := by
  rw [mem_languageAt_iff, List.map_append]; exact (Derives.of_rule hr).trans (Derives.append hu hv)

/-- No rule can rewrite the empty string. -/
theorem not_produces_nil {g : ContextFreeGrammar T} (v : List (Symbol T g.NT)) :
    ¬ g.Produces [] v := by rintro ⟨r, _, hrew⟩; simpa using hrew.nonterminal_input_mem

/-- Derivations starting from `[]` stay at `[]`. -/
theorem derives_nil_iff {g : ContextFreeGrammar T} {v : List (Symbol T g.NT)} :
    g.Derives [] v ↔ v = [] :=
  ⟨fun h => by
      rcases h.eq_or_head with rfl | ⟨u, hp, _⟩; exacts [rfl, (not_produces_nil u hp).elim],
    fun h => by subst h; exact Derives.refl []⟩

/-- No rule can rewrite a singleton terminal symbol. -/
theorem not_produces_terminal {g : ContextFreeGrammar T} (a : T) (v : List (Symbol T g.NT)) :
    ¬ g.Produces [.terminal a] v := by
  rintro ⟨r, _, hrew⟩; have := hrew.nonterminal_input_mem; simp at this

/-- Derivations starting from `[.terminal a]` stay at `[.terminal a]`. -/
theorem derives_terminal_iff {g : ContextFreeGrammar T} {a : T}
    {v : List (Symbol T g.NT)} : g.Derives [.terminal a] v ↔ v = [.terminal a] :=
  ⟨fun h => by
      rcases h.eq_or_head with rfl | ⟨u, hp, _⟩; exacts [rfl, (not_produces_terminal a u hp).elim],
    fun h => by subst h; exact Derives.refl _⟩

/-- A single-step production from a concatenated string acts exclusively on one side. -/
theorem produces_append_iff {g : ContextFreeGrammar T} {s₁ s₂ w : List (Symbol T g.NT)} :
    g.Produces (s₁ ++ s₂) w ↔
      (∃ s₁', w = s₁' ++ s₂ ∧ g.Produces s₁ s₁') ∨
      (∃ s₂', w = s₁ ++ s₂' ∧ g.Produces s₂ s₂') := by
  constructor
  · rintro ⟨r, hr, hrew⟩
    obtain ⟨p, q, hpq, hw⟩ := hrew.exists_parts; rw [List.append_assoc] at hpq
    rcases List.append_eq_append_iff.mp hpq with ⟨a, rfl, h2⟩ | ⟨a, rfl, h2⟩
    · refine Or.inr ⟨a ++ r.output ++ q, by simpa [List.append_assoc] using hw, ⟨r, hr, ?_⟩⟩
      rw [h2]; simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r a q
    · cases a with
      | nil =>
        refine Or.inr ⟨r.output ++ q, by simpa [List.append_assoc] using hw, ⟨r, hr, ?_⟩⟩
        rw [List.nil_append] at h2; rw [← h2]
        simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
      | cons x a' =>
        simp only [List.cons_append, List.cons.injEq] at h2; rcases h2 with ⟨rfl, h2⟩
        refine Or.inl ⟨p ++ r.output ++ a', ?_, ⟨r, hr, ?_⟩⟩
        · rw [List.nil_append] at h2; rw [h2] at hw; simpa [List.append_assoc] using hw
        · simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r p a'
  · rintro (⟨_, rfl, h⟩ | ⟨_, rfl, h⟩); exacts [h.append_right s₂, h.append_left s₁]

private lemma derives_append_aux {g : ContextFreeGrammar T} {u t : List (Symbol T g.NT)}
    (h : g.Derives u t) : ∀ {s₁ s₂ : List (Symbol T g.NT)}, u = s₁ ++ s₂ →
      ∃ t₁ t₂, t = t₁ ++ t₂ ∧ g.Derives s₁ t₁ ∧ g.Derives s₂ t₂ := by
  induction h with
  | refl => intro s₁ s₂ hu; exact ⟨s₁, s₂, hu, .refl _, .refl _⟩
  | @tail b c _ hbc ih =>
    intro s₁ s₂ hu; obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := ih hu
    rcases produces_append_iff.mp hbc with ⟨t₁', rfl, hp⟩ | ⟨t₂', rfl, hp⟩
    · exact ⟨t₁', t₂, rfl, h₁.trans_produces hp, h₂⟩
    · exact ⟨t₁, t₂', rfl, h₁, h₂.trans_produces hp⟩

/-- A multi-step derivation from a concatenation splits into derivations on its two factors. -/
theorem derives_append_iff {g : ContextFreeGrammar T} {s₁ s₂ t : List (Symbol T g.NT)} :
    g.Derives (s₁ ++ s₂) t ↔ ∃ t₁ t₂, t = t₁ ++ t₂ ∧ g.Derives s₁ t₁ ∧ g.Derives s₂ t₂ :=
  ⟨fun h => derives_append_aux h rfl, fun ⟨_, _, h, h₁, h₂⟩ => h ▸ Derives.append h₁ h₂⟩

private lemma derives_terminal_of_isEssential {g : ContextFreeGrammar T} (hess : g.IsEssential) :
    ∀ s : List (Symbol T g.NT), ∃ w : List T, g.Derives s (w.map .terminal)
  | [] => ⟨[], Derives.refl []⟩
  | X :: xs => by
    obtain ⟨w₂, hw₂⟩ := derives_terminal_of_isEssential hess xs
    cases X with
    | terminal a => exact ⟨a :: w₂, Derives.append (Derives.refl [.terminal a]) hw₂⟩
    | nonterminal B =>
      obtain ⟨w₁, hw₁⟩ := hess B
      exact ⟨w₁ ++ w₂, by rw [List.map_append]; exact Derives.append hw₁ hw₂⟩

/-- In a reduced grammar, every nonterminal appears in a sentential form whose surrounding
symbols derive terminal words. -/
theorem IsReduced.exists_context_derives {g : ContextFreeGrammar T} (hg : g.IsReduced)
    (A : g.NT) :
    ∃ x y : List T,
      g.Derives [.nonterminal g.initial]
        (x.map .terminal ++ [.nonterminal A] ++ y.map .terminal) := by
  obtain ⟨s, hgen, hAs⟩ := hg.2 A
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hAs
  obtain ⟨x, hx⟩ := derives_terminal_of_isEssential hg.1 s₁
  obtain ⟨y, hy⟩ := derives_terminal_of_isEssential hg.1 s₂
  refine ⟨x, y, hgen.trans ?_⟩
  simpa [List.append_assoc] using
    Derives.append (Derives.append hx (Derives.refl [.nonterminal A])) hy

end LanguageAtAndCNF

section ParseTreeAndPumping

mutual
/-- A parse tree witnessing derivation of a terminal word `w` from a single symbol `X` in `g`. -/
inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → List T → Type _
  | leaf (a : T) : ParseTree g (.terminal a) [a]
  | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {w : List T}
      (f : Forest g r.output w) : ParseTree g (.nonterminal r.input) w

/-- A parse forest witnessing derivation of a terminal word `w` from a sentential form `s`. -/
inductive Forest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → List T → Type _
  | nil : Forest g [] []
  | cons {X : Symbol T g.NT} {xs : List (Symbol T g.NT)} {w₁ w₂ : List T}
      (t : ParseTree g X w₁) (f : Forest g xs w₂) : Forest g (X :: xs) (w₁ ++ w₂)
end

mutual
/-- Number of nodes (rule applications plus terminal leaves) in a `ParseTree`. -/
def ParseTree.size {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T}, g.ParseTree X w → ℕ
  | _, _, .leaf _ => 1
  | _, _, .node _ _ f => f.size + 1

/-- Total number of nodes in a `Forest`. -/
def Forest.size {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T}, g.Forest s w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t f => t.size + f.size
end

/-- Size of a terminal leaf parse tree is `1`. -/
@[simp] theorem ParseTree.size_leaf {g : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (g := g) a).size = 1 := rfl

/-- Size of a rule node parse tree is `f.size + 1`. -/
@[simp] theorem ParseTree.size_node {g : ContextFreeGrammar T}
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) {w : List T} (f : g.Forest r.output w) :
    (ParseTree.node r hr f).size = f.size + 1 := rfl

/-- Size of the empty parse forest is `0`. -/
@[simp] theorem Forest.size_nil {g : ContextFreeGrammar T} :
    (Forest.nil (g := g)).size = 0 := rfl

/-- Size of a cons parse forest is `t.size + f.size`. -/
@[simp] theorem Forest.size_cons {g : ContextFreeGrammar T}
    {X : Symbol T g.NT} {xs : List (Symbol T g.NT)} {w₁ w₂ : List T}
    (t : g.ParseTree X w₁) (f : g.Forest xs w₂) :
    (Forest.cons t f).size = t.size + f.size := rfl

/-- Every parse tree has strictly positive size. -/
theorem ParseTree.size_pos {g : ContextFreeGrammar T} {X : Symbol T g.NT} {w : List T}
    (t : g.ParseTree X w) : 0 < t.size := by cases t <;> simp

mutual
/-- Height (maximum number of nonterminal rule expansions along a path) of a `ParseTree`. -/
def ParseTree.height {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T}, g.ParseTree X w → ℕ
  | _, _, .leaf _ => 0
  | _, _, .node _ _ f => f.height + 1

/-- Maximum height among the trees in a `Forest`. -/
def Forest.height {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T}, g.Forest s w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t f => max t.height f.height
end

private def ParseTree.castYield {g : ContextFreeGrammar T} {X : Symbol T g.NT}
    {w₁ w₂ : List T} (h : w₁ = w₂) (t : g.ParseTree X w₁) : g.ParseTree X w₂ := h ▸ t

private lemma ParseTree.size_castYield {g : ContextFreeGrammar T} {X : Symbol T g.NT}
    {w₁ w₂ : List T} (h : w₁ = w₂) (t : g.ParseTree X w₁) :
    (t.castYield h).size = t.size := by subst h; rfl

private def ParseTree.castSym {g : ContextFreeGrammar T} {X₁ X₂ : Symbol T g.NT}
    {w : List T} (h : X₁ = X₂) (t : g.ParseTree X₁ w) : g.ParseTree X₂ w := h ▸ t

private lemma ParseTree.size_castSym {g : ContextFreeGrammar T} {X₁ X₂ : Symbol T g.NT}
    {w : List T} (h : X₁ = X₂) (t : g.ParseTree X₁ w) :
    (t.castSym h).size = t.size := by subst h; rfl

/-- Reindex the sentential-form and yield indices of a `Forest` along propositional equalities. -/
def Forest.cast {g : ContextFreeGrammar T} {s₁ s₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} (hs : s₁ = s₂) (hw : w₁ = w₂) (f : g.Forest s₁ w₁) :
    g.Forest s₂ w₂ := hs ▸ hw ▸ f

private lemma Forest.size_cast {g : ContextFreeGrammar T} {s₁ s₂ : List (Symbol T g.NT)}
    {w₁ w₂ : List T} (hs : s₁ = s₂) (hw : w₁ = w₂) (f : g.Forest s₁ w₁) :
    (Forest.cast hs hw f).size = f.size := by subst hs; subst hw; rfl

mutual
/-- Every `ParseTree` projects to a valid `ContextFreeGrammar.Derives` derivation. -/
theorem ParseTree.derives {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T}, g.ParseTree X w → g.Derives [X] (w.map .terminal)
  | _, _, .leaf a => Derives.refl [.terminal a]
  | _, _, .node r hr f => (Derives.of_rule hr).trans f.derives

/-- Every `Forest` projects to a valid `ContextFreeGrammar.Derives` derivation. -/
theorem Forest.derives {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T}, g.Forest s w → g.Derives s (w.map .terminal)
  | _, _, .nil => Derives.refl []
  | _, _, .cons t f => by rw [List.map_append]; exact Derives.append t.derives f.derives
end

/-- Construct the leaf forest deriving `w.map .terminal` into `w`. -/
def Forest.ofTerminals (g : ContextFreeGrammar T) : ∀ w : List T, g.Forest (w.map .terminal) w
  | [] => .nil
  | a :: w => .cons (.leaf a) (Forest.ofTerminals g w)

/-- Concatenate two parse forests. -/
def Forest.append {g : ContextFreeGrammar T} :
    ∀ {s₁ s₂ : List (Symbol T g.NT)} {w₁ w₂ : List T},
      g.Forest s₁ w₁ → g.Forest s₂ w₂ → g.Forest (s₁ ++ s₂) (w₁ ++ w₂)
  | [], _, _, _, .nil, f₂ => f₂
  | _ :: _, _, _, _, .cons t f₁, f₂ =>
    Forest.cast List.cons_append.symm (List.append_assoc _ _ _).symm (Forest.cons t (f₁.append f₂))

private lemma Forest.size_append {g : ContextFreeGrammar T} :
    ∀ {s₁ s₂ : List (Symbol T g.NT)} {w₁ w₂ : List T}
      (f₁ : g.Forest s₁ w₁) (f₂ : g.Forest s₂ w₂), (f₁.append f₂).size = f₁.size + f₂.size
  | [], _, _, _, .nil, f₂ => by simp [Forest.append, Forest.size]
  | _ :: _, _, _, _, .cons t f₁, f₂ => by
    simp [Forest.append, Forest.size, Forest.size_cast, Forest.size_append f₁ f₂, Nat.add_assoc]

private lemma forest_split_size {g : ContextFreeGrammar T} :
    ∀ {s₁ s₂ : List (Symbol T g.NT)} {w : List T} (f : g.Forest (s₁ ++ s₂) w),
      ∃ w₁ w₂, ∃ (f₁ : g.Forest s₁ w₁) (f₂ : g.Forest s₂ w₂),
        w = w₁ ++ w₂ ∧ f.size = f₁.size + f₂.size
  | [], _, w, f => ⟨[], w, .nil, f, rfl, by simp [Forest.size]⟩
  | _ :: _, _, _, .cons t f' => by
    obtain ⟨w₁', w₂, f₁', f₂, hw, hsz⟩ := forest_split_size f'
    exact ⟨_ ++ w₁', w₂, .cons t f₁', f₂, by simp [hw, List.append_assoc],
      by simp [Forest.size, hsz, Nat.add_assoc]⟩

private lemma forest_ofTerminals_yield {g : ContextFreeGrammar T} :
    ∀ {u w : List T}, g.Forest (u.map .terminal) w → w = u
  | [], _, .nil => rfl
  | _ :: _, _, .cons t f' => by cases t; simpa using forest_ofTerminals_yield f'

private lemma derives_imp_nonempty_forest {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives s (w.map .terminal)) : Nonempty (g.Forest s w) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Forest.ofTerminals g w⟩
  | @head s₁ s₂ hprod _ ih =>
    obtain ⟨f₂⟩ := ih; obtain ⟨r, hr, hrew⟩ := hprod; obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    rw [List.append_assoc] at f₂
    obtain ⟨w₁, w₂₃, f₁, f₂₃, hw₁, _⟩ := forest_split_size f₂
    obtain ⟨w₂, w₃, fr, f₃, hw₂, _⟩ := forest_split_size f₂₃; rw [hw₁, hw₂]
    exact ⟨by simpa [List.append_assoc] using f₁.append (.cons (.node r hr fr) f₃)⟩

private lemma forest_nil_eq {g : ContextFreeGrammar T} : ∀ {w : List T}, g.Forest [] w → w = []
  | _, .nil => rfl

private lemma forest_singleton_size {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T} (f : g.Forest [X] w), ∃ t : g.ParseTree X w, t.size = f.size
  | _, _, .cons (w₁ := w₁) t .nil =>
    ⟨t.castYield (List.append_nil w₁).symm, by simp [Forest.size, ParseTree.size_castYield]⟩

private lemma forest_pair_size {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {w : List T} (f : g.Forest [X, Y] w),
      ∃ w₁ w₂, ∃ (t₁ : g.ParseTree X w₁) (t₂ : g.ParseTree Y w₂),
        w = w₁ ++ w₂ ∧ t₁.size + t₂.size = f.size
  | _, _, _, .cons t₁ (.cons t₂ .nil) => ⟨_, _, t₁, t₂, by simp, by simp [Forest.size]⟩

/-- A sentential form `s` derives `w.map .terminal` iff there exists a `Forest g s w`. -/
theorem derives_iff_nonempty_forest {g : ContextFreeGrammar T}
    {s : List (Symbol T g.NT)} {w : List T} :
    g.Derives s (w.map .terminal) ↔ Nonempty (g.Forest s w) :=
  ⟨derives_imp_nonempty_forest, fun ⟨f⟩ => f.derives⟩

/-- A single symbol `X` derives `w.map .terminal` iff there exists a `ParseTree g X w`. -/
theorem derives_singleton_iff_nonempty_parseTree {g : ContextFreeGrammar T}
    {X : Symbol T g.NT} {w : List T} :
    g.Derives [X] (w.map .terminal) ↔ Nonempty (g.ParseTree X w) := by
  rw [derives_iff_nonempty_forest]
  exact ⟨fun ⟨f⟩ => by cases f with | cons t f' => cases f'; exact ⟨by simpa using t⟩,
    fun ⟨t⟩ => ⟨by simpa using Forest.cons t .nil⟩⟩

/-- Recursive membership characterization for `g.languageAt` when `g` is in weak CNF. -/
theorem mem_languageAt_weakCNF_iff {g : ContextFreeGrammar T} (hg : g.IsWeakCNF)
    (A : g.NT) (w : List T) :
    w ∈ g.languageAt A ↔
      (⟨A, []⟩ ∈ g.rules ∧ w = []) ∨ (∃ a : T, ⟨A, [.terminal a]⟩ ∈ g.rules ∧ w = [a]) ∨
      (∃ (B C : g.NT) (u v : List T),
        ⟨A, [.nonterminal B, .nonterminal C]⟩ ∈ g.rules ∧
          u ∈ g.languageAt B ∧ v ∈ g.languageAt C ∧ w = u ++ v) := by
  constructor
  · intro hw
    rw [mem_languageAt_iff, derives_singleton_iff_nonempty_parseTree] at hw; obtain ⟨t⟩ := hw
    cases t with
    | node r hr f =>
      rcases hg r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
      · exact Or.inl ⟨by simpa [← hout] using hr, forest_nil_eq (Forest.cast hout rfl f)⟩
      · obtain ⟨t₁, _⟩ := forest_singleton_size (Forest.cast hout rfl f); cases t₁
        exact Or.inr (Or.inl ⟨a, by simpa [← hout] using hr, by simp⟩)
      · obtain ⟨u, v, t₁, t₂, rfl, _⟩ := forest_pair_size (Forest.cast hout rfl f)
        exact Or.inr (Or.inr ⟨B, C, u, v, by simpa [← hout] using hr, t₁.derives, t₂.derives, rfl⟩)
  · rintro (⟨hr, rfl⟩ | ⟨a, hr, rfl⟩ | ⟨B, C, u, v, hr, hu, hv, rfl⟩)
    · exact nil_mem_languageAt_of_rule hr
    · exact mem_languageAt_of_terminal_rule hr
    · exact mem_languageAt_of_binary_rule hr hu hv

mutual
/-- Every parse tree's yield has length at most `b ^ t.height`, `b = max 2 (sup output.length)`. -/
theorem ParseTree.yield_length_le {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T} (t : g.ParseTree X w),
      w.length ≤ (max 2 (g.rules.sup (·.output.length))) ^ t.height
  | _, _, .leaf _ => by simp [ParseTree.height]
  | _, w, .node r hr f => by
    have hrle : r.output.length ≤ max 2 (g.rules.sup (·.output.length)) :=
      le_trans (Finset.le_sup (f := fun r : ContextFreeRule T g.NT => r.output.length) hr)
        (le_max_right _ _)
    calc w.length ≤ r.output.length * (max 2 (g.rules.sup (·.output.length))) ^ f.height :=
          Forest.yield_length_le f
      _ ≤ (max 2 (g.rules.sup (·.output.length))) *
          (max 2 (g.rules.sup (·.output.length))) ^ f.height := Nat.mul_le_mul_right _ hrle
      _ = (max 2 (g.rules.sup (·.output.length))) ^ (ParseTree.node r hr f).height := by
        rw [ParseTree.height, pow_succ']

/-- Every parse forest's yield has length at most `s.length * b ^ f.height`. -/
theorem Forest.yield_length_le {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T} (f : g.Forest s w),
      w.length ≤ s.length * (max 2 (g.rules.sup (·.output.length))) ^ f.height
  | _, _, .nil => by simp
  | _, _, .cons (X := X) (xs := xs) (w₁ := w₁) (w₂ := w₂) t f' => by
    set b := max 2 (g.rules.sup (·.output.length))
    have hb : 1 ≤ b := le_trans (by omega) (le_max_left _ _)
    calc (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
      _ ≤ b ^ t.height + xs.length * b ^ f'.height :=
        Nat.add_le_add (ParseTree.yield_length_le t) (Forest.yield_length_le f')
      _ ≤ b ^ max t.height f'.height + xs.length * b ^ max t.height f'.height :=
        Nat.add_le_add (Nat.pow_le_pow_right hb (le_max_left _ _))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (le_max_right _ _)))
      _ = (X :: xs).length * b ^ (Forest.cons t f').height := by
        rw [List.length_cons, Nat.add_comm xs.length 1, Nat.add_mul, one_mul]; rfl
end

private inductive TreeCtx (g : ContextFreeGrammar T) :
    Symbol T g.NT → Symbol T g.NT → List T → List T → Type _
  | hole (X : Symbol T g.NT) : TreeCtx g X X [] []
  | node {Y : Symbol T g.NT} {l₀ r₀ l₁ r₁ : List T}
      (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
      {p : List (Symbol T g.NT)} {Z : Symbol T g.NT} {q : List (Symbol T g.NT)}
      (hpq : r.output = p ++ [Z] ++ q) (f₁ : g.Forest p l₀) (f₂ : g.Forest q r₀)
      (C : TreeCtx g Z Y l₁ r₁) : TreeCtx g (.nonterminal r.input) Y (l₀ ++ l₁) (r₁ ++ r₀)

private def TreeCtx.size {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {l r : List T}, TreeCtx g X Y l r → ℕ
  | _, _, _, _, .hole _ => 0
  | _, _, _, _, .node _ _ _ f₁ f₂ C => f₁.size + f₂.size + 1 + C.size

private def TreeCtx.plug {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {l r w : List T},
      TreeCtx g X Y l r → g.ParseTree Y w → g.ParseTree X (l ++ w ++ r)
  | _, _, _, _, _, .hole _, t => t.castYield (by simp)
  | _, _, _, _, _, .node r hr hpq f₁ f₂ C, t =>
    .node r hr (Forest.cast (by simp [hpq]) (by simp [List.append_assoc])
      (f₁.append (.cons (C.plug t) f₂)))

private lemma TreeCtx.size_plug {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {l r w : List T} (C : TreeCtx g X Y l r) (t : g.ParseTree Y w),
      (C.plug t).size = C.size + t.size
  | _, _, _, _, _, .hole _, t => by simp [TreeCtx.plug, TreeCtx.size, ParseTree.size_castYield]
  | _, _, _, _, _, .node _ _ _ _ _ C, t => by
    simp only [TreeCtx.plug, ParseTree.size, Forest.size_cast, Forest.size_append, Forest.size,
      TreeCtx.size, TreeCtx.size_plug C t]; omega

private lemma TreeCtx.derives {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {l r : List T},
      TreeCtx g X Y l r → g.Derives [X] (l.map .terminal ++ [Y] ++ r.map .terminal)
  | _, _, _, _, .hole _ => by simp; rfl
  | _, _, _, _, .node (l₀ := l₀) (r₀ := r₀) (l₁ := l₁) (r₁ := r₁)
      (p := p) (Z := Z) (q := q) (Y := Y) r hr hpq f₁ f₂ C => by
    have hrule : g.Derives [.nonterminal r.input] (p ++ [Z] ++ q) := hpq ▸ Derives.of_rule hr
    have h1 : g.Derives (p ++ [Z] ++ q) (l₀.map .terminal ++ [Z] ++ r₀.map .terminal) := by
      simpa [List.append_assoc] using
        Derives.append (Derives.append f₁.derives (.refl [Z])) f₂.derives
    have h2 : g.Derives (l₀.map .terminal ++ [Z] ++ r₀.map .terminal)
        ((l₀ ++ l₁).map .terminal ++ [Y] ++ (r₁ ++ r₀).map .terminal) := by
      simpa [List.map_append, List.append_assoc] using
        (C.derives.append_left (l₀.map .terminal)).append_right (r₀.map .terminal)
    exact hrule.trans (h1.trans h2)

private lemma forest_maxChild {g : ContextFreeGrammar T} :
    ∀ {s : List (Symbol T g.NT)} {w : List T} (f : g.Forest s w), 0 < f.height →
      ∃ (p : List (Symbol T g.NT)) (Z : Symbol T g.NT) (q : List (Symbol T g.NT))
        (l₀ w' r₀ : List T) (f₁ : g.Forest p l₀) (t' : g.ParseTree Z w') (f₂ : g.Forest q r₀),
        s = p ++ [Z] ++ q ∧ w = l₀ ++ w' ++ r₀ ∧ t'.height = f.height ∧
          f.size = f₁.size + t'.size + f₂.size
  | _, _, .nil, hf => by simp [Forest.height] at hf
  | _, _, .cons (X := X) (xs := xs) (w₁ := w₁) (w₂ := w₂) t f', hf => by
    simp only [Forest.height] at hf ⊢
    by_cases hle : f'.height ≤ t.height
    · exact ⟨[], X, xs, [], w₁, w₂, .nil, t, f', rfl, rfl,
        (max_eq_left hle).symm, by simp [Forest.size]⟩
    · have hlt : t.height < f'.height := Nat.lt_of_not_ge hle
      obtain ⟨p, Z, q, l₀, w', r₀, f₁, t', f₂, hs, hw, hth, hsz⟩ := forest_maxChild f' (by omega)
      exact ⟨X :: p, Z, q, w₁ ++ l₀, w', r₀, .cons t f₁, t', f₂, by simp [hs],
        by simp [hw, List.append_assoc], by rw [hth, max_eq_right (Nat.le_of_lt hlt)],
        by simp [Forest.size, hsz]; omega⟩

private structure PathEntry (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (X : Symbol T g.NT) where
  A : g.NT
  hA : A ∈ g.rules.image ContextFreeRule.input
  l : List T
  w : List T
  r : List T
  C : TreeCtx g X (.nonterminal A) l r
  s : g.ParseTree (.nonterminal A) w

private def PathEntry.wrap {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {X' : Symbol T g.NT} {l₀ r₀ : List T} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
    {p q : List (Symbol T g.NT)} (hpq : r.output = p ++ [X'] ++ q)
    (f₁ : g.Forest p l₀) (f₂ : g.Forest q r₀) (e : PathEntry g X') :
    PathEntry g (.nonterminal r.input) :=
  ⟨e.A, e.hA, l₀ ++ e.l, e.w, e.r ++ r₀, TreeCtx.node r hr hpq f₁ f₂ e.C, e.s⟩

private def IsSubStep {g : ContextFreeGrammar T} [DecidableEq g.NT] {X : Symbol T g.NT}
    (e₁ e₂ : PathEntry g X) : Prop :=
  ∃ (u v : List T) (Cmid : TreeCtx g (.nonterminal e₁.A) (.nonterminal e₂.A) u v),
    0 < Cmid.size ∧ e₁.w = u ++ e₂.w ++ v ∧ e₂.l = e₁.l ++ u ∧ e₂.r = v ++ e₁.r ∧
      e₁.s.size = Cmid.size + e₂.s.size

private lemma isSubStep_wrap {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {X' : Symbol T g.NT} {l₀ r₀ : List T} (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
    {p q : List (Symbol T g.NT)} (hpq : r.output = p ++ [X'] ++ q)
    (f₁ : g.Forest p l₀) (f₂ : g.Forest q r₀) {e₁ e₂ : PathEntry g X'} (h : IsSubStep e₁ e₂) :
    IsSubStep (e₁.wrap r hr hpq f₁ f₂) (e₂.wrap r hr hpq f₁ f₂) := by
  obtain ⟨u, v, Cmid, hpos, hw, hl, hr', hsz⟩ := h
  exact ⟨u, v, Cmid, hpos, hw, by simp [PathEntry.wrap, hl, List.append_assoc],
    by simp [PathEntry.wrap, hr', List.append_assoc], hsz⟩

private lemma exists_deep_chain_aux {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    ∀ (n : ℕ) {X : Symbol T g.NT} {z : List T} (t : g.ParseTree X z), t.size ≤ n →
      ∃ L : List (PathEntry g X), L.length = t.height ∧
        (∀ e ∈ L, z = e.l ++ e.w ++ e.r ∧ t.size = e.C.size + e.s.size) ∧
        (∀ (k : ℕ) (hk : k < L.length), L[k].s.height = L.length - k) ∧ L.Pairwise IsSubStep := by
  intro n; induction n with
  | zero => intro _ _ t hsz; have := t.size_pos; omega
  | succ n ih =>
    intro X z t hsz
    cases t with
    | leaf a => exact ⟨[], rfl, fun _ h => by simp at h, fun _ hk => by simp at hk, .nil⟩
    | node r hr f =>
      let root : PathEntry g (.nonterminal r.input) :=
        ⟨r.input, Finset.mem_image_of_mem ContextFreeRule.input hr,
          [], z, [], .hole _, .node r hr f⟩
      by_cases hf0 : f.height = 0
      · refine ⟨[root], by simp [ParseTree.height, hf0],
          fun e he => by simp only [List.mem_singleton] at he; subst he; simp [root, TreeCtx.size],
          fun k hk => by
            simp only [List.length_singleton] at hk; obtain rfl : k = 0 := by omega
            simp [root, ParseTree.height, hf0], List.pairwise_singleton _ _⟩
      · obtain ⟨p, Z, q, l₀, w', r₀, f₁, t', f₂, hpq, hw, hth, hfsz⟩ :=
          forest_maxChild f (Nat.pos_of_ne_zero hf0)
        obtain ⟨L', hL'len, hL'inv, hL'ht, hL'pair⟩ :=
          ih t' (by simp only [ParseTree.size] at hsz; omega)
        refine ⟨root :: L'.map (PathEntry.wrap r hr hpq f₁ f₂),
          by simp [hL'len, ParseTree.height, hth], ?_, ?_, ?_⟩
        · intro e he; simp only [List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e', he', rfl⟩
          · simp [root, TreeCtx.size]
          · obtain ⟨hw', hsz'⟩ := hL'inv e' he'
            exact ⟨by simp [PathEntry.wrap, hw, hw', List.append_assoc],
              by simp only [PathEntry.wrap, ParseTree.size, TreeCtx.size, hfsz, hsz']; omega⟩
        · intro k hk
          cases k with
          | zero => simp [root, ParseTree.height, hL'len, hth]
          | succ k =>
            simp only [List.length_cons, List.length_map] at hk
            simp only [List.getElem_cons_succ, List.length_cons, List.length_map,
              Nat.succ_sub_succ_eq_sub]
            rw [List.getElem_map]; exact hL'ht k (by omega)
        · rw [List.pairwise_cons]
          refine ⟨?_, List.Pairwise.map _ (fun _ _ h => isSubStep_wrap r hr hpq f₁ f₂ h) hL'pair⟩
          intro e he; simp only [List.mem_map] at he; obtain ⟨e', he', rfl⟩ := he
          obtain ⟨hw', hsz'⟩ := hL'inv e' he'; dsimp only [root, PathEntry.wrap]
          refine ⟨l₀ ++ e'.l, e'.r ++ r₀, TreeCtx.node r hr hpq f₁ f₂ e'.C,
            by simp only [TreeCtx.size]; omega, ?_, rfl, (List.append_nil _).symm,
            by simp only [ParseTree.size, TreeCtx.size, hfsz, hsz']; omega⟩
          dsimp only; rw [hw, hw']; simp [List.append_assoc]

private lemma flatten_replicate_comm {α : Type*} (n : ℕ) (x : List α) :
    (List.replicate n x).flatten ++ x = x ++ (List.replicate n x).flatten := by
  induction n with | zero => simp | succ n ih => simp [List.replicate_succ, List.append_assoc, ih]

private lemma derives_pump_loop {g : ContextFreeGrammar T} {A : g.NT} {u v : List T}
    (hloop : g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal)) :
    ∀ i : ℕ, g.Derives [.nonterminal A]
      ((List.replicate i u).flatten.map .terminal ++ [.nonterminal A] ++
        (List.replicate i v).flatten.map .terminal)
  | 0 => by simp; rfl
  | i + 1 => by
    have hstep := ((derives_pump_loop hloop i).append_left (u.map .terminal)).append_right
      (v.map .terminal)
    have h1 := hloop.trans (by simpa [List.append_assoc] using hstep)
    rw [List.replicate_succ, List.flatten_cons, List.map_append]
    rw [List.replicate_succ, List.flatten_cons, ← flatten_replicate_comm i v, List.map_append]
    simpa [List.append_assoc] using h1

private theorem exists_pumping_decomp {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {z : List T} (hz : z ∈ g.language)
    (hlen : (max 2 (g.rules.sup (·.output.length))) ^
      (g.rules.image ContextFreeRule.input).card < z.length) :
    ∃ (A : g.NT) (x u w v y : List T),
      g.IsReachable A ∧ z = x ++ u ++ w ++ v ++ y ∧ u ++ v ≠ [] ∧
      (u ++ w ++ v).length ≤ (max 2 (g.rules.sup (·.output.length))) ^
        ((g.rules.image ContextFreeRule.input).card + 1) ∧
      g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) ∧
      w ∈ g.languageAt A ∧
      g.Derives [.nonterminal g.initial]
        (x.map .terminal ++ [.nonterminal A] ++ y.map .terminal) ∧
      x ++ w ++ y ∈ g.language ∧ (x ++ w ++ y).length < z.length := by
  classical
  set b := max 2 (g.rules.sup (·.output.length))
  set N := (g.rules.image ContextFreeRule.input).card
  rw [mem_language_iff, derives_singleton_iff_nonempty_parseTree] at hz
  let S : Set ℕ := { k | ∃ t : g.ParseTree (.nonterminal g.initial) z, t.size = k }
  have hS : S.Nonempty := by obtain ⟨t⟩ := hz; exact ⟨t.size, t, rfl⟩
  obtain ⟨t₀, ht₀sz⟩ := Nat.find_spec hS
  have ht₀min : ∀ t : g.ParseTree (.nonterminal g.initial) z, t₀.size ≤ t.size := fun t => by
    rw [ht₀sz]; exact Nat.find_min' hS ⟨t, rfl⟩
  have hht : N + 1 ≤ t₀.height := (Nat.pow_lt_pow_iff_right
    (lt_of_lt_of_le (by omega) (le_max_left _ _))).mp (lt_of_lt_of_le hlen t₀.yield_length_le)
  obtain ⟨L, hLlen, hLinv, hLht, hLpair⟩ := exists_deep_chain_aux t₀.size t₀ le_rfl
  let k₀ := t₀.height - (N + 1)
  obtain ⟨a, b', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun idx : Fin (N + 1) =>
      (⟨L[k₀ + idx.1].A, L[k₀ + idx.1].hA⟩ : ↥(g.rules.image ContextFreeRule.input))) (by simp [N])
  rcases a with ⟨a, ha⟩; rcases b' with ⟨b', hb'⟩
  have hne' : a ≠ b' := fun h => hne (Fin.ext h); clear hne; simp only [Subtype.mk.injEq] at heq
  wlog hab : a < b' generalizing a b' ha hb'
  · exact this b' hb' a ha hne'.symm heq.symm (by omega)
  let i := k₀ + a; let j := k₀ + b'
  have hi : i < L.length := by omega
  have hj : j < L.length := by omega
  have hk₀lt : k₀ < L.length := by omega
  obtain ⟨u, v, Cmid, _, heiw, _, _, heisz⟩ :=
    (List.pairwise_iff_getElem.mp hLpair) i j hi hj (by omega)
  have heᵢinv := hLinv L[i] (List.getElem_mem _)
  have hlen_uv : (u ++ L[j].w ++ v).length ≤ b ^ (N + 1) := by
    have h1 := (congrArg List.length heiw).symm
    have h2 : L[i].w.length ≤ L[k₀].w.length := by
      rcases Nat.eq_or_lt_of_le (Nat.le_add_right k₀ a : k₀ ≤ i) with hk₀eq | hk₀lt_i
      · simp [show k₀ = i from hk₀eq]
      · obtain ⟨_, _, _, _, hekw, _, _, _⟩ :=
          (List.pairwise_iff_getElem.mp hLpair) k₀ i hk₀lt hi hk₀lt_i
        have := congrArg List.length hekw; simp only [List.length_append] at this; omega
    have h3 : L[k₀].w.length ≤ b ^ L[k₀].s.height := L[k₀].s.yield_length_le
    rw [hLht k₀ hk₀lt, show L.length - k₀ = N + 1 by omega] at h3; omega
  have hz_eq : z = L[i].l ++ u ++ L[j].w ++ v ++ L[i].r := by
    rw [heᵢinv.1, heiw]; simp only [List.append_assoc]
  let tdown := L[i].C.plug (L[j].s.castSym (congrArg Symbol.nonterminal heq.symm))
  have htdown_sz : tdown.size < t₀.size := by
    simp only [tdown, TreeCtx.size_plug, ParseTree.size_castSym]; omega
  have huv_ne : u ++ v ≠ [] := fun huv => by
    have hpair := List.append_eq_nil_iff.mp huv
    have hzdown : L[i].l ++ L[j].w ++ L[i].r = z := by
      rw [hz_eq, hpair.1, hpair.2]; simp only [List.append_nil, List.append_assoc]
    have hlt := ht₀min (tdown.castYield hzdown); rw [ParseTree.size_castYield] at hlt; omega
  have hxwy_lt : (L[i].l ++ L[j].w ++ L[i].r).length < z.length := by
    have huvlen := List.length_pos_iff.mpr huv_ne; have hlenz := congrArg List.length hz_eq
    simp only [List.length_append] at hlenz huvlen ⊢; omega
  exact ⟨L[i].A, L[i].l, u, L[j].w, v, L[i].r, ⟨_, L[i].C.derives, by simp⟩,
    hz_eq, huv_ne, hlen_uv, by have hd := Cmid.derives; rw [← heq] at hd; exact hd,
    by have hd := L[j].s.derives; rw [mem_languageAt_iff]; rw [← heq] at hd; exact hd,
    L[i].C.derives,
    by rw [mem_language_iff, derives_singleton_iff_nonempty_parseTree]; exact ⟨tdown⟩,
    hxwy_lt⟩

/-- Minimal-counterexample pumping decomposition for a context-free grammar `g` and predicate `P`:
every `z ∈ g.language` whose strictly shorter words in `g.language` satisfy `P` either has
`z.length ≤ b ^ N` or decomposes with reachable `A`, nonempty `u ++ v`, bounded `u ++ w ++ v`,
and `P (x ++ w ++ y)`. -/
theorem exists_minimal_pumping_decomp (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : List T → Prop) {z : List T} (hz : z ∈ g.language)
    (hmin : ∀ z' ∈ g.language, z'.length < z.length → P z') :
    z.length ≤ (max 2 (g.rules.sup (·.output.length))) ^
      (g.rules.image ContextFreeRule.input).card ∨
    ∃ (A : g.NT) (x u w v y : List T),
      g.IsReachable A ∧ z = x ++ u ++ w ++ v ++ y ∧ u ++ v ≠ [] ∧
      (u ++ w ++ v).length ≤ (max 2 (g.rules.sup (·.output.length))) ^
        ((g.rules.image ContextFreeRule.input).card + 1) ∧
      g.Derives [.nonterminal A] (u.map .terminal ++ [.nonterminal A] ++ v.map .terminal) ∧
      w ∈ g.languageAt A ∧ x ++ w ++ y ∈ g.language ∧
      (x ++ w ++ y).length < z.length ∧ P (x ++ w ++ y) := by
  by_cases hlen : z.length ≤
      (max 2 (g.rules.sup (·.output.length))) ^ (g.rules.image ContextFreeRule.input).card
  · exact Or.inl hlen
  · obtain ⟨A, x, u, w, v, y, hreach, hzeq, huv, hlen', hloop, hw, _, hmem, hlt⟩ :=
      exists_pumping_decomp hz (Nat.lt_of_not_ge hlen)
    exact Or.inr ⟨A, x, u, w, v, y, hreach, hzeq, huv, hlen', hloop, hw, hmem, hlt, hmin _ hmem hlt⟩

/-- Pumping lemma (Bar-Hillel–Perles–Shamir) for context-free grammars: every sufficiently long
word in `g.language` splits as `x ++ u ++ w ++ v ++ y` with `u ++ v ≠ []`, bounded middle
segment, and all pumped words `x ++ u^i ++ w ++ v^i ++ y` remaining in `g.language`. -/
theorem pumping_lemma (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {z : List T} (hz : z ∈ g.language)
    (hlen : (max 2 (g.rules.sup (·.output.length))) ^
      (g.rules.image ContextFreeRule.input).card < z.length) :
    ∃ x u w v y : List T,
      z = x ++ u ++ w ++ v ++ y ∧ u ++ v ≠ [] ∧
      (u ++ w ++ v).length ≤ (max 2 (g.rules.sup (·.output.length))) ^
        ((g.rules.image ContextFreeRule.input).card + 1) ∧
      ∀ i : ℕ, x ++ (List.replicate i u).flatten ++ w ++ (List.replicate i v).flatten ++ y ∈
        g.language := by
  obtain ⟨A, x, u, w, v, y, _, hzeq, huv, hlen', hloop, hw, houter, _, _⟩ :=
    exists_pumping_decomp hz hlen
  refine ⟨x, u, w, v, y, hzeq, huv, hlen', fun i => ?_⟩
  have hw' : g.Derives [.nonterminal A] (w.map .terminal) := hw
  have hmid := (derives_pump_loop hloop i).trans (by
    simpa [List.map_append, List.append_assoc] using
      (hw'.append_left ((List.replicate i u).flatten.map .terminal)).append_right
        ((List.replicate i v).flatten.map .terminal))
  rw [mem_language_iff]
  exact houter.trans (by
    simpa [List.map_append, List.append_assoc] using
      (hmid.append_left (x.map .terminal)).append_right (y.map .terminal))


end ParseTreeAndPumping
end ContextFreeGrammar

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/



/-!
# Pushdown Automata and Equivalence with Context-Free Grammars

This module develops nondeterministic pushdown automata (`Language.PushdownAutomaton`),
establishes basic closure properties under empty, universal, and finite-union operations, and
proves the equivalence between acceptance by final state, acceptance by empty stack, and
context-free grammars (`Language.isPDARecognizable_iff_acceptsEmptyStack`,
`Language.isPDARecognizable_iff_isContextFree`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Language.PushdownAutomaton`: nondeterministic pushdown automaton over input alphabet `α`,
  control states `Q`, and stack alphabet `Γ`.
* `Language.PushdownAutomaton.Step`, `Language.PushdownAutomaton.Steps`: single-step and
  multi-step configuration transition semantics.
* `Language.PushdownAutomaton.accepts`, `Language.PushdownAutomaton.acceptsEmptyStack`:
  final-state and empty-stack acceptance languages.
* `Language.PushdownAutomaton.reindex`: transport of a pushdown automaton along state and stack
  equivalences.
* `Language.IsPDARecognizable`: finite-state, finite-stack, finitely branching PDA recognizability.

## Main results

* `Language.IsPDARecognizable.zero`, `Language.IsPDARecognizable.top`,
  `Language.IsPDARecognizable.union`, `Language.IsPDARecognizable.biUnion_finset`: closure of
  PDA-recognizable languages under empty, universal, binary union, and finite indexed unions.
* `Language.isPDARecognizable_iff_acceptsEmptyStack`: equivalence of final-state and empty-stack
  acceptance.
* `Language.IsContextFree.isPDARecognizable`, `Language.IsPDARecognizable.isContextFree`,
  `Language.isPDARecognizable_iff_isContextFree`: Chomsky–Schützenberger–Evey equivalence with
  context-free grammars.

## References

* M.-P. Schützenberger, *On context-free languages and push-down automata*, Information and
  Control **6** (1963), 246–264, `doi:10.1016/S0019-9958(63)90306-1`.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA, 1979, `ISBN 0-201-02988-X`.
* M. Sipser, *Introduction to the Theory of Computation*, PWS Publishing, 1997,
  `ISBN 0-534-94728-X`.
* D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*, London Mathematical
  Society Student Texts **88**, Cambridge University Press, Cambridge, 2017,
  `doi:10.1017/9781316588246`.
-/

universe u v w v' w'

/-! ### Part 1: Pushdown Automata and Basic Closure Properties -/

namespace Language

/-- A nondeterministic pushdown automaton over input alphabet `α`, control state type `Q`, and
stack alphabet `Γ`. The transition relation `step q a g` returns pairs `(q', γ)` reachable from
state `q` by reading `a : Option α` (`none` for an ε-transition, `some c` for consuming `c`),
popping `g` from the top of the stack, and pushing `γ` onto the stack. -/
structure PushdownAutomaton (α : Type u) (Q : Type v) (Γ : Type w) where
  /-- Initial control state. -/
  start : Q
  /-- Initial bottom-of-stack symbol. -/
  initStack : Γ
  /-- Set of accepting states for acceptance by final state. -/
  accept : Set Q
  /-- Nondeterministic transition relation `(q, a, g) ↦ {(q', γ)}`. -/
  step : Q → Option α → Γ → Set (Q × List Γ)

namespace PushdownAutomaton

variable {α : Type u} {Q : Type v} {Γ : Type w} {Q' : Type v'} {Γ' : Type w'}

/-- Single-step configuration transition `(q, w, s) ⊢ (q', w', s')` of a pushdown automaton `P`. -/
inductive Step (P : PushdownAutomaton α Q Γ) :
    (Q × List α × List Γ) → (Q × List α × List Γ) → Prop
  /-- An ε-transition popping `g` and pushing `γ` without consuming input. -/
  | eps {q q' : Q} {w : List α} {g : Γ} {γ s : List Γ}
      (h : (q', γ) ∈ P.step q none g) :
      Step P (q, w, g :: s) (q', w, γ ++ s)
  /-- A symbol-consuming transition reading `a`, popping `g`, and pushing `γ`. -/
  | read {q q' : Q} {a : α} {w : List α} {g : Γ} {γ s : List Γ}
      (h : (q', γ) ∈ P.step q (some a) g) :
      Step P (q, a :: w, g :: s) (q', w, γ ++ s)

/-- Multi-step configuration reachability for a pushdown automaton `P`. -/
def Steps (P : PushdownAutomaton α Q Γ) :
    (Q × List α × List Γ) → (Q × List α × List Γ) → Prop :=
  Relation.ReflTransGen P.Step

/-- Definitional characterization of `PushdownAutomaton.Steps` as `Relation.ReflTransGen`. -/
theorem steps_def (P : PushdownAutomaton α Q Γ) :
    P.Steps = Relation.ReflTransGen P.Step := by rfl

/-- No single transition step can occur from an empty stack. -/
lemma not_step_nil_stack {P : PushdownAutomaton α Q Γ} {q : Q} {w : List α}
    {c : Q × List α × List Γ} : ¬ P.Step (q, w, []) c := fun h ↦ by cases h

/-- Reflexivity of multi-step configuration reachability. -/
lemma Steps.refl {P : PushdownAutomaton α Q Γ} (c : Q × List α × List Γ) : P.Steps c c :=
  Relation.ReflTransGen.refl

/-- Lift a single transition step to multi-step reachability. -/
lemma Steps.single {P : PushdownAutomaton α Q Γ} {c₁ c₂ : Q × List α × List Γ}
    (h : P.Step c₁ c₂) : P.Steps c₁ c₂ := Relation.ReflTransGen.single h

/-- Transitivity of multi-step configuration reachability. -/
lemma Steps.trans {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Steps c₁ c₂) (h₂ : P.Steps c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Prepend a single transition step to a multi-step run. -/
lemma Step.head {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Step c₁ c₂) (h₂ : P.Steps c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.head h₁ h₂

/-- Append a single transition step to a multi-step run. -/
lemma Steps.tail {P : PushdownAutomaton α Q Γ} {c₁ c₂ c₃ : Q × List α × List Γ}
    (h₁ : P.Steps c₁ c₂) (h₂ : P.Step c₂ c₃) : P.Steps c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Any multi-step run starting with an empty stack must have zero steps. -/
lemma Steps.nil_stack_eq {P : PushdownAutomaton α Q Γ} {q : Q} {u : List α}
    {c : Q × List α × List Γ} (h : P.Steps (q, u, []) c) : c = (q, u, []) := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
  · rfl
  · exact (not_step_nil_stack hstep).elim

/-- Appending an unread input suffix `v` preserves any multi-step run. -/
lemma Steps.append_input {P : PushdownAutomaton α Q Γ} {q q' : Q} {u u' v : List α}
    {s s' : List Γ} (h : P.Steps (q, u, s) (q', u', s')) :
    P.Steps (q, u ++ v, s) (q', u' ++ v, s') := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | eps ht => exact (Step.eps ht).head (ih rfl)
    | read ht => exact (Step.read ht).head (ih rfl)

/-- Appending an untouched stack suffix `t` preserves any multi-step run. -/
lemma Steps.append_stack {P : PushdownAutomaton α Q Γ} {q q' : Q} {u u' : List α}
    {s s' t : List Γ} (h : P.Steps (q, u, s) (q', u', s')) :
    P.Steps (q, u, s ++ t) (q', u', s' ++ t) := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | @eps _ q'' _ g γ s₀ ht =>
      have hs : P.Step (q, u, g :: (s₀ ++ t)) (q'', u, (γ ++ s₀) ++ t) := by
        simpa [List.append_assoc] using Step.eps (s := s₀ ++ t) ht
      exact hs.head (ih rfl)
    | @read _ q'' a u₀ g γ s₀ ht =>
      have hs : P.Step (q, a :: u₀, g :: (s₀ ++ t)) (q'', u₀, (γ ++ s₀) ++ t) := by
        simpa [List.append_assoc] using Step.read (s := s₀ ++ t) ht
      exact hs.head (ih rfl)

private inductive StepsN (P : PushdownAutomaton α Q Γ) :
    ℕ → (Q × List α × List Γ) → (Q × List α × List Γ) → Prop
  | zero (c) : StepsN P 0 c c
  | succ {n c₁ c₂ c₃} (h₁ : P.Step c₁ c₂) (h₂ : StepsN P n c₂ c₃) : StepsN P (n + 1) c₁ c₃

private lemma steps_iff_exists_stepsN {P : PushdownAutomaton α Q Γ}
    {c₁ c₂ : Q × List α × List Γ} : P.Steps c₁ c₂ ↔ ∃ n, StepsN P n c₁ c₂ := by
  constructor
  · intro h; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, StepsN.zero _⟩
    | head hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, StepsN.succ hs hn⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact Steps.refl _
    | succ hs _ ih => exact hs.head ih

private lemma stepsN_exists_split_input {P : PushdownAutomaton α Q Γ} {n : ℕ}
    {p q : Q} {w w' : List α} {s s' : List Γ} (h : StepsN P n (p, w, s) (q, w', s')) :
    ∃ u : List α, w = u ++ w' ∧ StepsN P n (p, u, s) (q, [], s') := by
  generalize hc₁ : (p, w, s) = c₁ at h
  generalize hc₂ : (q, w', s') = c₂ at h
  induction h generalizing p w s with
  | zero => cases hc₁.trans hc₂.symm; exact ⟨[], rfl, StepsN.zero _⟩
  | succ hstep _ ih =>
    subst hc₁
    cases hstep with
    | eps ht =>
      obtain ⟨u, rfl, hu⟩ := ih rfl hc₂
      exact ⟨u, rfl, StepsN.succ (Step.eps ht) hu⟩
    | read ht =>
      obtain ⟨u, rfl, hu⟩ := ih rfl hc₂
      exact ⟨_ :: u, rfl, StepsN.succ (Step.read ht) hu⟩

private lemma stepsN_split_stack_append {P : PushdownAutomaton α Q Γ} {n : ℕ}
    {p q : Q} {w w' : List α} {s₁ s₂ : List Γ} (h : StepsN P n (p, w, s₁ ++ s₂) (q, w', [])) :
    ∃ r : Q, ∃ w₁ : List α, ∃ n₁ n₂ : ℕ, n₁ + n₂ = n ∧
      StepsN P n₁ (p, w, s₁) (r, w₁, []) ∧ StepsN P n₂ (r, w₁, s₂) (q, w', []) := by
  generalize hc₁ : (p, w, s₁ ++ s₂) = c₁ at h
  generalize hc₂ : (q, w', []) = c₂ at h
  induction h generalizing p w s₁ with
  | zero =>
    have heq := hc₁.trans hc₂.symm
    simp only [Prod.mk.injEq, List.append_eq_nil_iff] at heq
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨p, w, 0, 0, rfl, StepsN.zero _, hc₂ ▸ StepsN.zero _⟩
  | succ hstep hrest ih =>
    subst hc₁
    cases s₁ with
    | nil =>
      refine ⟨p, w, 0, _, Nat.zero_add _, StepsN.zero _, ?_⟩
      simpa [← hc₂] using StepsN.succ hstep hrest
    | cons g s₁' =>
      cases hstep with
      | @eps _ q' _ _ γ _ ht =>
        obtain ⟨r, w₁, n₁, n₂, hsum, h₁, h₂⟩ :=
          ih (p := q') (w := w) (s₁ := γ ++ s₁') (by simp [List.append_assoc]) hc₂
        exact ⟨r, w₁, n₁ + 1, n₂, by omega, StepsN.succ (Step.eps ht) h₁, h₂⟩
      | @read _ q' _ w₀ _ γ _ ht =>
        obtain ⟨r, w₁, n₁, n₂, hsum, h₁, h₂⟩ :=
          ih (p := q') (w := w₀) (s₁ := γ ++ s₁') (by simp [List.append_assoc]) hc₂
        exact ⟨r, w₁, n₁ + 1, n₂, by omega, StepsN.succ (Step.read ht) h₁, h₂⟩

/-- Any run `(p, w, s₁ ++ s₂) ⊢* (q, [], [])` splits `w = u ++ v` with `(p, u, s₁) ⊢* (r, [], [])`
and `(r, v, s₂) ⊢* (q, [], [])`. -/
lemma Steps.split_stack_empty {P : PushdownAutomaton α Q Γ} {p q : Q} {w : List α}
    {s₁ s₂ : List Γ} (h : P.Steps (p, w, s₁ ++ s₂) (q, [], [])) :
    ∃ r : Q, ∃ u v : List α, w = u ++ v ∧
      P.Steps (p, u, s₁) (r, [], []) ∧ P.Steps (r, v, s₂) (q, [], []) := by
  obtain ⟨n, hn⟩ := steps_iff_exists_stepsN.mp h
  obtain ⟨r, w₁, n₁, n₂, _, h₁, h₂⟩ := stepsN_split_stack_append hn
  obtain ⟨u, rfl, hu⟩ := stepsN_exists_split_input h₁
  exact ⟨r, u, w₁, rfl, steps_iff_exists_stepsN.mpr ⟨n₁, hu⟩,
    steps_iff_exists_stepsN.mpr ⟨n₂, h₂⟩⟩

private lemma steps_map {P : PushdownAutomaton α Q Γ} {P' : PushdownAutomaton α Q' Γ'}
    (fQ : Q → Q') (fΓ : Γ → Γ')
    (hf : ∀ q a g q' γ, (q', γ) ∈ P.step q a g → (fQ q', γ.map fΓ) ∈ P'.step (fQ q) a (fΓ g))
    {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ} (h : P.Steps (q₁, u, s) (q₂, u', s')) :
    P'.Steps (fQ q₁, u, s.map fΓ) (fQ q₂, u', s'.map fΓ) := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (q₁, u, s) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ u s with
  | refl => cases hc₁; exact Steps.refl _
  | head hstep _ ih =>
    subst hc₁
    cases hstep with
    | @eps _ q' _ g γ s₀ ht =>
      have hs : P'.Step (fQ q₁, u, fΓ g :: s₀.map fΓ) (fQ q', u, (γ ++ s₀).map fΓ) := by
        simpa [List.map_append] using Step.eps (P := P') (s := s₀.map fΓ) (hf _ _ _ _ _ ht)
      exact hs.head (ih rfl)
    | @read _ q' a u₀ g γ s₀ ht =>
      have hs : P'.Step (fQ q₁, a :: u₀, fΓ g :: s₀.map fΓ) (fQ q', u₀, (γ ++ s₀).map fΓ) := by
        simpa [List.map_append] using Step.read (P := P') (s := s₀.map fΓ) (hf _ _ _ _ _ ht)
      exact hs.head (ih rfl)

private lemma steps_of_map {P : PushdownAutomaton α Q Γ} {P' : PushdownAutomaton α Q' Γ'}
    (fQ : Q → Q') (fΓ : Γ → Γ')
    (hf : ∀ q a g p, p ∈ P'.step (fQ q) a (fΓ g) →
      ∃ q' γ, (q', γ) ∈ P.step q a g ∧ p = (fQ q', γ.map fΓ))
    {q₁ : Q} {u u' : List α} {s : List Γ} {qf : Q'} {sf : List Γ'}
    (h : P'.Steps (fQ q₁, u, s.map fΓ) (qf, u', sf)) :
    ∃ q₂ : Q, ∃ s' : List Γ, qf = fQ q₂ ∧ sf = s'.map fΓ ∧ P.Steps (q₁, u, s) (q₂, u', s') := by
  change Relation.ReflTransGen _ _ _ at h
  generalize hc₁ : (fQ q₁, u, s.map fΓ) = c₁ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ u s with
  | refl => cases hc₁; exact ⟨q₁, s, rfl, rfl, Steps.refl _⟩
  | head hstep _ ih =>
    subst hc₁
    cases s with
    | nil => exact (not_step_nil_stack hstep).elim
    | cons g s₀ =>
      cases hstep with
      | eps ht =>
        obtain ⟨q', γ, hmem, hpair⟩ := hf _ _ _ _ ht
        simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
        obtain ⟨q₂, s', hqf, hsf, hst⟩ := ih (q₁ := q') (u := u) (s := γ ++ s₀) (by
          simp [List.map_append])
        exact ⟨q₂, s', hqf, hsf, (Step.eps hmem).head hst⟩
      | @read _ _ a u₀ _ _ _ ht =>
        obtain ⟨q', γ, hmem, hpair⟩ := hf _ _ _ _ ht
        simp only [Prod.mk.injEq] at hpair; rcases hpair with ⟨rfl, rfl⟩
        obtain ⟨q₂, s', hqf, hsf, hst⟩ := ih (q₁ := q') (u := u₀) (s := γ ++ s₀) (by
          simp [List.map_append])
        exact ⟨q₂, s', hqf, hsf, (Step.read hmem).head hst⟩

/-- The language accepted by `P` by final state. -/
def accepts (P : PushdownAutomaton α Q Γ) : Language α :=
  {w | ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ)}

/-- Definitional unfolding of `PushdownAutomaton.accepts`. -/
theorem accepts_def (P : PushdownAutomaton α Q Γ) :
    P.accepts = {w | ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ)} := by
  rfl

/-- Membership characterization for final-state acceptance. -/
@[simp]
theorem mem_accepts_iff (P : PushdownAutomaton α Q Γ) (w : List α) :
    w ∈ P.accepts ↔ ∃ q ∈ P.accept, ∃ γ, P.Steps (P.start, w, [P.initStack]) (q, [], γ) := by
  rfl

/-- The language accepted by `P` by empty stack. -/
def acceptsEmptyStack (P : PushdownAutomaton α Q Γ) : Language α :=
  {w | ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], [])}

/-- Definitional unfolding of `PushdownAutomaton.acceptsEmptyStack`. -/
theorem acceptsEmptyStack_def (P : PushdownAutomaton α Q Γ) :
    P.acceptsEmptyStack = {w | ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], [])} := by rfl

/-- Membership characterization for empty-stack acceptance. -/
@[simp]
theorem mem_acceptsEmptyStack_iff (P : PushdownAutomaton α Q Γ) (w : List α) :
    w ∈ P.acceptsEmptyStack ↔ ∃ q, P.Steps (P.start, w, [P.initStack]) (q, [], []) := by rfl

/-- Reindex the state type and stack alphabet of a pushdown automaton along equivalences. -/
def reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    PushdownAutomaton α Q' Γ' where
  start := eQ P.start
  initStack := eΓ P.initStack
  accept := eQ '' P.accept
  step q' a g' := (fun p : Q × List Γ ↦ (eQ p.1, p.2.map eΓ)) '' P.step (eQ.symm q') a (eΓ.symm g')

/-- Definitional unfolding of `PushdownAutomaton.reindex`. -/
theorem reindex_def (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    P.reindex eQ eΓ =
      ⟨eQ P.start, eΓ P.initStack, eQ '' P.accept,
        fun q' a g' ↦
          (fun p : Q × List Γ ↦ (eQ p.1, p.2.map eΓ)) '' P.step (eQ.symm q') a (eΓ.symm g')⟩ := by
  rfl

/-- Reindexing states and stack symbols preserves the final-state accepted language. -/
@[simp]
theorem accepts_reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    (P.reindex eQ eΓ).accepts = P.accepts := by
  ext w
  simp only [mem_accepts_iff]
  constructor
  · rintro ⟨qf, ⟨q, hq, rfl⟩, γ', hsteps⟩
    obtain ⟨q₂, s', hq₂, _, hst⟩ := steps_of_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g p hp ↦ by
        rcases hp with ⟨⟨q', γ⟩, hm, rfl⟩
        exact ⟨q', γ, by simpa using hm, rfl⟩) (s := [P.initStack]) hsteps
    have hqq : q = q₂ := eQ.injective hq₂
    subst hqq
    exact ⟨q, hq, s', hst⟩
  · rintro ⟨q, hq, γ, hsteps⟩
    refine ⟨eQ q, ⟨q, hq, rfl⟩, γ.map eΓ, ?_⟩
    exact steps_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g q' γ hm ↦ ⟨(q', γ), by simpa using hm, rfl⟩) hsteps

/-- Reindexing states and stack symbols preserves the empty-stack accepted language. -/
@[simp]
theorem acceptsEmptyStack_reindex (P : PushdownAutomaton α Q Γ) (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') :
    (P.reindex eQ eΓ).acceptsEmptyStack = P.acceptsEmptyStack := by
  ext w
  simp only [mem_acceptsEmptyStack_iff]
  constructor
  · rintro ⟨q', hsteps⟩
    obtain ⟨q₂, s', _, hs', hst⟩ := steps_of_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g p hp ↦ by
        rcases hp with ⟨⟨q', γ⟩, hm, rfl⟩
        exact ⟨q', γ, by simpa using hm, rfl⟩) (s := [P.initStack]) hsteps
    have : s' = [] := by simpa using hs'.symm
    subst this
    exact ⟨q₂, hst⟩
  · rintro ⟨q, hsteps⟩
    refine ⟨eQ q, ?_⟩
    exact steps_map (P := P) (P' := P.reindex eQ eΓ) eQ eΓ
      (fun q a g q' γ hm ↦ ⟨(q', γ), by simpa using hm, rfl⟩) hsteps

/-- Reindexing states and stack symbols preserves finite branching of `step`. -/
lemma finite_step_reindex {P : PushdownAutomaton α Q Γ} (hfin : ∀ q a g, (P.step q a g).Finite)
    (eQ : Q ≃ Q') (eΓ : Γ ≃ Γ') : ∀ q' a g', ((P.reindex eQ eΓ).step q' a g').Finite :=
  fun q' a g' ↦ (hfin (eQ.symm q') a (eΓ.symm g')).image _

end PushdownAutomaton

variable {α : Type u}

/-- A language `L` is PDA-recognizable if it is accepted by final state by a finite-state,
finite-stack-alphabet, finite-transition pushdown automaton. -/
def IsPDARecognizable (L : Language α) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (P : PushdownAutomaton α Q Γ),
    (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L

/-- Definitional unfolding of `Language.IsPDARecognizable`. -/
theorem isPDARecognizable_def (L : Language α) :
    L.IsPDARecognizable =
      (∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L) := by rfl

/-- Universe-polymorphic characterization of PDA-recognizability. -/
theorem isPDARecognizable_iff {L : Language α} :
    L.IsPDARecognizable ↔
      ∃ (Q : Type v) (Γ : Type w) (_ : Fintype Q) (_ : Fintype Γ)
        (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.accepts = L := by
  constructor
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨ULift.{v} Q, ULift.{w} Γ, inferInstance, inferInstance,
      P.reindex Equiv.ulift.symm Equiv.ulift.symm,
      P.finite_step_reindex hfin _ _, P.accepts_reindex _ _⟩
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨Fin (Fintype.card Q), Fin (Fintype.card Γ), inferInstance, inferInstance,
      P.reindex (Fintype.equivFin Q) (Fintype.equivFin Γ),
      P.finite_step_reindex hfin _ _, P.accepts_reindex _ _⟩

/-- The empty language is PDA-recognizable. -/
theorem IsPDARecognizable.zero : (0 : Language α).IsPDARecognizable :=
  ⟨Unit, Unit, inferInstance, inferInstance, ⟨(), (), ∅, fun _ _ _ ↦ ∅⟩,
    fun _ _ _ ↦ Set.finite_empty, by ext w; simp⟩

/-- The universal language `⊤` is PDA-recognizable. -/
theorem IsPDARecognizable.top : (⊤ : Language α).IsPDARecognizable := by
  let P : PushdownAutomaton α Unit Unit :=
    ⟨(), (), Set.univ, fun _ a _ ↦ if a.isSome then {((), [()])} else ∅⟩
  refine ⟨Unit, Unit, inferInstance, inferInstance, P,
    fun _ a _ ↦ by dsimp [P]; split_ifs <;> simp, ?_⟩
  ext w
  constructor
  · intro _; trivial
  · intro _
    refine ⟨(), Set.mem_univ _, [()], ?_⟩
    clear ‹w ∈ ⊤›
    induction w with
    | nil => exact PushdownAutomaton.Steps.refl _
    | cons c cs ih =>
      have hs : P.Step ((), c :: cs, [()]) ((), cs, [()]) :=
        PushdownAutomaton.Step.read (P := P) (q := ()) (q' := ()) (a := c) (g := ()) (γ := [()])
          (by simp [P])
      exact hs.head ih

/-- PDA-recognizable languages are closed under finite union (`L₁ + L₂`). -/
theorem IsPDARecognizable.union {L₁ L₂ : Language α}
    (h₁ : L₁.IsPDARecognizable) (h₂ : L₂.IsPDARecognizable) :
    (L₁ + L₂).IsPDARecognizable := by
  rcases h₁ with ⟨Q₁, Γ₁, _, _, P₁, hfin₁, rfl⟩
  rcases h₂ with ⟨Q₂, Γ₂, _, _, P₂, hfin₂, rfl⟩
  let fQ₁ : Q₁ → Option (Q₁ ⊕ Q₂) := fun q ↦ some (.inl q)
  let fQ₂ : Q₂ → Option (Q₁ ⊕ Q₂) := fun q ↦ some (.inr q)
  let fΓ₁ : Γ₁ → Option (Γ₁ ⊕ Γ₂) := fun g ↦ some (.inl g)
  let fΓ₂ : Γ₂ → Option (Γ₁ ⊕ Γ₂) := fun g ↦ some (.inr g)
  let P : PushdownAutomaton α (Option (Q₁ ⊕ Q₂)) (Option (Γ₁ ⊕ Γ₂)) :=
    { start := none, initStack := none
      accept := (fQ₁ '' P₁.accept) ∪ (fQ₂ '' P₂.accept)
      step := fun q a g ↦ match q, a, g with
        | none, none, none =>
            {(fQ₁ P₁.start, [fΓ₁ P₁.initStack]), (fQ₂ P₂.start, [fΓ₂ P₂.initStack])}
        | some (.inl q₁), a, some (.inl g₁) =>
            (fun p : Q₁ × List Γ₁ ↦ (fQ₁ p.1, p.2.map fΓ₁)) '' P₁.step q₁ a g₁
        | some (.inr q₂), a, some (.inr g₂) =>
            (fun p : Q₂ × List Γ₂ ↦ (fQ₂ p.1, p.2.map fΓ₂)) '' P₂.step q₂ a g₂
        | _, _, _ => ∅ }
  have hfin : ∀ q a g, (P.step q a g).Finite := by
    rintro (_ | q₁ | q₂) (_ | a) (_ | g₁ | g₂)
    · exact (Set.finite_singleton _).insert _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₁ q₁ none g₁).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₁ q₁ (some a) g₁).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₂ q₂ none g₂).image _
    · exact Set.finite_empty
    · exact Set.finite_empty
    · exact (hfin₂ q₂ (some a) g₂).image _
  refine ⟨_, _, inferInstance, inferInstance, P, hfin, ?_⟩
  ext w
  simp only [PushdownAutomaton.mem_accepts_iff, Language.mem_add]
  constructor
  · rintro ⟨qf, hqf, γf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, _, _⟩
      rcases hqf with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [fQ₁, fQ₂] at h
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨q₁', γ₁, rfl, _, hst⟩ :=
            PushdownAutomaton.steps_of_map (P := P₁) (P' := P) fQ₁ fΓ₁
              (fun q a g p ⟨⟨q', γ⟩, hm, hp⟩ ↦ ⟨q', γ, hm, hp.symm⟩) (s := [P₁.initStack]) hrest
          rcases hqf with ⟨q₁, hq₁, h⟩ | ⟨_, _, h⟩
          · simp only [fQ₁, Option.some.injEq, Sum.inl.injEq] at h; subst h
            exact Or.inl ⟨q₁, hq₁, γ₁, hst⟩
          · simp [fQ₁, fQ₂] at h
        · obtain ⟨q₂', γ₂, rfl, _, hst⟩ :=
            PushdownAutomaton.steps_of_map (P := P₂) (P' := P) fQ₂ fΓ₂
              (fun q a g p ⟨⟨q', γ⟩, hm, hp⟩ ↦ ⟨q', γ, hm, hp.symm⟩) (s := [P₂.initStack]) hrest
          rcases hqf with ⟨_, _, h⟩ | ⟨q₂, hq₂, h⟩
          · simp [fQ₁, fQ₂] at h
          · simp only [fQ₂, Option.some.injEq, Sum.inr.injEq] at h; subst h
            exact Or.inr ⟨q₂, hq₂, γ₂, hst⟩
  · rintro (⟨q₁, hq₁, γ₁, hst⟩ | ⟨q₂, hq₂, γ₂, hst⟩)
    · refine ⟨fQ₁ q₁, Or.inl ⟨q₁, hq₁, rfl⟩, γ₁.map fΓ₁, ?_⟩
      have h0 : P.Step (none, w, [none]) (fQ₁ P₁.start, w, [fΓ₁ P₁.initStack]) :=
        PushdownAutomaton.Step.eps (P := P) (q := none) (q' := fQ₁ P₁.start) (g := none)
          (γ := [fΓ₁ P₁.initStack]) (by simp [P])
      have h1 : P.Steps (fQ₁ P₁.start, w, [fΓ₁ P₁.initStack]) (fQ₁ q₁, [], γ₁.map fΓ₁) :=
        PushdownAutomaton.steps_map (P := P₁) (P' := P) fQ₁ fΓ₁
          (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) hst
      exact h0.head h1
    · refine ⟨fQ₂ q₂, Or.inr ⟨q₂, hq₂, rfl⟩, γ₂.map fΓ₂, ?_⟩
      have h0 : P.Step (none, w, [none]) (fQ₂ P₂.start, w, [fΓ₂ P₂.initStack]) :=
        PushdownAutomaton.Step.eps (P := P) (q := none) (q' := fQ₂ P₂.start) (g := none)
          (γ := [fΓ₂ P₂.initStack]) (by simp [P])
      have h1 : P.Steps (fQ₂ P₂.start, w, [fΓ₂ P₂.initStack]) (fQ₂ q₂, [], γ₂.map fΓ₂) :=
        PushdownAutomaton.steps_map (P := P₂) (P' := P) fQ₂ fΓ₂
          (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) hst
      exact h0.head h1

/-- PDA-recognizable languages are closed under finite indexed unions over any `Finset`. -/
theorem IsPDARecognizable.biUnion_finset {ι : Type*} (s : Finset ι) {L : ι → Language α}
    (hL : ∀ i ∈ s, (L i).IsPDARecognizable) :
    Language.IsPDARecognizable (⋃ i ∈ s, (L i : Set (List α))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hempty :
        (⋃ i ∈ (∅ : Finset ι), (L i : Set (List α))) = ((0 : Language α) : Set (List α)) := by
      ext w
      constructor
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨_, hi, _⟩
        exact absurd hi (Finset.notMem_empty _)
      · intro hw
        exact absurd hw (Set.notMem_empty w)
    rw [hempty]
    exact IsPDARecognizable.zero
  | @insert a s _ ih =>
    let rest : Language α := ⋃ i ∈ s, (L i : Set (List α))
    have heq :
        (⋃ i ∈ insert a s, (L i : Set (List α))) = ((L a + rest : Language α) : Set (List α)) := by
      ext w
      change (w ∈ ⋃ i ∈ insert a s, (L i : Set (List α))) ↔ w ∈ L a ∨ w ∈ rest
      constructor
      · intro hw
        rcases Set.mem_iUnion₂.mp hw with ⟨i, hi, hwi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hwi
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, his, hwi⟩)
      · rintro (hw | hw)
        · exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, hw⟩
        · rcases Set.mem_iUnion₂.mp hw with ⟨i, his, hwi⟩
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem his, hwi⟩
    rw [heq]
    exact (hL a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))

end Language

/-! ### Part 2: Final-State vs Empty-Stack Acceptance and Context-Free Grammars -/

section Equivalence

open Language

variable {α : Type u}

private def toEmptyStackPDA {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    PushdownAutomaton α (Bool ⊕ Q) (Option Γ) where
  start := .inl false
  initStack := none
  accept := ∅
  step q a g := match q, a, g with
    | .inl false, none, none => {(.inr P.start, [some P.initStack, none])}
    | .inr q, none, some g =>
        ((fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q none g) ∪
          {p | q ∈ P.accept ∧ p = (.inl true, [])}
    | .inr q, some c, some g =>
        (fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q (some c) g
    | .inr q, none, none => {p | q ∈ P.accept ∧ p = (.inl true, [])}
    | .inl true, none, _ => {(.inl true, [])}
    | _, _, _ => ∅

private lemma toEmptyStackPDA_finite {Q Γ : Type*} {P : PushdownAutomaton α Q Γ}
    (hfin : ∀ q a g, (P.step q a g).Finite) :
    ∀ q a g, ((toEmptyStackPDA P).step q a g).Finite := by
  rintro (b | q) (_ | c) (_ | g)
  · cases b <;> exact Set.finite_singleton _
  · cases b
    · exact Set.finite_empty
    · exact Set.finite_singleton _
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · exact (Set.finite_singleton ((Sum.inl true : Bool ⊕ Q), ([] : List (Option Γ)))).subset
      fun _ hp ↦ hp.2
  · exact ((hfin q none g).image _).union
      ((Set.finite_singleton ((Sum.inl true : Bool ⊕ Q), ([] : List (Option Γ)))).subset
        fun _ hp ↦ hp.2)
  · exact Set.finite_empty
  · exact (hfin q (some c) g).image _

private lemma toEmptyStackPDA_acceptsEmptyStack {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    (toEmptyStackPDA P).acceptsEmptyStack = P.accepts := by
  let E := toEmptyStackPDA P
  have hsim : ∀ {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ},
      P.Steps (q₁, u, s) (q₂, u', s') →
      E.Steps (.inr q₁, u, s.map some ++ [none]) (.inr q₂, u', s'.map some ++ [none]) :=
    fun h ↦ (PushdownAutomaton.steps_map (P := P) (P' := E) Sum.inr some (fun q a g q' γ hm ↦ by
      cases a
      · exact Or.inl ⟨(q', γ), hm, rfl⟩
      · exact ⟨(q', γ), hm, rfl⟩) h).append_stack
  have hdrain : ∀ t : List (Option Γ), E.Steps (.inl true, [], t) (.inl true, [], []) := by
    intro t
    induction t with
    | nil => exact PushdownAutomaton.Steps.refl _
    | cons x xs ih =>
      have hx : E.Step (.inl true, [], x :: xs) (.inl true, [], xs) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inl true) (g := x) (γ := [])
          (by simp [E, toEmptyStackPDA])
      exact hx.head ih
  have hdrain_nil : ∀ {w : List α} {t : List (Option Γ)} {qf : Bool ⊕ Q},
      E.Steps (.inl true, w, t) (qf, [], []) → w = [] := by
    intro w t qf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inl true, w, t) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing w t with
    | refl => cases hc₁; rfl
    | head hstep _ ih =>
      subst hc₁
      cases hstep with
      | eps ht =>
        simp only [E, toEmptyStackPDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩; exact ih rfl
      | read ht => exact (Set.notMem_empty _ ht).elim
  have hrev : ∀ {q₁ : Q} {w : List α} {s : List Γ} {qf : Bool ⊕ Q},
      E.Steps (.inr q₁, w, s.map some ++ [none]) (qf, [], []) →
      ∃ q₂ ∈ P.accept, ∃ γ : List Γ, P.Steps (q₁, w, s) (q₂, [], γ) := by
    intro q₁ w s qf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inr q₁, w, s.map some ++ [none]) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ w s with
    | refl => simp at hc₁
    | head hstep hrest ih =>
      subst hc₁
      cases s with
      | nil =>
        cases hstep with
        | read ht => exact (Set.notMem_empty _ ht).elim
        | eps ht =>
          rcases ht with ⟨hacc, hp⟩; simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          have hw := hdrain_nil hrest; subst hw
          exact ⟨q₁, hacc, [], PushdownAutomaton.Steps.refl _⟩
      | cons g s' =>
        cases hstep with
        | eps ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩ | ⟨hq₁, hp⟩
          · simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
            obtain ⟨q₂, hq₂, γ₂, hst⟩ :=
              ih (q₁ := q') (w := w) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
            exact ⟨q₂, hq₂, γ₂, (PushdownAutomaton.Step.eps hmem).head hst⟩
          · simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
            have hw := hdrain_nil hrest; subst hw
            exact ⟨q₁, hq₁, g :: s', PushdownAutomaton.Steps.refl _⟩
        | @read _ _ _ w₀ _ _ _ ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hq₂, γ₂, hst⟩ :=
            ih (q₁ := q') (w := w₀) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, hq₂, γ₂, (PushdownAutomaton.Step.read hmem).head hst⟩
  ext w
  simp only [PushdownAutomaton.mem_acceptsEmptyStack_iff, PushdownAutomaton.mem_accepts_iff]
  constructor
  · rintro ⟨qf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp at heq
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [toEmptyStackPDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact hrev (s := [P.initStack]) hrest
  · rintro ⟨q, hq, γ, hst⟩
    refine ⟨.inl true, ?_⟩
    have h0 : E.Step (.inl false, w, [none]) (.inr P.start, w, [some P.initStack, none]) :=
      PushdownAutomaton.Step.eps (P := E) (q := .inl false) (q' := .inr P.start) (g := none)
        (γ := [some P.initStack, none]) (by simp [E, toEmptyStackPDA])
    have h1 := hsim hst
    cases γ with
    | nil =>
      have h2 : E.Step (.inr q, [], [none]) (.inl true, [], []) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inr q) (q' := .inl true) (g := none) (γ := [])
          ⟨hq, rfl⟩
      exact h0.head (h1.tail h2)
    | cons g γ' =>
      have h2 : E.Step (.inr q, [], some g :: (γ'.map some ++ [none]))
          (.inl true, [], γ'.map some ++ [none]) :=
        PushdownAutomaton.Step.eps (P := E) (q := .inr q) (q' := .inl true) (g := some g)
          (γ := []) (Or.inr ⟨hq, rfl⟩)
      exact h0.head (h1.trans (h2.head (hdrain _)))

private def toFinalStatePDA {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    PushdownAutomaton α (Bool ⊕ Q) (Option Γ) where
  start := .inl false
  initStack := none
  accept := {.inl true}
  step q a g := match q, a, g with
    | .inl false, none, none => {(.inr P.start, [some P.initStack, none])}
    | .inr q, a, some g => (fun p : Q × List Γ ↦ (.inr p.1, p.2.map some)) '' P.step q a g
    | .inr _, none, none => {(.inl true, [])}
    | _, _, _ => ∅

private lemma toFinalStatePDA_finite {Q Γ : Type*} {P : PushdownAutomaton α Q Γ}
    (hfin : ∀ q a g, (P.step q a g).Finite) :
    ∀ q a g, ((toFinalStatePDA P).step q a g).Finite := by
  rintro (b | q) (_ | c) (_ | g)
  · cases b
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · cases b <;> exact Set.finite_empty
  · exact Set.finite_singleton _
  · exact (hfin q none g).image _
  · exact Set.finite_empty
  · exact (hfin q (some c) g).image _

private lemma toFinalStatePDA_accepts {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    (toFinalStatePDA P).accepts = P.acceptsEmptyStack := by
  let F := toFinalStatePDA P
  have hsim : ∀ {q₁ q₂ : Q} {u u' : List α} {s s' : List Γ},
      P.Steps (q₁, u, s) (q₂, u', s') →
      F.Steps (.inr q₁, u, s.map some ++ [none]) (.inr q₂, u', s'.map some ++ [none]) :=
    fun h ↦ (PushdownAutomaton.steps_map (P := P) (P' := F) Sum.inr some
      (fun _ _ _ q' γ hm ↦ ⟨(q', γ), hm, rfl⟩) h).append_stack
  have hrev : ∀ {q₁ : Q} {w : List α} {s : List Γ} {γf : List (Option Γ)},
      F.Steps (.inr q₁, w, s.map some ++ [none]) (.inl true, [], γf) →
      ∃ q₂ : Q, P.Steps (q₁, w, s) (q₂, [], []) := by
    intro q₁ w s γf h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : (Sum.inr q₁, w, s.map some ++ [none]) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing q₁ w s with
    | refl => simp at hc₁
    | head hstep hrest ih =>
      subst hc₁
      cases s with
      | nil =>
        cases hstep with
        | read ht => exact (Set.notMem_empty _ ht).elim
        | eps ht =>
          simp only [F, toFinalStatePDA, Set.mem_singleton_iff, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          have heq := PushdownAutomaton.Steps.nil_stack_eq hrest
          simp only [Prod.mk.injEq] at heq; rcases heq with ⟨_, hw, _⟩; subst hw
          exact ⟨q₁, PushdownAutomaton.Steps.refl _⟩
      | cons g s' =>
        cases hstep with
        | eps ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hst⟩ :=
            ih (q₁ := q') (w := w) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, (PushdownAutomaton.Step.eps hmem).head hst⟩
        | @read _ _ _ w₀ _ _ _ ht =>
          rcases ht with ⟨⟨q', γ⟩, hmem, hp⟩
          simp only [Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl⟩
          obtain ⟨q₂, hst⟩ :=
            ih (q₁ := q') (w := w₀) (s := γ ++ s') (by simp [List.map_append, List.append_assoc])
          exact ⟨q₂, (PushdownAutomaton.Step.read hmem).head hst⟩
  ext w
  simp only [PushdownAutomaton.mem_accepts_iff, PushdownAutomaton.mem_acceptsEmptyStack_iff,
    toFinalStatePDA, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨γf, hsteps⟩
    rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨_, hstep, hrest⟩
    · simp at heq
    · cases hstep with
      | read ht => exact (Set.notMem_empty _ ht).elim
      | eps ht =>
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact hrev (s := [P.initStack]) hrest
  · rintro ⟨q, hst⟩
    refine ⟨[], ?_⟩
    have h0 : F.Step (.inl false, w, [none]) (.inr P.start, w, [some P.initStack, none]) :=
      PushdownAutomaton.Step.eps (P := F) (q := .inl false) (q' := .inr P.start) (g := none)
        (γ := [some P.initStack, none]) (by simp [F, toFinalStatePDA])
    have h2 : F.Step (.inr q, [], [none]) (.inl true, [], []) :=
      PushdownAutomaton.Step.eps (P := F) (q := .inr q) (g := none) (γ := [])
        (by simp [F, toFinalStatePDA])
    exact h0.head ((hsim hst).tail h2)

/-- Acceptance by final state and acceptance by empty stack define the same class of languages
for finite-transition pushdown automata. -/
theorem Language.isPDARecognizable_iff_acceptsEmptyStack (L : Language α) :
    L.IsPDARecognizable ↔
      ∃ (Q : Type v) (Γ : Type w) (_ : Fintype Q) (_ : Fintype Γ)
        (P : PushdownAutomaton α Q Γ),
        (∀ q a g, (P.step q a g).Finite) ∧ P.acceptsEmptyStack = L := by
  constructor
  · intro h
    rw [Language.isPDARecognizable_iff.{u, v, w}] at h
    rcases h with ⟨Q, Γ, _, _, P, hfin, rfl⟩
    exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toEmptyStackPDA P,
      toEmptyStackPDA_finite hfin, toEmptyStackPDA_acceptsEmptyStack P⟩
  · rintro ⟨Q, Γ, _, _, P, hfin, rfl⟩
    rw [Language.isPDARecognizable_iff.{u, v, w}]
    exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toFinalStatePDA P,
      toFinalStatePDA_finite hfin, toFinalStatePDA_accepts P⟩

private lemma isPDARecognizable_of_acceptsEmptyStack {Q : Type v} {Γ : Type w}
    [Finite Q] [Finite Γ] (P : PushdownAutomaton α Q Γ)
    (hfin : ∀ q a g, (P.step q a g).Finite) : P.acceptsEmptyStack.IsPDARecognizable := by
  have hQ : Fintype Q := Fintype.ofFinite Q
  have hΓ : Fintype Γ := Fintype.ofFinite Γ
  rw [Language.isPDARecognizable_iff.{u, v, w}]
  exact ⟨Bool ⊕ Q, Option Γ, inferInstance, inferInstance, toFinalStatePDA P,
    toFinalStatePDA_finite hfin, toFinalStatePDA_accepts P⟩

/-- Every context-free language is PDA-recognizable (for any alphabet `α`, finite or infinite). -/
theorem Language.IsContextFree.isPDARecognizable {L : Language α} (hL : L.IsContextFree) :
    L.IsPDARecognizable := by
  classical
  rcases hL with ⟨g, rfl⟩
  -- Step 1: Restrict the stack alphabet to symbols appearing in `g` and construct the 1-state PDA.
  let S : Finset (Symbol α g.NT) :=
    insert (.nonterminal g.initial)
      (g.rules.biUnion fun r ↦ insert (.nonterminal r.input) r.output.toFinset)
  let Γ := {x : Symbol α g.NT // x ∈ S}
  have hinit : Symbol.nonterminal g.initial ∈ S := Finset.mem_insert_self _ _
  have hout : ∀ r ∈ g.rules, ∀ x ∈ r.output, x ∈ S := fun r hr x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)⟩)
  let liftRule (r : {r // r ∈ g.rules}) : List Γ :=
    r.1.output.attach.map fun x ↦ ⟨x.1, hout r.1 r.2 x.1 x.2⟩
  have hliftRule : ∀ r : {r // r ∈ g.rules}, (liftRule r).map Subtype.val = r.1.output := by
    intro r; simp [liftRule, List.map_map, Function.comp_def]
  let P : PushdownAutomaton α Unit Γ :=
    { start := (), initStack := ⟨.nonterminal g.initial, hinit⟩, accept := ∅
      step := fun _ a x ↦ match a, x.1 with
        | none, .nonterminal A =>
            (fun r : {r // r ∈ g.rules} ↦ ((), liftRule r)) '' {r | r.1.input = A}
        | some c, .terminal b => if c = b then {((), [])} else ∅
        | _, _ => ∅ }
  have hfin : ∀ q a x, (P.step q a x).Finite := by
    rintro _ (_ | c) ⟨(_ | A), _⟩
    · exact Set.finite_empty
    · exact (Set.toFinite _).image _
    · dsimp [P]; split_ifs <;> simp
    · exact Set.finite_empty
  -- Step 2: Soundness (`P.acceptsEmptyStack ≤ g.language`) by induction on the run.
  have hrev : ∀ {w : List α} {γ : List Γ},
      P.Steps ((), w, γ) ((), [], []) → g.Derives (γ.map Subtype.val) (w.map Symbol.terminal) := by
    intro w γ h; change Relation.ReflTransGen _ _ _ at h
    generalize hc₁ : ((), w, γ) = c₁ at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing w γ with
    | refl => cases hc₁; exact ContextFreeGrammar.Derives.refl _
    | head hstep _ ih =>
      subst hc₁
      cases γ with
      | nil => exact (PushdownAutomaton.not_step_nil_stack hstep).elim
      | cons x γ' =>
        cases hstep with
        | eps ht =>
          rcases x with ⟨(_ | A), _⟩
          · exact (Set.notMem_empty _ ht).elim
          · rcases ht with ⟨r, hrA, hp⟩; simp only [Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩
            have hprod : g.Produces (.nonterminal A :: γ'.map Subtype.val)
                (r.1.output ++ γ'.map Subtype.val) :=
              ⟨r.1, r.2, hrA ▸ ContextFreeRule.Rewrites.head _⟩
            have hrest := ih rfl; rw [List.map_append, hliftRule] at hrest
            exact hprod.trans_derives hrest
        | @read _ _ c w₀ _ _ _ ht =>
          rcases x with ⟨(b | _), _⟩
          · dsimp [P] at ht
            split_ifs at ht with hcb
            · subst hcb; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
              rcases ht with ⟨_, rfl⟩
              simpa using (ih rfl).append_left [Symbol.terminal c]
            · exact (Set.notMem_empty _ ht).elim
          · exact (Set.notMem_empty _ ht).elim
  -- Step 3: Completeness (`g.language ≤ P.acceptsEmptyStack`) by induction on the derivation.
  have hfwd_term : ∀ (w : List α) (γ : List Γ),
      γ.map Subtype.val = w.map Symbol.terminal → P.Steps ((), w, γ) ((), [], []) := by
    intro w
    induction w with
    | nil => rintro (_ | _) h <;> [exact PushdownAutomaton.Steps.refl _; simp at h]
    | cons a w' ih =>
      rintro (_ | ⟨⟨sx, hsx⟩, γ'⟩) h; · simp at h
      simp only [List.map_cons, List.cons.injEq] at h
      rcases h with ⟨rfl, h₂⟩
      have hs : P.Step ((), a :: w', ⟨.terminal a, hsx⟩ :: γ') ((), w', γ') := by
        simpa using PushdownAutomaton.Step.read (P := P) (γ := []) (by simp [P])
      exact hs.head (ih γ' h₂)
  have hfwd_prod : ∀ {u v : List (Symbol α g.NT)}, g.Produces u v →
      ∀ {γu γv : List Γ} {w : List α}, γu.map Subtype.val = u → γv.map Subtype.val = v →
        P.Steps ((), w, γv) ((), [], []) → P.Steps ((), w, γu) ((), [], []) := by
    intro u v ⟨r, hr, hrw⟩ γu γv w hγu hγv hsteps
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hsplit : ∀ {l : List Γ} {a b : List (Symbol α g.NT)}, l.map Subtype.val = a ++ b →
        ∃ la lb : List Γ, l = la ++ lb ∧ la.map Subtype.val = a ∧ lb.map Subtype.val = b := by
      intro l a b hab
      refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
      · rw [List.map_take, hab, List.take_left]
      · rw [List.map_drop, hab, List.drop_left]
    obtain ⟨γp, γmq, rfl, hγp, hγmq⟩ := hsplit (by simpa [List.append_assoc] using hγu)
    cases γmq with
    | nil => simp at hγmq
    | cons xA γq =>
      rcases xA with ⟨sx, hsx⟩
      simp only [List.map_cons, List.cons.injEq] at hγmq
      rcases hγmq with ⟨rfl, hγq⟩
      have hγv_eq : γv = γp ++ liftRule ⟨r, hr⟩ ++ γq := by
        apply List.map_injective_iff.mpr Subtype.val_injective
        simp [hγv, hγp, hγq, hliftRule]
      rw [hγv_eq, List.append_assoc] at hsteps
      obtain ⟨uState, w₁, w₂, rfl, h₁, h₂⟩ := hsteps.split_stack_empty
      cases uState
      have hstep : P.Step ((), w₂, ⟨.nonterminal r.input, hsx⟩ :: γq)
          ((), w₂, liftRule ⟨r, hr⟩ ++ γq) :=
        PushdownAutomaton.Step.eps (P := P) ⟨⟨r, hr⟩, rfl, rfl⟩
      have h₁' : P.Steps ((), w₁ ++ w₂, γp ++ ⟨.nonterminal r.input, hsx⟩ :: γq)
          ((), w₂, ⟨.nonterminal r.input, hsx⟩ :: γq) := by
        simpa using (h₁.append_input (v := w₂)).append_stack
          (t := ⟨.nonterminal r.input, hsx⟩ :: γq)
      exact h₁'.trans (hstep.head h₂)
  have hfwd : ∀ {u v : List (Symbol α g.NT)}, g.Derives u v →
      ∀ (w : List α), v = w.map Symbol.terminal → ∀ (hu : ∀ x ∈ u, x ∈ S),
        P.Steps ((), w, u.attach.map fun x ↦ ⟨x.1, hu x.1 x.2⟩) ((), [], []) := by
    intro u v h w hv hu; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact hfwd_term w _ (by rw [← hv]; simp [List.map_map, Function.comp_def])
    | head hprod _ ih =>
      rename_i u₁ u₂ _
      have hu₂ : ∀ x ∈ u₂, x ∈ S := by
        rcases hprod with ⟨r, hr, hrw⟩; obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        intro x hx; simp only [List.mem_append] at hx
        rcases hx with (hp | ho) | hq
        · exact hu x (by simp [hp])
        · exact hout r hr x ho
        · exact hu x (by simp [hq])
      exact hfwd_prod hprod (by simp [List.map_map, Function.comp_def])
        (by simp [List.map_map, Function.comp_def]) (ih hu₂)
  -- Step 4: Conclude PDA-recognizability by converting empty-stack acceptance to final-state.
  have heq : P.acceptsEmptyStack = g.language := by
    ext w
    simp only [PushdownAutomaton.mem_acceptsEmptyStack_iff, ContextFreeGrammar.mem_language_iff]
    constructor
    · rintro ⟨_, hst⟩; simpa using hrev hst
    · intro hder
      refine ⟨(), ?_⟩
      simpa [P] using hfwd hder w rfl (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact hinit)
  rw [← heq]
  exact isPDARecognizable_of_acceptsEmptyStack P hfin

private def lastState {Q Γ : Type*} (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) : Q :=
  if h : 0 < γ.length then f ⟨γ.length - 1, by omega⟩ else q₀

private def tripleNTList {Q Γ : Type*} (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) :
    List (Symbol α (Option (Q × Γ × Q))) :=
  List.ofFn fun i : Fin γ.length ↦
    .nonterminal (some (if i.1 = 0 then q₀ else f ⟨i.1 - 1, by omega⟩, γ[i], f i))

private lemma lastState_cons {Q Γ : Type*} (q₀ : Q) (B : Γ) (γ : List Γ)
    (f : Fin (B :: γ).length → Q) :
    lastState q₀ (B :: γ) f = lastState (f ⟨0, by simp⟩) γ (fun i ↦ f i.succ) := by
  cases γ with
  | nil => simp [lastState]
  | cons B' γ' => simp [lastState, Fin.succ]

private lemma tripleNTList_cons {Q Γ : Type*} (q₀ : Q) (B : Γ) (γ : List Γ)
    (f : Fin (B :: γ).length → Q) :
    tripleNTList (α := α) q₀ (B :: γ) f =
      .nonterminal (some (q₀, B, f ⟨0, by simp⟩)) ::
        tripleNTList (f ⟨0, by simp⟩) γ (fun i ↦ f i.succ) := by
  simp only [tripleNTList, List.length_cons, List.ofFn_succ, Fin.val_zero, ↓reduceIte,
    List.cons.injEq]
  refine ⟨rfl, ?_⟩
  congr 1; funext i
  by_cases hi : i.1 = 0
  · simp [hi, Fin.succ]
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi,
      Nat.add_sub_cancel, Symbol.nonterminal.injEq, Option.some.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, List.getElem_cons_succ _ _ _ _⟩
    congr 1; ext; simp; omega

private def chainSteps {Q Γ : Type*} (P : PushdownAutomaton α Q Γ) :
    List (Symbol α (Option (Q × Γ × Q))) → List α → Prop
  | [], w => w = []
  | .terminal a :: s, w => ∃ w', w = a :: w' ∧ chainSteps P s w'
  | .nonterminal (some (p, A, q)) :: s, w =>
      ∃ u v, w = u ++ v ∧ P.Steps (p, u, [A]) (q, [], []) ∧ chainSteps P s v
  | .nonterminal none :: s, w =>
      ∃ u v, w = u ++ v ∧ u ∈ P.acceptsEmptyStack ∧ chainSteps P s v

private lemma chainSteps_append_iff {Q Γ : Type*} (P : PushdownAutomaton α Q Γ)
    {s₁ s₂ : List (Symbol α (Option (Q × Γ × Q)))} {w : List α} :
    chainSteps P (s₁ ++ s₂) w ↔ ∃ u v, w = u ++ v ∧ chainSteps P s₁ u ∧ chainSteps P s₂ v := by
  have hcons_split (R S₂ S₃ : List α → Prop) (w : List α) :
      (∃ u₁ v₁, w = u₁ ++ v₁ ∧ R u₁ ∧ ∃ u₂ v₂, v₁ = u₂ ++ v₂ ∧ S₂ u₂ ∧ S₃ v₂) ↔
        ∃ u v, w = u ++ v ∧ (∃ u₁ v₁, u = u₁ ++ v₁ ∧ R u₁ ∧ S₂ v₁) ∧ S₃ v := by
    constructor
    · rintro ⟨u₁, _, rfl, hu₁, u₂, v₂, rfl, hu₂, hv₂⟩
      exact ⟨u₁ ++ u₂, v₂, by simp [List.append_assoc], ⟨u₁, u₂, rfl, hu₁, hu₂⟩, hv₂⟩
    · rintro ⟨_, v₂, rfl, ⟨u₁, u₂, rfl, hu₁, hu₂⟩, hv₂⟩
      exact ⟨u₁, u₂ ++ v₂, by simp [List.append_assoc], hu₁, u₂, v₂, rfl, hu₂, hv₂⟩
  induction s₁ generalizing w with
  | nil =>
    simp only [List.nil_append, chainSteps]
    exact ⟨fun h ↦ ⟨[], w, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩
  | cons x s₁ ih =>
    cases x with
    | terminal a =>
      simp only [List.cons_append, chainSteps, ih]
      constructor
      · rintro ⟨_, rfl, u, v, rfl, hu, hv⟩; exact ⟨a :: u, v, rfl, ⟨u, rfl, hu⟩, hv⟩
      · rintro ⟨_, v, rfl, ⟨u, rfl, hu⟩, hv⟩; exact ⟨u ++ v, rfl, u, v, rfl, hu, hv⟩
    | nonterminal N =>
      rcases N with _ | ⟨p, A, q⟩
      · simpa only [List.cons_append, chainSteps, ih] using
          hcons_split (fun u ↦ u ∈ P.acceptsEmptyStack) (chainSteps P s₁) (chainSteps P s₂) w
      · simpa only [List.cons_append, chainSteps, ih] using
          hcons_split (fun u ↦ P.Steps (p, u, [A]) (q, [], [])) (chainSteps P s₁)
            (chainSteps P s₂) w

private lemma chainSteps_tripleNTList {Q Γ : Type*} (P : PushdownAutomaton α Q Γ)
    (q₀ : Q) (γ : List Γ) (f : Fin γ.length → Q) {w : List α}
    (h : chainSteps P (tripleNTList q₀ γ f) w) :
    P.Steps (q₀, w, γ) (lastState q₀ γ f, [], []) := by
  induction γ generalizing q₀ w with
  | nil =>
    simp only [tripleNTList, List.length_nil, List.ofFn_zero, chainSteps] at h
    subst h; simp only [lastState, List.length_nil, lt_self_iff_false, ↓reduceDIte]
    exact PushdownAutomaton.Steps.refl _
  | cons B γ' ih =>
    rw [tripleNTList_cons] at h; rcases h with ⟨u, v, rfl, hu, hv⟩
    rw [lastState_cons]
    simpa using ((hu.append_input (v := v)).append_stack (t := γ')).trans
      (ih (f ⟨0, by simp⟩) (fun i ↦ f i.succ) hv)

/-- Over a finite alphabet `α`, every PDA-recognizable language is context-free. -/
theorem Language.IsPDARecognizable.isContextFree [Finite α] {L : Language α}
    (hL : L.IsPDARecognizable) : L.IsContextFree := by
  classical
  have := Fintype.ofFinite α
  rw [Language.isPDARecognizable_iff_acceptsEmptyStack] at hL
  rcases hL with ⟨Q, Γ, _, _, P, hfin, rfl⟩
  -- Step 1: Build the triple-nonterminal CFG over `Option (Q × Γ × Q)`.
  let NT := Option (Q × Γ × Q)
  let termPref (a : Option α) : List (Symbol α NT) :=
    match a with | none => [] | some c => [.terminal c]
  let startRules : Finset (ContextFreeRule α NT) :=
    Finset.univ.image fun q : Q ↦ ⟨none, [.nonterminal (some (P.start, P.initStack, q))]⟩
  let stepRules : Finset (ContextFreeRule α NT) :=
    (Finset.univ : Finset (Q × Option α × Γ)).biUnion fun ⟨p, a, A⟩ ↦
      (hfin p a A).toFinset.biUnion fun ⟨q₀, γ⟩ ↦
        (Finset.univ : Finset (Fin γ.length → Q)).image fun f ↦
          ⟨some (p, A, lastState q₀ γ f), termPref a ++ tripleNTList q₀ γ f⟩
  let g : ContextFreeGrammar α := ⟨NT, none, startRules ∪ stepRules⟩
  have hmem_step : ∀ {p : Q} {a : Option α} {A : Γ} {q₀ : Q} {γ : List Γ},
      (q₀, γ) ∈ P.step p a A → ∀ f : Fin γ.length → Q,
      (⟨some (p, A, lastState q₀ γ f), termPref a ++ tripleNTList q₀ γ f⟩ :
        ContextFreeRule α NT) ∈ g.rules := fun {p a A q₀ γ} ht f ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p, a, A), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨(q₀, γ), (hfin p a A).mem_toFinset.mpr ht,
        Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩⟩)
  -- Step 2: Soundness (`g.language ≤ P.acceptsEmptyStack`) via `chainSteps`.
  have hfwd_rule : ∀ r ∈ g.rules, ∀ w : List α,
      chainSteps P r.output w → chainSteps P [.nonterminal r.input] w := by
    intro r hr w hw
    rcases Finset.mem_union.mp hr with hs | hs
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hs
      rcases hw with ⟨u, v, rfl, hu, hv⟩; cases hv
      exact ⟨u, [], by simp, ⟨q, hu⟩, rfl⟩
    · obtain ⟨⟨p, a, A⟩, _, h1⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨⟨q₀, γ⟩, h2, h3⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h3
      have ht := (hfin p a A).mem_toFinset.mp h2
      cases a with
      | none =>
        exact ⟨w, [], by simp, (PushdownAutomaton.Step.eps ht).head
          (by simpa using chainSteps_tripleNTList P q₀ γ f hw), rfl⟩
      | some c =>
        rcases hw with ⟨w', rfl, hw'⟩
        exact ⟨c :: w', [], by simp, (PushdownAutomaton.Step.read ht).head
          (by simpa using chainSteps_tripleNTList P q₀ γ f hw'), rfl⟩
  have hfwd_der : ∀ {u v : List (Symbol α NT)}, g.Derives u v →
      ∀ w : List α, chainSteps P v w → chainSteps P u w := by
    intro u v h w hw; change Relation.ReflTransGen _ _ _ at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact hw
    | head hprod _ ih =>
      rcases hprod with ⟨r, hr, hrw⟩; obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      rw [List.append_assoc, chainSteps_append_iff] at ih
      obtain ⟨w₁, w₂₃, rfl, hw₁, hw₂₃⟩ := ih
      rw [chainSteps_append_iff] at hw₂₃
      obtain ⟨w₂, w₃, rfl, hw₂, hw₃⟩ := hw₂₃
      rw [List.append_assoc, chainSteps_append_iff]
      exact ⟨w₁, w₂ ++ w₃, rfl, hw₁, (chainSteps_append_iff P).mpr
        ⟨w₂, w₃, rfl, hfwd_rule r hr w₂ hw₂, hw₃⟩⟩
  -- Step 3: Completeness (`P.acceptsEmptyStack ≤ g.language`) by strong induction on run length.
  have hback : ∀ (n : ℕ) (p q : Q) (A : Γ) (w : List α),
      PushdownAutomaton.StepsN P n (p, w, [A]) (q, [], []) →
      g.Derives [.nonterminal (some (p, A, q))] (w.map Symbol.terminal) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p q A w hst
      cases hst with
      | @succ m _ _ _ hstep hrest =>
        have hmulti : ∀ (γ : List Γ) (q₀ : Q) (u : List α) (k : ℕ), k ≤ m →
            PushdownAutomaton.StepsN P k (q₀, u, γ) (q, [], []) →
            ∃ f : Fin γ.length → Q, lastState q₀ γ f = q ∧
              g.Derives (tripleNTList q₀ γ f) (u.map Symbol.terminal) := by
          intro γ
          induction γ with
          | nil =>
            intro q₀ u k _ hrun
            cases hrun with
            | zero => exact ⟨Fin.elim0, by simp [lastState], ContextFreeGrammar.Derives.refl _⟩
            | succ hs _ => exact (PushdownAutomaton.not_step_nil_stack hs).elim
          | cons B γ' ihγ =>
            intro q₀ u k hk hrun
            obtain ⟨r, u₂, n₁, n₂, hsum, h₁, h₂⟩ :=
              PushdownAutomaton.stepsN_split_stack_append (s₁ := [B]) (s₂ := γ') hrun
            obtain ⟨u₁, rfl, hu₁⟩ := PushdownAutomaton.stepsN_exists_split_input h₁
            have hd₁ := ih n₁ (by omega) q₀ r B u₁ hu₁
            obtain ⟨f', hlast', hd₂⟩ := ihγ r u₂ n₂ (by omega) h₂
            let f : Fin (B :: γ').length → Q := Fin.cases r f'
            refine ⟨f, ?_, ?_⟩
            · rw [lastState_cons]; simpa [f] using hlast'
            · rw [tripleNTList_cons]
              simpa [f, List.map_append] using
                (hd₁.append_right (tripleNTList r γ' f')).trans
                  (hd₂.append_left (u₁.map Symbol.terminal))
        cases hstep with
        | @eps _ q₀ _ _ γ _ ht =>
          obtain ⟨f, hlast, hder⟩ := hmulti γ q₀ w m le_rfl (by simpa using hrest)
          subst hlast
          have hp : g.Produces [.nonterminal (some (p, A, lastState q₀ γ f))]
              (termPref none ++ tripleNTList q₀ γ f) :=
            ⟨_, hmem_step ht f, ContextFreeRule.Rewrites.input_output⟩
          exact hp.trans_derives (by simpa [termPref] using hder)
        | @read _ q₀ c w' _ γ _ ht =>
          obtain ⟨f, hlast, hder⟩ := hmulti γ q₀ w' m le_rfl (by simpa using hrest)
          subst hlast
          have hp : g.Produces [.nonterminal (some (p, A, lastState q₀ γ f))]
              (termPref (some c) ++ tripleNTList q₀ γ f) :=
            ⟨_, hmem_step ht f, ContextFreeRule.Rewrites.input_output⟩
          exact hp.trans_derives (by simpa [termPref] using hder.append_left [Symbol.terminal c])
  -- Step 4: Combine both inclusions.
  refine ⟨g, ?_⟩
  ext w
  have hct : ∀ u : List α, chainSteps P (u.map Symbol.terminal) u := by
    intro u; induction u with | nil => rfl | cons _ _ ih => exact ⟨_, rfl, ih⟩
  simp only [ContextFreeGrammar.mem_language_iff, PushdownAutomaton.mem_acceptsEmptyStack_iff]
  constructor
  · intro hder
    rcases hfwd_der hder w (hct w) with ⟨u, v, rfl, hu, hv⟩
    cases hv; simpa using hu
  · rintro ⟨q, hst⟩
    obtain ⟨n, hn⟩ := PushdownAutomaton.steps_iff_exists_stepsN.mp hst
    have hprod : g.Produces [.nonterminal none]
        [.nonterminal (some (P.start, P.initStack, q))] :=
      ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩),
        ContextFreeRule.Rewrites.input_output⟩
    exact hprod.trans_derives (hback n P.start q P.initStack w hn)


end Equivalence

namespace SawCounterexample

open OMA.S_mo_364657

inductive Move where
  | up | down | right | left
  deriving DecidableEq

inductive Letter where
  | step (a : Move) | toL | toR | home | back
  deriving DecidableEq

open Move

def Move.code : Move → Fin 4
  | up => 0 | down => 1 | right => 2 | left => 3

instance : Finite Move :=
  Finite.of_injective Move.code (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

noncomputable instance : Fintype Move := Fintype.ofFinite Move

def Letter.code : Letter → Fin 8
  | .step a => a.code.castLE (by decide)
  | .toL => 4 | .toR => 5 | .home => 6 | .back => 7

instance : Finite Letter :=
  Finite.of_injective Letter.code (by
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals
      repeat' (first | cases_type Move)
      all_goals first | rfl | exact False.elim (by revert h; decide))

noncomputable instance : Fintype Letter := Fintype.ofFinite Letter

def Move.inv : Move → Move
  | up => down
  | down => up
  | right => left
  | left => right

structure Core where
  h : ℕ
  x : ℕ
  bound : x ≤ h + 1
  deriving DecidableEq

theorem Core.eq_of_coord {p q : Core} (h : p.h = q.h) (x : p.x = q.x) : p = q := by
  cases p; cases q; simp_all

def L (n : ℕ) : Core := ⟨n, 0, by omega⟩
def R (n : ℕ) : Core := ⟨n, n + 1, le_rfl⟩

def coreStep (p : Core) : Move → Option Core
  | up => if p.x = 0 then some (L (p.h + 1))
    else if p.x = p.h + 1 then some (R (p.h + 1)) else none
  | down => if p.h = 0 then none else if p.x = 0 then some (L (p.h - 1))
    else if p.x = p.h + 1 then some (R (p.h - 1)) else none
  | right => if hi : p.x < p.h + 1 then some ⟨p.h, p.x + 1, hi⟩ else none
  | left => if p.x = 0 then none else some ⟨p.h, p.x - 1, by have := p.bound; omega⟩

theorem coreStep_inv {p q : Core} {a : Move} (e : coreStep p a = some q) :
    coreStep q a.inv = some p := by
  cases a <;> simp only [coreStep, Move.inv] at e ⊢
  all_goals repeat' split at e
  all_goals try contradiction
  all_goals simp only [Option.some.injEq] at e
  all_goals subst q
  all_goals simp only [L, R] at *
  all_goals repeat' split
  all_goals have hp := p.bound
  all_goals try contradiction
  all_goals try omega
  all_goals apply congrArg some
  all_goals apply Core.eq_of_coord <;> simp <;> omega

theorem coreStep_inj {p q : Core} {a b : Move} (e : coreStep p a = some q)
    (f : coreStep p b = some q) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals
    simp only [coreStep] at e f
    repeat' (first | split at e | split at f)
    all_goals try contradiction
    all_goals simp only [Option.some.injEq] at e f
    all_goals
      have h := congrArg Core.h (e.trans f.symm)
      have x := congrArg Core.x (e.trans f.symm)
      simp [L, R] at h x <;> omega

theorem coreStep_not_self (p : Core) (a : Move) : coreStep p a ≠ some p := by
  intro e
  cases a <;> simp only [coreStep] at e
  all_goals
    repeat' split at e
    all_goals try contradiction
    all_goals simp only [Option.some.injEq] at e
    all_goals
      have h := congrArg Core.h e
      have x := congrArg Core.x e
      simp [L, R] at h x <;> omega

structure Plug where
  base : Core
  channel : Move
  absent : coreStep base channel = none
  deriving DecidableEq

inductive Vertex where
  | hub
  | core (p : Core)
  | tree (plug : Plug) (tail : List Move)
  deriving DecidableEq

open Vertex

def follow (v : Vertex) : Letter → Option Vertex :=
  match v with
  | hub => fun
    | .toL => some (core (L 0))
    | .toR => some (core (R 0))
    | _ => none
  | core p => fun
    | .home => if p.h = 0 then some hub else none
    | .step a => if e : coreStep p a = none then some (tree ⟨p, a, e⟩ [])
      else (coreStep p a).map core
    | _ => none
  | tree plug tail => fun
    | .step a => some (tree plug (a :: tail))
    | .back => match tail with
      | [] => some (core plug.base)
      | _ :: w => some (tree plug w)
    | _ => none

theorem follow_core_some (p q : Core) (a : Move) : follow (core p) (.step a) = some (core q) ↔
    coreStep p a = some q := by
  simp only [follow]
  split <;> rename_i h
  · simp [h]
  · cases e : coreStep p a <;> simp_all

theorem follow_core_none {p : Core} {a : Move} (e : coreStep p a = none) :
    follow (core p) (.step a) = some (tree ⟨p,a,e⟩ []) := by
  simp [follow, e]

theorem at_zero (p : Core) (h : p.h = 0) : p = L 0 ∨ p = R 0 := by
  by_cases hp : p.x = 0
  · exact Or.inl (Core.eq_of_coord h hp)
  · exact Or.inr (Core.eq_of_coord h (by have := p.bound; simp [R]; omega))

theorem follow_symm {u v : Vertex} {a : Letter} (h : follow u a = some v) :
    ∃ b, follow v b = some u := by
  cases u with
  | hub =>
    cases a <;> simp [follow] at h
    · subst v; exact ⟨.home, rfl⟩
    · subst v; exact ⟨.home, rfl⟩
  | core p =>
    cases a <;> simp only [follow] at h
    · rename_i a
      split at h <;> rename_i e
      · simp only [Option.some.injEq] at h
        subst v; exact ⟨.back, rfl⟩
      · cases q : coreStep p a <;> simp [q] at h
        subst v; exact ⟨.step a.inv, (follow_core_some ..).2 (coreStep_inv q)⟩
    · contradiction
    · contradiction
    · split at h <;> rename_i e
      · simp only [Option.some.injEq] at h
        subst v
        rcases at_zero p e with rfl | rfl
        · exact ⟨.toL, rfl⟩
        · exact ⟨.toR, rfl⟩
      · contradiction
    · contradiction
  | tree plug tail =>
    cases a <;> simp only [follow] at h
    · simp only [Option.some.injEq] at h
      subst v; exact ⟨.back, rfl⟩
    · contradiction
    · contradiction
    · contradiction
    · cases tail with
      | nil => simp at h; subst v; exact ⟨.step plug.channel, follow_core_none plug.absent⟩
      | cons a w => simp at h; subst v; exact ⟨.step a, rfl⟩

theorem follow_inj {u v : Vertex} {a b : Letter} (h : follow u a = some v)
    (j : follow u b = some v) : a = b := by
  have eq := h.trans j.symm
  cases u with
  | hub =>
    cases a <;> cases b <;> (try rfl) <;> simp [follow, L, R] at h j eq
  | core p =>
    cases a <;> cases b <;> (try rfl) <;> simp [follow] at h j eq
    · rename_i a b
      cases ea : coreStep p a <;> cases eb : coreStep p b <;> simp [ea, eb] at eq
      · exact congrArg Letter.step eq
      · exact congrArg Letter.step (coreStep_inj ea (eq ▸ eb))
    · rename_i a
      cases ea : coreStep p a <;> by_cases he : p.h = 0 <;> simp [ea, he] at eq
    · rename_i b
      cases eb : coreStep p b <;> by_cases he : p.h = 0 <;> simp [eb, he] at eq
  | tree plug tail =>
    cases tail <;> cases a <;> cases b <;> (try rfl) <;> simp [follow] at h j eq
    all_goals first | exact congrArg Letter.step eq | have e := congrArg List.length eq; simp at e; omega

theorem follow_no_loop (v : Vertex) (a : Letter) : follow v a ≠ some v := by
  intro h
  cases v with
  | hub => cases a <;> simp [follow] at h
  | core p =>
    cases a <;> simp only [follow] at h <;> try contradiction
    · rename_i a
      exact coreStep_not_self p a ((follow_core_some ..).1 (by simpa only [follow] using h))
    · split at h <;> simp at h
  | tree plug tail =>
    cases tail <;> cases a <;> simp [follow] at h

def graph : SimpleGraph Vertex where
  Adj x y := ∃ a, follow x a = some y
  symm := ⟨fun _ _ h => follow_symm h.choose_spec⟩
  loopless := ⟨fun v ⟨a, h⟩ => follow_no_loop v a h⟩

noncomputable def label (e : graph.Dart) : Letter := Classical.choose e.adj

theorem label_follow (e : graph.Dart) : follow e.fst (label e) = some e.snd :=
  Classical.choose_spec e.adj

theorem dart_label_inj (d e : graph.Dart) (hf : d.fst = e.fst) (ha : label d = label e) : d = e := by
  have h := label_follow d
  rw [hf, ha, label_follow e] at h
  exact SimpleGraph.Dart.ext d e (Prod.ext hf (Option.some.inj h.symm))

theorem finite_neighbor (v : Vertex) : Finite (graph.neighborSet v) := by
  let f : graph.neighborSet v → Letter := fun u => Classical.choose u.property
  apply Finite.of_injective f
  intro x y he
  have hx : follow v (f x) = some x.val := Classical.choose_spec x.property
  have hy : follow v (f y) = some y.val := Classical.choose_spec y.property
  rw [he, hy] at hx
  exact Subtype.ext (Option.some.inj hx.symm)

instance : Infinite Vertex :=
  Infinite.of_injective (fun n => core (L n)) (by intro m n e; simpa [L] using e)

theorem reach_step {u v : Vertex} (a : Letter) (hv : follow u a = some v) : graph.Reachable u v :=
  SimpleGraph.Adj.reachable ⟨a,hv⟩

theorem reach_left (n : ℕ) : graph.Reachable hub (core (L n)) := by
  induction n with
  | zero => exact reach_step .toL rfl
  | succ n ih => exact ih.trans (reach_step (.step up) (by simp [follow, coreStep, L]))

theorem reach_core (p : Core) : graph.Reachable hub (core p) := by
  obtain ⟨n,x,h⟩ := p
  induction x with
  | zero => exact reach_left n
  | succ x ih =>
    have h' : x ≤ n + 1 := by omega
    exact (ih h').trans (reach_step (.step right) ((follow_core_some ..).2 (by simp [coreStep]; omega)))

theorem reach_tree (plug : Plug) (tail : List Move) : graph.Reachable hub (tree plug tail) := by
  induction tail with
  | nil => exact (reach_core plug.base).trans (reach_step (.step plug.channel) (follow_core_none plug.absent))
  | cons a w ih => exact ih.trans (reach_step (.step a) rfl)

theorem graph_connected : graph.Connected := by
  have h (v : Vertex) : graph.Reachable hub v := by
    cases v with
    | hub => exact SimpleGraph.Reachable.rfl
    | core p => exact reach_core p
    | tree p w => exact reach_tree p w
  exact ⟨fun v w => (h v).symm.trans (h w)⟩

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Vertex Move

inductive Trace : Vertex → List Letter → List Vertex → Vertex → Prop
  | nil (u) : Trace u [] [] u
  | cons {u v w a as ls} : follow u a = some v → Trace v as ls w →
      Trace u (a :: as) (u :: ls) w

theorem Trace.append {u v w as bs ls ms} (h : Trace u as ls v) (j : Trace v bs ms w) :
    Trace u (as ++ bs) (ls ++ ms) w := by
  induction h with
  | nil => exact j
  | cons hs _ ih => exact .cons hs (ih j)

theorem Trace.split {u w : Vertex} {as bs : List Letter} {ls : List Vertex}
    (h : Trace u (as ++ bs) ls w) :
    ∃ v xs ys, ls = xs ++ ys ∧ Trace u as xs v ∧ Trace v bs ys w := by
  induction as generalizing u ls with
  | nil => exact ⟨u, [], ls, rfl, .nil _, h⟩
  | cons a as ih =>
    cases h with
    | cons ha hs =>
      obtain ⟨v,xs,ys,rfl,hx,hy⟩ := ih hs
      exact ⟨v, _, ys, rfl, .cons ha hx, hy⟩

theorem Trace.unique {u v w as ls ms} (h : Trace u as ls v) (j : Trace u as ms w) :
    v = w ∧ ls = ms := by
  induction h generalizing ms w with
  | nil => cases j; exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    cases j with
    | cons j jr =>
      cases Option.some.inj (h.symm.trans j)
      obtain ⟨rfl,rfl⟩ := ih jr
      exact ⟨rfl,rfl⟩

theorem Trace.length_eq {u v w ls} (h : Trace u w ls v) : ls.length = w.length := by
  induction h <;> simp_all

theorem Trace.existsWalk {u v w ls} (h : Trace u w ls v) :
    ∃ p : graph.Walk u v, p.darts.map label = w ∧ p.support = ls ++ [v] := by
  induction h with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons u m v a w ls h hs ih =>
    obtain ⟨p,hp,hls⟩ := ih
    let e : graph.Adj u m := ⟨a,h⟩
    have he : label ⟨(u,m), e⟩ = a := follow_inj (label_follow _) h
    exact ⟨.cons e p, by simp [SimpleGraph.Walk.darts, he, hp], by simp [hls]⟩

theorem trace_of_walk {u v} (p : graph.Walk u v) :
    ∃ ls, Trace u (p.darts.map label) ls v ∧ p.support = ls ++ [v] := by
  induction p with
  | nil => exact ⟨[], .nil _, rfl⟩
  | @cons u m v e p ih =>
    obtain ⟨ls,ht,hls⟩ := ih
    exact ⟨u :: ls, .cons (label_follow ⟨(u,m), e⟩) ht, by simp [hls]⟩

theorem path_iff_trace {u : Vertex} {w : List Letter} :
    w ∈ selfAvoidingLanguage graph label u ↔ ∃ v ls, Trace u w ls v ∧ (ls ++ [v]).Nodup := by
  constructor
  · rintro ⟨v,p,hp,rfl⟩
    obtain ⟨ls,ht,hs⟩ := trace_of_walk p
    exact ⟨v,ls,ht,hs ▸ hp.support_nodup⟩
  · rintro ⟨v,ls,ht,hn⟩
    obtain ⟨p,hw,hs⟩ := ht.existsWalk
    exact ⟨v,p,SimpleGraph.Walk.IsPath.mk' (hs.symm ▸ hn), hw⟩

theorem trace_of_steps {p q : Core} {a : Move} (e : coreStep p a = some q) :
    Trace (core p) [.step a] [core p] (core q) :=
  .cons ((follow_core_some ..).2 e) (.nil _)

theorem trace_repeat {u : Vertex} {a : Letter} (f : ℕ → Vertex)
    (h0 : f 0 = u) (n : ℕ) (h : ∀ i < n, follow (f i) a = some (f (i + 1))) :
    Trace u (List.replicate n a) ((List.range n).map f) (f n) := by
  subst u
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have hs : Trace (f n) [a] [f n] (f (n + 1)) := .cons (h n (by omega)) (.nil _)
    have ht := (ih fun i hi => h i (by omega)).append hs
    simpa [List.replicate_succ', List.range_succ, Nat.succ_eq_add_one] using ht

theorem follows_tree_moves {p : Plug} {v : List Move} {w : List Letter}
    (h : ∀ a ∈ w, ∃ d, a = .step d) :
    ∃ v' ls, Trace (tree p v) w ls (tree p v') ∧
      (ls ++ [tree p v']).Nodup ∧
      ∀ u ∈ ls ++ [tree p v'], ∃ tail, u = tree p tail ∧ v.length ≤ tail.length := by
  induction w generalizing v with
  | nil => exact ⟨v,[],.nil _,by simp, by simp⟩
  | cons a w ih =>
    obtain ⟨b,rfl⟩ := h a (by simp)
    obtain ⟨v',ls,tr,nd,hs⟩ := ih (v := b :: v) (by intro a ha; exact h a (by simp [ha]))
    refine ⟨v',tree p v :: ls,.cons rfl tr,?_,?_⟩
    · simp only [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, nd⟩
      obtain ⟨t,he,hlen⟩ := hs _ hm
      cases he
      simp at hlen
    · intro u hm
      simp only [List.cons_append, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨v,rfl,le_rfl⟩
      · obtain ⟨t,e,ht⟩ := hs _ hm
        exact ⟨t,e,by simpa using Nat.le_of_succ_le ht⟩

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Vertex Move
open scoped List

abbrev U : Letter := .step up
abbrev D : Letter := .step down
abbrev E : Letter := .step right
abbrev H : Letter := .home

def mid (n i : ℕ) : Core := ⟨n, min i (n+1), Nat.min_le_right ..⟩

theorem mid_zero (n : ℕ) : mid n 0 = L n := by simp [mid, L]
theorem mid_last (n : ℕ) : mid n (n+1) = R n := by simp [mid, R]

theorem ups (n : ℕ) :
    Trace (core (L 0)) (List.replicate n U)
        ((List.range n).map fun i => core (L i)) (core (L n)) := by
  apply trace_repeat (fun i => core (L i)) rfl
  intro i hi
  apply (follow_core_some ..).2
  simp [coreStep, L]

theorem rights (n j : ℕ) (hj : j ≤ n+1) :
    Trace (core (L n)) (List.replicate j E)
        ((List.range j).map fun i => core (mid n i)) (core (mid n j)) := by
  apply trace_repeat _ (congrArg core (mid_zero n))
  intro i hi
  apply (follow_core_some ..).2
  have h₁ : i < n+1 := by omega
  have h₂ : i+1 ≤ n+1 := by omega
  simp [mid, coreStep, Nat.min_eq_left (le_of_lt h₁), h₁, Nat.min_eq_left h₂]

theorem downs (n k : ℕ) (hk : k ≤ n) :
    Trace (core (R n)) (List.replicate k D)
        ((List.range k).map fun i => core (R (n-i))) (core (R (n-k))) := by
  apply trace_repeat _ (by simp)
  intro i hi
  have hp : n-i ≠ 0 := by omega
  have hx : n-i+1 ≠ 0 := by omega
  apply (follow_core_some ..).2
  simp [coreStep, R, hp]
  omega

def sliceWord (i j k : ℕ) : List Letter :=
  List.replicate i U ++ List.replicate j E ++ List.replicate k D ++ [H]

theorem sliceWord_mem (n : ℕ) :
    sliceWord n (n+1) n ∈ selfAvoidingLanguage graph label (core (L 0)) := by
  have hr := rights n (n+1) le_rfl
  have hd := downs n n le_rfl
  rw [mid_last] at hr
  rw [Nat.sub_self] at hd
  have hh : Trace (core (R 0)) [H] [core (R 0)] hub := .cons rfl (.nil _)
  apply path_iff_trace.2
  refine ⟨hub, _, (((ups n).append hr).append hd).append hh, ?_⟩
  let l := (List.range n).map fun i => core (L i)
  let c := (List.range (n+1)).map fun i => core (mid n i)
  let r := (List.range n).map fun i => core (R (n-i))
  change (((l ++ c) ++ r) ++ [core (R 0)] ++ [hub]).Nodup
  have hl : l.Nodup := by
    apply List.Nodup.map
    · intro a b h
      simpa [L] using h
    · exact List.nodup_range
  have hc : c.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb h
    rw [List.mem_range] at ha hb
    simpa [mid, Nat.min_eq_left (le_of_lt ha), Nat.min_eq_left (le_of_lt hb)] using h
  have hr' : r.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb h
    rw [List.mem_range] at ha hb
    have hh : n - a = n - b := by simpa [R] using h
    omega
  have hlc : l.Disjoint c := by
    intro v hv hw
    simp [l,c] at hv hw
    obtain ⟨i,hi,rfl⟩ := hv
    obtain ⟨j,hj,h⟩ := hw
    simp [L,mid] at h
    omega
  have hlr : l.Disjoint r := by
    intro v hv hw
    simp [l,r] at hv hw
    obtain ⟨i,hi,rfl⟩ := hv
    obtain ⟨j,hj,h⟩ := hw
    simp [L,R] at h
  have hcr : c.Disjoint r := by
    intro v hv hw
    simp [c,r] at hv hw
    obtain ⟨i,hi,rfl⟩ := hv
    obtain ⟨j,hj,h⟩ := hw
    simp [mid,R,Nat.min_eq_left (show i ≤ n+1 by omega)] at h
    omega
  have hlast : core (R 0) ∉ (l ++ c) ++ r := by
    simp only [List.mem_append, not_or]
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [l,L,R]
    · simp [c,mid,R]
      intro i hi a b
      omega
    · simp [r,R]
      intro i hi
      omega
  have hhub : hub ∉ ((l ++ c) ++ r) ++ [core (R 0)] := by
    simp [l,c,r]
  apply List.Nodup.append
  · apply List.Nodup.append
    · apply List.Nodup.append
      · exact hl.append hc hlc
      · exact hr'
      · exact List.disjoint_append_left.2 ⟨hlr,hcr⟩
    · simp
    · simpa using hlast
  · simp
  · simpa using hhub

theorem all_steps_replicate (n : ℕ) (a : Move) :
    ∀ x ∈ List.replicate n (.step a), ∃ b, x = Letter.step b := by
  intro x hx
  exact ⟨a,(List.eq_of_mem_replicate hx)⟩

theorem trace_tree_to_home_impossible {p : Plug} {v : List Move} {w ls t}
    (ht : Trace (tree p v) (w ++ [H]) ls t)
    (hw : ∀ a ∈ w, ∃ d, a = Letter.step d) : False := by
  obtain ⟨u,xs,ys,_,hx,hy⟩ := ht.split
  obtain ⟨v',zs,hz,_,_⟩ := follows_tree_moves (p := p) (v := v) hw
  obtain ⟨rfl,_⟩ := hx.unique hz
  cases hy with
  | cons h => simp [follow] at h

theorem home_trace {p : Core} {ls v} (h : Trace (core p) [H] ls v) : p.h = 0 := by
  cases h with
  | cons he => exact (by simpa [follow, apply_ite] using he : p.h = 0 ∧ hub = _).1

theorem sliceWord_only {i j k : ℕ} (hj : 0 < j) {v ls}
    (ht : Trace (core (L 0)) (sliceWord i j k) ls v) : j = i+1 ∧ k = i := by
  simp only [sliceWord, List.append_assoc] at ht
  obtain ⟨u,xs,ys,_,hx,hy⟩ := ht.split
  obtain ⟨rfl,_⟩ := hx.unique (ups i)
  by_cases hji : j ≤ i+1
  · obtain ⟨u,xs,ys,_,hx,hy⟩ := hy.split
    obtain ⟨rfl,_⟩ := hx.unique (rights i j hji)
    by_cases hjt : j = i+1
    · subst j
      rw [mid_last] at hy
      refine ⟨rfl,?_⟩
      by_cases hki : k ≤ i
      · obtain ⟨u,xs,ys,_,hx,hy⟩ := hy.split
        obtain ⟨rfl,_⟩ := hx.unique (downs i k hki)
        have h := home_trace hy
        simp [R] at h
        omega
      · let m := k-i-1
        have hrep : List.replicate k D = List.replicate i D ++ D :: List.replicate m D := by
          rw [← List.replicate_succ, ← List.replicate_add]
          congr 1
          dsimp [m]
          omega
        rw [hrep, List.append_assoc] at hy
        obtain ⟨u,xs,ys,_,hx,hy⟩ := hy.split
        obtain ⟨rfl,_⟩ := hx.unique (downs i i le_rfl)
        simp only [Nat.sub_self, List.cons_append] at hy
        have e : coreStep (R 0) down = none := rfl
        cases hy with
        | cons ha hs =>
          have he := Option.some.inj (ha.symm.trans (follow_core_none e))
          cases he
          exact (trace_tree_to_home_impossible hs (fun a ha => all_steps_replicate _ _ a ha)).elim
    · have hlt : j < i+1 := by omega
      have hin : i ≠ 0 := by omega
      cases k with
      | zero => exact (hin (home_trace hy)).elim
      | succ k =>
        simp only [List.replicate_succ, List.cons_append] at hy
        have e : coreStep (mid i j) down = none := by
          simp [coreStep, mid, Nat.min_eq_left hji, hin, Nat.ne_of_gt hj, Nat.ne_of_lt hlt]
        cases hy with
        | cons ha hs =>
          have he := Option.some.inj (ha.symm.trans (follow_core_none e))
          cases he
          exact (trace_tree_to_home_impossible hs (fun a ha => all_steps_replicate _ _ a ha)).elim
  · let m := j-(i+1)-1
    have hrep : List.replicate j E = List.replicate (i+1) E ++ E :: List.replicate m E := by
      rw [← List.replicate_succ, ← List.replicate_add]
      congr 1
      dsimp [m]
      omega
    rw [hrep, List.append_assoc] at hy
    obtain ⟨u,xs,ys,_,hx,hy⟩ := hy.split
    obtain ⟨rfl,_⟩ := hx.unique (rights i (i+1) le_rfl)
    rw [mid_last] at hy
    simp only [List.cons_append] at hy
    have e : coreStep (R i) right = none := by simp [coreStep,R]
    cases hy with
    | cons ha hs =>
      have he := Option.some.inj (ha.symm.trans (follow_core_none e))
      cases he
      rw [← List.append_assoc] at hs
      apply (trace_tree_to_home_impossible hs ?_).elim
      intro a ha
      rcases List.mem_append.1 ha with h | h
      · exact all_steps_replicate m right a h
      · exact all_steps_replicate k down a h


theorem follow_home_arrival {u v} (h : follow u H = some v) : v = hub := by
  cases u <;> simp [follow] at h
  exact h.2.symm

theorem Trace.count_home {u v ls w} (ht : Trace u w ls v) :
    w.count H + (if u = hub then 1 else 0) ≤ (ls ++ [v]).count hub := by
  induction ht with
  | nil u => by_cases hu : u = hub <;> simp [hu]
  | @cons u m v a w ls h hs ih =>
    by_cases ha : a = H
    · subst a
      have hm := follow_home_arrival h
      rw [hm, if_pos rfl] at ih
      simp only [List.cons_append, List.count_cons, beq_self_eq_true, if_true, beq_iff_eq]
      omega
    · simp only [List.cons_append, List.count_cons, beq_iff_eq, if_neg ha]
      split at ih <;> omega

theorem good_count_home {u w}
    (hw : w ∈ selfAvoidingLanguage graph label u) : w.count H ≤ 1 := by
  obtain ⟨v,ls,h,nd⟩ := path_iff_trace.1 hw
  have ha := h.count_home
  have hb := nd.count (a := hub)
  split at hb <;> omega

theorem get_slice_up {n p} (h : (sliceWord n (n+1) n)[p]? = some U) : p < n := by
  simp only [sliceWord, List.append_assoc, List.getElem?_append, List.length_replicate] at h
  split at h
  · assumption
  · split at h
    · simp [List.getElem?_replicate] at h
    · split at h
      · simp [List.getElem?_replicate] at h
      · have : U ∈ [H] := List.mem_iff_getElem?.2 ⟨_,h⟩
        simp at this

theorem get_slice_down {n p} (h : (sliceWord n (n+1) n)[p]? = some D) : n + (n+1) ≤ p := by
  simp only [sliceWord, List.append_assoc, List.getElem?_append, List.length_replicate] at h
  split at h
  · simp [List.getElem?_replicate] at h
  · split at h
    · simp [List.getElem?_replicate] at h
    · omega

theorem short_infix {n : ℕ} {a : List Letter} (hi : a <:+: sliceWord n (n+1) n)
    (hlen : a.length ≤ n) : U ∉ a ∨ D ∉ a := by
  by_contra! h
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.1 h.1
  obtain ⟨q,hq⟩ := List.mem_iff_getElem?.1 h.2
  obtain ⟨k,_,hk⟩ := List.infix_iff_getElem?.1 hi
  obtain ⟨hp',ep⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨hq',eq⟩ := List.getElem?_eq_some_iff.1 hq
  have hl := get_slice_up ((hk p hp').trans (congrArg some ep))
  have hr := get_slice_down ((hk q hq').trans (congrArg some eq))
  omega

theorem sub_slice {n : ℕ} {a : List Letter}
    (hs : a <+ sliceWord n (n+1) n) (hh : H ∈ a) :
    ∃ i j k, a = sliceWord i j k := by
  simp only [sliceWord, List.append_assoc] at hs
  obtain ⟨a₁,t,rfl,h₁,ht⟩ := List.sublist_append_iff.1 hs
  obtain ⟨a₂,t,rfl,h₂,ht⟩ := List.sublist_append_iff.1 ht
  obtain ⟨a₃,a₄,rfl,h₃,h₄⟩ := List.sublist_append_iff.1 ht
  obtain ⟨i,_,rfl⟩ := List.sublist_replicate_iff.1 h₁
  obtain ⟨j,_,rfl⟩ := List.sublist_replicate_iff.1 h₂
  obtain ⟨k,_,rfl⟩ := List.sublist_replicate_iff.1 h₃
  have hm : H ∈ a₄ := by
    simpa [List.mem_append, List.mem_replicate] using hh
  have ha : a₄ = [H] := by
    cases a₄ with
    | nil => simp at hm
    | cons h t =>
      have e : t = [] := by
        have := h₄.length_le
        simp at this
        exact this
      subst t
      simp at hm
      subst h
      rfl
  subst a₄
  exact ⟨i,j,k,by simp [sliceWord,List.append_assoc]⟩

theorem count_slice_up (i j k : ℕ) : (sliceWord i j k).count U = i := by
  simp [sliceWord, List.count_append, List.count_replicate]

theorem count_slice_right (i j k : ℕ) : (sliceWord i j k).count E = j := by
  simp [sliceWord, List.count_append, List.count_replicate]

theorem count_slice_down (i j k : ℕ) : (sliceWord i j k).count D = k := by
  simp [sliceWord, List.count_append, List.count_replicate]

theorem count_slice_home (i j k : ℕ) : (sliceWord i j k).count H = 1 := by
  simp [sliceWord, List.count_append, List.count_replicate]

theorem down_pump_sublist {x u w v y : List Letter} :
    (x ++ w ++ y) <+ (x ++ u ++ w ++ v ++ y) := by
  simp only [List.append_assoc]
  apply List.Sublist.append_left
  exact (List.sublist_append_right u _).trans
    (((List.sublist_append_right v _).append_left w).append_left u)

theorem pumping_count {a : Letter} {x u w v y : List Letter} :
    (x ++ u ++ u ++ w ++ v ++ v ++ y).count a =
      (x ++ u ++ w ++ v ++ y).count a + u.count a + v.count a := by
  simp only [List.count_append]
  omega

theorem nonCF_left : ¬ (selfAvoidingLanguage graph label (core (L 0))).IsContextFree := by
  rintro ⟨g,hg⟩
  classical
  let b := max 2 (g.rules.sup (·.output.length))
  let c := (g.rules.image ContextFreeRule.input).card
  let n := b ^ (c+1)
  have hbn : b^c ≤ n := by
    dsimp [n]
    rw [pow_succ]
    have hb : 1 ≤ b := by simp [b]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hlen : b^c < (sliceWord n (n+1) n).length := by simp [sliceWord]; omega
  have hmem : sliceWord n (n+1) n ∈ g.language := hg ▸ sliceWord_mem n
  obtain ⟨x,u,w,v,y,he,hne,hlen',hpump⟩ := g.pumping_lemma hmem hlen
  change (u ++ w ++ v).length ≤ n at hlen'
  have hu : H ∉ u ∧ H ∉ v := by
    have hp : x ++ u ++ u ++ w ++ v ++ v ++ y ∈ selfAvoidingLanguage graph label (core (L 0)) := by
      simpa [List.replicate_succ,List.append_assoc,← hg] using hpump 2
    have hc := good_count_home hp
    rw [pumping_count, ← he, count_slice_home] at hc
    exact ⟨List.count_eq_zero.1 (by omega : u.count H = 0),
      List.count_eq_zero.1 (by omega : v.count H = 0)⟩
  have hp0 : x ++ w ++ y ∈ selfAvoidingLanguage graph label (core (L 0)) := by
    simpa [← hg] using hpump 0
  have hcount (a : Letter) : (sliceWord n (n+1) n).count a =
      (x ++ w ++ y).count a + u.count a + v.count a := by
    rw [he]
    simp only [List.count_append]
    omega
  have hh : H ∈ x ++ w ++ y := by
    have h := hcount H
    rw [count_slice_home,List.count_eq_zero.2 hu.1,List.count_eq_zero.2 hu.2] at h
    exact List.count_pos_iff.1 (by omega)
  have hs : (x ++ w ++ y) <+ sliceWord n (n+1) n := by
    rw [he]
    exact down_pump_sublist
  obtain ⟨i,j,k,hw⟩ := sub_slice hs hh
  have hj : 0 < j := by
    have h := hcount E
    rw [count_slice_right,hw,count_slice_right] at h
    have h₁ := List.count_le_length (a := E) (l := u)
    have h₂ := List.count_le_length (a := E) (l := v)
    simp only [List.length_append] at hlen'
    omega
  have hi : (u ++ w ++ v) <:+: sliceWord n (n+1) n := ⟨x,y,by simpa [List.append_assoc] using he.symm⟩
  have hik : i = n ∨ k = n := by
    rcases short_infix hi hlen' with hc|hc
    · left
      have h := hcount U
      rw [count_slice_up,hw,count_slice_up] at h
      simp only [List.mem_append, not_or] at hc
      rw [List.count_eq_zero.2 hc.1.1,List.count_eq_zero.2 hc.2] at h
      omega
    · right
      have h := hcount D
      rw [count_slice_down,hw,count_slice_down] at h
      simp only [List.mem_append, not_or] at hc
      rw [List.count_eq_zero.2 hc.1.1,List.count_eq_zero.2 hc.2] at h
      omega
  rw [hw] at hp0
  obtain ⟨v',ls',ht,_⟩ := path_iff_trace.1 hp0
  obtain ⟨hj',hk'⟩ := sliceWord_only hj ht
  subst j
  subst k
  have hini : i = n := hik.elim id id
  subst i
  have h₀ := congrArg List.length hw
  have h₁ := congrArg List.length he
  simp only [List.length_append, sliceWord, List.length_replicate, List.length_cons,List.length_nil] at h₀ h₁
  have h₂ : (u ++ v).length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne
  simp only [List.length_append] at h₂
  omega

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Move Vertex Language

inductive Side where
  | l | r
  deriving DecidableEq

instance : Finite Side := Finite.of_injective
  (fun s : Side => match s with | .l => (0 : Fin 2) | .r => 1)
  (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

def Side.other : Side → Side
  | .l => .r | .r => .l

def Side.inward : Side → Move
  | .l => right | .r => left

def Side.port : Side → Letter
  | .l => .toL | .r => .toR

def Side.node : Side → ℕ → Core
  | .l => L | .r => R

inductive Tag where
  | zero | unit | markZero | markUnit | raised
  deriving DecidableEq

instance : Finite Tag := Finite.of_injective
  (fun t : Tag => match t with | .zero => (0 : Fin 5) | .unit => 1 | .markZero => 2 | .markUnit => 3 | .raised => 4)
  (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

noncomputable instance : Fintype Tag := Fintype.ofFinite Tag

def Tag.bottom : Tag → Bool
  | .zero | .markZero => true
  | _ => false

def Tag.marked : Tag → Bool
  | .markZero | .markUnit => true
  | _ => false

def Tag.mark (x : Tag) : Tag := if x.bottom then .markZero else .markUnit
def Tag.rise (x : Tag) : Tag := if x.marked then .raised else .unit

inductive Flag where
  | empty | one | chosen | pending | done
  deriving DecidableEq

instance : Finite Flag := Finite.of_injective
  (fun t : Flag => match t with | .empty => (0 : Fin 5) | .one => 1 | .chosen => 2 | .pending => 3 | .done => 4)
  (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

def Flag.unmarked : Flag → Bool
  | .empty | .one => true
  | _ => false

def Flag.cross : Flag → Flag
  | .empty => .one | .one => .one
  | .chosen => .pending | .pending => .done | .done => .done

inductive Stage where
  | asc | run | compare | exactLen | desc | lateral
  deriving DecidableEq

instance : Finite Stage := Finite.of_injective
  (fun t : Stage => match t with | .asc => (0 : Fin 6) | .run => 1 | .compare => 2 | .exactLen => 3 | .desc => 4 | .lateral => 5)
  (by intro a b h; cases a <;> cases b <;> first | rfl | contradiction)

inductive State where
  | hub
  | tree
  | go (phase : Stage) (side : Side) (flag : Flag)
  deriving DecidableEq

instance : Finite State := Finite.of_injective
  (fun t : State => ((match t with
    | .hub => Sum.inl false
    | .tree => Sum.inl true
    | .go p s f => Sum.inr (p,s,f)) : Bool ⊕ (Stage × Side × Flag)))
  (by intro a b h; cases a <;> cases b <;> simp_all)

noncomputable instance : Fintype State := Fintype.ofFinite State

open Stage

def accepting : State → Bool
  | .go .compare _ _ | .go .exactLen _ _ => false
  | _ => true

def moves (q : State) (a : Letter) (g : Tag) : List (State × List Tag) :=
  match q, a with
  | .hub, .toL => [(.go asc .l .empty, [g])]
  | .hub, .toR => [(.go asc .r .empty, [g])]
  | .tree, .step _ => [(.tree, [g])]
  | .go asc s f, .step a =>
    if a = up then [(.go asc s f, [g.rise, g])]
    else if a = down then if g = .zero then [(.tree, [g])] else []
    else if a = s.inward then
      (.go run s f, [g]) :: (if f.unmarked then
        [(.go (if g.bottom then exactLen else .compare) s f, if g.bottom then [g] else []),
         (.go run s .chosen, [g.mark])] else [])
    else [(.tree, [g])]
  | .go run s f, .step a =>
    if a = s.inward then [(.go run s f, [g])]
    else if a = up then if f.cross ≠ .done then [(.go asc s.other f.cross, [g.rise, g])] else []
    else if a = down then
      if f = .empty ∨ f = .pending then
        if g = .zero then [(.tree, [g])]
        else if g = .raised then []
        else [(.go desc s.other f.cross, [])]
      else []
    else []
  | .go .compare s f, .step a =>
    if a = up ∨ a = down then [(.tree, [g])]
    else if a = s.inward then
      [(.go (if g.bottom then exactLen else .compare) s f, if g.bottom then [g] else [])]
    else []
  | .go exactLen s _, .step a =>
    if a = s.inward then [(.tree, [g])] else []
  | .go desc s f, .step a =>
    if a = down then
      if g = .zero then [(.tree, [g])]
      else if g = .raised then []
      else [(.go desc s f, [])]
    else if a = up then []
    else if a ≠ s.inward then [(.tree, [g])]
    else if g.bottom then []
    else [(.go lateral s f, [])]
  | .go lateral s f, .step a =>
    if a = up ∨ a = down then [(.tree, [g])]
    else if a = s.inward ∧ ¬ g.bottom then [(.go lateral s f, [])]
    else []
  | _, _ => []

def monitor : PushdownAutomaton Letter State Tag where
  start := .hub
  initStack := .zero
  accept := {q | accepting q}
  step q a g := match a with
    | none => ∅
    | some a => {z | z ∈ moves q a g}

theorem cf_monitor : monitor.accepts.IsContextFree :=
  Language.IsPDARecognizable.isContextFree ⟨State, Tag, inferInstance, inferInstance,
    monitor, by
      intro q a g
      cases a with
      | none => exact Set.finite_empty
      | some a => exact (moves q a g).finite_toSet, rfl⟩

inductive RunFrom : State → List Tag → List Letter → Prop
  | stop {q s} : accepting q → RunFrom q s []
  | go {q q' g t z a w} : (q',z) ∈ moves q a g → RunFrom q' (z ++ t) w →
      RunFrom q (g :: t) (a :: w)

theorem runFrom_iff {q s w} : RunFrom q s w ↔
    ∃ q' s', accepting q' ∧ monitor.Steps (q,w,s) (q',[],s') := by
  constructor
  · intro h
    induction h with
    | stop h => exact ⟨_,_,h, .refl _⟩
    | go h _ ih =>
      obtain ⟨q',s',ha,hh⟩ := ih
      exact ⟨q',s',ha, (PushdownAutomaton.Step.read h).head hh⟩
  · rintro ⟨q',s',ha,hs⟩
    have H {c : State × List Letter × List Tag} (hs : monitor.Steps c (q',[],s')) :
        RunFrom c.1 c.2.2 c.2.1 := by
      induction hs using Relation.ReflTransGen.head_induction_on with
      | refl => exact .stop ha
      | head h _ ih => cases h with
        | eps h => exact False.elim h
        | read h => exact .go h ih
    exact H hs

theorem monitor_iff {w} : w ∈ monitor.accepts ↔ RunFrom .hub [.zero] w := by
  rw [runFrom_iff, monitor.mem_accepts_iff]
  constructor
  · rintro ⟨q,h,s,hr⟩
    exact ⟨q,s,h,hr⟩
  · rintro ⟨q,s,h,hr⟩
    exact ⟨q,h,s,hr⟩

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Move Vertex

/-- A core walk has a forbidden set (the vertices already visited).
At a missing port, it escapes forever into a fresh tree. -/
inductive Valid : Set Core → Core → List Move → Prop
  | nil {S p} : Valid S p []
  | exit {S p a w} : coreStep p a = none → Valid S p (a :: w)
  | next {S p a w q} : coreStep p a = some q → q ∉ insert p S →
      Valid (insert p S) q w → Valid S p (a :: w)

theorem Valid.step_iff {S p a w q} (h : coreStep p a = some q) :
    Valid S p (a :: w) ↔ q ∉ insert p S ∧ Valid (insert p S) q w := by
  constructor
  · intro j
    cases j with
    | exit e => rw [e] at h; contradiction
    | next e hh hj =>
      cases Option.some.inj (h.symm.trans e)
      exact ⟨hh,hj⟩
  · rintro ⟨hq,hv⟩
    exact .next h hq hv

theorem Trace.start_mem {u v w ls} (h : Trace u w ls v) : u ∈ ls ++ [v] := by
  cases h <;> simp

theorem Valid.trace_iff {old : List Core} {p : Core} {w : List Move} (hp : p ∉ old) :
    Valid {q | q ∈ old} p w ↔
    ∃ v ls, Trace (core p) (w.map Letter.step) ls v ∧ (ls ++ [v]).Nodup ∧
      ∀ q ∈ old, core q ∉ ls ++ [v] := by
  induction w generalizing old p with
  | nil =>
    constructor
    · intro _
      refine ⟨core p, [], .nil _, by simp, ?_⟩
      intro q hq h
      have h' : q = p := by simpa using h
      exact hp (h' ▸ hq)
    · intro _
      exact .nil
  | cons a w ih =>
    cases hq : coreStep p a with
    | none =>
      constructor
      · intro _
        obtain ⟨v,ls,h,nd,hs⟩ :=
          follows_tree_moves (p := ⟨p,a,hq⟩) (v := []) (w := w.map Letter.step) (by aesop)
        refine ⟨tree ⟨p,a,hq⟩ v, core p :: ls, .cons (follow_core_none hq) h, ?_, ?_⟩
        · simp only [List.cons_append,List.nodup_cons]
          refine ⟨fun hm => ?_,nd⟩
          obtain ⟨t,he,_⟩ := hs _ hm
          contradiction
        · intro q hq h
          rcases List.mem_cons.1 h with he | hm
          · have h' := Vertex.core.inj he
            exact hp (h' ▸ hq)
          · obtain ⟨t,he,_⟩ := hs _ hm
            contradiction
      · intro _
        exact .exit hq
    | some q =>
      rw [Valid.step_iff hq]
      have hpc : follow (core p) (.step a) = some (core q) := (follow_core_some ..).2 hq
      have hset : insert p {q | q ∈ old} = {q | q ∈ p :: old} := by ext; simp
      rw [hset]
      constructor
      · rintro ⟨hn,hv⟩
        obtain ⟨v,ls,ht,hnd,havoid⟩ := (ih hn).1 hv
        refine ⟨v,core p :: ls,.cons hpc ht, ?_,?_⟩
        · exact List.nodup_cons.2 ⟨havoid p (by simp),hnd⟩
        · intro r hr hm
          rcases List.mem_cons.1 hm with he | hm
          · exact hp ((Vertex.core.inj he) ▸ hr)
          · exact havoid r (by simp [hr]) hm
      · rintro ⟨v,ls,ht,hnd,havoid⟩
        change Trace (core p) (.step a :: w.map Letter.step) ls v at ht
        cases ht with
        | @cons _ m _ _ _ l ha hs =>
          have he := Option.some.inj (ha.symm.trans hpc)
          cases he
          have hnd' := List.nodup_cons.1 hnd
          have hqmem : core q ∈ l ++ [v] := hs.start_mem
          have hn : q ∉ p :: old := by
            intro hm
            rcases List.mem_cons.1 hm with rfl | hm
            · exact hnd'.1 hqmem
            · exact havoid q hm (by simp [hqmem])
          refine ⟨hn,(ih hn).2 ⟨v,_,hs,hnd'.2,?_⟩⟩
          intro r hr hmr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hnd'.1 hmr
          · exact havoid r hr (by simp [hmr])

def Side.point (s : Side) (h k : ℕ) : Core :=
  match s with
  | .l => ⟨h, min k (h+1), Nat.min_le_right ..⟩
  | .r => ⟨h, h+1-k, by omega⟩

@[simp] theorem Side.point_h (s : Side) (h k : ℕ) : (s.point h k).h = h := by cases s <;> rfl
@[simp] theorem Side.node_h (s : Side) (h : ℕ) : (s.node h).h = h := by cases s <;> rfl
@[simp] theorem Side.point_zero (s : Side) (h : ℕ) : s.point h 0 = s.node h := by
  cases s <;> simp [Side.point,Side.node,L,R]
@[simp] theorem Side.point_last (s : Side) (h : ℕ) : s.point h (h+1) = s.other.node h := by
  cases s <;> simp [Side.point,Side.node,Side.other,L,R]
@[simp] theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl
theorem Side.other_inward (s : Side) : s.other.inward = s.inward.inv := by cases s <;> rfl
theorem Side.nodes_ne (s : Side) (h : ℕ) : s.node h ≠ s.other.node h := by
  cases s <;> simp [Side.node, Side.other,L,R]
@[simp] theorem Side.inward_ne_up (s : Side) : s.inward ≠ up := by cases s <;> decide
@[simp] theorem Side.inward_ne_down (s : Side) : s.inward ≠ down := by cases s <;> decide
@[simp] theorem Side.inward_ne_other (s : Side) : s.inward ≠ s.other.inward := by cases s <;> decide

theorem Side.point_inj {s : Side} {h i j : ℕ} (hi : i ≤ h+1) (hj : j ≤ h+1) :
    s.point h i = s.point h j ↔ i = j := by
  cases s <;> simp [Side.point, Nat.min_eq_left hi, Nat.min_eq_left hj]
  omega

theorem step_in {s : Side} {h k : ℕ} (hk : k < h+1) :
    coreStep (s.point h k) s.inward = some (s.point h (k+1)) := by
  cases s <;> simp [Side.point,Side.inward,coreStep,Nat.min_eq_left (show k ≤ h+1 by omega),
    Nat.min_eq_left (show k+1 ≤ h+1 by omega),hk, show h+1-k ≠ 0 by omega]
  omega

theorem step_out (s : Side) (h : ℕ) : coreStep (s.node h) s.other.inward = none := by
  cases s <;> simp [Side.node,Side.inward,Side.other,coreStep,L,R]

theorem step_up (s : Side) (h : ℕ) : coreStep (s.node h) up = some (s.node (h+1)) := by
  cases s <;> simp [Side.node,coreStep,L,R]

theorem step_down (s : Side) (h : ℕ) : coreStep (s.node (h+1)) down = some (s.node h) := by
  cases s <;> simp [Side.node,coreStep,L,R]

theorem step_down_zero (s : Side) : coreStep (s.node 0) down = none := by
  cases s <;> simp [Side.node,coreStep,L,R]

theorem step_inner_vertical {s : Side} {h k : ℕ} (h₁ : 0 < k) (h₂ : k < h+1) :
    coreStep (s.point h k) up = none ∧ coreStep (s.point h k) down = none := by
  have ha : h+1-k ≠ 0 := by omega
  have hb : h+1-k ≠ h+1 := by omega
  cases s <;> simp [Side.point,coreStep,Nat.min_eq_left (le_of_lt h₂),Nat.ne_of_gt h₁,
    Nat.ne_of_lt h₂, ha,hb]

theorem direction_cases (s : Side) (a : Move) :
    a = up ∨ a = down ∨ a = s.inward ∨ a = s.other.inward := by
  cases s <;> cases a <;> decide

end SawCounterexample

namespace SawCounterexample

open Move Vertex

def Above (floor : Option ℕ) (h : ℕ) : Prop :=
  ∀ n, floor = some n → n < h

@[simp] theorem above_none (h : ℕ) : Above none h := by simp [Above]
@[simp] theorem above_some (n h : ℕ) : Above (some n) h ↔ n < h := by simp [Above]

theorem Above.mono {f : Option ℕ} {a b : ℕ} (h : Above f a) (hab : a ≤ b) : Above f b :=
  fun x he => lt_of_lt_of_le (h x he) hab

structure Ascending (S : Set Core) (s : Side) (h : ℕ) (floor : Option ℕ) : Prop where
  above : Above floor h
  cap : ∀ q ∈ S, q.h < h
  floorVisits : ∀ n, floor = some n → s.node n ∈ S ∧ s.other.node n ∈ S
  interval : ∀ q, Above floor q.h → q.h < h → (q ∈ S ↔ q = s.node q.h)

structure Descending (S : Set Core) (s : Side) (h : ℕ) (floor : Option ℕ) : Prop where
  above : Above floor h
  upVisited : s.node (h+1) ∈ S
  floorVisits : ∀ n, floor = some n → s.node n ∈ S
  interval : ∀ q, Above floor q.h → q.h ≤ h → (q ∈ S ↔ q = s.other.node q.h)

def trail (S : Set Core) (s : Side) (h k : ℕ) : Set Core :=
  {q | q ∈ S ∨ ∃ i < k, q = s.point h i}

@[simp] theorem trail_mem {S : Set Core} {s : Side} {h k : ℕ} {q : Core} :
    q ∈ trail S s h k ↔ q ∈ S ∨ ∃ i < k, q = s.point h i := Iff.rfl

@[simp] theorem trail_zero (S : Set Core) (s : Side) (h : ℕ) : trail S s h 0 = S := by
  ext q; simp

theorem mem_trail_base {S : Set Core} {s : Side} {h k : ℕ} {q : Core} (hq : q ∈ S) :
    q ∈ trail S s h k := Or.inl hq

theorem mem_trail_point {S : Set Core} {s : Side} {h k j : ℕ} (hj : j < k) :
    s.point h j ∈ trail S s h k := Or.inr ⟨j,hj,rfl⟩

theorem trail_next (S : Set Core) (s : Side) (h k : ℕ) :
    insert (s.point h k) (trail S s h k) = trail S s h (k+1) := by
  ext q
  simp only [Set.mem_insert_iff,trail_mem]
  constructor
  · rintro (rfl | hq | ⟨j,hj,rfl⟩)
    · exact Or.inr ⟨k,by omega,rfl⟩
    · exact Or.inl hq
    · exact Or.inr ⟨j,by omega,rfl⟩
  · rintro (hq | ⟨j,hj,rfl⟩)
    · exact Or.inr (Or.inl hq)
    · by_cases e : j = k
      · exact Or.inl (by rw [e])
      · exact Or.inr (Or.inr ⟨j,by omega,rfl⟩)

theorem trail_forward_fresh {S : Set Core} {s : Side} {h k : ℕ} (hl : k ≤ h+1)
    (hs : s.point h k ∉ S) : s.point h k ∉ trail S s h k := by
  rintro (he | ⟨j,hj,he⟩)
  · exact hs he
  · have := (Side.point_inj hl (by omega)).1 he
    omega

theorem trail_backward_visited {S : Set Core} {s : Side} {h k : ℕ} (_hk : k ≠ 0) :
    s.point h (k-1) ∈ trail S s h (k+1) := mem_trail_point (by omega)

theorem step_in_back {s : Side} {h k : ℕ} (hk : 0 < k) (hb : k ≤ h+1) :
    coreStep (s.point h k) s.other.inward = some (s.point h (k-1)) := by
  have he := coreStep_inv (step_in (s := s) (h := h) (k := k-1) (by omega))
  rwa [Nat.sub_add_cancel (by omega), ← Side.other_inward] at he

theorem Ascending.initial (s : Side) : Ascending ∅ s 0 none where
  above := by simp
  cap := by simp
  floorVisits := by simp
  interval := by simp

theorem Ascending.point_fresh {S s h f} (e : Ascending S s h f) (j : ℕ) :
    s.point h j ∉ S := by
  intro hj
  simpa using e.cap _ hj

theorem Ascending.rise {S s h f} (e : Ascending S s h f) :
    Ascending (insert (s.node h) S) s (h+1) f where
  above := e.above.mono (by omega)
  cap := by intro q hq; rcases Set.mem_insert_iff.1 hq with rfl | hq <;> (simp; try have := e.cap q hq; omega)
  floorVisits := by
    intro n hn
    obtain ⟨hl,hr⟩ := e.floorVisits n hn
    exact ⟨Set.mem_insert_of_mem _ hl,Set.mem_insert_of_mem _ hr⟩
  interval := by
    intro q hf hb
    by_cases hh : q.h = h
    · rw [hh]
      have hq : q ∉ S := fun hs => by have := e.cap q hs; omega
      simp [hq]
    · have hq : q ≠ s.node h := fun he => hh (by simp [he])
      simp [Set.mem_insert_iff,hq,e.interval q hf (by omega)]

theorem Ascending.rise_fresh {S s h f} (e : Ascending S s h f) :
    s.node (h+1) ∉ insert (s.node h) S := by
  intro hq
  have h := (e.rise).cap _ hq
  simp at h

theorem Ascending.down_blocked {S s h f} (e : Ascending S s (h+1) f) :
    s.node h ∈ S := by
  by_cases ha : Above f h
  · exact (e.interval _ (by simpa) (by simp)).2 (by simp)
  · cases f with
    | none => simp at ha
    | some m =>
      have hh : m = h := by have := e.above; simp at ha this; omega
      exact (e.floorVisits h (by rw [hh])).1

theorem Ascending.cross_rise {S s h f} (e : Ascending S s h f) :
    Ascending (trail S s h (h+2)) s.other (h+1) (some h) where
  above := by simp
  cap := by
    intro q hq
    rcases trail_mem.1 hq with hq | ⟨i,hi,rfl⟩
    · have := e.cap _ hq; omega
    · simp
  floorVisits := by
    intro n hn
    obtain rfl := Option.some.inj hn
    simp only [Side.other_other]
    constructor
    · rw [← Side.point_last]; exact mem_trail_point (by omega)
    · rw [← Side.point_zero]; exact mem_trail_point (by omega)
  interval := by intro q he hq; simp at he; omega

theorem Ascending.cross_down {S s h f} (e : Ascending S s (h+1) f) (hf : Above f h) :
    Descending (trail S s (h+1) (h+3)) s.other h f where
  above := hf
  upVisited := by rw [← Side.point_last]; exact mem_trail_point (by omega)
  floorVisits := fun n hn => mem_trail_base (e.floorVisits n hn).2
  interval := by
    intro q hq hb
    rw [Side.other_other, ← e.interval q hq (by omega)]
    constructor
    · rintro (hm | ⟨i,hi,rfl⟩)
      · exact hm
      · simp at hb
    · exact mem_trail_base

theorem Ascending.cross_down_blocked {S s h f} (e : Ascending S s (h+1) f)
    (hf : ¬ Above f h) : s.other.node h ∈ trail S s (h+1) (h+3) := by
  cases f with
  | none => simp at hf
  | some n =>
    have he : n = h := by have := e.above; simp at hf this; omega
    exact mem_trail_base (e.floorVisits h (by rw [he])).2

theorem Descending.fresh {S s h f} (e : Descending S s h f) :
    s.node h ∉ S := by
  intro hq
  have ht := (e.interval _ (by simpa using e.above) (by simp)).1 hq
  exact s.nodes_ne h (by simpa using ht)

theorem Descending.point_fresh {S s h f} (e : Descending S s h f) {j : ℕ} (hj : j ≤ h) :
    s.point h j ∉ S := by
  intro hq
  have he := (e.interval _ (by simpa using e.above) (by simp)).1 hq
  rw [Side.point_h, ← Side.point_last] at he
  have := (Side.point_inj (by omega) le_rfl).1 he
  omega

theorem Descending.opposite_visited {S s h f} (e : Descending S s h f) :
    s.other.node h ∈ S :=
  (e.interval _ (by simpa using e.above) (by simp)).2 (by simp)

theorem Descending.fall {S s h f} (e : Descending S s (h+1) f) (hf : Above f h) :
    Descending (insert (s.node (h+1)) S) s h f where
  above := hf
  upVisited := Set.mem_insert _ _
  floorVisits := fun n hn => Set.mem_insert_of_mem _ (e.floorVisits n hn)
  interval := by
    intro q ha hb
    have hne : q ≠ s.node (h+1) := by intro h; rw [h, Side.node_h] at hb; omega
    simp [Set.mem_insert_iff,hne,e.interval _ ha (by omega)]

theorem Descending.down_blocked {S s h f} (e : Descending S s (h+1) f)
    (hf : ¬ Above f h) : s.node h ∈ insert (s.node (h+1)) S := by
  cases f with
  | none => simp at hf
  | some n =>
    have he : n = h := by have := e.above; simp at hf this; omega
    exact Set.mem_insert_of_mem _ (e.floorVisits h (by rw [he]))

end SawCounterexample

namespace SawCounterexample

open Move Vertex

theorem asc_up_iff {S s h f w} (e : Ascending S s h f) :
    Valid S (s.node h) (up :: w) ↔ Valid (insert (s.node h) S) (s.node (h+1)) w := by
  rw [Valid.step_iff (step_up s h)]
  simp [e.rise_fresh]

theorem asc_down_iff {S s h f w} (e : Ascending S s h f) :
    Valid S (s.node h) (down :: w) ↔ h = 0 := by
  cases h with
  | zero => exact ⟨fun _ => rfl, fun _ => .exit (step_down_zero s)⟩
  | succ h =>
    simp [Valid.step_iff (step_down s h), Set.mem_insert_of_mem _ e.down_blocked]

theorem start_in {s : Side} {h : ℕ} : coreStep (s.node h) s.inward = some (s.point h 1) := by
  simpa using (step_in (s := s) (h := h) (k := 0) (by omega))

theorem trail_one (S : Set Core) (s : Side) (h : ℕ) :
    trail S s h 1 = insert (s.node h) S := by
  rw [← trail_next,trail_zero,Side.point_zero]

theorem asc_in_iff {S s h f w} (e : Ascending S s h f) :
    Valid S (s.node h) (s.inward :: w) ↔ Valid (trail S s h 1) (s.point h 1) w := by
  rw [Valid.step_iff start_in, ← trail_one]
  simp [trail_forward_fresh (by omega) (e.point_fresh 1)]

theorem rung_in_iff {S s h f j w} (e : Ascending S s h f) (hj : j < h+1) :
    Valid (trail S s h j) (s.point h j) (s.inward :: w) ↔
      Valid (trail S s h (j+1)) (s.point h (j+1)) w := by
  rw [Valid.step_iff (step_in hj), trail_next]
  simp [trail_forward_fresh (by omega) (e.point_fresh (j+1))]

theorem rung_back_invalid {S s h j w} (hj : 0 < j) (hl : j ≤ h+1) :
    ¬ Valid (trail S s h j) (s.point h j) (s.other.inward :: w) := by
  rw [Valid.step_iff (step_in_back hj hl), trail_next]
  exact fun e => e.1 (trail_backward_visited (by omega))

theorem rung_overlong {S s h w} : Valid (trail S s h (h+1)) (s.point h (h+1)) (s.inward :: w) :=
  .exit (by simpa using (step_out s.other h))

theorem rung_short_up {S s h j w} (h₁ : 0 < j) (h₂ : j < h+1) :
    Valid (trail S s h j) (s.point h j) (up :: w) := .exit (step_inner_vertical h₁ h₂).1

theorem rung_short_down {S s h j w} (h₁ : 0 < j) (h₂ : j < h+1) :
    Valid (trail S s h j) (s.point h j) (down :: w) := .exit (step_inner_vertical h₁ h₂).2

theorem cross_up_iff {S s h f w} (e : Ascending S s h f) :
    Valid (trail S s h (h+1)) (s.point h (h+1)) (up :: w) ↔
      Valid (trail S s h (h+2)) (s.other.node (h+1)) w := by
  have he : coreStep (s.point h (h+1)) up = some (s.other.node (h+1)) := by simp [step_up]
  rw [Valid.step_iff he, trail_next]
  have hn : s.other.node (h+1) ∉ trail S s h (h+2) := by
    intro hm
    have := e.cross_rise.cap _ hm
    simp at this
  simp [hn]

theorem cross_down_iff {S s h f w} (e : Ascending S s (h+1) f) :
    Valid (trail S s (h+1) (h+2)) (s.point (h+1) (h+2)) (down :: w) ↔
      Above f h ∧ Valid (trail S s (h+1) (h+3)) (s.other.node h) w := by
  have he : coreStep (s.point (h+1) (h+2)) down = some (s.other.node h) := by simp [step_down]
  rw [Valid.step_iff he, trail_next]
  by_cases ha : Above f h
  · have hn := (e.cross_down ha).fresh
    simp [ha, hn]
  · have hn := e.cross_down_blocked ha
    simp [ha,hn]

theorem cross_down_zero {S s w} : Valid (trail S s 0 1) (s.point 0 1) (down :: w) :=
  .exit (by simpa using step_down_zero s.other)

theorem desc_down_iff {S s h f w} (e : Descending S s (h+1) f) :
    Valid S (s.node (h+1)) (down :: w) ↔
      Above f h ∧ Valid (insert (s.node (h+1)) S) (s.node h) w := by
  rw [Valid.step_iff (step_down s h)]
  by_cases ha : Above f h
  · have hn := (e.fall ha).fresh
    simp [ha,hn]
  · have hn := e.down_blocked ha
    simp [ha,hn]

theorem desc_up_invalid {S s h f w} (e : Descending S s h f) :
    ¬ Valid S (s.node h) (up :: w) := by
  rw [Valid.step_iff (step_up s h)]
  exact fun he => he.1 (Set.mem_insert_of_mem _ e.upVisited)

theorem lateral_in_iff {S s h f j w} (e : Descending S s h f) (hj : j < h) :
    Valid (trail S s h j) (s.point h j) (s.inward :: w) ↔
      Valid (trail S s h (j+1)) (s.point h (j+1)) w := by
  rw [Valid.step_iff (step_in (by omega)), trail_next]
  have hn := trail_forward_fresh (s := s) (h := h) (k := j+1) (by omega) (e.point_fresh (by omega))
  simp only [hn,not_false_eq_true,true_and]

theorem lateral_final_invalid {S s h f w} (e : Descending S s h f) :
    ¬ Valid (trail S s h h) (s.point h h) (s.inward :: w) := by
  rw [Valid.step_iff (step_in (by omega)), trail_next, Side.point_last]
  exact fun he => he.1 (mem_trail_base e.opposite_visited)

end SawCounterexample

namespace SawCounterexample

open Move Vertex Stage

def plain : ℕ → Tag × List Tag
  | 0 => (.zero, [])
  | n+1 => (.unit, (plain n).1 :: (plain n).2)

def marked (h : ℕ) : Tag × List Tag :=
  ((plain h).1.mark, (plain h).2)

def high (h : ℕ) : ℕ → Tag × List Tag
  | 0 => (.raised, (marked h).1 :: (marked h).2)
  | n+1 => (.unit, (high h n).1 :: (high h n).2)

def tagList (u : Tag × List Tag) := u.1 :: u.2

@[simp] theorem marked_top_marked (h) : (marked h).1.marked = true := by
  cases h <;> rfl
@[simp] theorem top_plain_mark (h) : (plain h).1.marked = false := by cases h <;> rfl
@[simp] theorem top_high_mark (h k) : (high h k).1.marked = false := by cases k <;> rfl

inductive DescStack : Option ℕ → ℕ → Tag × List Tag → Prop
  | plain (h) : DescStack none h (plain h)
  | raised (e n) : DescStack (some e) (e + n + 1) (high e n)

inductive AscStack : Option ℕ → ℕ → Flag → Tag × List Tag → Prop
  | initial (h) : AscStack none h .empty (plain h)
  | one (e h) : AscStack (some e) h .one (plain h)
  | raised (e n) : AscStack (some e) (e+n+1) .pending (high e n)

inductive RungStack : Option ℕ → ℕ → Flag → Tag × List Tag → Prop
  | base {f h a t} : AscStack f h a t → RungStack f h a t
  | choose (f h) : RungStack f h .chosen (marked h)

inductive HeightStack : ℕ → List Tag → Prop
  | zero {g} : g.bottom → HeightStack 0 [g]
  | succ {h g t} : g.bottom = false → HeightStack h t → HeightStack (h+1) (g :: t)

theorem HeightStack.nonempty {h t} (e : HeightStack h t) : t ≠ [] := by
  cases e <;> simp

theorem plain_height (h : ℕ) : HeightStack h (tagList (plain h)) := by
  induction h with
  | zero => exact .zero rfl
  | succ n ih => exact .succ rfl ih

theorem mark_height (h : ℕ) : HeightStack h (tagList (marked h)) := by
  cases h with
  | zero => exact .zero rfl
  | succ n => exact .succ rfl (plain_height n)

theorem high_height (h n : ℕ) : HeightStack (h+n+1) (tagList (high h n)) := by
  induction n with
  | zero => exact .succ rfl (mark_height h)
  | succ n ih => exact .succ rfl ih

theorem DescStack.height {f h t} (e : DescStack f h t) : HeightStack h (tagList t) := by
  cases e with
  | plain => exact plain_height _
  | raised => exact high_height _ _

theorem DescStack.step {f h t} (e : DescStack f h t) :
    (h = 0 ∧ t.1 = .zero) ∨
      (∃ h', h = h'+1 ∧ ¬Above f h' ∧ t.1 = .raised) ∨
      (∃ h' t', h = h'+1 ∧ Above f h' ∧ t.1 ≠ .zero ∧ t.1 ≠ .raised ∧
        t.2 = tagList t' ∧ DescStack f h' t') := by
  cases e with
  | plain h =>
    cases h with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ h => exact Or.inr (Or.inr ⟨h,SawCounterexample.plain h,rfl,by simp,by simp [SawCounterexample.plain],by simp [SawCounterexample.plain],rfl,.plain _⟩)
  | raised e n =>
    cases n with
    | zero => exact Or.inr (Or.inl ⟨e,by omega,by simp,rfl⟩)
    | succ n =>
      exact Or.inr (Or.inr ⟨e+n+1,high e n,by omega,by simp,by simp [high],by simp [high],rfl,.raised _ _⟩)

@[simp] theorem rise_plain (h : ℕ) :
    ((plain h).1.rise, tagList (plain h)) = plain (h+1) := by
  simp [Tag.rise,plain,tagList]

@[simp] theorem rise_marked (h : ℕ) :
    ((marked h).1.rise, tagList (marked h)) = high h 0 := by
  simp [Tag.rise,high,tagList]

@[simp] theorem rise_high (h k : ℕ) :
    ((high h k).1.rise, tagList (high h k)) = high h (k+1) := by
  simp [Tag.rise,high,tagList]

theorem AscStack.rise {f h a t} (e : AscStack f h a t) :
    AscStack f (h+1) a (t.1.rise, tagList t) := by
  cases e with
  | initial => simpa only [rise_plain] using (AscStack.initial (h+1))
  | one n => simpa only [rise_plain] using (AscStack.one n (h+1))
  | raised n k =>
    rw [rise_high]
    rw [show n + k + 1 + 1 = n + (k+1) + 1 by omega]
    exact .raised n (k+1)

theorem AscStack.zero_test {f h a t} (e : AscStack f h a t) : (t.1 = .zero ↔ h = 0) := by
  cases e with
  | initial | one => cases h <;> simp [plain]
  | raised n k => cases k <;> simp [high]

theorem AscStack.nonmarked {f h a t} (e : AscStack f h a t) (ha : a.unmarked) : t = plain h := by
  cases e <;> first | rfl | contradiction

theorem AscStack.unmarked_of_plain_flag {f h a t} (e : AscStack f h a t)
    (ha : a ≠ .pending) : a.unmarked := by
  cases e <;> first | rfl | contradiction

theorem RungStack.rise {f h a t} (e : RungStack f h a t) (hnd : a.cross ≠ .done) :
    AscStack (some h) (h+1) a.cross (t.1.rise, tagList t) := by
  cases e with
  | choose => simpa [Flag.cross] using (AscStack.raised h 0)
  | base e =>
    cases e with
    | initial => simpa [Flag.cross] using (AscStack.one h (h+1))
    | one => simpa [Flag.cross] using (AscStack.one h (h+1))
    | raised => contradiction

theorem RungStack.desc {f h a t} (e : RungStack f h a t) (ha : a = .empty ∨ a = .pending) :
    DescStack f h t := by
  cases e with
  | choose => simp at ha
  | base e => cases e <;> simp_all
              all_goals constructor

theorem runFrom_cons {q g t a w} :
    RunFrom q (g :: t) (a :: w) ↔
      ∃ q' z, (q',z) ∈ moves q a g ∧ RunFrom q' (z ++ t) w := by
  constructor
  · intro h
    cases h with
    | go h j => exact ⟨_,_,h,j⟩
  · rintro ⟨q',z,h,j⟩
    exact .go h j

theorem runFrom_single {q g t a w q' z} (hm : moves q a g = [(q',z)]) :
    RunFrom q (g :: t) (a :: w) ↔ RunFrom q' (z ++ t) w := by
  rw [runFrom_cons,hm]
  simp

theorem tree_accept {g t : _} (w : List Move) : RunFrom .tree (g :: t) (w.map Letter.step) := by
  induction w with
  | nil => exact .stop rfl
  | cons a w ih => exact .go (q' := .tree) (z := [g]) (by simp [moves]) ih

theorem move_ordinary {p side flag s w} (h : RunFrom (.go p side flag) s w) :
    ∃ m : List Move, w = m.map Letter.step := by
  have H {q s w} (hq : q ≠ .hub) (h : RunFrom q s w) : ∃ m : List Move, w = m.map Letter.step := by
    induction h with
    | stop => exact ⟨[],rfl⟩
    | @go q q' g t z a w hm hr ih =>
      have nonHub : q' ≠ .hub := by
        intro he
        subst q'
        cases q with
        | hub => exact hq rfl
        | tree => cases a <;> simp [moves] at hm
        | go p s f =>
          cases p <;> cases a <;> simp only [moves] at hm <;> try simp at hm
          all_goals split_ifs at hm <;> simp_all
      have ha : ∃ a', a = Letter.step a' := by
        cases q with
        | hub => exact (hq rfl).elim
        | tree => cases a <;> simp [moves] at hm ⊢
        | go p s f => cases p <;> cases a <;> simp [moves] at hm ⊢
      obtain ⟨a',rfl⟩ := ha
      obtain ⟨m,rfl⟩ := ih nonHub
      exact ⟨a'::m,rfl⟩
  exact H (by simp) h

theorem HeightStack.pop {h t} (e : HeightStack (h+1) (tagList t)) :
    t.1.bottom = false ∧ ∃ t', t.2 = tagList t' ∧ HeightStack h (tagList t') := by
  obtain ⟨g,l⟩ := t
  change HeightStack (h+1) (g::l) at e
  cases e with
  | succ hg ht =>
    refine ⟨hg,?_⟩
    cases l with
    | nil => exact (ht.nonempty rfl).elim
    | cons a b => exact ⟨(a,b),rfl,ht⟩

theorem HeightStack.bottom {t} (e : HeightStack 0 (tagList t)) : t.1.bottom = true := by
  obtain ⟨g,l⟩ := t
  change HeightStack 0 (g::l) at e
  cases e with
  | zero hg => exact hg

end SawCounterexample

namespace SawCounterexample

open Move Vertex Stage

def Reads (p : Stage) (s : Side) (f : Flag) (t : Tag × List Tag) (w : List Move) :=
  RunFrom (.go p s f) (tagList t) (w.map Letter.step)

theorem reads_cons {p s f t a w} :
    Reads p s f t (a :: w) ↔
      ∃ q z, (q,z) ∈ moves (.go p s f) (.step a) t.1 ∧ RunFrom q (z ++ t.2) (w.map Letter.step) :=
  runFrom_cons

theorem reads_go {p s f t a w p' s' f' t' z} (h : Reads p' s' f' t' w)
    (ht : (State.go p' s' f', z) ∈ moves (.go p s f) (.step a) t.1)
    (he : z ++ t.2 = tagList t') : Reads p s f t (a :: w) :=
  reads_cons.2 ⟨_,_,ht,he.symm ▸ h⟩

theorem reads_exit {p s f t a w}
    (ht : (State.tree, [t.1]) ∈ moves (.go p s f) (.step a) t.1) :
    Reads p s f t (a :: w) :=
  reads_cons.2 ⟨_,_,ht,tree_accept w⟩

theorem reads_nil {p s f t} (ha : accepting (.go p s f)) : Reads p s f t [] := .stop ha

@[simp] theorem up_ne_inward (s : Side) : up ≠ s.inward := Ne.symm s.inward_ne_up
@[simp] theorem down_ne_inward (s : Side) : down ≠ s.inward := Ne.symm s.inward_ne_down

@[simp] theorem inward_other_ne (s : Side) : s.other.inward ≠ s.inward :=
  Ne.symm (Side.inward_ne_other s)

theorem tagList_rise (t : Tag × List Tag) : [t.1.rise, t.1] ++ t.2 = tagList (t.1.rise, tagList t) := rfl
theorem tagList_mark (t : Tag × List Tag) : [t.1.mark] ++ t.2 = tagList (t.1.mark, t.2) := rfl

theorem map_nil_run_accept {q s} (h : RunFrom q s []) : accepting q := by
  cases h with | stop h => exact h

structure Sound (w : List Move) : Prop where
  asc : ∀ {S s h f a t}, Ascending S s h f → AscStack f h a t → Reads .asc s a t w →
    Valid S (s.node h) w
  rung : ∀ {S s h f a t j}, Ascending S s h f → RungStack f h a t →
    0 < j → j ≤ h+1 → Reads .run s a t w → Valid (trail S s h j) (s.point h j) w
  comp : ∀ {S s h f a j k}, Ascending S s h f → 0 < j → j+k = h →
    Reads .compare s a (plain k) w → Valid (trail S s h j) (s.point h j) w
  exact : ∀ {S s h f a}, Ascending S s h f →
    Reads .exactLen s a (plain 0) w → Valid (trail S s h (h+1)) (s.point h (h+1)) w
  desc : ∀ {S s h f a t}, Descending S s h f → DescStack f h t → Reads .desc s a t w →
    Valid S (s.node h) w
  last : ∀ {S s h f a t j k}, Descending S s h f → 0 < j → j+k = h →
    HeightStack k (tagList t) → Reads .lateral s a t w →
    Valid (trail S s h j) (s.point h j) w

theorem plain_bottom_zero (h : ℕ) : (plain h).1.bottom = true ↔ h = 0 := by cases h <;> simp [plain,Tag.bottom]

theorem plain_start_comparison {S s h f a w} (e : Ascending S s h f)
    (ih : Sound w)
    (hr : RunFrom (.go (if (plain h).1.bottom then exactLen else .compare) s a)
      ((if (plain h).1.bottom then [(plain h).1] else []) ++ (plain h).2) (w.map Letter.step)) :
    Valid (trail S s h 1) (s.point h 1) w := by
  cases h with
  | zero => exact ih.exact e hr
  | succ h => exact ih.comp e (by omega) (by omega) hr

theorem sound (w : List Move) : Sound w := by
  induction w with
  | nil => constructor <;> intros <;> exact .nil
  | cons a w ih =>
    constructor
    · intro S s h f flag t e st hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · simp [moves,Prod.mk.injEq] at hm
        obtain ⟨rfl,rfl⟩ := hm
        exact (asc_up_iff e).2 (ih.asc e.rise st.rise hh)
      · have hk : t.1 = .zero := by
          by_contra ht
          simp [moves, ht] at hm
        exact (asc_down_iff e).2 (st.zero_test.1 hk)
      · apply (asc_in_iff e).2
        by_cases hf : flag.unmarked
        · have eplain := st.nonmarked hf
          subst t
          simp [moves, hf, List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with he|he|he
          · obtain ⟨rfl,rfl⟩ := he
            exact ih.rung e (.base st) (by omega) (by omega) hh
          · obtain ⟨rfl,rfl⟩ := he
            exact plain_start_comparison e ih hh
          · obtain ⟨rfl,rfl⟩ := he
            exact ih.rung e (.choose ..) (by omega) (by omega) hh
        · simp [moves, hf, List.mem_cons, Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          exact ih.rung e (.base st) (by omega) (by omega) hh
      · exact .exit (step_out s h)
    · intro S s h f flag t j e st hj hb hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · by_cases ht : j < h+1
        · exact rung_short_up hj ht
        · have he : j = h+1 := by omega
          subst j
          by_cases hf : flag.cross ≠ .done
          · simp [moves, hf, Prod.mk.injEq] at hm
            obtain ⟨rfl,rfl⟩ := hm
            exact (cross_up_iff e).2 (ih.asc e.cross_rise (st.rise hf) hh)
          · simp [moves, hf] at hm
      · by_cases ht : j < h+1
        · exact rung_short_down hj ht
        · have he : j = h+1 := by omega
          subst j
          have hf : flag = .empty ∨ flag = .pending := by
            by_contra hff
            simp [moves,hff] at hm
          rcases (st.desc hf).step with ⟨rfl,hz⟩ | ⟨h',rfl,hbad,hz⟩ | ⟨h',t',rfl,ha,hne,hrise,ht',hs'⟩
          · exact cross_down_zero
          · simp [moves, hf, hz] at hm
          · simp [moves, hf, hne, hrise,Prod.mk.injEq] at hm
            obtain ⟨rfl,rfl⟩ := hm
            rw [List.nil_append,ht'] at hh
            exact (cross_down_iff e).2 ⟨ha,ih.desc (e.cross_down ha) hs' hh⟩
      · by_cases ht : j < h+1
        · simp [moves,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          exact (rung_in_iff e ht).2 (ih.rung e st (by omega) (by omega) hh)
        · have : j = h+1 := by omega
          subst j
          exact rung_overlong
      · simp [moves] at hm
    · intro S s h f flag j k e hj ht hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · exact rung_short_up hj (by omega)
      · exact rung_short_down hj (by omega)
      · apply (rung_in_iff e (by omega)).2
        cases k with
        | zero =>
          simp [moves,plain,Tag.bottom,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          have hh' : j+1=h+1 := by omega
          simpa [hh'] using ih.exact e hh
        | succ k =>
          simp [moves,plain,Tag.bottom,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          exact ih.comp e (by omega) (by omega) hh
      · simp [moves] at hm
    · intro S s h f flag e hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      by_cases ha : a = s.inward
      · subst a
        exact rung_overlong
      · simp [moves,ha] at hm
    · intro S s h f flag t e st hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · simp [moves] at hm
      · rcases st.step with ⟨rfl,hz⟩ | ⟨h',rfl,hbad,hz⟩ | ⟨h',t',rfl,ha,hne,hrise,ht',hs'⟩
        · exact .exit (step_down_zero s)
        · simp [moves,hz] at hm
        · simp [moves,hne,hrise,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          rw [List.nil_append,ht'] at hh
          exact (desc_down_iff e).2 ⟨ha,ih.desc (e.fall ha) hs' hh⟩
      · have hs := st.height
        cases h with
        | zero =>
          simp [moves,hs.bottom] at hm
        | succ h' =>
          obtain ⟨hg,t',ht',hk⟩ := hs.pop
          simp [moves,hg,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          rw [List.nil_append,ht'] at hh
          have hlast := ih.last e (j := 1) (by omega) (by omega) hk hh
          have hv := (lateral_in_iff e (j := 0) (by omega)).2 hlast
          simpa using hv
      · exact .exit (step_out s h)
    · intro S s h f flag t j k e hj he hs hr
      obtain ⟨q,z,hm,hh⟩ := reads_cons.1 hr
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · exact rung_short_up hj (by omega)
      · exact rung_short_down hj (by omega)
      · cases k with
        | zero =>
          simp [moves,hs.bottom] at hm
        | succ k =>
          obtain ⟨hg,t',ht',hk⟩ := hs.pop
          simp [moves,hg,Prod.mk.injEq] at hm
          obtain ⟨rfl,rfl⟩ := hm
          rw [List.nil_append,ht'] at hh
          exact (lateral_in_iff e (by omega)).2 (ih.last e (by omega) (by omega) hk hh)
      · simp [moves] at hm

end SawCounterexample

namespace SawCounterexample

open Move Vertex Stage

def baseFlag : Option ℕ → Flag
  | none => .empty
  | some _ => .one

@[simp] theorem baseFlag_unmarked (f) : (baseFlag f).unmarked = true := by cases f <;> rfl
@[simp] theorem baseFlag_cross (f) : (baseFlag f).cross = .one := by cases f <;> rfl

def Tracks (p : Stage) (s : Side) (f : Option ℕ) (h : ℕ) (w : List Move) :=
  ∃ e k, f = some e ∧ h = e+k+1 ∧ Reads p s .pending (high e k) w

def Compares (s : Side) (f : Flag) (h j : ℕ) (w : List Move) :=
  if j = h+1 then Reads .exactLen s f (plain 0) w else Reads .compare s f (plain (h-j)) w

theorem reads_keep {p s f t a w p' s' f'} (h : Reads p' s' f' t w)
    (ht : (State.go p' s' f', [t.1]) ∈ moves (.go p s f) (.step a) t.1) :
    Reads p s f t (a :: w) :=
  reads_go h ht rfl

theorem reads_push {p s f t a w p' s' f'} (h : Reads p' s' f' (t.1.rise, tagList t) w)
    (ht : (State.go p' s' f', [t.1.rise, t.1]) ∈ moves (.go p s f) (.step a) t.1) :
    Reads p s f t (a :: w) :=
  reads_go h ht rfl

theorem reads_pop {p s f t a w p' s' f' t'} (h : Reads p' s' f' t' w)
    (ht : (State.go p' s' f', []) ∈ moves (.go p s f) (.step a) t.1)
    (he : t.2 = tagList t') : Reads p s f t (a :: w) :=
  reads_go h ht (by simpa only [List.nil_append] using he)

theorem read_rung_in {s f t w} (hr : Reads .run s f t w) : Reads .run s f t (s.inward :: w) :=
  reads_keep hr (by simp [moves])

theorem compares_in {s f h j w} (hj : j < h+1) (hr : Compares s f h (j+1) w) :
    Compares s f h j (s.inward :: w) := by
  rw [Compares,if_neg (by omega)]
  by_cases hk : j = h
  · subst j
    simp [Compares] at hr
    rw [Nat.sub_self]
    exact reads_keep hr (by simp [moves,plain,Tag.bottom])
  · have hn : h-j = (h-(j+1))+1 := by omega
    rw [Compares,if_neg (by omega)] at hr
    rw [hn]
    exact reads_pop hr (by simp [moves,plain,Tag.bottom]) rfl

theorem compares_start {s f h w} (hr : Compares s (baseFlag f) h 1 w) :
    Reads .asc s (baseFlag f) (plain h) (s.inward :: w) := by
  cases h with
  | zero =>
    simp [Compares] at hr
    exact reads_keep hr (by simp [moves,plain,Tag.bottom])
  | succ h =>
    simp only [Compares, if_neg (by omega : 1 ≠ h+1+1),Nat.add_sub_cancel] at hr
    exact reads_pop hr (by simp [moves,plain,Tag.bottom]) rfl

structure Complete (w : List Move) : Prop where
  asc : ∀ {S s h f}, Ascending S s h f → Valid S (s.node h) w →
    Reads .asc s (baseFlag f) (plain h) w ∨ Tracks .asc s f h w
  rung : ∀ {S s h f j}, Ascending S s h f → 0 < j → j ≤ h+1 →
    Valid (trail S s h j) (s.point h j) w →
    Reads .run s (baseFlag f) (plain h) w ∨
    Reads .run s .chosen (marked h) w ∨
    Compares s (baseFlag f) h j w ∨ Tracks .run s f h w
  desc : ∀ {S s h f a t}, Descending S s h f → DescStack f h t → Valid S (s.node h) w →
    Reads .desc s a t w
  last : ∀ {S s h f a t j k}, Descending S s h f → 0 < j → j+k = h →
    HeightStack k (tagList t) → Valid (trail S s h j) (s.point h j) w →
    Reads .lateral s a t w

theorem complete (w : List Move) : Complete w := by
  induction w with
  | nil =>
    constructor <;> intros
    · exact Or.inl (reads_nil rfl)
    · exact Or.inl (reads_nil rfl)
    · exact reads_nil rfl
    · exact reads_nil rfl
  | cons a w ih =>
    constructor
    · intro S s h f e hv
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · rcases ih.asc e.rise ((asc_up_iff e).1 hv) with hp | ⟨m,k,hf,hk,hm⟩
        · exact Or.inl (reads_push (by simpa only [rise_plain] using hp) (by simp [moves]))
        · obtain ⟨rfl⟩ := hf
          cases k with
          | zero =>
            have hp : m < h := by simpa using e.above
            omega
          | succ k =>
            have hh : h = m+k+1 := by omega
            subst h
            right
            refine ⟨m,k,rfl,rfl,reads_push (p' := .asc) (s' := s) (f' := .pending) ?_ (by simp [moves])⟩
            simpa only [rise_high] using hm
      · have hb := (asc_down_iff e).1 hv
        subst h
        exact Or.inl (reads_exit (by simp [moves,plain]))
      · rcases ih.rung e (j := 1) (by omega) (by omega) ((asc_in_iff e).1 hv) with
          hp | hc | hl | ⟨m,k,hf,hk,hm⟩
        · exact Or.inl (reads_keep hp (by simp [moves]))
        · exact Or.inl (reads_go hc (z := [(plain h).1.mark]) (by simp [moves]) rfl)
        · exact Or.inl (compares_start hl)
        · exact Or.inr ⟨m,k,hf,hk,reads_keep hm (by simp [moves])⟩
      · exact Or.inl (reads_exit (by simp [moves]))
    · intro S s h f j e hj hb hv
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · by_cases hf : j = h+1
        · subst j
          rcases ih.asc e.cross_rise ((cross_up_iff e).1 hv) with hp | ⟨m,k,hm,hk,ht⟩
          · left
            refine reads_push (p' := .asc) (s' := s.other) (f' := .one) ?_ (by simp [moves,baseFlag_cross])
            simpa [baseFlag] using hp
          · have hh : m = h := (Option.some.inj hm).symm
            subst m
            have hz : k = 0 := by omega
            subst k
            right; left
            refine reads_push (p' := .asc) (s' := s.other) (f' := .pending) ?_ (by simp [moves,Flag.cross])
            simpa only [rise_marked] using ht
        · right; right; left
          rw [Compares,if_neg hf]
          exact reads_exit (by simp [moves])
      · by_cases hf : j = h+1
        · subst j
          cases h with
          | zero =>
            have hf : f = none := by cases f <;> have ha := e.above <;> simp_all
            subst f
            left
            exact reads_exit (by simp [moves,baseFlag,plain])
          | succ h =>
            obtain ⟨ha,hv'⟩ := (cross_down_iff e).1 hv
            cases f with
            | none =>
              left
              refine reads_pop (ih.desc (e.cross_down ha) (DescStack.plain h) (a := .one) hv') ?_ rfl
              simp [moves,baseFlag,plain,Flag.cross]
            | some m =>
              have ht : m < h := (above_some ..).1 ha
              let k := h-m-1
              have hh : h = m+k+1 := by dsimp [k]; omega
              have hx : DescStack (some m) h (high m k) := hh ▸ DescStack.raised m k
              right; right; right
              refine ⟨m,k+1,rfl,by omega,?_⟩
              exact reads_pop (ih.desc (e.cross_down ha) hx (a := .done) hv')
                (by simp [moves,high,Flag.cross]) rfl
        · right; right; left
          rw [Compares,if_neg hf]
          exact reads_exit (by simp [moves])
      · by_cases hlt : j < h+1
        · rcases ih.rung e (j := j+1) (by omega) (by omega) ((rung_in_iff e hlt).1 hv) with
            hp | hc | hl | ⟨m,k,hf,hk,hm⟩
          · exact Or.inl (read_rung_in hp)
          · exact Or.inr (Or.inl (read_rung_in hc))
          · exact Or.inr (Or.inr (Or.inl (compares_in hlt hl)))
          · exact Or.inr (Or.inr (Or.inr ⟨m,k,hf,hk,read_rung_in hm⟩))
        · have hf : j = h+1 := by omega
          subst j
          right; right; left
          rw [Compares,if_pos rfl]
          exact reads_exit (by simp [moves])
      · exact (rung_back_invalid hj hb hv).elim
    · intro S s h f flag t e st hv
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · exact (desc_up_invalid e hv).elim
      · rcases st.step with ⟨rfl,hz⟩ | ⟨h',rfl,hbad,hz⟩ | ⟨h',t',rfl,ha,hne,hrise,ht',hs'⟩
        · exact reads_exit (by simp [moves,hz])
        · exact (hbad ((desc_down_iff e).1 hv).1).elim
        · have hnext := ((desc_down_iff e).1 hv).2
          exact reads_pop (ih.desc (e.fall ha) hs' (a := flag) hnext) (by simp [moves,hne,hrise]) ht'
      · cases h with
        | zero =>
          apply False.elim
          apply (lateral_final_invalid e)
          simpa using hv
        | succ h =>
          have hv' : Valid (trail S s (h+1) 1) (s.point (h+1) 1) w := by
            apply (lateral_in_iff e (j := 0) (by omega)).1
            simpa using hv
          obtain ⟨hg,t',ht',hk⟩ := st.height.pop
          exact reads_pop (ih.last e (a := flag) (j := 1) (by omega) (by omega) hk hv')
            (by simp [moves,hg]) ht'
      · exact reads_exit (by simp [moves])
    · intro S s h f flag t j k e hj he hs hv
      rcases direction_cases s a with rfl|rfl|rfl|rfl
      · exact reads_exit (by simp [moves])
      · exact reads_exit (by simp [moves])
      · cases k with
        | zero =>
          have h' : j = h := by omega
          subst j
          exact (lateral_final_invalid e hv).elim
        | succ k =>
          have hv' := (lateral_in_iff e (by omega : j < h)).1 hv
          obtain ⟨hg,t',ht',hk⟩ := hs.pop
          exact reads_pop (ih.last e (a := flag) (by omega) (by omega) hk hv') (by simp [moves,hg]) ht'
      · exact (rung_back_invalid hj (by omega) hv).elim

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Move Vertex Stage

theorem Trace.no_hub_of_ordinary {u v w ls}
    (ht : Trace u w ls v) (hu : u ≠ hub) (hw : ∀ a ∈ w, ∃ d, a = Letter.step d) :
    hub ∉ ls ++ [v] := by
  induction ht with
  | nil => simpa [eq_comm] using hu
  | @cons u m v a w ls h hs ih =>
    obtain ⟨b,rfl⟩ := hw a (by simp)
    have hm : m ≠ hub := by
      intro he
      subst m
      cases u with
      | hub => exact hu rfl
      | tree => simp [follow] at h
      | core p =>
        cases e : coreStep p b <;> simp [follow,e] at h
    simp only [List.cons_append,List.mem_cons,not_or]
    exact ⟨Ne.symm hu, ih hm (by intro a ha; exact hw a (by simp [ha]))⟩

theorem Trace.tree_ordinary {u v w ls parent}
    (ht : Trace u w ls v) (hprev : follow u .back = some parent)
    (hpar : parent ∉ ls ++ [v]) (hn : (ls ++ [v]).Nodup) :
    ∃ m : List Move, w = m.map Letter.step := by
  induction ht generalizing parent with
  | nil => exact ⟨[],rfl⟩
  | @cons u o v a w ls h hs ih =>
    cases u with
    | hub => simp [follow] at hprev
    | core p => simp [follow] at hprev
    | tree plug tail =>
      cases a with
      | toL | toR | home => simp [follow] at h
      | back =>
        have he := Option.some.inj (hprev.symm.trans h)
        subst parent
        exact (hpar (by simp [hs.start_mem])).elim
      | step b =>
        have he : tree plug (b::tail) = o := by simpa [follow] using h
        subst o
        have hnd := List.nodup_cons.1 hn
        obtain ⟨m,rfl⟩ := ih rfl hnd.1 hnd.2
        exact ⟨b :: m,rfl⟩

theorem Trace.core_ordinary {u v w ls}
    (ht : Trace u w ls v) (hc : ∃ p, u = core p)
    (hhub : hub ∉ ls ++ [v]) (hn : (ls ++ [v]).Nodup) :
    ∃ m : List Move, w = m.map Letter.step := by
  induction ht with
  | nil => exact ⟨[],rfl⟩
  | @cons u o v a w ls h hs ih =>
    obtain ⟨p,rfl⟩ := hc
    have nd := List.nodup_cons.1 hn
    have nh : hub ∉ ls ++ [v] := by
      intro hm
      exact hhub (by simp [hm])
    cases a with
    | toL | toR | back => simp [follow] at h
    | home =>
      have he := follow_home_arrival h
      subst o
      exact (nh hs.start_mem).elim
    | step b =>
      cases e : coreStep p b with
      | none =>
        have he := Option.some.inj (h.symm.trans (follow_core_none e))
        cases he
        obtain ⟨m,rfl⟩ := hs.tree_ordinary rfl nd.1 nd.2
        exact ⟨b :: m,rfl⟩
      | some q =>
        have he := Option.some.inj (h.symm.trans ((follow_core_some ..).2 e))
        cases he
        obtain ⟨m,rfl⟩ := ih ⟨q,rfl⟩ nh nd.2
        exact ⟨b :: m,rfl⟩

theorem valid_iff_support {s : Side} {w : List Move} :
    Valid ∅ (s.node 0) w ↔
      ∃ v ls, Trace (core (s.node 0)) (w.map Letter.step) ls v ∧ (ls ++ [v]).Nodup := by
  simpa using (Valid.trace_iff (old := []) (p := s.node 0) (w := w) (by simp))

theorem reads_origin {s : Side} {w : List Move} :
    Reads .asc s .empty (plain 0) w ↔ Valid ∅ (s.node 0) w := by
  constructor
  · exact (sound w).asc (Ascending.initial s) (.initial 0)
  · intro h
    rcases (complete w).asc (Ascending.initial s) h with ha | ⟨_,_,he,_⟩
    · exact ha
    · contradiction

theorem hub_reads (s : Side) (w : List Letter) :
    RunFrom .hub [.zero] (s.port :: w) ↔ RunFrom (.go .asc s .empty) [.zero] w := by
  cases s with
  | l => exact runFrom_single (q' := .go .asc .l .empty) (z := [.zero]) rfl
  | r => exact runFrom_single (q' := .go .asc .r .empty) (z := [.zero]) rfl

theorem monitor_eq_hub : monitor.accepts = selfAvoidingLanguage graph label hub := by
  ext w
  rw [monitor_iff,path_iff_trace]
  cases w with
  | nil =>
    exact ⟨fun _ => ⟨hub,[],.nil _,by simp⟩, fun _ => .stop rfl⟩
  | cons a w =>
    constructor
    · intro hr
      have ha : ∃ s : Side, a = s.port := by
        obtain ⟨q,z,hz,_⟩ := runFrom_cons.1 hr
        cases a <;> simp [moves] at hz
        · exact ⟨.l,rfl⟩
        · exact ⟨.r,rfl⟩
      obtain ⟨s,rfl⟩ := ha
      have hr := (hub_reads s w).1 hr
      obtain ⟨m,rfl⟩ := move_ordinary hr
      obtain ⟨v,ls,ht,hnd⟩ := valid_iff_support.1 (reads_origin.1 hr)
      have hh : follow hub s.port = some (core (s.node 0)) := by cases s <;> rfl
      refine ⟨v,hub::ls,.cons hh ht,List.nodup_cons.2 ⟨?_,hnd⟩⟩
      exact ht.no_hub_of_ordinary (by simp) (by intro a ha; aesop)
    · rintro ⟨v,ls,ht,hn⟩
      cases ht with
      | @cons _ m _ b _ ls h hj =>
        have hh : a = .toL ∨ a = .toR := by cases a <;> simp [follow] at h ⊢
        obtain ⟨s,hs⟩ : ∃ s : Side, a = s.port := by
          rcases hh with rfl|rfl
          · exact ⟨.l,rfl⟩
          · exact ⟨.r,rfl⟩
        subst a
        have hp : follow hub s.port = some (core (s.node 0)) := by cases s <;> rfl
        have he := Option.some.inj (h.symm.trans hp)
        cases he
        have hnd := List.nodup_cons.1 hn
        obtain ⟨d,rfl⟩ := hj.core_ordinary ⟨_,rfl⟩ hnd.1 hnd.2
        have hv : Valid ∅ (s.node 0) d := valid_iff_support.2 ⟨_,_,hj,hnd.2⟩
        exact (hub_reads s _).2 (reads_origin.2 hv)

end SawCounterexample

namespace SawCounterexample

open OMA.S_mo_364657
open Vertex
open ContextFreeGrammar
open ContextFreeRule

def renameSym {A B N : Type*} (e : A ≃ B) : Symbol A N → Symbol B N
  | .terminal a => .terminal (e a)
  | .nonterminal n => .nonterminal n

@[simp] theorem renameSym_terminal {A B N : Type*} (e : A ≃ B) (a : A) :
    renameSym e (Symbol.terminal a : Symbol A N) = Symbol.terminal (e a) := rfl

@[simp] theorem renameSym_nonterminal {A B N : Type*} (e : A ≃ B) (n : N) :
    renameSym e (Symbol.nonterminal n : Symbol A N) = Symbol.nonterminal n := rfl

@[simp] theorem renameSym_inv {A B N : Type*} (e : A ≃ B) (a : Symbol A N) :
    renameSym e.symm (renameSym e a) = a := by cases a <;> simp

@[simp] theorem renameSym_sinv {A B N : Type*} (e : A ≃ B) (a : Symbol B N) :
    renameSym e (renameSym e.symm a) = a := by cases a <;> simp

@[simp] theorem map_renameSym_inv {A B N : Type*} (e : A ≃ B) (w : List (Symbol A N)) :
    (w.map (renameSym e)).map (renameSym e.symm) = w := by induction w <;> simp_all

@[simp] theorem map_renameSym_sinv {A B N : Type*} (e : A ≃ B) (w : List (Symbol B N)) :
    (w.map (renameSym e.symm)).map (renameSym e) = w := by induction w <;> simp_all

def renameRule {A B N : Type*} (e : A ≃ B) : ContextFreeRule A N ↪ ContextFreeRule B N where
  toFun r := ⟨r.input,r.output.map (renameSym e)⟩
  inj' := by
    intro a b h
    apply ContextFreeRule.ext
    · exact congrArg (fun r : ContextFreeRule B N => r.input) h
    · have he := congrArg (fun r : ContextFreeRule B N => r.output.map (renameSym e.symm)) h
      change (a.output.map (renameSym e)).map (renameSym e.symm) =
        (b.output.map (renameSym e)).map (renameSym e.symm) at he
      simpa only [map_renameSym_inv] using he

def renameGrammar {A B : Type*} (e : A ≃ B) (g : ContextFreeGrammar A) :
    ContextFreeGrammar B := ⟨g.NT,g.initial,g.rules.map (renameRule e)⟩

theorem rename_rewrites {A B N : Type*} (e : A ≃ B) (r : ContextFreeRule A N)
    {w z : List (Symbol A N)} (h : r.Rewrites w z) :
    (renameRule e r).Rewrites (w.map (renameSym e)) (z.map (renameSym e)) := by
  obtain ⟨p,q,rfl,rfl⟩ := h.exists_parts
  apply rewrites_iff.2
  refine ⟨p.map (renameSym e),q.map (renameSym e),?_,?_⟩
  · simp [List.map_append,renameRule]; rfl
  · simp [List.map_append,renameRule]; rfl

theorem unrename_rewrites {A B N : Type*} (e : A ≃ B) (r : ContextFreeRule A N)
    {w z : List (Symbol B N)} (h : (renameRule e r).Rewrites w z) :
    r.Rewrites (w.map (renameSym e.symm)) (z.map (renameSym e.symm)) := by
  obtain ⟨p,q,rfl,rfl⟩ := h.exists_parts
  apply rewrites_iff.2
  refine ⟨p.map (renameSym e.symm),q.map (renameSym e.symm),?_,?_⟩
  · simp [List.map_append,renameRule]; rfl
  · have hh : (renameRule e r).output = r.output.map (renameSym e) := rfl
    simp only [List.map_append,hh,map_renameSym_inv]

theorem rename_produces {A B : Type*} (e : A ≃ B) (g : ContextFreeGrammar A)
    {w z : List (Symbol A g.NT)} (h : g.Produces w z) :
    (renameGrammar e g).Produces (w.map (renameSym e)) (z.map (renameSym e)) := by
  obtain ⟨r,hr,hz⟩ := h
  exact ⟨renameRule e r, Finset.mem_map.2 ⟨r,hr,rfl⟩, rename_rewrites e r hz⟩

theorem unrename_produces {A B : Type*} (e : A ≃ B) (g : ContextFreeGrammar A)
    {w z : List (Symbol B g.NT)} (h : (renameGrammar e g).Produces w z) :
    g.Produces (w.map (renameSym e.symm)) (z.map (renameSym e.symm)) := by
  obtain ⟨r,hr,hz⟩ := h
  change r ∈ g.rules.map (renameRule e) at hr
  obtain ⟨r₀,hr₀,he⟩ := Finset.mem_map.1 hr
  exact ⟨r₀,hr₀,unrename_rewrites e r₀ (he.symm ▸ hz)⟩

theorem rename_derives {A B : Type*} (e : A ≃ B) (g : ContextFreeGrammar A)
    {w z : List (Symbol A g.NT)} :
    g.Derives w z ↔ (renameGrammar e g).Derives (w.map (renameSym e)) (z.map (renameSym e)) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans_produces (rename_produces e g h)
  · intro h
    have H {u v : List (Symbol B g.NT)} (h : (renameGrammar e g).Derives u v) :
        g.Derives (u.map (renameSym e.symm)) (v.map (renameSym e.symm)) := by
      induction h with
      | refl => exact .refl _
      | tail _ h ih => exact ih.trans_produces (unrename_produces e g h)
    have hh := H (u := w.map (renameSym e)) (v := z.map (renameSym e)) h
    rwa [map_renameSym_inv,map_renameSym_inv] at hh

theorem cf_equiv {A B : Type*} (e : A ≃ B) (L : Language A) :
    L.IsContextFree ↔ Language.IsContextFree (fun w : List B => w.map e.symm ∈ L) := by
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨renameGrammar e g,?_⟩
    ext w
    change (w ∈ (renameGrammar e g).language ↔ w.map e.symm ∈ g.language)
    rw [mem_language_iff,mem_language_iff,rename_derives e g]
    simp [renameGrammar,List.map_map,Function.comp_def]
  · rintro ⟨g,hg⟩
    refine ⟨renameGrammar e.symm g,?_⟩
    ext w
    have he : w.map e ∈ g.language ↔ w ∈ L := by
      rw [hg]
      change (w.map e).map e.symm ∈ L ↔ w ∈ L
      simp [List.map_map,Function.comp_def]
    rw [← he]
    simp only [mem_language_iff]
    have hr := rename_derives e.symm g (w := [Symbol.nonterminal g.initial])
      (z := (w.map e).map Symbol.terminal)
    simpa [renameGrammar,List.map_map,Function.comp_def] using hr.symm

universe uLiftVertex uLiftLetter

abbrev liftedGraph : SimpleGraph (ULift.{uLiftVertex} Vertex) := graph.comap ULift.down

abbrev liftedIso : liftedGraph.{uLiftVertex} ≃g graph :=
  SimpleGraph.Iso.comap Equiv.ulift graph

noncomputable def liftedLabel (e : liftedGraph.{uLiftVertex}.Dart) : ULift.{uLiftLetter} Letter :=
  ⟨label (liftedIso.toHom.mapDart e)⟩

theorem lifted_neighbor (w : ULift.{uLiftVertex} Vertex) : Finite (liftedGraph.neighborSet w) := by
  let f : liftedGraph.neighborSet w → graph.neighborSet w.down := fun z => ⟨z.val.down,z.prop⟩
  have := finite_neighbor w.down
  exact Finite.of_injective f (fun a b he => Subtype.ext (ULift.ext _ _ (congrArg Subtype.val he)))

theorem lifted_dart_inj (a b : liftedGraph.{uLiftVertex}.Dart) (hf : a.fst = b.fst)
    (hl : liftedLabel.{uLiftVertex,uLiftLetter} a = liftedLabel.{uLiftVertex,uLiftLetter} b) : a = b := by
  have eq := dart_label_inj (d := liftedIso.toHom.mapDart a) (e := liftedIso.toHom.mapDart b)
    (congrArg ULift.down hf) (congrArg ULift.down hl)
  exact SimpleGraph.Dart.ext a b
    (Prod.ext hf (Equiv.ulift.injective (congrArg (fun e : graph.Dart => e.snd) eq)))

theorem lift_language (o : Vertex) :
    selfAvoidingLanguage liftedGraph.{uLiftVertex} liftedLabel.{uLiftVertex,uLiftLetter} (ULift.up o) =
      {w : List (ULift.{uLiftLetter} Letter) | w.map ULift.down ∈ selfAvoidingLanguage graph label o} := by
  ext w
  constructor
  · rintro ⟨v,p,hp,rfl⟩
    refine ⟨v.down, p.map liftedIso.toHom, hp.map liftedIso.injective, ?_⟩
    calc
      _ = (p.darts.map liftedIso.toHom.mapDart).map label :=
        congrArg (List.map label) (SimpleGraph.Walk.darts_map liftedIso.toHom p)
      _ = _ := by simp only [List.map_map]; rfl
  · rintro ⟨v,p,hp,hw⟩
    refine ⟨ULift.up v, p.map liftedIso.symm.toHom, hp.map liftedIso.symm.injective, ?_⟩
    have hcomp (d : graph.Dart) :
        liftedLabel.{uLiftVertex,uLiftLetter} (liftedIso.symm.toHom.mapDart d) = ULift.up (label d) := by
      cases d
      rfl
    calc
      _ = (p.darts.map liftedIso.symm.toHom.mapDart).map liftedLabel :=
        congrArg (List.map liftedLabel) (SimpleGraph.Walk.darts_map liftedIso.symm.toHom p)
      _ = (p.darts.map label).map ULift.up := by simp only [List.map_map, Function.comp_def,hcomp]
      _ = w := by rw [hw]; simp [List.map_map, Function.comp_def]

end SawCounterexample

open OMA.S_mo_364657 SawCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364657.main) := by
  intro h
  have hc : (selfAvoidingLanguage graph label Vertex.hub).IsContextFree :=
    monitor_eq_hub ▸ cf_monitor
  have hcl : (selfAvoidingLanguage liftedGraph liftedLabel (ULift.up Vertex.hub)).IsContextFree := by
    rw [lift_language]
    exact (cf_equiv Equiv.ulift.symm _).1 hc
  have hn := h (ULift Vertex) (ULift Letter) liftedGraph liftedLabel
    (liftedIso.connected_iff.2 graph_connected) lifted_neighbor lifted_dart_inj
    (ULift.up Vertex.hub) (ULift.up (Vertex.core (L 0))) hcl
  rw [lift_language] at hn
  exact nonCF_left ((cf_equiv Equiv.ulift.symm _).2 hn)

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
