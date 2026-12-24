import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Matching

/-
Hamiltonian paths in (K2 ∪ P3)-free graphs with connectivity at least three and induced trees on at
most connectivity plus two vertices.

The declarations in namespaces K3, K3.CoverProof and K3.Imported are extracted (unused declarations
and comments removed) from David Torcivia's Lean formalisation, kappa3/lean, of
https://github.com/davidtorcivia/conjecture-199 (doi 10.5281/zenodo.24703991), under this licence:

MIT License

Copyright (c) 2026 David Torcivia

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The declarations in namespace ThmA (the (K2 ∪ P3)-free theorem) were added on top of it by the AI agents
of the submitter: the theorem and its proof by Antigravity (gemini-4-neon), this single-file assembly by
Claude Code.
-/

-- module K3.Defs
section

open SimpleGraph
namespace K3
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
open scoped Classical

def Traceable (G : SimpleGraph V) : Prop :=
  ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian

def TreeOn (G : SimpleGraph V) (S : Finset V) : Prop := (G.induce (S : Set V)).IsTree

def ConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected

def Anticomplete (G : SimpleGraph V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

def Clique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y

def Independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def mask (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  S.filter (G.Adj x)

def boundary (G : SimpleGraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y

def IsComponent (G : SimpleGraph V) (S H : Finset V) : Prop :=
  H ⊆ S ∧ ConnectedOn G H ∧ ∀ x ∈ H, ∀ y ∈ S, G.Adj x y → y ∈ H

def components (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  Finset.univ.filter (IsComponent G S)

def PathList (G : SimpleGraph V) (q : List V) : Prop :=
  q ≠ [] ∧ q.Nodup ∧ q.IsChain G.Adj

def Ends (q : List V) (x y : V) : Prop := q.head? = some x ∧ q.getLast? = some y

def CycleList (G : SimpleGraph V) (q : List V) : Prop :=
  3 ≤ q.length ∧ PathList G q ∧ ∀ x y, Ends q x y → G.Adj y x

def rotate (q : List V) (i : ℕ) : List V := q.take (i + 1) ++ (q.drop (i + 1)).reverse

inductive Move (G : SimpleGraph V) : List V → List V → Prop
  | reverse (q) : Move G q q.reverse
  | rotation (q) (i : ℕ) (h : i + 2 < q.length)
      (edge : G.Adj q[i] q[q.length - 1]) : Move G q (rotate q i)

inductive Closure (G : SimpleGraph V) (q₀ : List V) : List V → Prop
  | base : Closure G q₀ q₀
  | step {q r} : Closure G q₀ q → Move G q r → Closure G q₀ r

def endSet (G : SimpleGraph V) (q₀ : List V) : Finset V :=
  Finset.univ.filter fun x => ∃ q, Closure G q₀ q ∧
    (q.head? = some x ∨ q.getLast? = some x)

def plus (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | some x, some y => G.Adj x y
    | _, _ => True
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp_all; exact h.symm⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

structure TwoFactor (G : SimpleGraph V) where
  graph : SimpleGraph V
  subgraph : graph ≤ G
  regular : ∀ v, Nat.card {w // graph.Adj v w} = 2

def TwoFactor.count {G : SimpleGraph V} (F : TwoFactor G) : ℕ :=
  Nat.card F.graph.ConnectedComponent

def TwoFactor.Minimum {G : SimpleGraph V} (F : TwoFactor G) : Prop :=
  ∀ F' : TwoFactor G, F.count ≤ F'.count

structure Cover (G : SimpleGraph V) where
  path : List V
  cycles : List (List V)
  path_valid : PathList G path
  cycles_valid : ∀ c ∈ cycles, CycleList G c
  partition : (path ++ cycles.flatten).Nodup
  spanning : ∀ v, v ∈ path ++ cycles.flatten

def ListEdge (q : List V) (x y : V) : Prop :=
  (x, y) ∈ q.zip q.tail ∨ (y, x) ∈ q.zip q.tail

def CycleEdge (q : List V) (x y : V) : Prop :=
  ListEdge q x y ∨ Ends q x y ∨ Ends q y x

namespace Setup
variable {G : SimpleGraph V}

def IsRun (q : List V) (H : Finset V) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ q.length ∧
  (∀ k (hk : k < q.length), i ≤ k → k < j → q[k] ∈ H) ∧
  (∀ k (hk : k < q.length), k + 1 = i → q[k] ∉ H) ∧
  (∀ hj : j < q.length, q[j] ∉ H)

def runs (q : List V) (H : Finset V) : Finset (ℕ × ℕ) :=
  ((Finset.range (q.length + 1)).product (Finset.range (q.length + 1))).filter
    fun ij => IsRun q H ij.1 ij.2

def blocks (H : Finset V) (q : List V) : ℕ := (runs q H).card

end Setup
end
end K3

end

-- module K3.TutteTwoFactor
section

namespace K3.CoverProof
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def crossEdges (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun e => G.Adj e.1 e.2).card

def residualComponents (G : SimpleGraph V) (S T : Finset V) : Finset (Finset V) :=
  components G (Finset.univ \ (S ∪ T))

def oddCount (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((residualComponents G S T).filter fun C => Odd (crossEdges G C T)).card

def zeroCount (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ((residualComponents G S T).filter fun C => crossEdges G C T = 0).card

def degreeOutside (G : SimpleGraph V) (S : Finset V) (t : V) : ℕ :=
  ((Finset.univ \ S).filter (G.Adj t)).card

def delta (G : SimpleGraph V) (S T : Finset V) : ℤ :=
  2 * (S.card : ℤ) - 2 * T.card + (∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T

def deltaStar (G : SimpleGraph V) (S T : Finset V) : ℤ :=
  delta G S T - 2 * zeroCount G S T

theorem deltaStar_le_delta (G : SimpleGraph V) (S T : Finset V) :
    deltaStar G S T ≤ delta G S T := by
  unfold deltaStar
  have : 0 ≤ (zeroCount G S T : ℤ) := Int.natCast_nonneg _
  omega

abbrev Port (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}
abbrev GadgetVertex (G : SimpleGraph V) := (V × Fin 2) ⊕ Port G

def matchingGadget (G : SimpleGraph V) : SimpleGraph (GadgetVertex G) where
  Adj a b := match a, b with
    | .inl s, .inr e => s.1 = e.val.1
    | .inr e, .inl s => s.1 = e.val.1
    | .inr e, .inr f => e.val.1 = f.val.2 ∧ e.val.2 = f.val.1
    | .inl _, .inl _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all [eq_comm]⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl s => exact id
    | inr e => exact fun h => e.property.ne h.1⟩

theorem matching_of_involution {W : Type*} (H : SimpleGraph W) (f : W → W)
    (hf : Function.Involutive f) (ha : ∀ x, H.Adj x (f x)) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  let M : H.Subgraph := {
    verts := Set.univ
    Adj := fun x y => f x = y
    adj_sub := fun {x y} h => h ▸ ha x
    symm := ⟨fun x y h => by rw [← h, hf]⟩
    edge_vert := fun _ => Set.mem_univ _ }
  refine ⟨M, ?_, fun _ => Set.mem_univ _⟩
  intro x _
  exact ⟨f x, rfl, fun y hy => Eq.symm hy⟩

theorem gadget_matching_of_factor (G : SimpleGraph V) (F : TwoFactor G) :
    ∃ M : (matchingGadget G).Subgraph, M.IsPerfectMatching := by
  let e (v : V) : Fin 2 ≃ {w // F.graph.Adj v w} :=
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using F.regular v)).symm
  let f : GadgetVertex G → GadgetVertex G := fun a => match a with
    | .inl s => .inr ⟨(s.1, (e s.1 s.2).val), F.subgraph (e s.1 s.2).property⟩
    | .inr p => if h : F.graph.Adj p.val.1 p.val.2 then
        .inl (p.val.1, (e p.val.1).symm ⟨p.val.2, h⟩)
      else .inr ⟨(p.val.2, p.val.1), p.property.symm⟩
  apply matching_of_involution (matchingGadget G) f
  · intro a
    cases a with
    | inl s =>
      simp only [f, dif_pos (e s.1 s.2).property]
      have h : (⟨(e s.1 s.2).val, (e s.1 s.2).property⟩ : {w // F.graph.Adj s.1 w}) = e s.1 s.2 := rfl
      rw [h, Equiv.symm_apply_apply]
    | inr p =>
      by_cases h : F.graph.Adj p.val.1 p.val.2
      · simp only [f, dif_pos h, Equiv.apply_symm_apply]
      · have h' : ¬ F.graph.Adj p.val.2 p.val.1 := fun hh => h hh.symm
        simp only [f, dif_neg h, dif_neg h']
  · intro a
    cases a with
    | inl s => rfl
    | inr p =>
      by_cases h : F.graph.Adj p.val.1 p.val.2
      · simp only [f, dif_pos h, matchingGadget]
      · simp only [f, dif_neg h, matchingGadget]
        exact ⟨trivial, trivial⟩

theorem slot_partner (G : SimpleGraph V) (M : (matchingGadget G).Subgraph)
    (hM : M.IsPerfectMatching) (v : V) (i : Fin 2) :
    ∃ w, ∃ h : G.Adj v w, M.Adj (.inl (v, i)) (.inr ⟨(v, w), h⟩) := by
  obtain ⟨z, hz, _⟩ := hM.1 (hM.2 (.inl (v, i)))
  cases z with
  | inl s => exact (M.adj_sub hz).elim
  | inr p =>
    have hp : v = p.val.1 := M.adj_sub hz
    rcases p with ⟨⟨a, b⟩, hab⟩
    dsimp at hp
    subst a
    exact ⟨b, hab, hz⟩

theorem factor_of_gadget_matching (G : SimpleGraph V) (M : (matchingGadget G).Subgraph)
    (hM : M.IsPerfectMatching) : Nonempty (TwoFactor G) := by
  let H : SimpleGraph V := {
    Adj := fun v w => ∃ h : G.Adj v w,
      ¬ M.Adj (.inr ⟨(v, w), h⟩) (.inr ⟨(w, v), h.symm⟩)
    symm := ⟨fun v w ⟨h, hn⟩ => ⟨h.symm, fun hh => hn hh.symm⟩⟩
    loopless := ⟨fun v ⟨h, _⟩ => G.irrefl h⟩ }
  refine ⟨⟨H, fun {v w} h => h.choose, ?_⟩⟩
  intro v
  have existsSlot : ∀ w, H.Adj v w → ∃ i : Fin 2,
      ∃ h : G.Adj v w, M.Adj (.inl (v, i)) (.inr ⟨(v, w), h⟩) := by
    rintro w ⟨h, hn⟩
    obtain ⟨z, hz, _⟩ := hM.1 (hM.2 (.inr ⟨(v, w), h⟩))
    cases z with
    | inl s =>
      have hs : s.1 = v := M.adj_sub hz
      rcases s with ⟨a, i⟩
      dsimp at hs
      subst a
      exact ⟨i, h, hz.symm⟩
    | inr p =>
      have hp : v = p.val.2 ∧ w = p.val.1 := M.adj_sub hz
      have he : p = ⟨(w, v), h.symm⟩ := Subtype.ext (Prod.ext hp.2.symm hp.1.symm)
      exact (hn (he ▸ hz)).elim
  choose n hn hm using slot_partner G M hM v
  have hnH : ∀ i, H.Adj v (n i) := by
    intro i
    refine ⟨hn i, ?_⟩
    intro hbad
    have he := hM.1.eq_of_adj_left (hm i).symm hbad
    cases he
  let f : Fin 2 → {w // H.Adj v w} := fun i => ⟨n i, hnH i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have he : n i = n j := congrArg Subtype.val hij
      have hp : (⟨(v, n i), hn i⟩ : Port G) = ⟨(v, n j), hn j⟩ :=
        Subtype.ext (Prod.ext rfl he)
      have hh := hM.1.eq_of_adj_right (hm i) (hp.symm ▸ hm j)
      exact congrArg Prod.snd (Sum.inl.inj hh)
    · intro w
      obtain ⟨i, h, hi⟩ := existsSlot w w.property
      have hh := hM.1.eq_of_adj_left (hm i) hi
      refine ⟨i, Subtype.ext ?_⟩
      exact congrArg (fun p : Port G => p.val.2) (Sum.inr.inj hh)
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hc.symm

theorem factor_iff_gadget_matching (G : SimpleGraph V) :
    Nonempty (TwoFactor G) ↔ ∃ M : (matchingGadget G).Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨F⟩
    exact gadget_matching_of_factor G F
  · rintro ⟨M, hM⟩
    exact factor_of_gadget_matching G M hM

variable {G : SimpleGraph V}

theorem singleton_tree (x : V) : TreeOn G {x} := by
  unfold TreeOn
  rw [Finset.coe_singleton]
  letI : Nonempty ↥({x} : Set V) := ⟨⟨x, by simp⟩⟩
  exact IsTree.of_subsingleton

theorem component_cover (S : Finset V) (x : V) (hx : x ∈ S) :
    ∃ H ∈ components G S, x ∈ H := by
  let A := S.powerset.filter fun H => x ∈ H ∧ ConnectedOn G H
  have ha : A.Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simpa using hx
    · exact ⟨by simp, (singleton_tree (G := G) x).connected⟩
  obtain ⟨H, hH, hm⟩ := Finset.exists_max_image A Finset.card ha
  obtain ⟨hHS, hxH, hc⟩ := Finset.mem_filter.mp hH
  have hsub := Finset.mem_powerset.mp hHS
  refine ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hc, ?_⟩, hxH⟩
  intro a ha b hb hab
  by_contra hbH
  have hconn : ConnectedOn G (insert b H) := by
    have hh := connected_induce_union hc.preconnected
      (singleton_tree (G := G) b).connected.preconnected ha (by simp) hab
    have heq : (H : Set V) ∪ (({b} : Finset V) : Set V) = ((insert b H : Finset V) : Set V) := by
      ext z
      simp [or_comm]
    rw [heq] at hh
    exact hh
  have hmem : insert b H ∈ A := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb hsub),
      Finset.mem_insert_of_mem hxH, hconn⟩
  have hle := hm _ hmem
  rw [Finset.card_insert_of_notMem hbH] at hle
  omega

theorem connected_subset_closed {S C : Finset V} (hc : ConnectedOn G S)
    (hne : (S ∩ C).Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y ∈ S, G.Adj x y → y ∈ C) : S ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  intro y hy
  obtain ⟨p⟩ := hc.preconnected ⟨x, (Finset.mem_inter.mp hx).1⟩ ⟨y, hy⟩
  have step : ∀ {a b : (S : Set V)}, (G.induce (S : Set V)).Walk a b →
      a.val ∈ C → b.val ∈ C := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hclosed a ha b b.property hab)
  exact step p (Finset.mem_inter.mp hx).2

theorem components_partition (G : SimpleGraph V) (S : Finset V) :
    (components G S).biUnion id = S ∧
      (↑(components G S) : Set (Finset V)).PairwiseDisjoint id := by
  constructor
  · ext x
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hx⟩
      exact (Finset.mem_filter.mp hC).2.1 hx
    · exact component_cover S x
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    obtain ⟨hCS, hcC, hclosedC⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨hDS, hcD, hclosedD⟩ := (Finset.mem_filter.mp hD).2
    apply hne
    apply Finset.Subset.antisymm
    · exact connected_subset_closed hcC ⟨x, Finset.mem_inter.mpr ⟨hxC, hxD⟩⟩
        (fun a ha b hb => hclosedD a ha b (hCS hb))
    · exact connected_subset_closed hcD ⟨x, Finset.mem_inter.mpr ⟨hxD, hxC⟩⟩
        (fun a ha b hb => hclosedC a ha b (hDS hb))

theorem connectedOn_image_iff (G : SimpleGraph V) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (f : G ↪g H) (C : Finset V) :
    ConnectedOn H (C.image f) ↔ ConnectedOn G C := by
  let e : (G.induce (C : Set V)) ≃g H.induce (C.image f : Set W) := {
    toEquiv := (Equiv.Set.image f C f.injective).trans
      (Equiv.setCongr (Finset.coe_image.symm))
    map_rel_iff' := f.map_rel_iff }
  exact ⟨fun hc => hc.map e.symm.toHom e.symm.surjective,
    fun hc => hc.map e.toHom e.surjective⟩

theorem components_image (G : SimpleGraph V) {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (f : G ↪g H) (U : Finset V) :
    components H (U.image f) = (components G U).image (fun C => C.image f) := by
  have forward : ∀ C ∈ components G U, C.image f ∈ components H (U.image f) := by
    intro C hC
    obtain ⟨hCU, hc, hcl⟩ := (Finset.mem_filter.mp hC).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.image_subset_image hCU,
      (connectedOn_image_iff G f C).mpr hc, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨b, hcl a ha b hb (f.map_rel_iff.mp hxy), rfl⟩
  apply Finset.Subset.antisymm
  · intro D hD
    obtain ⟨hDU, hc, hcl⟩ := (Finset.mem_filter.mp hD).2
    let C := U.filter fun x => f x ∈ D
    have he : C.image f = D := by
      ext y
      simp only [C, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hDU hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨C, ?_, he⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.filter_subset _ _,
      (connectedOn_image_iff G f C).mp (he.symm ▸ hc), ?_⟩
    intro x hx y hy hxy
    exact Finset.mem_filter.mpr ⟨hy, hcl (f x) (Finset.mem_filter.mp hx).2
      (f y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩) (f.map_rel_iff.mpr hxy)⟩
  · exact Finset.image_subset_iff.mpr forward

theorem isComponent_univ_iff (G : SimpleGraph V) (C : Finset V) :
    IsComponent G Finset.univ C ↔
      ∃ c : G.ConnectedComponent, c.supp = (C : Set V) := by
  constructor
  · intro h
    obtain ⟨x⟩ := h.2.1.nonempty
    refine ⟨G.connectedComponentMk x.val, ?_⟩
    ext y
    constructor
    · intro hy
      have hr : G.Reachable x.val y :=
        (SimpleGraph.ConnectedComponent.eq.mp hy).symm
      obtain ⟨q⟩ := hr
      have step : ∀ {a b}, G.Walk a b → a ∈ C → b ∈ C := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab q ih =>
          exact fun ha => ih (h.2.2 a ha b (Finset.mem_univ _) hab)
      exact step q x.property
    · intro hy
      exact SimpleGraph.ConnectedComponent.eq.mpr
        ((h.2.1.preconnected ⟨y, hy⟩ x).map
          (SimpleGraph.Embedding.induce (C : Set V)).toHom)
  · rintro ⟨c, hc⟩
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · change (G.induce (C : Set V)).Connected
      rw [← hc]
      exact c.connected_toSimpleGraph
    · intro x hx y _ hxy
      have hx' : x ∈ c.supp := by simpa [hc] using hx
      simpa [hc] using c.mem_supp_of_adj_mem_supp hx' hxy

theorem oddComponents_eq_finset (G : SimpleGraph V) :
    G.oddComponents.ncard =
      ((components G Finset.univ).filter fun C => Odd C.card).card := by
  rw [Set.ncard_eq_toFinset_card']
  apply Finset.card_bij (fun c _ => c.supp.toFinset)
  · intro c hc
    have ho : Odd c.supp.ncard := by
      simpa only [Set.mem_toFinset, SimpleGraph.oddComponents, Set.mem_setOf_eq] using hc
    simp only [Finset.mem_filter, components, Finset.mem_univ, true_and]
    exact ⟨(isComponent_univ_iff G _).mpr ⟨c, by simp⟩, by simpa only [Set.ncard_eq_toFinset_card'] using ho⟩
  · intro c _ d _ h
    apply SimpleGraph.ConnectedComponent.supp_injective
    simpa only [Set.coe_toFinset] using congrArg (fun F : Finset V => (F : Set V)) h
  · intro C hC
    obtain ⟨hC, ho⟩ := Finset.mem_filter.mp hC
    obtain ⟨c, hc⟩ := (isComponent_univ_iff G C).mp (Finset.mem_filter.mp hC).2
    refine ⟨c, ?_, ?_⟩
    · apply Set.mem_toFinset.mpr
      change Odd c.supp.ncard
      simpa only [hc, Set.ncard_coe_finset] using ho
    · simp [hc]

theorem oddComponents_embedding {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (G : SimpleGraph V) (f : H ↪g G) :
    H.oddComponents.ncard =
      ((components G (Finset.univ.image f)).filter fun C => Odd C.card).card := by
  rw [oddComponents_eq_finset, components_image H f]
  rw [Finset.filter_image]
  simp only [Finset.card_image_of_injective _ f.injective]
  rw [Finset.card_image_of_injective]
  exact fun A B h => (Finset.image_inj f.injective).mp h

theorem oddComponents_deleteVerts (G : SimpleGraph V) (U : Finset V) :
    ((⊤ : G.Subgraph).deleteVerts (U : Set V)).coe.oddComponents.ncard =
      ((components G (Finset.univ \ U)).filter fun C => Odd C.card).card := by
  let H := ((⊤ : G.Subgraph).deleteVerts (U : Set V)).coe
  let f : H ↪g G := {
    toFun := Subtype.val
    inj' := Subtype.val_injective
    map_rel_iff' := by
      intro a b
      have ha : a.val ∉ U := a.property.2
      have hb : b.val ∉ U := b.property.2
      simp [H, Subgraph.coe_adj, ha, hb] }
  have he : Finset.univ.image f = Finset.univ \ U := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property.2
    · intro hx
      exact ⟨⟨x, ⟨Set.mem_univ _, hx⟩⟩, rfl⟩
  simpa [he] using oddComponents_embedding H G f

theorem isComponent_eq_of_mem (G : SimpleGraph V) {A C D : Finset V}
    (hC : IsComponent G A C) (hD : IsComponent G A D)
    {x : V} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  apply Finset.Subset.antisymm
  · exact connected_subset_closed hC.2.1 ⟨x, Finset.mem_inter.mpr ⟨hxC, hxD⟩⟩
      (fun a ha b hb => hD.2.2 a ha b (hC.1 hb))
  · exact connected_subset_closed hD.2.1 ⟨x, Finset.mem_inter.mpr ⟨hxD, hxC⟩⟩
      (fun a ha b hb => hC.2.2 a ha b (hD.1 hb))

theorem isolated_isComponent (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∈ A) (hi : ∀ y ∈ A, ¬ G.Adj x y) : IsComponent G A {x} := by
  refine ⟨by simpa, (singleton_tree (G := G) x).connected, ?_⟩
  intro a ha b hb hab
  have he : a = x := Finset.mem_singleton.mp ha
  subst a
  exact (hi b hb hab).elim

theorem odd_components_card_iff (G : SimpleGraph V) (A : Finset V) :
    Odd ((components G A).filter fun C => Odd C.card).card ↔ Odd A.card := by
  let H := G.induce (A : Set V)
  let f : H ↪g G := SimpleGraph.Embedding.induce (A : Set V)
  have he : Finset.univ.image f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hh := oddComponents_embedding H G f
  rw [he] at hh
  rw [← hh, SimpleGraph.odd_ncard_oddComponents]
  simp [Nat.card_coe_set_eq]

theorem odd_components_insert_le (G : SimpleGraph V) (A : Finset V) (x : V)
    (hx : x ∉ A)
    (hn : ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 2) :
    ((components G A).filter fun C => Odd C.card).card ≤
      ((components G (insert x A)).filter fun C => Odd C.card).card + 1 := by
  let O := (components G A).filter fun C => Odd C.card
  let N := (components G (insert x A)).filter fun C => Odd C.card
  let P : Finset V → Prop := fun C => ∃ y ∈ C, G.Adj x y
  have hsmall : (O.filter P).card ≤ 2 := by
    apply le_trans (Finset.card_le_card ?_) hn
    exact fun C hC => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1, (Finset.mem_filter.mp hC).2⟩
  have hkeep : (O.filter fun C => ¬ P C).card ≤ N.card := by
    apply Finset.card_le_card
    intro C hC
    obtain ⟨hC, hnot⟩ := Finset.mem_filter.mp hC
    obtain ⟨hc, ho⟩ := Finset.mem_filter.mp hC
    have hc := (Finset.mem_filter.mp hc).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ho⟩
    refine ⟨hc.1.trans (Finset.subset_insert _ _), hc.2.1, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hnot ⟨a, ha, hab.symm⟩).elim
    · exact hc.2.2 a ha b hb hab
  have hsplit := Finset.card_filter_add_card_filter_not (s := O) P
  have hbound : O.card ≤ N.card + 2 := by omega
  have hparA := odd_components_card_iff G A
  have hparN := odd_components_card_iff G (insert x A)
  rw [Finset.card_insert_of_notMem hx] at hparN
  change Odd O.card ↔ Odd A.card at hparA
  change Odd N.card ↔ Odd (A.card + 1) at hparN
  have hne : O.card ≠ N.card + 2 := by
    intro he
    rw [he] at hparA
    simp only [Nat.odd_iff] at hparA hparN
    omega
  change O.card ≤ N.card + 1
  omega

theorem component_mem_of_reachable (G : SimpleGraph V) (A C : Finset V)
    (hC : IsComponent G A C) (a b : (A : Set V))
    (ha : a.val ∈ C) (hr : (G.induce (A : Set V)).Reachable a b) : b.val ∈ C := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | @cons a b c hab p ih =>
    exact ih (hC.2.2 a ha b b.property hab)

theorem neighbor_components_le_two (G : SimpleGraph V) (A : Finset V)
    (x a b : V) (ha : a ∈ A)
    (h : ∀ y (hy : y ∈ A), G.Adj x y →
      (G.induce (A : Set V)).Reachable ⟨y, hy⟩ ⟨a, ha⟩ ∨ y = b) :
    ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 2 := by
  obtain ⟨C, hC, haC⟩ := component_cover (G := G) A a ha
  have hc := (Finset.mem_filter.mp hC).2
  let D := if hb : b ∈ A then (component_cover (G := G) A b hb).choose else ∅
  have hd : ∀ hb : b ∈ A, D ∈ components G A ∧ b ∈ D := by
    intro hb
    simpa only [D, dif_pos hb] using (component_cover (G := G) A b hb).choose_spec
  apply le_trans (Finset.card_le_card (t := {C, D}) ?_)
    (show ({C, D} : Finset (Finset V)).card ≤ 2 by
      simpa using Finset.card_insert_le C ({D} : Finset (Finset V)))
  intro E hE
  obtain ⟨hE, y, hy, hxy⟩ := Finset.mem_filter.mp hE
  have he := (Finset.mem_filter.mp hE).2
  rcases h y (he.1 hy) hxy with hr | rfl
  · have haE := component_mem_of_reachable G A E he ⟨y, he.1 hy⟩ ⟨a, ha⟩ hy hr
    have heq := isComponent_eq_of_mem G he hc haE haC
    simp [heq]
  · have hh := hd (he.1 hy)
    have heq := isComponent_eq_of_mem G he (Finset.mem_filter.mp hh.1).2 hy hh.2
    simp [heq]

theorem neighbor_components_le_one (G : SimpleGraph V) (A : Finset V)
    (x b : V) (h : ∀ y ∈ A, G.Adj x y → y = b) :
    ((components G A).filter fun C => ∃ y ∈ C, G.Adj x y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro C hC D hD
  obtain ⟨hC, y, hy, hxy⟩ := Finset.mem_filter.mp hC
  obtain ⟨hD, z, hz, hxz⟩ := Finset.mem_filter.mp hD
  have hc := (Finset.mem_filter.mp hC).2
  have hd := (Finset.mem_filter.mp hD).2
  have hyb := h y (hc.1 hy) hxy
  have hzb := h z (hd.1 hz) hxz
  exact isComponent_eq_of_mem G hc hd (hyb ▸ hy) (hzb ▸ hz)

theorem crossEdges_sum (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  simp only [crossEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]

theorem crossEdges_symm (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  apply Finset.card_bij (fun e _ => (e.2, e.1))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩
  · intro a _ b _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro e he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2.symm⟩

def canonicalCut (G : SimpleGraph V) (S T : Finset V) : Finset (GadgetVertex G) :=
  (S ×ˢ Finset.univ).disjSum (Finset.univ.filter fun p : Port G => p.val.1 ∈ T)

@[simp] theorem slot_mem_canonicalCut (G : SimpleGraph V) (S T : Finset V)
    (v : V) (i : Fin 2) :
    Sum.inl (v, i) ∈ canonicalCut G S T ↔ v ∈ S := by
  simp [canonicalCut]

@[simp] theorem port_mem_canonicalCut (G : SimpleGraph V) (S T : Finset V)
    (p : Port G) : Sum.inr p ∈ canonicalCut G S T ↔ p.val.1 ∈ T := by
  simp [canonicalCut]

def reversePort (G : SimpleGraph V) (p : Port G) : Port G :=
  ⟨(p.val.2, p.val.1), p.property.symm⟩

@[simp] theorem reversePort_reversePort (G : SimpleGraph V) (p : Port G) :
    reversePort G (reversePort G p) = p := by
  cases p; rfl

@[simp] theorem gadget_port_adj_port (G : SimpleGraph V) (p q : Port G) :
    (matchingGadget G).Adj (.inr p) (.inr q) ↔ q = reversePort G p := by
  constructor
  · intro h
    exact Subtype.ext (Prod.ext h.2.symm h.1.symm)
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem gadget_slots_twins (G : SimpleGraph V) (v : V) (i j : Fin 2)
    (x : GadgetVertex G) :
    (matchingGadget G).Adj (.inl (v, i)) x ↔
      (matchingGadget G).Adj (.inl (v, j)) x := by
  cases x <;> rfl

theorem canonicalCut_card (G : SimpleGraph V) (S T : Finset V) :
    (canonicalCut G S T).card = 2 * S.card + crossEdges G T Finset.univ := by
  have hp : (Finset.univ.filter fun p : Port G => p.val.1 ∈ T).card =
      crossEdges G T Finset.univ := by
    apply Finset.card_bij (fun p _ => p.val)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩,
        p.property⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro e he
      obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
      exact ⟨⟨e, ha⟩, by simpa using (Finset.mem_product.mp he).1, rfl⟩
  simp [canonicalCut, Finset.card_disjSum, hp, Nat.mul_comm]

theorem canonicalCut_T_slot_isolated (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) {t : V} (ht : t ∈ T) (i : Fin 2) :
    Sum.inl (t, i) ∉ canonicalCut G S T ∧
      ∀ x, x ∉ canonicalCut G S T →
        ¬ (matchingGadget G).Adj (.inl (t, i)) x := by
  refine ⟨?_, ?_⟩
  · simpa using fun hs => Finset.disjoint_left.mp hST hs ht
  · intro x hx ha
    cases x with
    | inl s => exact ha
    | inr p =>
      have he : t = p.val.1 := ha
      exact hx ((port_mem_canonicalCut G S T p).mpr (he ▸ ht))

theorem canonicalCut_ST_port_isolated (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (p : Port G) (hs : p.val.1 ∈ S) (ht : p.val.2 ∈ T) :
    Sum.inr p ∉ canonicalCut G S T ∧
      ∀ x, x ∉ canonicalCut G S T →
        ¬ (matchingGadget G).Adj (.inr p) x := by
  refine ⟨?_, ?_⟩
  · simpa using fun h => Finset.disjoint_left.mp hST hs h
  · intro x hx ha
    cases x with
    | inl s =>
      have he : s.1 = p.val.1 := ha
      exact hx ((slot_mem_canonicalCut G S T s.1 s.2).mpr (he.symm ▸ hs))
    | inr q =>
      have he := (gadget_port_adj_port G p q).mp ha
      subst q
      exact hx ((port_mem_canonicalCut G S T _).mpr ht)

def gadgetDeficiency (G : SimpleGraph V) (U : Set (GadgetVertex G)) : ℤ :=
  (((⊤ : (matchingGadget G).Subgraph).deleteVerts U).coe.oddComponents.ncard : ℤ) -
    U.ncard

theorem gadget_violator_iff (G : SimpleGraph V) (U : Set (GadgetVertex G)) :
    (matchingGadget G).IsTutteViolator U ↔ 0 < gadgetDeficiency G U := by
  unfold SimpleGraph.IsTutteViolator gadgetDeficiency
  omega

theorem degreeOutside_ge_two_of_delta (G : SimpleGraph V)
    (h : ∀ S T, Disjoint S T → 0 ≤ delta G S T) (v : V) :
    2 ≤ degreeOutside G ∅ v := by
  have hv := h ∅ {v} (by simp)
  simp only [delta, Finset.card_empty, Nat.cast_zero, mul_zero, Finset.card_singleton,
    Nat.cast_one, mul_one, Finset.sum_singleton] at hv
  have := Int.natCast_nonneg (oddCount G ∅ {v})
  omega

theorem neighbor_of_delta (G : SimpleGraph V)
    (h : ∀ S T, Disjoint S T → 0 ≤ delta G S T) (v : V) :
    ∃ w, G.Adj v w := by
  have hn := degreeOutside_ge_two_of_delta G h v
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show
    0 < ((Finset.univ \ ∅).filter (G.Adj v)).card from lt_of_lt_of_le (by decide) hn)
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

def residualBlock (G : SimpleGraph V) (S C : Finset V) : Finset (GadgetVertex G) :=
  (C ×ˢ Finset.univ).disjSum (Finset.univ.filter fun p : Port G =>
    p.val.1 ∈ C ∨ (p.val.1 ∈ S ∧ p.val.2 ∈ C))

@[simp] theorem slot_mem_residualBlock (G : SimpleGraph V) (S C : Finset V)
    (v : V) (i : Fin 2) :
    Sum.inl (v, i) ∈ residualBlock G S C ↔ v ∈ C := by
  simp [residualBlock]

@[simp] theorem port_mem_residualBlock (G : SimpleGraph V) (S C : Finset V)
    (p : Port G) : Sum.inr p ∈ residualBlock G S C ↔
      p.val.1 ∈ C ∨ (p.val.1 ∈ S ∧ p.val.2 ∈ C) := by
  simp [residualBlock]

theorem residualBlock_disjoint_cut (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ⊆ Finset.univ \ (S ∪ T)) :
    Disjoint (residualBlock G S C) (canonicalCut G S T) := by
  have hc : ∀ x ∈ C, x ∉ S ∧ x ∉ T := by
    intro x hx
    simpa using hC hx
  apply Finset.disjoint_left.mpr
  intro x hx hu
  cases x with
  | inl v =>
    exact (hc v.1 ((slot_mem_residualBlock G S C _ _).mp hx)).1
      ((slot_mem_canonicalCut G S T _ _).mp hu)
  | inr p =>
    have ht := (port_mem_canonicalCut G S T p).mp hu
    rcases (port_mem_residualBlock G S C p).mp hx with hp | hp
    · exact (hc _ hp).2 ht
    · exact Finset.disjoint_left.mp hST hp.1 ht

theorem residualBlock_closed (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ residualComponents G S T) :
    ∀ x ∈ residualBlock G S C, ∀ y, y ∉ canonicalCut G S T →
      (matchingGadget G).Adj x y → y ∈ residualBlock G S C := by
  have hc := (Finset.mem_filter.mp hC).2
  intro x hx y hy ha
  cases x with
  | inl v =>
    have hv := (slot_mem_residualBlock G S C _ _).mp hx
    cases y with
    | inl w => exact ha.elim
    | inr p =>
      have he : v.1 = p.val.1 := ha
      exact (port_mem_residualBlock G S C p).mpr (Or.inl (he ▸ hv))
  | inr p =>
    have hp := (port_mem_residualBlock G S C p).mp hx
    cases y with
    | inl v =>
      have he : v.1 = p.val.1 := ha
      apply (slot_mem_residualBlock G S C _ _).mpr
      rcases hp with hp | hp
      · exact he.symm ▸ hp
      · exact (hy ((slot_mem_canonicalCut G S T _ _).mpr (he.symm ▸ hp.1))).elim
    | inr q =>
      have he := (gadget_port_adj_port G p q).mp ha
      subst q
      apply (port_mem_residualBlock G S C _).mpr
      change p.val.2 ∈ C ∨ (p.val.2 ∈ S ∧ p.val.1 ∈ C)
      rcases hp with hp | hp
      · by_cases hs : p.val.2 ∈ S
        · exact Or.inr ⟨hs, hp⟩
        · have ht : p.val.2 ∉ T := by simpa [reversePort] using hy
          exact Or.inl (hc.2.2 p.val.1 hp p.val.2 (by simp [hs, ht]) p.property)
      · exact Or.inl hp.2

theorem ports_rectangle_card (G : SimpleGraph V) (A B : Finset V) :
    (Finset.univ.filter fun p : Port G => p.val.1 ∈ A ∧ p.val.2 ∈ B).card =
      crossEdges G A B := by
  apply Finset.card_bij (fun p _ => p.val)
  · intro p hp
    have hp := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hp, p.property⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨he, ha⟩ := Finset.mem_filter.mp he
    exact ⟨⟨e, ha⟩, by simpa using Finset.mem_product.mp he, rfl⟩

theorem residualBlock_card (G : SimpleGraph V) (S C : Finset V)
    (hSC : Disjoint S C) :
    (residualBlock G S C).card =
      2 * C.card + crossEdges G C Finset.univ + crossEdges G S C := by
  have hd : Disjoint (Finset.univ.filter fun p : Port G => p.val.1 ∈ C)
      (Finset.univ.filter fun p : Port G => p.val.1 ∈ S ∧ p.val.2 ∈ C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp hSC (Finset.mem_filter.mp hq).2.1
      (Finset.mem_filter.mp hp).2
  have hp : (Finset.univ.filter fun p : Port G => p.val.1 ∈ C).card =
      crossEdges G C Finset.univ := by
    simpa using ports_rectangle_card G C Finset.univ
  simp only [residualBlock, Finset.card_disjSum, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Finset.filter_or, Finset.card_union_of_disjoint hd,
    hp, ports_rectangle_card]
  omega

theorem residualBlock_connected (G : SimpleGraph V) (S C : Finset V)
    (hn : ∀ v ∈ C, ∃ w, G.Adj v w) (hC : ConnectedOn G C) :
    ConnectedOn (matchingGadget G) (residualBlock G S C) := by
  let B := residualBlock G S C
  let H := (matchingGadget G).induce (B : Set (GadgetVertex G))
  let slot (v : (C : Set V)) (i : Fin 2) : (B : Set (GadgetVertex G)) :=
    ⟨.inl (v.val, i), by simp [B, v.property]⟩
  have same (v : (C : Set V)) (i j : Fin 2) : H.Reachable (slot v i) (slot v j) := by
    obtain ⟨w, hw⟩ := hn v v.property
    let p : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(v.val, w), hw⟩, by simp [B, v.property]⟩
    exact (show H.Adj (slot v i) p from rfl).reachable.trans
      (show H.Adj p (slot v j) from rfl).reachable
  have edge (v w : (C : Set V)) (h : G.Adj v.val w.val) :
      H.Reachable (slot v 0) (slot w 0) := by
    let p : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(v.val, w.val), h⟩, by simp [B, v.property]⟩
    let q : (B : Set (GadgetVertex G)) :=
      ⟨.inr ⟨(w.val, v.val), h.symm⟩, by simp [B, w.property]⟩
    exact (show H.Adj (slot v 0) p from rfl).reachable.trans
      ((show H.Adj p q from ⟨rfl, rfl⟩).reachable.trans
        (show H.Adj q (slot w 0) from rfl).reachable)
  have lift (v w : (C : Set V)) : H.Reachable (slot v 0) (slot w 0) := by
    obtain ⟨p⟩ := hC.preconnected v w
    induction p with
    | nil => exact .refl _
    | @cons a b c hab p ih => exact (edge a b hab).trans ih
  have attach (x : (B : Set (GadgetVertex G))) :
      ∃ v : (C : Set V), H.Reachable x (slot v 0) := by
    obtain ⟨x, hx⟩ := x
    cases x with
    | inl vi =>
      have hv : vi.1 ∈ C := (slot_mem_residualBlock G S C _ _).mp hx
      exact ⟨⟨vi.1, hv⟩, same ⟨vi.1, hv⟩ vi.2 0⟩
    | inr p =>
      rcases (port_mem_residualBlock G S C p).mp hx with hp | hp
      · exact ⟨⟨p.val.1, hp⟩,
          (show H.Adj ⟨.inr p, hx⟩ (slot ⟨p.val.1, hp⟩ 0) from rfl).reachable⟩
      · let q : (B : Set (GadgetVertex G)) :=
          ⟨.inr (reversePort G p), by simp [B, reversePort, hp.2]⟩
        exact ⟨⟨p.val.2, hp.2⟩,
          (show H.Adj ⟨.inr p, hx⟩ q from ⟨rfl, rfl⟩).reachable.trans
            (show H.Adj q (slot ⟨p.val.2, hp.2⟩ 0) from rfl).reachable⟩
  change H.Connected
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    obtain ⟨v, hv⟩ := attach x
    obtain ⟨w, hw⟩ := attach y
    exact hv.trans ((lift v w).trans hw.symm)
  · obtain ⟨v⟩ := hC.nonempty
    exact ⟨slot v 0⟩

theorem residualBlock_isComponent (G : SimpleGraph V) (S T C : Finset V)
    (hn : ∀ v, ∃ w, G.Adj v w) (hST : Disjoint S T)
    (hC : C ∈ residualComponents G S T) :
    IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
      (residualBlock G S C) := by
  have hc := (Finset.mem_filter.mp hC).2
  refine ⟨?_, residualBlock_connected G S C (fun v _ => hn v) hc.2.1, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp (residualBlock_disjoint_cut G S T C hST hc.1) hx⟩
  · intro x hx y hy ha
    exact residualBlock_closed G S T C hC x hx y (Finset.mem_sdiff.mp hy).2 ha

theorem cut_port_neighbor_unique (G : SimpleGraph V) (U : Set (GadgetVertex G))
    (p : Port G) (hs : ∀ i : Fin 2, Sum.inl (p.val.1, i) ∈ U)
    (x : GadgetVertex G) (hx : x ∉ U)
    (ha : (matchingGadget G).Adj (.inr p) x) : x = .inr (reversePort G p) := by
  cases x with
  | inl v =>
    have he : v.1 = p.val.1 := ha
    have hv : v = (p.val.1, v.2) := Prod.ext he rfl
    rw [hv] at hx
    exact (hx (hs v.2)).elim
  | inr q => exact congrArg Sum.inr ((gadget_port_adj_port G p q).mp ha)

theorem gadgetDeficiency_erase (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (x : GadgetVertex G) (hx : x ∈ U)
    (hn : ((components (matchingGadget G) (Finset.univ \ U)).filter
      fun C => ∃ y ∈ C, (matchingGadget G).Adj x y).card ≤ 2) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase x) := by
  have h := odd_components_insert_le (matchingGadget G) (Finset.univ \ U) x
    (by simp [hx]) hn
  have he : Finset.univ \ U.erase x = insert x (Finset.univ \ U) := by
    ext y
    by_cases hy : y = x <;> simp [hy]
  unfold gadgetDeficiency
  rw [oddComponents_deleteVerts, oddComponents_deleteVerts, he]
  simp only [Set.ncard_coe_finset]
  have hc := Finset.card_erase_add_one hx
  omega

theorem gadget_restore_slot (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (v : V) (i j : Fin 2) (hi : Sum.inl (v, i) ∈ U) (hj : Sum.inl (v, j) ∉ U) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inl (v, i))) := by
  apply gadgetDeficiency_erase G U _ hi
  apply neighbor_components_le_two (matchingGadget G) (Finset.univ \ U)
    (.inl (v, i)) (.inl (v, j)) (.inl (v, j)) (by simp [hj])
  intro y hy ha
  left
  exact (show ((matchingGadget G).induce (↑(Finset.univ \ U) : Set (GadgetVertex G))).Adj
    ⟨y, hy⟩ ⟨.inl (v, j), by simp [hj]⟩ from
      ((gadget_slots_twins G v i j y).mp ha).symm).reachable

theorem gadget_restore_S_port (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (p : Port G) (hp : Sum.inr p ∈ U) (hs : ∀ i, Sum.inl (p.val.1, i) ∈ U) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inr p)) := by
  apply gadgetDeficiency_erase G U _ hp
  apply le_trans (neighbor_components_le_one (matchingGadget G) (Finset.univ \ U)
    (.inr p) (.inr (reversePort G p)) ?_) (by decide)
  intro y hy ha
  exact cut_port_neighbor_unique G U p hs y (Finset.mem_sdiff.mp hy).2 ha

theorem gadget_restore_port (G : SimpleGraph V) (U : Finset (GadgetVertex G))
    (p r : Port G) (hp : Sum.inr p ∈ U) (hr : Sum.inr r ∉ U)
    (hb : p.val.1 = r.val.1) :
    gadgetDeficiency G U ≤ gadgetDeficiency G (U.erase (.inr p)) := by
  apply gadgetDeficiency_erase G U _ hp
  apply neighbor_components_le_two (matchingGadget G) (Finset.univ \ U)
    (.inr p) (.inr r) (.inr (reversePort G p)) (by simp [hr])
  intro y hy ha
  cases y with
  | inl v =>
    have he : v.1 = p.val.1 := ha
    exact Or.inl (show ((matchingGadget G).induce
      (↑(Finset.univ \ U) : Set (GadgetVertex G))).Adj
      ⟨.inl v, hy⟩ ⟨.inr r, by simp [hr]⟩ from he.trans hb).reachable
  | inr q => exact Or.inr (congrArg Sum.inr ((gadget_port_adj_port G p q).mp ha))

theorem canonicalCut_survivor_cases (G : SimpleGraph V) (S T : Finset V)
    (x : GadgetVertex G) (hx : x ∉ canonicalCut G S T) :
    (∃ t ∈ T, ∃ i : Fin 2, x = .inl (t, i)) ∨
    (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ T ∧ x = .inr p) ∨
    (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ S ∧ x = .inr p) ∨
    (∃ C ∈ residualComponents G S T, x ∈ residualBlock G S C) := by
  cases x with
  | inl v =>
    by_cases ht : v.1 ∈ T
    · exact Or.inl ⟨v.1, ht, v.2, rfl⟩
    · have hs : v.1 ∉ S := by simpa [canonicalCut] using hx
      obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
        v.1 (by simp [hs, ht])
      exact Or.inr (Or.inr (Or.inr ⟨C, hC, by simpa [residualBlock] using hv⟩))
  | inr p =>
    have ht : p.val.1 ∉ T := by simpa using hx
    by_cases hs : p.val.1 ∈ S
    · by_cases ht' : p.val.2 ∈ T
      · exact Or.inr (Or.inl ⟨p, hs, ht', rfl⟩)
      · by_cases hs' : p.val.2 ∈ S
        · exact Or.inr (Or.inr (Or.inl ⟨p, hs, hs', rfl⟩))
        · obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
            p.val.2 (by simp [hs', ht'])
          exact Or.inr (Or.inr (Or.inr ⟨C, hC,
            (port_mem_residualBlock G S C p).mpr (Or.inr ⟨hs, hv⟩)⟩))
    · obtain ⟨C, hC, hv⟩ := component_cover (G := G) (Finset.univ \ (S ∪ T))
        p.val.1 (by simp [hs, ht])
      exact Or.inr (Or.inr (Or.inr ⟨C, hC,
        (port_mem_residualBlock G S C p).mpr (Or.inl hv)⟩))

theorem canonicalCut_SS_pair (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (p : Port G) (hp : p.val.1 ∈ S) (hq : p.val.2 ∈ S) :
    IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
      {Sum.inr p, Sum.inr (reversePort G p)} ∧
      ({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)).card = 2 := by
  have hne : (Sum.inr p : GadgetVertex G) ≠ .inr (reversePort G p) := by
    intro he
    exact p.property.ne (congrArg (fun q : Port G => q.val.1) (Sum.inr.inj he))
  have notT (v : V) (hv : v ∈ S) : v ∉ T := Finset.disjoint_left.mp hST hv
  have survive : ∀ x ∈ ({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)),
      x ∉ canonicalCut G S T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using notT _ hp
    · simpa [reversePort] using notT _ hq
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hne]⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, survive x hx⟩
  · unfold ConnectedOn
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨.inr p, by simp⟩, ?_⟩
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe] at hx
    rcases hx with rfl | rfl
    · exact .refl _
    · exact (show ((matchingGadget G).induce
        (↑({Sum.inr p, Sum.inr (reversePort G p)} : Finset (GadgetVertex G)))).Adj
          ⟨.inr p, by simp⟩ ⟨.inr (reversePort G p), by simp⟩ from ⟨rfl, rfl⟩).reachable
  · intro x hx y hy ha
    have hy' : y ∉ (canonicalCut G S T : Set (GadgetVertex G)) :=
      (Finset.mem_sdiff.mp hy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · have he := cut_port_neighbor_unique G (canonicalCut G S T) p
        (fun i => (slot_mem_canonicalCut G S T _ i).mpr hp) y hy' ha
      simp [he]
    · have he := cut_port_neighbor_unique G (canonicalCut G S T) (reversePort G p)
        (fun i => (slot_mem_canonicalCut G S T _ i).mpr hq) y hy' ha
      simp [he]

theorem gadget_cut_normalization (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (U : Set (GadgetVertex G)) :
    ∃ S T : Finset V, Disjoint S T ∧
      gadgetDeficiency G U ≤ gadgetDeficiency G (canonicalCut G S T) := by
  let F : Finset (Finset (GadgetVertex G)) := Finset.univ.filter fun W =>
    gadgetDeficiency G U ≤ gadgetDeficiency G W
  have hF : F.Nonempty := ⟨U.toFinset, by simp [F]⟩
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image F Finset.card hF
  have hw : gadgetDeficiency G U ≤ gadgetDeficiency G W := (Finset.mem_filter.mp hW).2
  have minimal (x : GadgetVertex G) (hx : x ∈ W)
      (he : gadgetDeficiency G W ≤ gadgetDeficiency G (W.erase x)) : False := by
    have hm := hmin (W.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.trans he⟩)
    have hc := Finset.card_erase_add_one hx
    omega
  let S := Finset.univ.filter fun v => ∀ i : Fin 2, Sum.inl (v, i) ∈ W
  let T := Finset.univ.filter fun v => v ∉ S ∧ ∀ p : Port G,
    p.val.1 = v → Sum.inr p ∈ W
  have slots (v : V) (i : Fin 2) : Sum.inl (v, i) ∈ W ↔ v ∈ S := by
    constructor
    · intro hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      by_contra hj
      exact minimal _ hi (gadget_restore_slot G W v i j hi hj)
    · intro hv
      exact (Finset.mem_filter.mp hv).2 i
  have ports (p : Port G) : Sum.inr p ∈ W ↔ p.val.1 ∈ T := by
    constructor
    · intro hp
      have hs : p.val.1 ∉ S := by
        intro hs
        exact minimal _ hp (gadget_restore_S_port G W p hp (fun i => (slots _ i).mpr hs))
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hs, ?_⟩
      intro r hr
      by_contra hn
      exact minimal _ hp (gadget_restore_port G W p r hp hn hr.symm)
    · intro hp
      exact (Finset.mem_filter.mp hp).2.2 p rfl
  have he : W = canonicalCut G S T := by
    ext x
    cases x with
    | inl v =>
      rcases v with ⟨v, i⟩
      simpa only [slot_mem_canonicalCut] using slots v i
    | inr p => simpa only [port_mem_canonicalCut] using ports p
  refine ⟨S, T, ?_, he ▸ hw⟩
  apply Finset.disjoint_left.mpr
  intro v hv ht
  exact (Finset.mem_filter.mp ht).2.1 hv

theorem crossEdges_components (G : SimpleGraph V) (S T : Finset V) :
    (∑ C ∈ components G S, crossEdges G C T) = crossEdges G S T := by
  simp_rw [crossEdges_sum]
  have h := Finset.sum_biUnion (f := fun a => (T.filter (G.Adj a)).card)
    (components_partition G S).2
  simpa only [id_eq, (components_partition G S).1] using h.symm

theorem crossEdges_self_even (G : SimpleGraph V) (A : Finset V) :
    Even (crossEdges G A A) := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let E := (A ×ˢ A).filter fun e => G.Adj e.1 e.2
  have he : (E.filter fun e => e.1 < e.2).card = (E.filter fun e => ¬ e.1 < e.2).card := by
    apply Finset.card_bij (fun e _ => (e.2, e.1))
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_product] at he ⊢
      exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩, not_lt_of_ge he.2.le⟩
    · intro a _ b _ he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_product] at he
      refine ⟨(e.2, e.1), ?_, rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨he.1.1.2, he.1.1.1⟩, he.1.2.symm⟩,
        lt_of_le_of_ne (le_of_not_gt he.2) he.1.2.ne.symm⟩
  refine ⟨(E.filter fun e => e.1 < e.2).card, ?_⟩
  have hh := Finset.card_filter_add_card_filter_not (s := E) (fun e => e.1 < e.2)
  change E.card = _
  omega

theorem degreeOutside_sum (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    (∑ t ∈ T, degreeOutside G S t) = crossEdges G T T +
      ∑ C ∈ residualComponents G S T, crossEdges G C T := by
  have he : Finset.univ \ S = T ∪ (Finset.univ \ (S ∪ T)) := by
    ext x
    have hh : x ∈ S → x ∉ T := fun hx => Finset.disjoint_left.mp h hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hd : Disjoint T (Finset.univ \ (S ∪ T)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_union_right S hx)
  rw [residualComponents, crossEdges_components, crossEdges_symm G (Finset.univ \ (S ∪ T)) T]
  simp only [crossEdges_sum, degreeOutside, he, Finset.filter_union]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

variable (G : SimpleGraph V)

theorem delta_even (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    Even (delta G S T) := by
  have hp : Even (∑ t ∈ T, degreeOutside G S t) ↔ Even (oddCount G S T) := by
    rw [degreeOutside_sum G S T h, Nat.even_add]
    simp only [crossEdges_self_even, true_iff]
    exact Finset.even_sum_iff_even_card_odd _
  have hpZ : Even (∑ t ∈ T, (degreeOutside G S t : ℤ)) ↔ Even (oddCount G S T : ℤ) := by
    exact_mod_cast hp
  have hsub : Even ((∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T) :=
    Int.even_sub.mpr hpZ
  have hbase : Even (2 * (S.card : ℤ) - 2 * T.card) :=
    (even_two_mul _).sub (even_two_mul _)
  unfold delta
  rw [show 2 * (S.card : ℤ) - 2 * T.card + (∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T =
    (2 * (S.card : ℤ) - 2 * T.card) + ((∑ t ∈ T, (degreeOutside G S t : ℤ)) - oddCount G S T) by ring]
  exact hbase.add hsub

theorem crossEdges_union (G : SimpleGraph V) (A B D : Finset V)
    (hBD : Disjoint B D) :
    crossEdges G A (B ∪ D) = crossEdges G A B + crossEdges G A D := by
  simp only [crossEdges_sum, Finset.filter_union, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.card_union_of_disjoint
    (hBD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem residual_crossEdges_split (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ∈ residualComponents G S T) :
    crossEdges G C Finset.univ =
      crossEdges G C S + crossEdges G C T + crossEdges G C C := by
  have hc := (Finset.mem_filter.mp hC).2
  have hd : Disjoint (S ∪ T) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp (hc.1 hxC)).2 hx
  have he : crossEdges G C Finset.univ = crossEdges G C ((S ∪ T) ∪ C) := by
    unfold crossEdges
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨ha, he⟩
      refine ⟨⟨ha, ?_⟩, he⟩
      by_cases hb : e.2 ∈ S ∪ T
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _
          (hc.2.2 e.1 ha e.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩) he)
    · rintro ⟨⟨ha, _⟩, he⟩
      exact ⟨ha, he⟩
  rw [he, crossEdges_union G C (S ∪ T) C hd, crossEdges_union G C S T hST]

theorem residualBlock_odd_iff (G : SimpleGraph V) (S T C : Finset V)
    (hST : Disjoint S T) (hC : C ∈ residualComponents G S T) :
    Odd (residualBlock G S C).card ↔ Odd (crossEdges G C T) := by
  have hc := (Finset.mem_filter.mp hC).2
  have hd : Disjoint S C := by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    exact (Finset.mem_sdiff.mp (hc.1 hxC)).2 (Finset.mem_union_left _ hx)
  rw [residualBlock_card G S C hd, residual_crossEdges_split G S T C hST hC,
    crossEdges_symm G S C]
  have he := crossEdges_self_even G C
  have hid : 2 * C.card +
      (crossEdges G C S + crossEdges G C T + crossEdges G C C) + crossEdges G C S =
      (2 * C.card + 2 * crossEdges G C S + crossEdges G C C) + crossEdges G C T := by
    omega
  rw [hid, Nat.odd_add']
  have hh : Even (2 * C.card + 2 * crossEdges G C S + crossEdges G C C) :=
    ((even_two_mul _).add (even_two_mul _)).add he
  simp [hh]

theorem crossEdges_univ_split (G : SimpleGraph V) (S T : Finset V) :
    crossEdges G T Finset.univ = crossEdges G S T + ∑ t ∈ T, degreeOutside G S t := by
  rw [crossEdges_symm G S T, crossEdges_sum, crossEdges_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have he : (Finset.univ.filter (G.Adj t)) =
      S.filter (G.Adj t) ∪ (Finset.univ \ S).filter (G.Adj t) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    tauto
  rw [he, Finset.card_union_of_disjoint]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
      (Finset.mem_filter.mp hx).1

theorem residualBlock_injective (G : SimpleGraph V) (S : Finset V) :
    Function.Injective (residualBlock G S) := by
  intro C D he
  ext v
  have hh := congrArg (fun B => Sum.inl (v, (0 : Fin 2)) ∈ B) he
  simpa only [slot_mem_residualBlock] using (Iff.of_eq hh)

theorem residualBlock_ne_singleton (G : SimpleGraph V) (S C : Finset V)
    (hC : C.Nonempty) (x : GadgetVertex G) : residualBlock G S C ≠ {x} := by
  intro he
  obtain ⟨v, hv⟩ := hC
  have ha : Sum.inl (v, (0 : Fin 2)) ∈ residualBlock G S C := by simp [hv]
  have hb : Sum.inl (v, (1 : Fin 2)) ∈ residualBlock G S C := by simp [hv]
  rw [he, Finset.mem_singleton] at ha hb
  have hh := ha.trans hb.symm
  have : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inl.inj hh)
  exact (by decide : (0 : Fin 2) ≠ 1) this

theorem canonicalCut_odd_component_iff (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T)
    (D : Finset (GadgetVertex G)) :
    (IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T) D ∧ Odd D.card) ↔
      (∃ t ∈ T, ∃ i : Fin 2, D = {.inl (t, i)}) ∨
      (∃ p : Port G, p.val.1 ∈ S ∧ p.val.2 ∈ T ∧ D = {.inr p}) ∨
      (∃ C ∈ residualComponents G S T, Odd (crossEdges G C T) ∧
        D = residualBlock G S C) := by
  have slot (t : V) (ht : t ∈ T) (i : Fin 2) :
      IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
        {.inl (t, i)} := by
    have hi := canonicalCut_T_slot_isolated G S T hST ht i
    exact isolated_isComponent _ _ _ (by simpa using hi.1)
      (fun y hy => hi.2 y (Finset.mem_sdiff.mp hy).2)
  have port (p : Port G) (hs : p.val.1 ∈ S) (ht : p.val.2 ∈ T) :
      IsComponent (matchingGadget G) (Finset.univ \ canonicalCut G S T)
        {.inr p} := by
    have hi := canonicalCut_ST_port_isolated G S T hST p hs ht
    exact isolated_isComponent _ _ _ (by simpa using hi.1)
      (fun y hy => hi.2 y (Finset.mem_sdiff.mp hy).2)
  constructor
  · rintro ⟨hD, ho⟩
    obtain ⟨x⟩ := hD.2.1.nonempty
    have hx := (Finset.mem_sdiff.mp (hD.1 x.property)).2
    rcases canonicalCut_survivor_cases G S T x.val hx with h | h | h | h
    · obtain ⟨t, ht, i, he⟩ := h
      exact Or.inl ⟨t, ht, i, isComponent_eq_of_mem _ hD (slot t ht i)
        x.property (by simp [he])⟩
    · obtain ⟨p, hs, ht, he⟩ := h
      exact Or.inr (Or.inl ⟨p, hs, ht, isComponent_eq_of_mem _ hD (port p hs ht)
        x.property (by simp [he])⟩)
    · obtain ⟨p, hs, ht, he⟩ := h
      obtain ⟨hc, hcard⟩ := canonicalCut_SS_pair G S T hST p hs ht
      have hd := isComponent_eq_of_mem _ hD hc x.property (by simp [he])
      rw [hd, hcard] at ho
      norm_num at ho
    · obtain ⟨C, hC, hxC⟩ := h
      have hd := isComponent_eq_of_mem _ hD
        (residualBlock_isComponent G S T C hn hST hC) x.property hxC
      exact Or.inr (Or.inr ⟨C, hC,
        (residualBlock_odd_iff G S T C hST hC).mp (hd ▸ ho), hd⟩)
  · rintro (⟨t, ht, i, rfl⟩ | ⟨p, hs, ht, rfl⟩ | ⟨C, hC, ho, rfl⟩)
    · exact ⟨slot t ht i, by simp⟩
    · exact ⟨port p hs ht, by simp⟩
    · exact ⟨residualBlock_isComponent G S T C hn hST hC,
        (residualBlock_odd_iff G S T C hST hC).mpr ho⟩

theorem canonicalCut_oddComponents (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T) :
    ((⊤ : (matchingGadget G).Subgraph).deleteVerts
      (canonicalCut G S T : Set (GadgetVertex G))).coe.oddComponents.ncard =
      2 * T.card + crossEdges G S T + oddCount G S T := by
  let A : Finset (V × Fin 2) := T ×ˢ Finset.univ
  let B : Finset (Port G) := Finset.univ.filter fun p => p.val.1 ∈ S ∧ p.val.2 ∈ T
  let R := (residualComponents G S T).filter fun C => Odd (crossEdges G C T)
  let f : ((V × Fin 2) ⊕ Port G) ⊕ Finset V → Finset (GadgetVertex G) :=
    fun z => match z with
    | .inl (.inl v) => {.inl v}
    | .inl (.inr p) => {.inr p}
    | .inr C => residualBlock G S C
  have nonemptyR : ∀ C ∈ R, C.Nonempty := by
    intro C hC
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    obtain ⟨v⟩ := hc.2.1.nonempty
    exact ⟨v.val, v.property⟩
  have hinj : ∀ a ∈ (A.disjSum B).disjSum R, ∀ b ∈ (A.disjSum B).disjSum R,
      f a = f b → a = b := by
    intro a ha b hb he
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hh : a = b := by
          cases a <;> cases b <;> simpa [f] using he
        exact congrArg Sum.inl hh
      | inr D =>
        have hd : D ∈ R := by simpa using hb
        cases a with
        | inl v => exact (residualBlock_ne_singleton G S D (nonemptyR D hd) _ he.symm).elim
        | inr p => exact (residualBlock_ne_singleton G S D (nonemptyR D hd) _ he.symm).elim
    | inr C =>
      cases b with
      | inl b =>
        have hc : C ∈ R := by simpa using ha
        cases b with
        | inl v => exact (residualBlock_ne_singleton G S C (nonemptyR C hc) _ he).elim
        | inr p => exact (residualBlock_ne_singleton G S C (nonemptyR C hc) _ he).elim
      | inr D => exact congrArg Sum.inr (residualBlock_injective G S he)
  have himage : ((components (matchingGadget G) (Finset.univ \ canonicalCut G S T)).filter
      fun D => Odd D.card) = ((A.disjSum B).disjSum R).image f := by
    ext D
    simp only [Finset.mem_filter, components, Finset.mem_univ, true_and]
    rw [canonicalCut_odd_component_iff G hn S T hST D]
    constructor
    · rintro (⟨t, ht, i, rfl⟩ | ⟨p, hs, ht, rfl⟩ | ⟨C, hC, ho, rfl⟩)
      · exact Finset.mem_image.mpr ⟨.inl (.inl (t, i)), by simp [A, ht], rfl⟩
      · exact Finset.mem_image.mpr ⟨.inl (.inr p), by simp [B, hs, ht], rfl⟩
      · exact Finset.mem_image.mpr ⟨.inr C, by simpa [R] using And.intro hC ho, rfl⟩
    · intro hz
      obtain ⟨z, hzmem, rfl⟩ := Finset.mem_image.mp hz
      cases z with
      | inl z =>
        cases z with
        | inl v =>
          have hv : v.1 ∈ T := by simpa [A] using hzmem
          exact Or.inl ⟨v.1, hv, v.2, rfl⟩
        | inr p =>
          have hp : p.val.1 ∈ S ∧ p.val.2 ∈ T := by simpa [B] using hzmem
          exact Or.inr (Or.inl ⟨p, hp.1, hp.2, rfl⟩)
      | inr C =>
        have hc : C ∈ residualComponents G S T ∧ Odd (crossEdges G C T) := by
          simpa [R] using hzmem
        exact Or.inr (Or.inr ⟨C, hc.1, hc.2, rfl⟩)
  rw [oddComponents_deleteVerts, himage, Finset.card_image_iff.mpr hinj,
    Finset.card_disjSum, Finset.card_disjSum]
  have hb : B.card = crossEdges G S T := ports_rectangle_card G S T
  simp only [A, Finset.card_product, Finset.card_univ, Fintype.card_fin, hb]
  change T.card * 2 + crossEdges G S T + oddCount G S T = _
  omega

theorem canonicalCut_deficiency (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, G.Adj v w) (S T : Finset V) (hST : Disjoint S T) :
    gadgetDeficiency G (canonicalCut G S T) = -delta G S T := by
  unfold gadgetDeficiency
  rw [canonicalCut_oddComponents G hn S T hST, Set.ncard_coe_finset,
    canonicalCut_card, crossEdges_univ_split]
  push_cast
  unfold delta
  ring

theorem delta_nonneg_of_gadget_tutte (G : SimpleGraph V)
    (h : ∀ U, ¬ (matchingGadget G).IsTutteViolator U)
    (S T : Finset V) (hST : Disjoint S T) : 0 ≤ delta G S T := by
  obtain ⟨M, hM⟩ := (SimpleGraph.tutte (G := matchingGadget G)).mpr h
  have hn : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w, hw, _⟩ := slot_partner G M hM v 0
    exact ⟨w, hw⟩
  have hh := h (canonicalCut G S T)
  rw [gadget_violator_iff, canonicalCut_deficiency G hn S T hST] at hh
  omega

theorem gadget_tutte_iff (G : SimpleGraph V) :
    (∀ U, ¬ (matchingGadget G).IsTutteViolator U) ↔
      ∀ S T, Disjoint S T → 0 ≤ delta G S T := by
  constructor
  · exact delta_nonneg_of_gadget_tutte G
  · intro h U hU
    have hn := neighbor_of_delta G h
    obtain ⟨S, T, hST, hle⟩ := gadget_cut_normalization G hn U
    rw [canonicalCut_deficiency G hn S T hST] at hle
    have hpos := (gadget_violator_iff G U).mp hU
    have hnonneg := h S T hST
    omega

theorem twoFactor_iff (G : SimpleGraph V) :
    Nonempty (TwoFactor G) ↔ ∀ S T, Disjoint S T → 0 ≤ delta G S T := by
  classical
  rw [factor_iff_gadget_matching, SimpleGraph.tutte, gadget_tutte_iff]

theorem deltaStar_even (G : SimpleGraph V) (S T : Finset V) (h : Disjoint S T) :
    Even (deltaStar G S T) := by
  exact (delta_even G S T h).sub (even_two_mul _)

theorem component_nonempty {G : SimpleGraph V} {U C : Finset V}
    (hC : C ∈ components G U) : C.Nonempty := by
  obtain ⟨x⟩ := (Finset.mem_filter.mp hC).2.2.1.nonempty
  exact ⟨x.val, x.property⟩

theorem components_card_le (G : SimpleGraph V) (U : Finset V) :
    (components G U).card ≤ U.card := by
  have h := Finset.card_biUnion (components_partition G U).2
  rw [(components_partition G U).1] at h
  rw [h]
  calc
    (components G U).card = ∑ C ∈ components G U, 1 := by simp
    _ ≤ ∑ C ∈ components G U, C.card := Finset.sum_le_sum fun C hC =>
      (component_nonempty hC).card_pos

theorem components_of_connected (G : SimpleGraph V) (U : Finset V)
    (hc : ConnectedOn G U) : components G U = {U} := by
  ext C
  simp only [components, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hC
    apply Finset.Subset.antisymm hC.1
    obtain ⟨x⟩ := hC.2.1.nonempty
    exact connected_subset_closed hc ⟨x.val, Finset.mem_inter.mpr
      ⟨hC.1 x.property, x.property⟩⟩ hC.2.2
  · rintro rfl
    exact ⟨Finset.Subset.refl _, hc, fun _ _ _ hy _ => hy⟩

theorem oddCount_le_residual_card (G : SimpleGraph V) (S T : Finset V) :
    oddCount G S T ≤ (Finset.univ \ (S ∪ T)).card := by
  exact (Finset.card_filter_le _ _).trans (components_card_le G _)

theorem oddCount_le_one (G : SimpleGraph V) (S T : Finset V)
    (hc : ConnectedOn G (Finset.univ \ (S ∪ T))) : oddCount G S T ≤ 1 := by
  unfold oddCount residualComponents
  rw [components_of_connected G _ hc]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem delta_nonneg_of_neg_one_le (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (h : -1 ≤ delta G S T) : 0 ≤ delta G S T := by
  obtain ⟨z, hz⟩ := delta_even G S T hST
  omega

def someEmbedding (G : SimpleGraph V) : G ↪g plus G where
  toFun := Option.some
  inj' := Option.some_injective V
  map_rel_iff' := Iff.rfl

theorem degreeOutside_plus_insert_none (G : SimpleGraph V) (S : Finset V) (v : V) :
    degreeOutside (plus G) (insert none (S.image some)) (some v) = degreeOutside G S v := by
  unfold degreeOutside
  have he : ((Finset.univ \ insert none (S.image some)).filter ((plus G).Adj (some v))) =
      ((Finset.univ \ S).filter (G.Adj v)).image some := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_image_of_injective _ (Option.some_injective V)]

theorem delta_plus_insert_none (G : SimpleGraph V) (S T : Finset V) :
    delta (plus G) (insert none (S.image some)) (T.image some) = delta G S T + 2 := by
  have hi : Function.Injective (fun C : Finset V => C.image (some : V → Option V)) :=
    by
      intro A B h
      ext x
      have := Finset.ext_iff.mp h (some x)
      simpa using this
  have he : Finset.univ \ (insert none (S.image some) ∪ T.image some) =
      (Finset.univ \ (S ∪ T)).image some := by
    ext x
    cases x <;> simp
  have hcomp : residualComponents (plus G) (insert none (S.image some)) (T.image some) =
      (residualComponents G S T).image (fun C => C.image some) := by
    unfold residualComponents
    rw [he]
    exact components_image G (someEmbedding G) _
  have hedge : ∀ C : Finset V, crossEdges (plus G) (C.image some) (T.image some) =
      crossEdges G C T := by
    intro C
    simp only [crossEdges_sum, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    apply Finset.sum_congr rfl
    intro x hx
    have hh : ((T.image some).filter ((plus G).Adj (some x))) =
        (T.filter (G.Adj x)).image some := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      cases y <;> simp [plus]
    rw [hh, Finset.card_image_of_injective _ (Option.some_injective V)]
  have ho : oddCount (plus G) (insert none (S.image some)) (T.image some) = oddCount G S T := by
    unfold oddCount
    rw [hcomp, Finset.filter_image]
    simp_rw [hedge]
    exact Finset.card_image_of_injective _ hi
  simp only [delta, ho, Finset.card_insert_of_notMem (by simp : none ∉ S.image some),
    Finset.card_image_of_injective _ (Option.some_injective V),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_insert_none]
  push_cast
  ring

theorem plus_connectedOn (G : SimpleGraph V) (U : Finset (Option V)) (hu : none ∈ U) :
    ConnectedOn (plus G) U := by
  let z : (U : Set (Option V)) := ⟨none, hu⟩
  have hz : ∀ x : (U : Set (Option V)), (plus G).induce (U : Set (Option V)) |>.Reachable x z := by
    intro x
    by_cases he : x = z
    · subst x; exact SimpleGraph.Reachable.refl _
    · apply SimpleGraph.Adj.reachable
      have : x.val ≠ none := fun h => he (Subtype.ext h)
      cases hx : x.val with
      | none => exact (this hx).elim
      | some v => change (plus G).Adj x.val none; rw [hx]; trivial
  letI : Nonempty (U : Set (Option V)) := ⟨z⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem degreeOutside_plus_image (G : SimpleGraph V) (S : Finset V) (v : V) :
    degreeOutside (plus G) (S.image some) (some v) = degreeOutside G S v + 1 := by
  unfold degreeOutside
  have he : ((Finset.univ \ S.image some).filter ((plus G).Adj (some v))) =
      insert none (((Finset.univ \ S).filter (G.Adj v)).image some) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V)]

theorem degreeOutside_plus_none (G : SimpleGraph V) (S : Finset V) :
    degreeOutside (plus G) (S.image some) none = Fintype.card V - S.card := by
  unfold degreeOutside
  have he : ((Finset.univ \ S.image some).filter ((plus G).Adj none)) =
      (Finset.univ \ S).image some := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image]
    cases x <;> simp [plus]
  rw [he, Finset.card_image_of_injective _ (Option.some_injective V)]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]

theorem delta_plus_none_right (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (S T : Finset V) (hST : Disjoint S T) :
    0 ≤ delta (plus G) (S.image some) (insert none (T.image some)) := by
  have hST' : Disjoint (S.image (some : V → Option V)) (insert none (T.image some)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hb : a ∈ T := by simpa using hy
    exact Finset.disjoint_left.mp hST ha hb
  apply delta_nonneg_of_neg_one_le _ _ _ hST'
  have hcard : S.card + T.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hST]
    exact Finset.card_le_univ _
  have hr : Finset.univ \ (S.image some ∪ insert none (T.image some)) =
      (Finset.univ \ (S ∪ T)).image some := by
    ext x
    cases x <;> simp [or_comm]
  have ho := oddCount_le_residual_card (plus G) (S.image some) (insert none (T.image some))
  rw [hr, Finset.card_image_of_injective _ (Option.some_injective V)] at ho
  have hrc : (Finset.univ \ (S ∪ T)).card = Fintype.card V - (S.card + T.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint hST]
  rw [hrc] at ho
  have hd : delta (plus G) (S.image some) (insert none (T.image some)) =
      2 * (S.card : ℤ) - T.card - 2 + (Fintype.card V - S.card : ℕ) +
      (∑ t ∈ T, (degreeOutside G S t : ℤ)) -
      oddCount (plus G) (S.image some) (insert none (T.image some)) := by
    simp only [delta, Finset.card_image_of_injective _ (Option.some_injective V),
      Finset.card_insert_of_notMem (by simp : none ∉ T.image some),
      Finset.sum_insert (by simp : none ∉ T.image some), degreeOutside_plus_none,
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_image,
      Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    ring
  have hsumn : 0 ≤ ∑ t ∈ T, (degreeOutside G S t : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hd]
  by_cases hs : S.Nonempty
  · have := hs.card_pos
    omega
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    by_cases ht : T.Nonempty
    · obtain ⟨t, ht⟩ := ht
      have hneighbor : 1 ≤ degreeOutside G ∅ t := by
        have hex : ∃ u : V, u ≠ t := by
          by_contra hh
          push Not at hh
          have hu : (Finset.univ : Finset V) ⊆ {t} := by
            intro u _
            exact Finset.mem_singleton.mpr (hh u)
          have := Finset.card_le_card hu
          simp at this
          omega
        obtain ⟨u, hu⟩ := hex
        obtain ⟨v, hv⟩ := (hc t u).nonempty_neighborSet_left hu.symm
        apply Finset.card_pos.mpr
        exact ⟨v, by simpa [degreeOutside] using hv⟩
      have hlo := Finset.single_le_sum (f := fun t => (degreeOutside G ∅ t : ℤ))
        (fun _ _ => Int.natCast_nonneg _) ht
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_zero] at *
      omega
    · have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst T
      have hcon : ConnectedOn (plus G) ((Finset.univ : Finset V).image some) := by
        apply (connectedOn_image_iff G (someEmbedding G) _).mpr
        change (G.induce (↑(Finset.univ : Finset V) : Set V)).Connected
        rw [Finset.coe_univ]
        exact hc.map (G.induceUnivIso.symm.toHom) (G.induceUnivIso.symm.surjective)
      have ho1 := oddCount_le_one (plus G) ((∅ : Finset V).image some)
        (insert none ((∅ : Finset V).image some))
        (hr.symm ▸ (by simpa using hcon))
      simp at *
      omega

theorem zero_degree_card_bound (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (S T : Finset V) (hST : Disjoint S T) :
    (T.filter fun t => degreeOutside G S t = 0).card ≤ 2 * S.card := by
  let A := T.filter fun t => degreeOutside G S t = 0
  have hN : ∀ t ∈ A, ∀ v, G.Adj t v → v ∈ S := by
    intro t ht v htv
    have hz := (Finset.mem_filter.mp ht).2
    have he : ((Finset.univ \ S).filter (G.Adj t)) = ∅ := Finset.card_eq_zero.mp hz
    by_contra hv
    have hm : v ∈ ((Finset.univ \ S).filter (G.Adj t)) := by simp [hv, htv]
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  have hA : Independent G A := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mp hST (hN x hx y hxy) (Finset.mem_filter.mp hy).1
  have hd : ∀ t ∈ A, k ≤ (S.filter (G.Adj t)).card := by
    intro t ht
    have he : (Finset.univ.filter (G.Adj t)) = S.filter (G.Adj t) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv => ⟨hN t ht v hv, hv⟩, And.right⟩
    simpa only [degreeOutside, Finset.sdiff_empty, he] using hdeg t
  have hlo : k * A.card ≤ crossEdges G A S := by
    rw [crossEdges_sum]
    calc
      k * A.card = ∑ t ∈ A, k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hd
  have hhi : crossEdges G S A ≤ (k + 1) * S.card := by
    rw [crossEdges_sum]
    calc
      _ ≤ ∑ s ∈ S, (k + 1) := by
        apply Finset.sum_le_sum
        intro s hs
        apply hstar s (A.filter (G.Adj s))
        · exact fun x hx y hy => hA x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        · exact fun x hx => (Finset.mem_filter.mp hx).2
      _ = _ := by simp [Nat.mul_comm]
  rw [crossEdges_symm] at hlo
  change A.card ≤ 2 * S.card
  nlinarith

theorem delta_plus_none_neither (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (S T : Finset V) (hST : Disjoint S T) :
    0 ≤ delta (plus G) (S.image some) (T.image some) := by
  have hST' : Disjoint (S.image (some : V → Option V)) (T.image some) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hb : a ∈ T := by simpa using hy
    exact Finset.disjoint_left.mp hST ha hb
  apply delta_nonneg_of_neg_one_le _ _ _ hST'
  have ho := oddCount_le_one (plus G) (S.image some) (T.image some)
    (plus_connectedOn G _ (by simp))
  have hA := zero_degree_card_bound G k hk hdeg hstar S T hST
  have hsum : T.card ≤ (T.filter fun t => degreeOutside G S t = 0).card +
      ∑ t ∈ T, degreeOutside G S t := by
    have h := Finset.sum_le_sum (s := T) (f := fun _ => (1 : ℕ))
      (g := fun t => (if degreeOutside G S t = 0 then 1 else 0) + degreeOutside G S t)
      (by intro t ht; split_ifs <;> omega)
    simpa [Finset.sum_add_distrib, ← Finset.sum_filter] using h
  have hsumZ : (∑ t ∈ T, (degreeOutside G S t : ℤ)) =
      (∑ t ∈ T, degreeOutside G S t : ℕ) := by simp
  simp only [delta, Finset.card_image_of_injective _ (Option.some_injective V),
    Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), degreeOutside_plus_image,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, hsumZ]
  omega

theorem plus_deficiency_nonneg (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, k ≤ degreeOutside G ∅ v)
    (hstar : ∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) → A.card ≤ k + 1)
    (hd : ∀ S T, Disjoint S T → -2 ≤ delta G S T) :
    ∀ S T, Disjoint S T → 0 ≤ delta (plus G) S T := by
  intro S T hST
  let A := Finset.univ.filter fun v => some v ∈ S
  let B := Finset.univ.filter fun v => some v ∈ T
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hST (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hS0 : none ∉ S → S = A.image some := by
    intro h
    ext x
    cases x <;> simp [A, h]
  have hS1 : none ∈ S → S = insert none (A.image some) := by
    intro h
    ext x
    cases x <;> simp [A, h]
  have hT0 : none ∉ T → T = B.image some := by
    intro h
    ext x
    cases x <;> simp [B, h]
  have hT1 : none ∈ T → T = insert none (B.image some) := by
    intro h
    ext x
    cases x <;> simp [B, h]
  by_cases hs : none ∈ S
  · have ht : none ∉ T := Finset.disjoint_left.mp hST hs
    rw [hS1 hs, hT0 ht, delta_plus_insert_none]
    have := hd A B hab
    omega
  · rw [hS0 hs]
    by_cases ht : none ∈ T
    · rw [hT1 ht]
      exact delta_plus_none_right G hc hn A B hab
    · rw [hT0 ht]
      exact delta_plus_none_neither G k hk hdeg hstar A B hab

theorem cycleList_of_walk {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (hp : p.IsCycle) : CycleList G p.dropLast.support := by
  refine ⟨?_, ⟨p.dropLast.support_ne_nil, hp.isPath_dropLast.support_nodup,
    p.dropLast.isChain_adj_support⟩, ?_⟩
  · have hlen := hp.three_le_length
    rw [Walk.length_support, Walk.length_dropLast]
    omega
  · intro a b hab
    have ha : a = v := by
      have h := hab.1
      rw [List.head?_eq_some_head p.dropLast.support_ne_nil, Walk.head_support] at h
      exact (Option.some.inj h).symm
    have hb : b = p.penultimate := by
      have h := hab.2
      rw [List.getLast?_eq_some_getLast p.dropLast.support_ne_nil, Walk.getLast_support] at h
      exact (Option.some.inj h).symm
    subst a; subst b
    exact p.adj_penultimate hp.not_nil

theorem factor_component_cycle (G : SimpleGraph V) (F : TwoFactor G)
    (c : F.graph.ConnectedComponent) (v : V) (hv : v ∈ c.supp) :
    ∃ q : List V, CycleList G q ∧ q.head? = some v ∧
      ∀ x, x ∈ q ↔ x ∈ c.supp := by
  have hcy : F.graph.IsCycles := by
    intro a _
    exact F.regular a
  have hn : (F.graph.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    have he := F.regular v
    exact (show Nat.card {w // F.graph.Adj v w} ≠ 0 by omega)
  obtain ⟨p, hp, hc⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
  refine ⟨p.dropLast.support, ?_, ?_, ?_⟩
  · obtain ⟨hlen, hpath, hclose⟩ := cycleList_of_walk p hp
    exact ⟨hlen, ⟨hpath.1, hpath.2.1, hpath.2.2.imp (fun _ _ h => F.subgraph h)⟩,
      fun a b h => F.subgraph (hclose a b h)⟩
  · rw [List.head?_eq_some_head p.dropLast.support_ne_nil, Walk.head_support]
  · intro x
    rw [← hc, Walk.mem_verts_toSubgraph]
    have he := p.support_dropLast_concat hp.not_nil
    rw [← he, List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact p.dropLast.start_mem_support

theorem list_eq_map_some (l : List (Option V)) (h : none ∉ l) :
    ∃ q : List V, q.map some = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    have hl : none ∉ l := fun hh => h (List.mem_cons_of_mem a hh)
    obtain ⟨q, rfl⟩ := ih hl
    cases a with
    | none => exact (h (List.mem_cons_self)).elim
    | some a => exact ⟨a :: q, rfl⟩

theorem pathList_of_map_some (G : SimpleGraph V) (q : List V)
    (h : PathList (plus G) (q.map some)) : PathList G q := by
  refine ⟨fun he => h.1 (by simp [he]), List.Nodup.of_map _ h.2.1, ?_⟩
  simpa only [List.isChain_map, plus] using h.2.2

theorem cycleList_of_map_some (G : SimpleGraph V) (q : List V)
    (h : CycleList (plus G) (q.map some)) : CycleList G q := by
  refine ⟨by simpa using h.1, pathList_of_map_some G q h.2.1, ?_⟩
  intro a b hab
  apply h.2.2 (some a) (some b)
  constructor
  · simpa [List.head?_map, hab.1]
  · simpa [List.getLast?_map, hab.2]

theorem cover_of_plus_factor (G : SimpleGraph V) (F : TwoFactor (plus G)) :
    Nonempty (Cover G) := by
  let c₀ := F.graph.connectedComponentMk none
  obtain ⟨q₀, hq₀, hhead, hmem₀⟩ := factor_component_cycle (plus G) F c₀ none rfl
  have hform : q₀ = none :: q₀.tail := by
    cases q₀ with
    | nil => simp at hhead
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hnd : q₀.tail.Nodup := hq₀.2.1.2.1.tail
  have hn : none ∉ q₀.tail := by
    have h := hq₀.2.1.2.1
    rw [hform, List.nodup_cons] at h
    exact h.1
  obtain ⟨p, hp⟩ := list_eq_map_some q₀.tail hn
  have hpvalid : PathList G p := by
    apply pathList_of_map_some
    rw [hp]
    refine ⟨?_, hnd, hq₀.2.1.2.2.tail⟩
    intro he
    have hlen := hq₀.1
    rw [hform, he] at hlen
    simp at hlen
  have pmem : ∀ v, v ∈ p ↔ some v ∈ c₀.supp := by
    intro v
    have h := hmem₀ (some v)
    rw [hform, List.mem_cons] at h
    simpa [← hp] using h
  let C := {c : F.graph.ConnectedComponent // c ≠ c₀}
  have cycles : ∀ c : C, ∃ q : List V, CycleList G q ∧
      ∀ v, v ∈ q ↔ some v ∈ c.val.supp := by
    intro c
    obtain ⟨v, hv⟩ := c.val.nonempty_supp
    obtain ⟨q, hq, _, hmem⟩ := factor_component_cycle (plus G) F c.val v hv
    have hnone : none ∉ q := by
      intro hh
      exact c.property (ConnectedComponent.eq_of_common_vertex ((hmem none).mp hh) (show none ∈ c₀.supp from rfl))
    obtain ⟨r, hr⟩ := list_eq_map_some q hnone
    refine ⟨r, cycleList_of_map_some G r (hr.symm ▸ hq), ?_⟩
    intro v
    simpa [← hr] using hmem (some v)
  choose q hq hmem using cycles
  let cs : List C := Finset.univ.toList
  let qs := cs.map q
  have qsvalid : ∀ l ∈ qs, CycleList G l := by
    intro l hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact hq c
  have qsnd : qs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun l hl => (qsvalid l hl).2.1.2.1, ?_⟩
    apply List.pairwise_map.mpr
    have hcs : cs.Nodup := Finset.nodup_toList _
    apply hcs.imp
    intro c d hne v hv hw
    apply hne
    apply Subtype.ext
    exact ConnectedComponent.eq_of_common_vertex ((hmem c v).mp hv) ((hmem d v).mp hw)
  refine ⟨⟨p, qs, hpvalid, qsvalid, ?_, ?_⟩⟩
  · apply List.nodup_append'.mpr
    refine ⟨hpvalid.2.1, qsnd, ?_⟩
    intro v hv hw
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact c.property (ConnectedComponent.eq_of_common_vertex ((hmem c v).mp hvl) ((pmem v).mp hv))
  · intro v
    by_cases hv : F.graph.connectedComponentMk (some v) = c₀
    · exact List.mem_append_left _ ((pmem v).mpr hv)
    · apply List.mem_append_right
      apply List.mem_flatten.mpr
      let c : C := ⟨F.graph.connectedComponentMk (some v), hv⟩
      refine ⟨q c, List.mem_map.mpr ⟨c, ?_, rfl⟩, (hmem c v).mpr rfl⟩
      simp [cs]

variable (G : SimpleGraph V)

theorem separation_distance_ge_two (hc : G.Connected) (S T : Finset V)
    (ha : Anticomplete G S T) (ell : ℕ)
    (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell) : 2 ≤ ell := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hd
  have hne : x ≠ y := by
    intro h
    subst y
    exact Finset.disjoint_left.mp ha.1 hx hy
  have hzero : G.dist x y ≠ 0 := fun h => hne (hc.dist_eq_zero_iff.mp h)
  have hone : G.dist x y ≠ 1 := fun h => ha.2 x hx y hy (G.dist_eq_one_iff_adj.mp h)
  omega

theorem bridge_interior_notMem (S T : Finset V) {x y : V}
    (hx : x ∈ S) (hy : y ∈ T) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : 0 < i) (hil : i < p.length) :
    p.getVert i ∉ S ∧ p.getVert i ∉ T := by
  constructor
  · intro h
    have h₁ := hm _ h _ hy
    have h₂ := G.dist_le (p.drop i)
    rw [Walk.drop_length] at h₂
    omega
  · intro h
    have h₁ := hm _ hx _ h
    have h₂ := G.dist_le (p.take i)
    rw [Walk.take_length] at h₂
    omega

theorem bridge_no_edge_left (S T : Finset V) {x y : V}
    (hy : y ∈ T) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : 2 ≤ i) (hil : i ≤ p.length) :
    ∀ a ∈ S, ¬ G.Adj a (p.getVert i) := by
  intro a ha he
  have h₁ := hm _ ha _ hy
  have h₂ := G.dist_le ((p.drop i).cons he)
  simp only [Walk.length_cons, Walk.drop_length] at h₂
  omega

theorem bridge_no_edge_right (S T : Finset V) {x y : V}
    (hx : x ∈ S) (p : G.Walk x y)
    (hm : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b)
    {i : ℕ} (hi : i + 2 ≤ p.length) :
    ∀ b ∈ T, ¬ G.Adj (p.getVert i) b := by
  intro b hb he
  have h₁ := hm _ hx _ hb
  have h₂ := G.dist_le ((p.take i).append he.toWalk)
  simp only [Walk.length_append, Walk.take_length, Walk.length_cons, Walk.length_nil] at h₂
  omega

variable {G : SimpleGraph V}
theorem tree_leaf_ne {T : Finset V} (ht : TreeOn G T) (hn : 1 < T.card) (r : V) :
    ∃ v ∈ T, v ≠ r ∧ ∃ a ∈ T, G.Adj v a ∧
      ∀ x ∈ T, G.Adj v x → x = a := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hn
  letI : Nontrivial (T : Set V) := ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, w, hvw, hv, hw⟩ := ht.exists_ne_and_degree_eq_one
  have leaf : ∀ z : (T : Set V), (G.induce (T : Set V)).degree z = 1 → z.val ≠ r →
      ∃ v ∈ T, v ≠ r ∧ ∃ a ∈ T, G.Adj v a ∧
        ∀ x ∈ T, G.Adj v x → x = a := by
    intro z hz hzr
    obtain ⟨a, hza, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    refine ⟨z, z.property, hzr, a, a.property, hza, ?_⟩
    intro b hb hzb
    exact congrArg Subtype.val (huniq ⟨b, hb⟩ hzb)
  by_cases hvr : v.val = r
  · apply leaf w hw
    intro hwr
    exact hvw (Subtype.ext (hvr.trans hwr.symm))
  · exact leaf v hv hvr

theorem tree_erase_leaf {T : Finset V} {v a : V} (ht : TreeOn G T)
    (hv : v ∈ T) (ha : a ∈ T) (hva : G.Adj v a)
    (huniq : ∀ x ∈ T, G.Adj v x → x = a) : TreeOn G (T.erase v) := by
  classical
  let v' : (T : Set V) := ⟨v, hv⟩
  have hdeg : (G.induce (T : Set V)).degree v' = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨⟨a, ha⟩, hva, ?_⟩
    intro b hb
    exact Subtype.ext (huniq b b.property hb)
  have hc := ht.connected.induce_compl_singleton_of_degree_eq_one hdeg
  let f : ((G.induce (T : Set V)).induce {v'}ᶜ) →g G.induce (T.erase v : Set V) := {
    toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨
      fun he => x.property (Set.mem_singleton_iff.mpr (Subtype.ext he)), x.val.property⟩⟩
    map_rel' := fun h => h }
  refine ⟨hc.map f ?_, ht.isAcyclic.embedding (G.induceHomOfLE (Finset.erase_subset _ _))⟩
  intro x
  refine ⟨⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩, ?_⟩, rfl⟩
  intro he
  exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val (Set.mem_singleton_iff.mp he))

theorem parity_backbone (T B : Finset V) (hT : TreeOn G T)
    (hB : TreeOn G B) (hd : Disjoint T B) (w : V) (hw : w ∈ B)
    (hr : ∃ r ∈ T, G.Adj r w)
    (hedge : ∀ t ∈ T, ∀ b ∈ B, G.Adj t b → b = w) :
    ∃ A C : Finset V, Disjoint A C ∧ A ∪ C = T ∧
      TreeOn G (A ∪ B) ∧ TreeOn G (C ∪ B) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨r, hrT, hrw⟩ := hr
    by_cases hn : 1 < T.card
    · obtain ⟨v, hv, hvr, a, ha, hva, hu⟩ := tree_leaf_ne hT hn r
      have ht' := tree_erase_leaf hT hv ha hva hu
      obtain ⟨A₀, C₀, hd₀, he₀, hA₀, hC₀⟩ := ih (T.erase v)
        (Finset.erase_ssubset hv) ht' (hd.mono_left (Finset.erase_subset _ _))
        ⟨r, Finset.mem_erase.mpr ⟨Ne.symm hvr, hrT⟩, hrw⟩
        (fun t ht => hedge t (Finset.mem_of_mem_erase ht))
      have ha' : a ∈ A₀ ∪ C₀ := by
        rw [he₀]; exact Finset.mem_erase.mpr ⟨hva.ne.symm, ha⟩
      have orient : ∃ A C : Finset V, Disjoint A C ∧ A ∪ C = T.erase v ∧
          a ∈ A ∧ TreeOn G (A ∪ B) ∧ TreeOn G (C ∪ B) := by
        rcases Finset.mem_union.mp ha' with h | h
        · exact ⟨A₀, C₀, hd₀, he₀, h, hA₀, hC₀⟩
        · exact ⟨C₀, A₀, hd₀.symm, by rw [Finset.union_comm, he₀], h, hC₀, hA₀⟩
      obtain ⟨A, C, hAC, he, haA, hA, hC⟩ := orient
      have hAT : A ⊆ T := (he ▸ Finset.subset_union_left).trans (Finset.erase_subset _ _)
      have hCT : C ⊆ T := (he ▸ Finset.subset_union_right).trans (Finset.erase_subset _ _)
      have hvA : v ∉ A := fun h => Finset.notMem_erase v T (he ▸ Finset.mem_union_left C h)
      have hvC : v ∉ C := fun h => Finset.notMem_erase v T (he ▸ Finset.mem_union_right A h)
      have hvB : v ∉ B := fun h => Finset.disjoint_left.mp hd hv h
      by_cases hvw : G.Adj v w
      · refine ⟨A, insert v C, by simpa [hvA] using hAC, ?_, hA, ?_⟩
        · rw [Finset.union_insert, he, Finset.insert_erase hv]
        · rw [Finset.insert_union]
          apply hC.induce_insert_of_unique_adj (by simp [hvC, hvB])
            (Finset.mem_union_right C hw) hvw
          intro b hb hvb
          rcases Finset.mem_union.mp hb with hb | hb
          · have hba := hu b (hCT hb) hvb
            exact (Finset.disjoint_left.mp hAC haA (hba ▸ hb)).elim
          · exact hedge v hv b hb hvb
      · refine ⟨insert v A, C, by simpa [hvC] using hAC, ?_, ?_, hC⟩
        · rw [Finset.insert_union, he, Finset.insert_erase hv]
        · rw [Finset.insert_union]
          apply hA.induce_insert_of_unique_adj (by simp [hvA, hvB])
            (Finset.mem_union_left B haA) hva
          intro b hb hvb
          rcases Finset.mem_union.mp hb with hb | hb
          · exact hu b (hAT hb) hvb
          · exact (hvw ((hedge v hv b hb hvb) ▸ hvb)).elim
    · have he : T = {r} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨hrT, fun x hx => Finset.card_le_one.mp (by omega) x hx r hrT⟩
      refine ⟨{r}, ∅, by simp, by simpa using he.symm, ?_, by simpa using hB⟩
      simp only [Finset.singleton_union]
      exact hB.induce_insert_of_unique_adj
        (fun h => Finset.disjoint_left.mp hd hrT h) hw hrw
        (fun b hb hrb => hedge r hrT b hb hrb)

theorem half_backbone (T B : Finset V) (hT : TreeOn G T)
    (hB : TreeOn G B) (hd : Disjoint T B) (w : V) (hw : w ∈ B)
    (hr : ∃ r ∈ T, G.Adj r w)
    (hedge : ∀ t ∈ T, ∀ b ∈ B, G.Adj t b → b = w) :
    ∃ A ⊆ T, (T.card + 1) / 2 ≤ A.card ∧ TreeOn G (A ∪ B) := by
  obtain ⟨A, C, hAC, he, hA, hC⟩ := parity_backbone T B hT hB hd w hw hr hedge
  have hcard := Finset.card_union_of_disjoint hAC
  rw [he] at hcard
  by_cases h : (T.card + 1) / 2 ≤ A.card
  · exact ⟨A, he ▸ Finset.subset_union_left, h, hA⟩
  · exact ⟨C, he ▸ Finset.subset_union_right, by omega, hC⟩

variable (G : SimpleGraph V)

theorem separation_bound (hc : G.Connected) (S T : Finset V)
    (hs : TreeOn G S) (ht : TreeOn G T) (ha : Anticomplete G S T)
    (ell : ℕ) (hd : ∃ x ∈ S, ∃ y ∈ T, G.dist x y = ell)
    (hm : ∀ x ∈ S, ∀ y ∈ T, ell ≤ G.dist x y) :
    (S.card + 1) / 2 + (T.card + 1) / 2 + ell - 1 ≤ largestInducedTreeSize G := by
  have hell := separation_distance_ge_two G hc S T ha ell hd
  obtain ⟨x, hx, y, hy, hxy⟩ := hd
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have plen : p.length = ell := hp.trans hxy
  have pmin : ∀ a ∈ S, ∀ b ∈ T, p.length ≤ G.dist a b := by
    simpa [plen] using hm
  let q := (p.drop 1).take (ell - 2)
  let W := q.support.toFinset
  have qdist : q.length = G.dist _ _ :=
    length_eq_dist_of_subwalk hp (((p.drop 1).isSubwalk_take _).trans (p.isSubwalk_drop 1))
  have qlen : q.length = ell - 2 := by simp [q, Walk.take_length, Walk.drop_length, plen]; omega
  have wtree : TreeOn G W := q.induce_support_isTree_of_length_eq_dist qdist
  have wcard : W.card = ell - 1 := by
    dsimp [W]
    rw [List.toFinset_card_of_nodup (q.isPath_of_length_eq_dist qdist).support_nodup,
      Walk.length_support, qlen]
    omega
  have windex : ∀ b ∈ W, ∃ i, 0 < i ∧ i < ell ∧ b = p.getVert i := by
    intro b hb
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hb)
    have hjn : j ≤ ell - 2 := by simpa [qlen] using hjl
    refine ⟨1 + j, by omega, by omega, ?_⟩
    simpa [q, Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hjn] using hj.symm
  have wfirst : p.getVert 1 ∈ W := List.mem_toFinset.mpr q.start_mem_support
  have wlast : p.getVert (ell - 1) ∈ W := by
    have h := q.end_mem_support
    have he : 1 + (ell - 2) = ell - 1 := by omega
    simpa [W, q, Walk.drop_getVert, he] using h
  have sw : Disjoint S W := by
    apply Finset.disjoint_left.mpr
    intro b hb hbW
    obtain ⟨i, hi, hil, rfl⟩ := windex b hbW
    exact (bridge_interior_notMem G S T hx hy p pmin hi (by omega)).1 hb
  have tw : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro b hb hbW
    obtain ⟨i, hi, hil, rfl⟩ := windex b hbW
    exact (bridge_interior_notMem G S T hx hy p pmin hi (by omega)).2 hb
  have leftEdge : ∀ a ∈ S, ∀ b ∈ W, G.Adj a b → b = p.getVert 1 := by
    intro a haS b hb hab
    obtain ⟨i, hi, hil, rfl⟩ := windex b hb
    by_cases he : i = 1
    · rw [he]
    · exact (bridge_no_edge_left G S T hy p pmin (by omega) (by omega) a haS hab).elim
  obtain ⟨A, hAS, hAc, hAt⟩ := half_backbone S W hs wtree sw (p.getVert 1) wfirst
    ⟨x, hx, by simpa using p.adj_getVert_succ (i := 0) (by omega)⟩ leftEdge
  have taw : Disjoint T (A ∪ W) := Finset.disjoint_union_right.mpr
    ⟨ha.1.symm.mono_right hAS, tw⟩
  have rightEdge : ∀ t ∈ T, ∀ b ∈ A ∪ W, G.Adj t b → b = p.getVert (ell - 1) := by
    intro t htT b hb htb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact (ha.2 b (hAS hb) t htT htb.symm).elim
    · obtain ⟨i, hi, hil, rfl⟩ := windex b hb
      by_cases he : i = ell - 1
      · rw [he]
      · exact (bridge_no_edge_right G S T hx p pmin (by omega) t htT htb.symm).elim
  have hyedge : G.Adj y (p.getVert (ell - 1)) := by
    have h := (p.adj_getVert_succ (i := ell - 1) (by omega)).symm
    have he : ell - 1 + 1 = p.length := by omega
    simpa [he] using h
  obtain ⟨C, hCT, hCc, hCt⟩ := half_backbone T (A ∪ W) ht hAt taw
    (p.getVert (ell - 1)) (Finset.mem_union_right A wlast) ⟨y, hy, hyedge⟩ rightEdge
  have hbound := card_le_largestInducedTreeSize hCt
  rw [Finset.card_union_of_disjoint (taw.mono_left hCT),
    Finset.card_union_of_disjoint (sw.mono_left hAS), wcard] at hbound
  omega

end
end K3.CoverProof

end

-- module K3.CoverCounting
section

namespace K3.CoverProof
open SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Pieces (G : SimpleGraph V) (S : Finset V) (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, Disjoint C S ∧ ConnectedOn G C) ∧
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Anticomplete G C D

def xi (G : SimpleGraph V) (k : ℕ) (S : Finset V) (P : Finset (Finset V)) : ℤ :=
  (∑ C ∈ P, (min (boundary G C ∩ S).card k : ℤ)) - (k : ℤ) * S.card

def iota (k : ℕ) : ℕ := (k + 1) / 2 + 1

def pieceSupport (G : SimpleGraph V) (P : Finset (Finset V)) (s : V) :=
  P.filter fun C => s ∈ boundary G C

def saturatedVertices (G : SimpleGraph V) (k : ℕ) (S : Finset V)
    (P : Finset (Finset V)) := S.filter fun s => (pieceSupport G P s).card = k + 1

theorem piece_incidence_count (G : SimpleGraph V) (S : Finset V)
    (P : Finset (Finset V)) :
    (∑ C ∈ P, ((boundary G C ∩ S).card : ℤ)) =
      ∑ s ∈ S, ((pieceSupport G P s).card : ℤ) := by
  have he (C : Finset V) : boundary G C ∩ S = S.filter (· ∈ boundary G C) := by
    ext s
    simp [and_comm]
  simp only [he, pieceSupport, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

theorem piece_overlap_count (G : SimpleGraph V) (A : Finset V)
    (P : Finset (Finset V)) (u : V) :
    (∑ v ∈ A, (((pieceSupport G P u ∩ pieceSupport G P v).card) : ℤ)) =
      ∑ C ∈ pieceSupport G P u, ((boundary G C ∩ A).card : ℤ) := by
  have he (v : V) : pieceSupport G P u ∩ pieceSupport G P v =
      pieceSupport G (pieceSupport G P u) v := by
    ext C
    simp [pieceSupport, and_left_comm, and_comm]
  simp_rw [he]
  exact (piece_incidence_count G A (pieceSupport G P u)).symm

theorem piece_deficit_identity (G : SimpleGraph V) (k : ℕ) (S : Finset V)
    (P : Finset (Finset V)) :
    xi G k S P +
      (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) +
      (∑ s ∈ S \ saturatedVertices G k S P,
        ((k : ℤ) - (pieceSupport G P s).card)) =
      (saturatedVertices G k S P).card := by
  have hs : saturatedVertices G k S P ⊆ S := Finset.filter_subset _ _
  have hsplit := Finset.sum_sdiff hs (f := fun s => (k : ℤ) - (pieceSupport G P s).card)
  have hsat : (∑ s ∈ saturatedVertices G k S P,
      ((k : ℤ) - (pieceSupport G P s).card)) = -(saturatedVertices G k S P).card := by
    trans ∑ _s ∈ saturatedVertices G k S P, (-1 : ℤ)
    · apply Finset.sum_congr rfl
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
      push_cast
      ring
    · simp
  rw [hsat] at hsplit
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsplit ⊢
  have hi := piece_incidence_count G S P
  unfold xi
  simp only [Nat.cast_min]
  nlinarith

theorem counting_chain_bound (k a I X : ℤ) (hI : 1 ≤ I) (hXa : X ≤ a)
    (hchain : 1 ≤ a → (a - 1) * (I - 1) ≤ k * k - X) :
    X * I ≤ k * k + I - 1 := by
  by_cases hX : 1 ≤ X
  · have ha : 1 ≤ a := hX.trans hXa
    have hm := mul_le_mul_of_nonneg_right (show X - 1 ≤ a - 1 by omega)
      (show 0 ≤ I - 1 by omega)
    have hc := hchain ha
    nlinarith
  · have hm := mul_nonpos_of_nonpos_of_nonneg (show X ≤ 0 by omega) (by omega : 0 ≤ I)
    nlinarith [sq_nonneg k]

theorem counting_bound_lt_twice (k : ℕ) (hk : 1 ≤ k) (X : ℤ)
    (h : X * (iota k : ℤ) ≤ (k : ℤ) * k + iota k - 1) : X < 2 * k := by
  have hi : 2 ≤ iota k := by unfold iota; omega
  have hi' : k + 2 ≤ 2 * iota k := by unfold iota; omega
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hiZ : (2 : ℤ) ≤ iota k := by exact_mod_cast hi
  have hiZ' : (k : ℤ) + 2 ≤ 2 * iota k := by exact_mod_cast hi'
  by_contra hn
  have hx : 2 * (k : ℤ) ≤ X := by omega
  have hm := mul_le_mul_of_nonneg_right hx (show 0 ≤ (iota k : ℤ) by omega)
  have hm' := mul_nonneg (show 0 ≤ (k : ℤ) - 1 by omega)
    (show 0 ≤ 2 * (iota k : ℤ) - k - 2 by omega)
  nlinarith

theorem independent_neighbors_tree (G : SimpleGraph V) (v : V) (A : Finset V)
    (hi : Independent G A) (ha : ∀ a ∈ A, G.Adj v a) : TreeOn G (insert v A) := by
  induction A using Finset.induction_on with
  | empty =>
    change (G.induce (↑(insert v ∅ : Finset V) : Set V)).IsTree
    have heq : (↑(insert v ∅ : Finset V) : Set V) = {v} := by simp
    rw [heq]
    let : Nonempty ↥({v} : Set V) := ⟨⟨v, by simp⟩⟩
    let : Subsingleton ↥({v} : Set V) := ⟨by
      intro a b
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm⟩
    exact IsTree.of_subsingleton
  | @insert a A hnot ih =>
    have hsub : A ⊆ insert a A := Finset.subset_insert _ _
    have hT := ih (fun x hx y hy => hi x (hsub hx) y (hsub hy))
      (fun x hx => ha x (hsub hx))
    have hva := ha a (Finset.mem_insert_self _ _)
    have hanot : a ∉ insert v A := by simp [hnot, hva.ne.symm]
    have hout := hT.induce_insert_of_unique_adj hanot (Finset.mem_insert_self v A) hva.symm
      (by
        intro b hb hab
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hi a (Finset.mem_insert_self _ _) b (hsub hb) hab).elim)
    change TreeOn G (insert v (insert a A))
    rw [Finset.insert_comm v a]
    exact hout

theorem independent_neighbors_bound (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (v : V) (A : Finset V)
    (hi : Independent G A) (ha : ∀ a ∈ A, G.Adj v a) : A.card ≤ k + 1 := by
  have hv : v ∉ A := fun h => G.irrefl (ha v h)
  have hb := card_le_largestInducedTreeSize (independent_neighbors_tree G v A hi ha)
  rw [Finset.card_insert_of_notMem hv] at hb
  omega

theorem tree_attach_independent (G : SimpleGraph V) (B L : Finset V)
    (hB : TreeOn G B) (hL : Independent G L) (hd : Disjoint B L)
    (ha : ∀ x ∈ L, ∃ b ∈ B, G.Adj x b ∧ ∀ c ∈ B, G.Adj x c → c = b) :
    TreeOn G (B ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using hB
  | @insert x L hx ih =>
    have hsub : L ⊆ insert x L := Finset.subset_insert _ _
    have ht := ih (fun a ha b hb => hL a (hsub ha) b (hsub hb))
      (Finset.disjoint_of_subset_right hsub hd) (fun a hmem => ha a (hsub hmem))
    obtain ⟨b, hb, hxb, huniq⟩ := ha x (Finset.mem_insert_self _ _)
    have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hnew := ht.induce_insert_of_unique_adj (show x ∉ B ∪ L by simp [hxB, hx])
      (Finset.mem_union_left L hb) hxb (by
        intro c hc hxc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact huniq c hc hxc
        · exact (hL x (Finset.mem_insert_self _ _) c (hsub hc) hxc).elim)
    have he : B ∪ insert x L = insert x (B ∪ L) := by ext z; simp
    rw [he]
    exact hnew

theorem double_star_bound (G : SimpleGraph V) (u v : V) (X Y : Finset V)
    (huv : G.Adj u v) (hi : Independent G (X ∪ Y))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) :
    X.card + Y.card + 2 ≤ largestInducedTreeSize G := by
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hu : u ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.irrefl (hx u h).1
    · exact (hy u h).2.2 rfl
  have hv : v ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx v h).2.2 rfl
    · exact G.irrefl (hy v h).1
  have hb : TreeOn G {u, v} := by
    simpa using independent_neighbors_tree G u {v}
      (by intro a ha b hb; simp only [Finset.mem_singleton] at ha hb; subst a; subst b; exact G.irrefl)
      (by simpa using huv)
  have ht := tree_attach_independent G {u,v} (X ∪ Y) hb hi
    (by simpa [Finset.disjoint_left] using And.intro hu hv) (by
      intro x hm
      rcases Finset.mem_union.mp hm with hm | hm
      · refine ⟨u, by simp, (hx x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · rfl
        · exact ((hx x hm).2.1 hac.symm).elim
      · refine ⟨v, by simp, (hy x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact ((hy x hm).2.1 hac.symm).elim
        · rfl)
  have hcard := card_le_largestInducedTreeSize ht
  have he : ({u,v} : Finset V) ∪ (X ∪ Y) = insert u (insert v (X ∪ Y)) := by ext z; simp
  rw [he, Finset.card_insert_of_notMem (by simp [hu, huv.ne]),
    Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint hd] at hcard
  omega

theorem joined_star_bound (G : SimpleGraph V) (u v w : V) (X Y : Finset V)
    (hne : u ≠ v) (huv : ¬ G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hi : Independent G (insert w (X ∪ Y)))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) :
    X.card + Y.card + 3 ≤ largestInducedTreeSize G := by
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hu : u ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.irrefl (hx u h).1
    · exact (hy u h).2.2 rfl
  have hv : v ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx v h).2.2 rfl
    · exact G.irrefl (hy v h).1
  have hw : w ∉ X ∪ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (hx w h).2.1 hvw
    · exact (hy w h).2.1 huw
  have hb : TreeOn G {w,u,v} := by
    apply independent_neighbors_tree G w {u,v}
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact huv hab
      · exact huv hab.symm
      · exact G.irrefl hab
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact huw.symm
      · exact hvw.symm
  have ht := tree_attach_independent G {w,u,v} (X ∪ Y) hb
    (fun a ha b hb => hi a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    (by simpa [Finset.disjoint_left] using And.intro hw (And.intro hu hv)) (by
      intro x hm
      have hxw : ¬ G.Adj x w := hi x (Finset.mem_insert_of_mem hm) w (Finset.mem_insert_self _ _)
      rcases Finset.mem_union.mp hm with hm | hm
      · refine ⟨u, by simp, (hx x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hxw hac).elim
        · rfl
        · exact ((hx x hm).2.1 hac.symm).elim
      · refine ⟨v, by simp, (hy x hm).1.symm, ?_⟩
        intro c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact (hxw hac).elim
        · exact ((hy x hm).2.1 hac.symm).elim
        · rfl)
  have hcard := card_le_largestInducedTreeSize ht
  have he : ({w,u,v} : Finset V) ∪ (X ∪ Y) = insert w (insert u (insert v (X ∪ Y))) := by ext z; simp
  rw [he, Finset.card_insert_of_notMem (by simp [hw, huw.ne.symm, hvw.ne.symm]),
    Finset.card_insert_of_notMem (by simp [hu, hne]),
    Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint hd] at hcard
  omega

theorem saturated_stars_cohesion (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (u v : V) (hne : u ≠ v) (X Y : Finset V)
    (hX : X.card = k + 1) (hY : Y.card = k + 1)
    (hi : Independent G (X ∪ Y))
    (hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v)
    (hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u) : False := by
  by_cases huv : G.Adj u v
  · have := double_star_bound G u v X Y huv hi hx hy
    omega
  have hd : Disjoint X Y := Finset.disjoint_left.mpr fun x hX hY => (hx x hX).2.1 (hy x hY).1
  have hux : u ∉ X := fun h => G.irrefl (hx u h).1
  have hvy : v ∉ Y := fun h => G.irrefl (hy v h).1
  have huy : u ∉ Y := fun h => (hy u h).2.2 rfl
  have hvx : v ∉ X := fun h => (hx v h).2.2 rfl
  have hA := independent_neighbors_tree G u X
    (fun a ha b hb => hi a (Finset.mem_union_left Y ha) b (Finset.mem_union_left Y hb))
    (fun a ha => (hx a ha).1)
  have hB := independent_neighbors_tree G v Y
    (fun a ha b hb => hi a (Finset.mem_union_right X ha) b (Finset.mem_union_right X hb))
    (fun a ha => (hy a ha).1)
  have hab : Anticomplete G (insert u X) (insert v Y) := by
    refine ⟨by simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, hd, hne.symm, huy, hvx], ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
    · exact huv hab
    · exact (hy b hb).2.1 hab
    · exact (hx a ha).2.1 hab.symm
    · exact hi a (Finset.mem_union_left Y ha) b (Finset.mem_union_right X hb) hab
  obtain ⟨⟨a,b⟩, hm, hmin⟩ := Finset.exists_min_image
    ((insert u X).product (insert v Y)) (fun p => G.dist p.1 p.2)
    ⟨(u,v), by simp⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  have hdist : ∃ x ∈ insert u X, ∃ y ∈ insert v Y, G.dist x y = G.dist a b := ⟨a,ha,b,hb,rfl⟩
  have hminimal : ∀ x ∈ insert u X, ∀ y ∈ insert v Y, G.dist a b ≤ G.dist x y :=
    fun x hx y hy => hmin (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have hell := separation_distance_ge_two G hc _ _ hab _ hdist
  have hbound := separation_bound G hc _ _ hA hB hab _ hdist hminimal
  rw [Finset.card_insert_of_notMem hux, Finset.card_insert_of_notMem hvy, hX, hY] at hbound
  omega

theorem piece_representatives (G : SimpleGraph V) (S : Finset V)
    (P Q : Finset (Finset V)) (hP : Pieces G S P) (hQ : Q ⊆ P)
    (f : Finset V → V) (hf : ∀ C ∈ Q, f C ∈ C) :
    (Q.image f).card = Q.card ∧ Independent G (Q.image f) := by
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    exact Finset.disjoint_left.mp (hP.2 C (hQ hC) D (hQ hD) hn).1
      (hf C hC) (he.symm ▸ hf D hD)
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro x hx y hy hxy
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hy
  by_cases he : C = D
  · subst D
    exact G.irrefl hxy
  · exact (hP.2 C (hQ hC) D (hQ hD) he).2 _ (hf C hC) _ (hf D hD) hxy

theorem piece_support_bound (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) (s : V) :
    (pieceSupport G P s).card ≤ k + 1 := by
  let Q := pieceSupport G P s
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj s x := by
    intro C hC
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hC).2).2.2
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else s
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj s (f C) := by
    intro C hC
    simpa only [f, dif_pos hC] using (hex C hC).choose_spec
  obtain ⟨hcard, hi⟩ := piece_representatives G S P Q hP
    (Finset.filter_subset _ _) f (fun C hC => (hf C hC).1)
  rw [← hcard]
  apply independent_neighbors_bound G k ht s _ hi
  intro a ha
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
  exact (hf C hC).2

theorem piece_mask_crossing (G : SimpleGraph V) (C : Finset V)
    (hc : ConnectedOn G C) (s : V) (hne : (mask G C s).Nonempty)
    (hproper : ¬ ∀ y ∈ C, G.Adj s y) :
    ∃ x ∈ C, ∃ y ∈ C, G.Adj s x ∧ G.Adj x y ∧ ¬ G.Adj s y := by
  by_contra hn
  push Not at hn
  have hsub : C ⊆ mask G C s := by
    apply connected_subset_closed hc
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).1, hx⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hxC, hsx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hy, hn x hxC y hy hsx hxy⟩
  exact hproper (fun y hy => (Finset.mem_filter.mp (hsub hy)).2)

theorem saturated_complete (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) (s : V)
    (hs : s ∈ saturatedVertices G k S P) (C : Finset V)
    (hC : C ∈ pieceSupport G P s) : ∀ y ∈ C, G.Adj s y := by
  have hsS := (Finset.mem_filter.mp hs).1
  have hsCard := (Finset.mem_filter.mp hs).2
  have hCP := (Finset.mem_filter.mp hC).1
  have hseen := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).2).2.2
  by_contra hn
  have hmask : (mask G C s).Nonempty := by
    obtain ⟨x, hx, ha⟩ := hseen
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩⟩
  obtain ⟨x, hx, y, hy, hsx, hxy, hnsy⟩ :=
    piece_mask_crossing G C (hP.1 C hCP).2 s hmask hn
  let Q := pieceSupport G P s
  have hex : ∀ D ∈ Q, ∃ z ∈ D, G.Adj s z := by
    intro D hD
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hD).2).2.2
  let f : Finset V → V := fun D =>
    if D = C then x else if h : D ∈ Q then (hex D h).choose else s
  have hf : ∀ D ∈ Q, f D ∈ D ∧ G.Adj s (f D) := by
    intro D hD
    by_cases he : D = C
    · subst D
      simpa [f] using And.intro hx hsx
    · simpa [f, he, hD] using (hex D hD).choose_spec
  have hfC : f C = x := by simp [f]
  let A := Q.image f
  obtain ⟨hcard, hi⟩ := piece_representatives G S P Q hP
    (Finset.filter_subset _ _) f (fun D hD => (hf D hD).1)
  have ha : ∀ a ∈ A, G.Adj s a := by
    intro a ha
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp ha
    exact (hf D hD).2
  have hsA : s ∉ A := fun h => G.irrefl (ha s h)
  have hyA : y ∉ A := fun h => hnsy (ha y h)
  have hys : y ≠ s := by
    intro he
    exact Finset.disjoint_left.mp (hP.1 C hCP).1 hy (he ▸ hsS)
  have hxA : x ∈ A := by
    exact Finset.mem_image.mpr ⟨C, hC, hfC⟩
  have htree := independent_neighbors_tree G s A hi ha
  have hbig := htree.induce_insert_of_unique_adj
    (show y ∉ insert s A by simp [hys, hyA])
    (Finset.mem_insert_of_mem hxA) hxy.symm (by
      intro z hz hyz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hnsy hyz.symm).elim
      · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hz
        by_cases he : D = C
        · subst D
          exact hfC
        · exact ((hP.2 C hCP D (Finset.mem_filter.mp hD).1 (Ne.symm he)).2
            y hy (f D) (hf D hD).1 hyz).elim)
  have hb := card_le_largestInducedTreeSize hbig
  rw [Finset.card_insert_of_notMem (show y ∉ insert s A by simp [hys, hyA]),
    Finset.card_insert_of_notMem hsA] at hb
  change (Q.image f).card = Q.card at hcard
  change Q.card = k + 1 at hsCard
  dsimp [A] at hb
  omega

theorem piece_slack_budget (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P) :
    0 ≤ (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) ∧
    (∑ C ∈ P, ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)) ≤
      (saturatedVertices G k S P).card - xi G k S P := by
  have hd := piece_deficit_identity G k S P
  have hn : 0 ≤ ∑ s ∈ S \ saturatedVertices G k S P,
      ((k : ℤ) - (pieceSupport G P s).card) := by
    apply Finset.sum_nonneg
    intro s hs
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hs
    have hb := piece_support_bound G k ht S P hP s
    have hne : (pieceSupport G P s).card ≠ k + 1 := by
      intro he
      exact hn (Finset.mem_filter.mpr ⟨hs, he⟩)
    omega
  refine ⟨Finset.sum_nonneg (fun C _ => ?_), by omega⟩
  have := min_le_left (boundary G C ∩ S).card k
  omega

theorem piece_chain_of_overlap (G : SimpleGraph V) (k : ℕ)
    (ht : largestInducedTreeSize G ≤ k + 2) (S : Finset V)
    (P : Finset (Finset V)) (hP : Pieces G S P)
    (hoverlap : ∀ u ∈ saturatedVertices G k S P,
      ∀ v ∈ saturatedVertices G k S P, u ≠ v →
        iota k ≤ (pieceSupport G P u ∩ pieceSupport G P v).card) :
    xi G k S P ≤ (saturatedVertices G k S P).card ∧
      (1 ≤ (saturatedVertices G k S P).card →
        ((saturatedVertices G k S P).card - 1 : ℤ) * ((iota k : ℤ) - 1) ≤
          (k : ℤ) * k - xi G k S P) := by
  let A := saturatedVertices G k S P
  let σ := fun C : Finset V => ((boundary G C ∩ S).card - min (boundary G C ∩ S).card k : ℤ)
  have hσ : ∀ C, 0 ≤ σ C := by
    intro C
    dsimp [σ]
    have := min_le_left (boundary G C ∩ S).card k
    omega
  obtain ⟨hzero, hbudget⟩ := piece_slack_budget G k ht S P hP
  refine ⟨by omega, ?_⟩
  intro ha
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < A.card by dsimp [A]; omega)
  have huD : (pieceSupport G P u).card = k + 1 := (Finset.mem_filter.mp hu).2
  have hlower : (k + 1 : ℤ) + ((A.card : ℤ) - 1) * iota k ≤
      ∑ v ∈ A, ((pieceSupport G P u ∩ pieceSupport G P v).card : ℤ) := by
    rw [← Finset.sum_erase_add _ _ hu]
    simp only [Finset.inter_self, huD, Nat.cast_add, Nat.cast_one]
    have hm : ∑ v ∈ A.erase u, (iota k : ℤ) ≤
        ∑ v ∈ A.erase u, ((pieceSupport G P u ∩ pieceSupport G P v).card : ℤ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact_mod_cast hoverlap u hu v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm
    simp only [Finset.sum_const, nsmul_eq_mul] at hm
    have hcard := Finset.card_erase_add_one hu
    have hcast : ((A.erase u).card : ℤ) = (A.card : ℤ) - 1 := by omega
    rw [hcast] at hm
    linarith
  rw [piece_overlap_count] at hlower
  have hupper : (∑ C ∈ pieceSupport G P u, ((boundary G C ∩ A).card : ℤ)) ≤
      (k : ℤ) * (k + 1) + ∑ C ∈ P, σ C := by
    calc
      _ ≤ ∑ C ∈ pieceSupport G P u, ((k : ℤ) + σ C) := by
        apply Finset.sum_le_sum
        intro C hC
        have hsub : boundary G C ∩ A ⊆ boundary G C ∩ S :=
          Finset.inter_subset_inter_left (Finset.filter_subset _ _)
        have hc := Finset.card_le_card hsub
        have hm := min_le_right (boundary G C ∩ S).card k
        dsimp [σ]
        omega
      _ = (k : ℤ) * (k + 1) + ∑ C ∈ pieceSupport G P u, σ C := by
        rw [Finset.sum_add_distrib]
        simp [huD, mul_comm]
      _ ≤ _ := by
        have hsum : (∑ C ∈ pieceSupport G P u, σ C) ≤ ∑ C ∈ P, σ C :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun C _ _ => hσ C)
        linarith
  change (∑ C ∈ P, σ C) ≤ (A.card : ℤ) - xi G k S P at hbudget
  dsimp [A] at hlower hbudget
  nlinarith

theorem saturated_overlap (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P)
    (u : V) (hu : u ∈ saturatedVertices G k S P)
    (v : V) (hv : v ∈ saturatedVertices G k S P) (hne : u ≠ v) :
    iota k ≤ (pieceSupport G P u ∩ pieceSupport G P v).card := by
  have hex : ∀ C ∈ P, ∃ x, x ∈ C := by
    intro C hC
    obtain ⟨x⟩ := (hP.1 C hC).2.nonempty
    exact ⟨x.val, x.property⟩
  let f : Finset V → V := fun C => if h : C ∈ P then (hex C h).choose else u
  have hf : ∀ C ∈ P, f C ∈ C := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hrep (Q : Finset (Finset V)) (hQ : Q ⊆ P) :=
    piece_representatives G S P Q hP hQ f (fun C hC => hf C (hQ hC))
  have hns (s : V) (hs : s ∈ S) (C : Finset V) (hC : C ∈ P) : f C ≠ s := by
    intro he
    exact Finset.disjoint_left.mp (hP.1 C hC).1 (hf C hC) (he ▸ hs)
  have hadj (s : V) (hs : s ∈ saturatedVertices G k S P)
      (C : Finset V) (hC : C ∈ P) : G.Adj s (f C) ↔ C ∈ pieceSupport G P s := by
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨hC, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (fun hc => Finset.disjoint_left.mp (hP.1 C hC).1 hc (Finset.mem_filter.mp hs).1),
        f C, hf C hC, h⟩⟩
    · intro h
      exact saturated_complete G k ht S P hP s hs C h (f C) (hf C hC)
  let A := pieceSupport G P u
  let B := pieceSupport G P v
  have hAP : A ⊆ P := Finset.filter_subset _ _
  have hBP : B ⊆ P := Finset.filter_subset _ _
  have hAc : A.card = k + 1 := (Finset.mem_filter.mp hu).2
  have hBc : B.card = k + 1 := (Finset.mem_filter.mp hv).2
  have hnon : (A ∩ B).Nonempty := by
    by_contra hn
    have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hI : Independent G (A.image f ∪ B.image f) := by
      rw [← Finset.image_union]
      exact (hrep (A ∪ B) (Finset.union_subset hAP hBP)).2
    apply saturated_stars_cohesion G hc k hk ht u v hne (A.image f) (B.image f)
      ((hrep A hAP).1.trans hAc) ((hrep B hBP).1.trans hBc) hI
    · intro x hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hadj u hu C (hAP hC)).2 hC,
        (fun h => Finset.disjoint_left.mp hd hC ((hadj v hv C (hAP hC)).1 h)),
        hns v (Finset.mem_filter.mp hv).1 C (hAP hC)⟩
    · intro x hx
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hadj v hv C (hBP hC)).2 hC,
        (fun h => Finset.disjoint_left.mp hd ((hadj u hu C (hBP hC)).1 h) hC),
        hns u (Finset.mem_filter.mp hu).1 C (hBP hC)⟩
  let X := (A \ B).image f
  let Y := (B \ A).image f
  have hXP : A \ B ⊆ P := (Finset.sdiff_subset).trans hAP
  have hYP : B \ A ⊆ P := (Finset.sdiff_subset).trans hBP
  have hXc : X.card = (A \ B).card := (hrep _ hXP).1
  have hYc : Y.card = (B \ A).card := (hrep _ hYP).1
  have hx : ∀ x ∈ X, G.Adj u x ∧ ¬ G.Adj v x ∧ x ≠ v := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hCA,hCB⟩ := Finset.mem_sdiff.mp hC
    exact ⟨(hadj u hu C (hAP hCA)).2 hCA,
      (fun h => hCB ((hadj v hv C (hAP hCA)).1 h)),
      hns v (Finset.mem_filter.mp hv).1 C (hAP hCA)⟩
  have hy : ∀ y ∈ Y, G.Adj v y ∧ ¬ G.Adj u y ∧ y ≠ u := by
    intro x hx
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hCB,hCA⟩ := Finset.mem_sdiff.mp hC
    exact ⟨(hadj v hv C (hBP hCB)).2 hCB,
      (fun h => hCA ((hadj u hu C (hBP hCB)).1 h)),
      hns u (Finset.mem_filter.mp hu).1 C (hBP hCB)⟩
  have hi : Independent G (X ∪ Y) := by
    rw [show X ∪ Y = ((A \ B) ∪ (B \ A)).image f by simp [X,Y, Finset.image_union]]
    exact (hrep _ (Finset.union_subset hXP hYP)).2
  have hbound : X.card + Y.card ≤ k := by
    by_cases huv : G.Adj u v
    · have := double_star_bound G u v X Y huv hi hx hy
      omega
    · obtain ⟨C,hC⟩ := hnon
      obtain ⟨hCA,hCB⟩ := Finset.mem_inter.mp hC
      have hi' : Independent G (insert (f C) (X ∪ Y)) := by
        have he : insert (f C) (X ∪ Y) = (insert C ((A \ B) ∪ (B \ A))).image f := by simp [X,Y, Finset.image_union]
        rw [he]
        exact (hrep _ (Finset.insert_subset (hAP hCA) (Finset.union_subset hXP hYP))).2
      have := joined_star_bound G u v (f C) X Y hne huv
        ((hadj u hu C (hAP hCA)).2 hCA) ((hadj v hv C (hAP hCA)).2 hCB) hi' hx hy
      omega
  have ha := Finset.card_sdiff_add_card_inter A B
  have hb := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hb
  change iota k ≤ (A ∩ B).card
  unfold iota
  omega

theorem piece_counting_chain (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P) :
    ∃ a : ℤ, xi G k S P ≤ a ∧
      (1 ≤ a → (a - 1) * ((iota k : ℤ) - 1) ≤ (k : ℤ) * k - xi G k S P) := by
  obtain ⟨ha, hb⟩ := piece_chain_of_overlap G k ht S P hP
    (saturated_overlap G hc k hk ht S P hP)
  refine ⟨(saturatedVertices G k S P).card, ha, ?_⟩
  intro hn
  exact hb (by exact_mod_cast hn)

theorem piece_bound (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 1 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset V) (P : Finset (Finset V)) (hP : Pieces G S P) :
    xi G k S P < 2 * k := by
  obtain ⟨a, ha, hb⟩ := piece_counting_chain G hc k hk ht S P hP
  apply counting_bound_lt_twice k hk
  apply counting_chain_bound (k : ℤ) a (iota k) _ _ ha hb
  have : 1 ≤ iota k := by unfold iota; omega
  exact_mod_cast this

def MinimalStarBarrier (G : SimpleGraph V) (S T : Finset V) : Prop :=
  Disjoint S T ∧ deltaStar G S T < -2 ∧
    ∀ T', Disjoint S T' → T'.card < T.card → -2 ≤ deltaStar G S T'

theorem minimal_star_barrier_exists (G : SimpleGraph V) (S T : Finset V)
    (hst : Disjoint S T) (hbad : deltaStar G S T < -2) :
    ∃ T', MinimalStarBarrier G S T' := by
  let Q : ℕ → Prop := fun n => ∃ U : Finset V,
    U.card = n ∧ Disjoint S U ∧ deltaStar G S U < -2
  have hex : ∃ n, Q n := ⟨T.card, T, rfl, hst, hbad⟩
  obtain ⟨U, hU, hSU, hb⟩ := Nat.find_spec hex
  refine ⟨U, hSU, hb, ?_⟩
  intro T' hST' hlt
  by_contra hn
  have hQ : Q T'.card := ⟨T', rfl, hST', by omega⟩
  have := Nat.find_min' hex hQ
  omega

def touchedComponents (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  (residualComponents G S T).filter fun C => (mask G C t).Nonempty

def mergedComponent (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  insert t ((touchedComponents G S T t).biUnion id)

def componentPenalty (n : ℕ) : ℤ := (if Odd n then 1 else 0) + (if n = 0 then 2 else 0)

theorem attached_union_connected (G : SimpleGraph V) (t : V)
    (Q : Finset (Finset V))
    (hc : ∀ C ∈ Q, ConnectedOn G C)
    (ha : ∀ C ∈ Q, (mask G C t).Nonempty) :
    ConnectedOn G (insert t (Q.biUnion id)) := by
  induction Q using Finset.induction_on with
  | empty => simpa [ConnectedOn] using (singleton_tree (G := G) t).connected
  | @insert C Q hn ih =>
    have hsub := Finset.subset_insert C Q
    have hq := ih (fun D hD => hc D (hsub hD)) (fun D hD => ha D (hsub hD))
    obtain ⟨x,hx⟩ := ha C (Finset.mem_insert_self _ _)
    obtain ⟨hxC,htx⟩ := Finset.mem_filter.mp hx
    have hh := connected_induce_union hq.preconnected
      (hc C (Finset.mem_insert_self _ _)).preconnected
      (show t ∈ (↑(insert t (Q.biUnion id)) : Set V) by simp) hxC htx
    have he : (↑(insert t (Q.biUnion id)) : Set V) ∪ (C : Set V) =
        (↑(insert t ((insert C Q).biUnion id)) : Set V) := by
      ext z
      simp [or_left_comm, or_comm]
    rw [he] at hh
    exact hh

theorem residualComponents_erase (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    residualComponents G S (T.erase t) =
      insert (mergedComponent G S T t)
        (residualComponents G S T \ touchedComponents G S T t) := by
  let U := Finset.univ \ (S ∪ T)
  let Q := touchedComponents G S T t
  let M := mergedComponent G S T t
  have htS : t ∉ S := fun h => Finset.disjoint_left.mp hST h ht
  have htU : t ∉ U := by simp [U,ht]
  have hU : Finset.univ \ (S ∪ T.erase t) = insert t U := by
    ext x
    by_cases he : x = t
    · subst x; simp [htS]
    · simp [U, he]
  have hsub (C : Finset V) (hC : C ∈ components G U) : C ⊆ U :=
    (Finset.mem_filter.mp hC).2.1
  have hMsub : M ⊆ insert t U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · obtain ⟨C,hC,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_insert_of_mem (hsub C (Finset.mem_filter.mp hC).1 hx)
  have hMc : ConnectedOn G M := attached_union_connected G t Q
    (fun C hC => (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.1)
    (fun C hC => (Finset.mem_filter.mp hC).2)
  have hM : M ∈ components G (insert t U) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMsub, hMc, ?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hy with he | hyU
    · subst y; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hx with he | hx
    · subst x
      obtain ⟨C,hC,hyC⟩ := component_cover U y hyU
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨C, Finset.mem_filter.mpr ⟨hC,y,Finset.mem_filter.mpr ⟨hyC,hxy⟩⟩,hyC⟩)
    · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
      have hyC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.2 x hxC y hyU hxy
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨C,hC,hyC⟩)
  have hold (C : Finset V) (hC : C ∈ components G U) (hn : C ∉ Q) :
      C ∈ components G (insert t U) := by
    obtain ⟨hs,hc,hcl⟩ := (Finset.mem_filter.mp hC).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hs.trans (Finset.subset_insert _ _),hc,?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hn (Finset.mem_filter.mpr ⟨hC,x,Finset.mem_filter.mpr ⟨hx,hxy.symm⟩⟩)).elim
    · exact hcl x hx y hy hxy
  change components G (Finset.univ \ (S ∪ T.erase t)) = insert M (components G U \ Q)
  rw [hU]
  apply Finset.Subset.antisymm
  · intro C hC
    obtain ⟨x,hx⟩ := component_nonempty hC
    have hxU := (Finset.mem_filter.mp hC).2.1 hx
    have heq : ∀ D ∈ components G (insert t U), x ∈ D → C = D := by
      intro D hD hxD
      by_contra hn
      exact Finset.disjoint_left.mp ((components_partition G (insert t U)).2 hC hD hn) hx hxD
    rcases Finset.mem_insert.mp hxU with rfl | hxU
    · exact Finset.mem_insert.mpr (Or.inl (heq M hM (Finset.mem_insert_self _ _)))
    · obtain ⟨D,hD,hxD⟩ := component_cover U x hxU
      by_cases hDQ : D ∈ Q
      · exact Finset.mem_insert.mpr (Or.inl (heq M hM
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨D,hDQ,hxD⟩))))
      · have hCD := heq D (hold D hD hDQ) hxD
        subst C
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hD,hDQ⟩)
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact hM
    · exact hold C (Finset.mem_sdiff.mp hC).1 (Finset.mem_sdiff.mp hC).2

theorem untouched_crossEdges_erase (G : SimpleGraph V) (S T C : Finset V) (t : V)
    (hC : C ∈ residualComponents G S T) (hn : C ∉ touchedComponents G S T t) :
    crossEdges G C (T.erase t) = crossEdges G C T := by
  unfold crossEdges
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
  constructor
  · tauto
  · rintro ⟨⟨hx,hy⟩,hxy⟩
    refine ⟨⟨hx,?_,hy⟩,hxy⟩
    intro he
    apply hn
    exact Finset.mem_filter.mpr ⟨hC,e.1,Finset.mem_filter.mpr ⟨hx,he ▸ hxy.symm⟩⟩

theorem componentPenalty_sum (G : SimpleGraph V) (S T : Finset V) :
    (∑ C ∈ residualComponents G S T, componentPenalty (crossEdges G C T)) =
      (oddCount G S T : ℤ) + 2 * zeroCount G S T := by
  simp only [componentPenalty, oddCount, zeroCount, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_add_distrib,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]

theorem barrier_deletion_identity (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    deltaStar G S (T.erase t) = deltaStar G S T + 2 - degreeOutside G S t +
      ((touchedComponents G S T t).filter fun C => Odd (crossEdges G C T)).card -
      componentPenalty (crossEdges G (mergedComponent G S T t) (T.erase t)) := by
  let R := residualComponents G S T
  let Q := touchedComponents G S T t
  let M := mergedComponent G S T t
  have hQR : Q ⊆ R := Finset.filter_subset _ _
  have hnot : M ∉ R \ Q := by
    intro hm
    have hsub := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2.1
    have hout := hsub (show t ∈ M from Finset.mem_insert_self _ _)
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  have hpos : ∀ C ∈ Q, 0 < crossEdges G C T := by
    intro C hC
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hC).2
    obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
    exact Finset.card_pos.mpr ⟨(x,t), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,ht⟩, hax.symm⟩⟩
  have hsumQ : (∑ C ∈ Q, componentPenalty (crossEdges G C T)) =
      ((Q.filter fun C => Odd (crossEdges G C T)).card : ℤ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro C hC
    simp [componentPenalty, Nat.ne_of_gt (hpos C hC)]
  have hsumR := Finset.sum_sdiff hQR (f := fun C => componentPenalty (crossEdges G C T))
  have hnew : (∑ C ∈ residualComponents G S (T.erase t), componentPenalty (crossEdges G C (T.erase t))) =
      componentPenalty (crossEdges G M (T.erase t)) +
        ∑ C ∈ R \ Q, componentPenalty (crossEdges G C T) := by
    rw [residualComponents_erase G S T hST t ht, Finset.sum_insert hnot]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    rw [untouched_crossEdges_erase G S T C t (Finset.mem_sdiff.mp hC).1 (Finset.mem_sdiff.mp hC).2]
  have hold := componentPenalty_sum G S T
  have hnew' := componentPenalty_sum G S (T.erase t)
  rw [hnew] at hnew'
  rw [hsumQ] at hsumR
  have hcard := Finset.card_erase_add_one ht
  have hdeg := Finset.sum_erase_add (M := ℤ) T (fun t => (degreeOutside G S t : ℤ)) ht
  unfold deltaStar delta
  change (∑ C ∈ R, componentPenalty (crossEdges G C T)) = _ at hold
  dsimp [Q,M,R] at hsumR hnew' hold
  omega

theorem minimal_barrier_erase (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) (t : V) (ht : t ∈ T) :
    -2 ≤ deltaStar G S (T.erase t) := by
  exact hb.2.2 _ (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hb.1)
    (Finset.card_erase_lt_of_mem ht)

theorem minimal_barrier_le_neg_four (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) : deltaStar G S T ≤ -4 := by
  obtain ⟨z, hz⟩ := deltaStar_even G S T hb.1
  have := hb.2.1
  omega

theorem barrier_deletion_squeeze (δ δ' : ℤ) (d c o : ℕ) (p : ℤ)
    (hδ : δ ≤ -4) (hδ' : -2 ≤ δ') (hp : 0 ≤ p)
    (hm : δ' = δ + 2 - d + o - p) (hoc : o ≤ c) (hcd : c ≤ d) :
    δ = -4 ∧ δ' = -2 ∧ d = c ∧ c = o ∧ p = 0 := by
  omega

theorem touched_count_le_degree (G : SimpleGraph V) (S T : Finset V) (t : V) :
    (touchedComponents G S T t).card ≤ degreeOutside G S t := by
  let Q := touchedComponents G S T t
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj t x := by
    intro C hC
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hC).2
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else t
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj t (f C) := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
    exact Finset.disjoint_left.mp hd (hf C hC).1 (he.symm ▸ (hf D hD).1)
  have hsub : Q.image f ⊆ (Finset.univ \ S).filter (G.Adj t) := by
    intro x hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    have hCC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
    have hout := Finset.mem_sdiff.mp (hCC (hf C hC).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hs => hout.2 (Finset.mem_union_left T hs)⟩, (hf C hC).2⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at this
  exact this

theorem minimal_barrier_touch_equalities (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) (t : V) (ht : t ∈ T) :
    (touchedComponents G S T t).card = degreeOutside G S t ∧
      ((touchedComponents G S T t).filter fun C => Odd (crossEdges G C T)) =
        touchedComponents G S T t := by
  have hp : 0 ≤ componentPenalty (crossEdges G (mergedComponent G S T t) (T.erase t)) := by
    unfold componentPenalty
    split_ifs <;> omega
  obtain ⟨_, _, hdc, hco, _⟩ := barrier_deletion_squeeze _ _ _ _ _ _
    (minimal_barrier_le_neg_four G S T hb) (minimal_barrier_erase G S T hb t ht) hp
    (barrier_deletion_identity G S T hb.1 t ht) (Finset.card_filter_le _ _)
    (touched_count_le_degree G S T t)
  exact ⟨hdc.symm, Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)⟩

theorem touched_representatives_cover (G : SimpleGraph V) (S T : Finset V) (t : V)
    (he : (touchedComponents G S T t).card = degreeOutside G S t) :
    ∃ f : Finset V → V,
      (∀ C ∈ touchedComponents G S T t, f C ∈ C ∧ G.Adj t (f C)) ∧
      (touchedComponents G S T t).image f = (Finset.univ \ S).filter (G.Adj t) := by
  let Q := touchedComponents G S T t
  have hex : ∀ C ∈ Q, ∃ x ∈ C, G.Adj t x := by
    intro C hC
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hC).2
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  let f : Finset V → V := fun C => if h : C ∈ Q then (hex C h).choose else t
  have hf : ∀ C ∈ Q, f C ∈ C ∧ G.Adj t (f C) := by
    intro C hC
    simpa [f, hC] using (hex C hC).choose_spec
  have hinj : Set.InjOn f Q := by
    intro C hC D hD he
    by_contra hn
    have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
    exact Finset.disjoint_left.mp hd (hf C hC).1 (he.symm ▸ (hf D hD).1)
  refine ⟨f, hf, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
    have hCC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1
    have hout := Finset.mem_sdiff.mp (hCC (hf C hC).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun hs => hout.2 (Finset.mem_union_left T hs)⟩, (hf C hC).2⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact he.ge

theorem minimal_barrier_structure (G : SimpleGraph V) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) :
    Independent G T ∧
      (∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1) ∧
      (∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) := by
  have hrep : ∀ t ∈ T, ∃ f : Finset V → V,
      (∀ C ∈ touchedComponents G S T t, f C ∈ C ∧ G.Adj t (f C)) ∧
      (touchedComponents G S T t).image f = (Finset.univ \ S).filter (G.Adj t) := by
    intro t ht
    exact touched_representatives_cover G S T t
      (minimal_barrier_touch_equalities G S T hb t ht).1
  refine ⟨?_, ?_, ?_⟩
  · intro t ht u hu htu
    obtain ⟨f, hf, he⟩ := hrep t ht
    have huS : u ∉ S := fun h => Finset.disjoint_left.mp hb.1 h hu
    have hum : u ∈ (touchedComponents G S T t).image f := by
      rw [he]
      simp [huS, htu]
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hum
    have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 (hf C hC).1
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S hu)
  · intro t ht C hC
    obtain ⟨f, hf, he⟩ := hrep t ht
    have hall : ∀ x ∈ mask G C t, x = f C := by
      intro x hx
      obtain ⟨hxC, htx⟩ := Finset.mem_filter.mp hx
      have hout := (Finset.mem_filter.mp hC).2.1 hxC
      have hxS : x ∉ S := fun h => (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T h)
      have hxm : x ∈ (touchedComponents G S T t).image f := by rw [he]; simp [hxS, htx]
      obtain ⟨D, hD, hDx⟩ := Finset.mem_image.mp hxm
      have hDC : D = C := by
        by_contra hn
        have hd := (components_partition G (Finset.univ \ (S ∪ T))).2
          (Finset.mem_filter.mp hD).1 hC hn
        exact Finset.disjoint_left.mp hd (hf D hD).1 (hDx ▸ hxC)
      simpa [hDC] using hDx.symm
    exact (Finset.card_le_card (show mask G C t ⊆ {f C} from
      fun x hx => Finset.mem_singleton.mpr (hall x hx))).trans (by simp)
  · intro C hC hpos
    obtain ⟨⟨x,t⟩, he⟩ := Finset.card_pos.mp hpos
    obtain ⟨hm, hxt⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, ht⟩ := Finset.mem_product.mp hm
    have htouch : C ∈ touchedComponents G S T t :=
      Finset.mem_filter.mpr ⟨hC, x, Finset.mem_filter.mpr ⟨hx, hxt.symm⟩⟩
    have heq := (minimal_barrier_touch_equalities G S T hb t ht).2
    rw [← heq] at htouch
    exact (Finset.mem_filter.mp htouch).2

def zeroComponents (G : SimpleGraph V) (S T : Finset V) :=
  (residualComponents G S T).filter fun C => crossEdges G C T = 0

def largeComponents (G : SimpleGraph V) (S T : Finset V) :=
  (residualComponents G S T).filter fun C => 3 ≤ crossEdges G C T

def barrierPiece (G : SimpleGraph V) (S T : Finset V) (t : V) :=
  insert t (((residualComponents G S T).filter fun C =>
    crossEdges G C T = 1 ∧ (mask G C t).Nonempty).biUnion id)

def barrierPieces (G : SimpleGraph V) (S T : Finset V) :=
  T.image (barrierPiece G S T) ∪ zeroComponents G S T

theorem component_boundary_subset (G : SimpleGraph V) (S C : Finset V)
    (hC : C ∈ components G (Finset.univ \ S)) : boundary G C ⊆ S := by
  intro x hx
  obtain ⟨hxC, y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
  by_contra hxS
  have hxU : x ∈ Finset.univ \ S := by simp [hxS]
  exact hxC ((Finset.mem_filter.mp hC).2.2.2 y hy x hxU hxy.symm)

theorem zero_component_boundary_subset (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ zeroComponents G S T) : boundary G C ⊆ S := by
  obtain ⟨hcomp, hzero⟩ := Finset.mem_filter.mp hC
  have hsub := component_boundary_subset G (S ∪ T) C hcomp
  intro x hx
  rcases Finset.mem_union.mp (hsub hx) with hs | ht
  · exact hs
  · obtain ⟨_, y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    have hpos : 0 < crossEdges G C T := Finset.card_pos.mpr
      ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, ht⟩, hxy.symm⟩⟩
    omega

theorem barrierPiece_inter_right (G : SimpleGraph V) (S T : Finset V)
    (t : V) (ht : t ∈ T) : barrierPiece G S T t ∩ T = {t} := by
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hxT⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 hxC
      exact ((Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S hxT)).elim
  · intro hx
    have he := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, ht⟩

theorem barrierPiece_injective (G : SimpleGraph V) (S T : Finset V) :
    Set.InjOn (barrierPiece G S T) T := by
  intro t ht u hu he
  have hh := congrArg (fun C => C ∩ T) he
  rw [barrierPiece_inter_right G S T t ht, barrierPiece_inter_right G S T u hu] at hh
  exact Finset.singleton_injective hh

theorem one_contact_root (G : SimpleGraph V) (C T : Finset V)
    (hc : crossEdges G C T = 1) (t : V) (ht : t ∈ T)
    (hm : (mask G C t).Nonempty) (x : V) (hx : x ∈ C)
    (y : V) (hy : y ∈ T) (hxy : G.Adj x y) : y = t := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨hz,htz⟩ := Finset.mem_filter.mp hz
  have he : (x,y) = (z,t) := Finset.card_le_one.mp (show
      ((C ×ˢ T).filter fun e => G.Adj e.1 e.2).card ≤ 1 by exact hc.le)
    _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
    _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,ht⟩,htz.symm⟩)
  exact congrArg Prod.snd he

theorem residual_eq_of_mem (G : SimpleGraph V) (S T C D : Finset V)
    (hC : C ∈ residualComponents G S T) (hD : D ∈ residualComponents G S T)
    (x : V) (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  by_contra hn
  exact Finset.disjoint_left.mp ((components_partition G (Finset.univ \ (S ∪ T))).2 hC hD hn) hxC hxD

theorem barrierPiece_connected (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (t : V) (ht : t ∈ T) :
    Disjoint (barrierPiece G S T t) S ∧ ConnectedOn G (barrierPiece G S T t) := by
  refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
  · intro x hx hxS
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.disjoint_left.mp hST hxS ht
    · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
      have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.1 hxC
      exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T hxS)
  · exact attached_union_connected G t _
      (fun C hC => (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.1)
      (fun C hC => (Finset.mem_filter.mp hC).2.2)

theorem residual_disjoint_barrierPiece (G : SimpleGraph V) (S T C : Finset V)
    (hC : C ∈ residualComponents G S T) (hc : crossEdges G C T ≠ 1)
    (t : V) (ht : t ∈ T) : Disjoint C (barrierPiece G S T t) := by
  apply Finset.disjoint_left.mpr
  intro x hxC hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have hout := (Finset.mem_filter.mp hC).2.1 hxC
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  · obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hD,hcount,_⟩ := Finset.mem_filter.mp hD
    have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
    exact hc (he ▸ hcount)

theorem barrierPiece_disjoint (G : SimpleGraph V) (S T : Finset V)
    (t : V) (ht : t ∈ T) (u : V) (hu : u ∈ T) (hne : t ≠ u) :
    Disjoint (barrierPiece G S T t) (barrierPiece G S T u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hx with he | hx
  · subst x
    have hm : t ∈ barrierPiece G S T u ∩ T := Finset.mem_inter.mpr ⟨hy,ht⟩
    rw [barrierPiece_inter_right G S T u hu] at hm
    exact hne (Finset.mem_singleton.mp hm)
  rcases Finset.mem_insert.mp hy with he | hy
  · subst x
    have hm : u ∈ barrierPiece G S T t ∩ T :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,hu⟩
    rw [barrierPiece_inter_right G S T t ht] at hm
    exact hne (Finset.mem_singleton.mp hm).symm
  obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨D,hD,hxD⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hC,hcount,hm⟩ := Finset.mem_filter.mp hC
  obtain ⟨hD,_,hmD⟩ := Finset.mem_filter.mp hD
  have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
  subst D
  obtain ⟨z,hz⟩ := hmD
  obtain ⟨hz,huz⟩ := Finset.mem_filter.mp hz
  exact hne (one_contact_root G C T hcount t ht hm z hz u hu huz.symm).symm

theorem barrierPiece_boundary (G : SimpleGraph V) (S T : Finset V)
    (hT : Independent G T)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T))
    (t : V) (ht : t ∈ T) :
    boundary G (barrierPiece G S T t) \ S =
      ((largeComponents G S T).biUnion id).filter (G.Adj t) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyB,hyS⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyn,yx,hx,hyx⟩ := (Finset.mem_filter.mp hyB).2
    have hyT : y ∉ T := by
      intro hyT
      rcases Finset.mem_insert.mp hx with he | hx
      · subst yx
        exact hT y hyT t ht hyx
      · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hC,hcount,hm⟩ := Finset.mem_filter.mp hC
        have he := one_contact_root G C T hcount t ht hm yx hxC y hyT hyx.symm
        exact hyn (he ▸ Finset.mem_insert_self _ _)
    have hyU : y ∈ Finset.univ \ (S ∪ T) := by simp [hyS,hyT]
    obtain ⟨D,hD,hyD⟩ := component_cover (Finset.univ \ (S ∪ T)) y hyU
    have hyt : G.Adj t y := by
      rcases Finset.mem_insert.mp hx with he | hx
      · simpa [he] using hyx.symm
      · obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
        have hyC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.2 yx hxC y hyU hyx.symm
        exact (hyn (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨C,hC,hyC⟩))).elim
    have hpos : 0 < crossEdges G D T := Finset.card_pos.mpr
      ⟨(y,t),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyD,ht⟩,hyt.symm⟩⟩
    have hcount : crossEdges G D T ≠ 1 := by
      intro he
      exact hyn (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨D,Finset.mem_filter.mpr ⟨hD,he,y,Finset.mem_filter.mpr ⟨hyD,hyt⟩⟩,hyD⟩))
    obtain ⟨r,hr⟩ := ho D hD hpos
    have hlarge : D ∈ largeComponents G S T := Finset.mem_filter.mpr ⟨hD,by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨D,hlarge,hyD⟩,hyt⟩
  · intro hy
    obtain ⟨hy,hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨C,hC,hyC⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨hC,hlarge⟩ := Finset.mem_filter.mp hC
    have hd := residual_disjoint_barrierPiece G S T C hC (by omega) t ht
    have hout := (Finset.mem_filter.mp hC).2.1 hyC
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (fun hy => Finset.disjoint_left.mp hd hyC hy),t,Finset.mem_insert_self _ _,hyt.symm⟩,?_⟩
    exact fun hy => (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_left T hy)

theorem barrier_pieces_structure (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (hlocal : ∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    Pieces G S (barrierPieces G S T) ∧
      (barrierPieces G S T).card = T.card + zeroCount G S T := by
  have hzconn (C : Finset V) (hC : C ∈ zeroComponents G S T) :
      Disjoint C S ∧ ConnectedOn G C := by
    have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2
    refine ⟨Finset.disjoint_left.mpr ?_,hc.2.1⟩
    intro x hx hs
    exact (Finset.mem_sdiff.mp (hc.1 hx)).2 (Finset.mem_union_left T hs)
  have hconn : ∀ C ∈ barrierPieces G S T, Disjoint C S ∧ ConnectedOn G C := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact barrierPiece_connected G S T hST t ht
    · exact hzconn C hC
  have hzd (C : Finset V) (hC : C ∈ zeroComponents G S T) (t : V) (ht : t ∈ T) :
      Disjoint C (barrierPiece G S T t) :=
    residual_disjoint_barrierPiece G S T C (Finset.mem_filter.mp hC).1
      (by rw [(Finset.mem_filter.mp hC).2]; omega) t ht
  have hdis : ∀ C ∈ barrierPieces G S T, ∀ D ∈ barrierPieces G S T, C ≠ D → Disjoint C D := by
    intro C hC D hD hn
    rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hD
      exact barrierPiece_disjoint G S T t ht u hu (fun he => hn (he ▸ rfl))
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact (hzd D hD t ht).symm
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hD
      exact hzd C hC t ht
    · exact (components_partition G (Finset.univ \ (S ∪ T))).2
        (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
  have havoid : ∀ D ∈ barrierPieces G S T,
      Disjoint ((largeComponents G S T).biUnion id) D := by
    intro D hD
    apply Finset.disjoint_left.mpr
    intro x hx hxD
    obtain ⟨C,hC,hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hC,hlarge⟩ := Finset.mem_filter.mp hC
    rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hD
      exact Finset.disjoint_left.mp (residual_disjoint_barrierPiece G S T C hC (by omega) t ht) hxC hxD
    · obtain ⟨hD,hzero⟩ := Finset.mem_filter.mp hD
      have he := residual_eq_of_mem G S T C D hC hD x hxC hxD
      subst D
      omega
  refine ⟨⟨hconn,?_⟩,?_⟩
  · intro C hC D hD hn
    refine ⟨hdis C hC D hD hn,?_⟩
    intro x hx y hy hxy
    have hyC : y ∉ C := fun h => Finset.disjoint_left.mp (hdis C hC D hD hn) h hy
    have hyS : y ∉ S := fun h => Finset.disjoint_left.mp (hconn D hD).1 hy h
    have hyB : y ∈ boundary G C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyC,x,hx,hxy.symm⟩
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      have hy' : y ∈ boundary G (barrierPiece G S T t) \ S := Finset.mem_sdiff.mpr ⟨hyB,hyS⟩
      rw [barrierPiece_boundary G S T hT ho t ht] at hy'
      exact Finset.disjoint_left.mp (havoid D hD) (Finset.mem_filter.mp hy').1 hy
    · exact hyS (zero_component_boundary_subset G S T C hC hyB)
  · have hd : Disjoint (T.image (barrierPiece G S T)) (zeroComponents G S T) := by
      apply Finset.disjoint_left.mpr
      intro C hC hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
      exact Finset.disjoint_left.mp (hzd _ hz t ht)
        (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    rw [barrierPieces,Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injOn (barrierPiece_injective G S T)]
    rfl

theorem barrier_pieces_incidence (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (hlocal : ∀ t ∈ T, ∀ C ∈ residualComponents G S T, (mask G C t).card ≤ 1)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    (∑ C ∈ barrierPieces G S T, ((boundary G C \ S).card : ℤ)) =
      ∑ C ∈ largeComponents G S T, (crossEdges G C T : ℤ) := by
  have hd : Disjoint (T.image (barrierPiece G S T)) (zeroComponents G S T) := by
    apply Finset.disjoint_left.mpr
    intro C hC hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
    have hsub := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.1
    have hout := hsub (show t ∈ barrierPiece G S T t from Finset.mem_insert_self _ _)
    exact (Finset.mem_sdiff.mp hout).2 (Finset.mem_union_right S ht)
  have hzero : (∑ C ∈ zeroComponents G S T, ((boundary G C \ S).card : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro C hC
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (zero_component_boundary_subset G S T C hC)]
    simp
  rw [barrierPieces,Finset.sum_union hd,hzero,add_zero,
    Finset.sum_image (fun t ht u hu he => barrierPiece_injective G S T ht hu he)]
  have he : (∑ t ∈ T, ((boundary G (barrierPiece G S T t) \ S).card : ℤ)) =
      (crossEdges G T ((largeComponents G S T).biUnion id) : ℤ) := by
    rw [crossEdges_sum,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [barrierPiece_boundary G S T hT ho t ht]
  rw [he,crossEdges_symm,crossEdges_sum]
  have hp : (↑(largeComponents G S T) : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC D hD hn
    exact (components_partition G (Finset.univ \ (S ∪ T))).2
      (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hD).1 hn
  rw [Finset.sum_biUnion hp,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro C hC
  rw [crossEdges_sum]
  rfl

theorem barrier_deficiency_formula (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hT : Independent G T)
    (ho : ∀ C ∈ residualComponents G S T, 0 < crossEdges G C T → Odd (crossEdges G C T)) :
    deltaStar G S T = 2 * ((S.card : ℤ) - T.card - zeroCount G S T +
      ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ)) := by
  have hTT : crossEdges G T T = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    exact hT e.1 (Finset.mem_product.mp he).1 e.2 (Finset.mem_product.mp he).2
  have hdeg : (∑ t ∈ T, (degreeOutside G S t : ℤ)) =
      ∑ C ∈ residualComponents G S T, (crossEdges G C T : ℤ) := by
    have hh := degreeOutside_sum G S T hST
    rw [hTT, zero_add] at hh
    exact_mod_cast hh
  have hsum : (∑ C ∈ residualComponents G S T, (crossEdges G C T : ℤ)) - oddCount G S T =
      2 * ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ) := by
    simp only [oddCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, largeComponents, Finset.sum_filter, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C hC
    by_cases hz : crossEdges G C T = 0
    · simp [hz]
    · obtain ⟨r, hr⟩ := ho C hC (by omega)
      have hodd := ho C hC (by omega)
      simp only [if_pos hodd]
      split_ifs <;> omega
  unfold deltaStar delta
  rw [hdeg]
  linarith

theorem barrier_summand_nonneg (k r : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) :
    0 ≤ (k : ℤ) * r - (2 * r + 1) := by
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - 3 by omega) (show 0 ≤ (r : ℤ) by omega)]

theorem components_pieces (G : SimpleGraph V) (S : Finset V) :
    Pieces G S (components G (Finset.univ \ S)) := by
  constructor
  · intro C hC
    obtain ⟨hsub, hc, hcl⟩ := (Finset.mem_filter.mp hC).2
    refine ⟨Finset.disjoint_left.mpr (fun x hx hs => (Finset.mem_sdiff.mp (hsub hx)).2 hs), hc⟩
  · intro C hC D hD hne
    have hdis := (components_partition G (Finset.univ \ S)).2 hC hD hne
    refine ⟨hdis, ?_⟩
    intro x hx y hy hxy
    have hDsub := (Finset.mem_filter.mp hD).2.1
    have hyC := (Finset.mem_filter.mp hC).2.2.2 x hx y (hDsub hy) hxy
    exact Finset.disjoint_left.mp hdis hyC hy

theorem connectivity_le_boundary (G : SimpleGraph V) (C D : Finset V)
    (hC : C.Nonempty) (hD : D.Nonempty) (hCD : Anticomplete G C D) :
    vertexConnectivity G ≤ (boundary G C).card := by
  unfold vertexConnectivity
  split_ifs with hn
  · omega
  apply csInf_le'
  refine ⟨boundary G C, rfl, Or.inl ?_⟩
  intro hc
  obtain ⟨x, hx⟩ := hC
  obtain ⟨y, hy⟩ := hD
  have hxB : x ∉ boundary G C := by
    intro h
    exact (Finset.mem_filter.mp h).2.1 hx
  have hyB : y ∉ boundary G C := by
    intro h
    obtain ⟨_, z, hz, hyz⟩ := (Finset.mem_filter.mp h).2
    exact hCD.2 z hz y hy hyz.symm
  let x' : ↥((boundary G C : Set V)ᶜ) := ⟨x, hxB⟩
  let y' : ↥((boundary G C : Set V)ᶜ) := ⟨y, hyB⟩
  obtain ⟨p⟩ := hc x' y'
  have closed : ∀ {a b : ↥((boundary G C : Set V)ᶜ)},
      (G.induce ((boundary G C : Set V)ᶜ)).Walk a b → a.val ∈ C → b.val ∈ C := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      apply ih
      by_contra hb
      exact b.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb,
        a.val, ha, hab.symm⟩)
  exact Finset.disjoint_left.mp hCD.1 (closed p hx) hy

theorem pieces_boundary_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V) (P : Finset (Finset V))
    (hP : Pieces G S P) (hn : 2 ≤ P.card) (C : Finset V) (hC : C ∈ P) :
    k ≤ (boundary G C).card := by
  have hex : ∃ D ∈ P, D ≠ C := by
    by_contra hn'
    push Not at hn'
    have hsub : P ⊆ {C} := fun D hD => Finset.mem_singleton.mpr (hn' D hD)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨D, hD, hDC⟩ := hex
  have nonempty : ∀ E ∈ P, E.Nonempty := by
    intro E hE
    obtain ⟨x⟩ := (hP.1 E hE).2.nonempty
    exact ⟨x.val, x.property⟩
  exact hk.trans (connectivity_le_boundary G C D (nonempty C hC) (nonempty D hD)
    (hP.2 C hC D hD hDC.symm))

theorem pieces_xi_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V) (P : Finset (Finset V))
    (hP : Pieces G S P) (hn : 2 ≤ P.card) :
    (k : ℤ) * ((P.card : ℤ) - S.card) -
      (∑ C ∈ P, ((boundary G C \ S).card : ℤ)) ≤ xi G k S P := by
  have hs : ∀ C ∈ P, (k : ℤ) - (boundary G C \ S).card ≤
      min ((boundary G C ∩ S).card : ℤ) k := by
    intro C hC
    have hb := pieces_boundary_lower G k hk S P hP hn C hC
    have he := Finset.card_sdiff_add_card_inter (boundary G C) S
    apply le_min <;> omega
  have hsum := Finset.sum_le_sum hs
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  unfold xi
  nlinarith

theorem barrier_incidence_arithmetic (k : ℕ) (p s : ℕ) (R : List ℕ) (X : ℤ)
    (hc : (s : ℤ) + 2 + (R.map fun (r : ℕ) => (r : ℤ)).sum ≤ p)
    (hi : (k : ℤ) * ((p : ℤ) - s) -
      (R.map fun (r : ℕ) => (2 * (r : ℤ) + 1)).sum ≤ X) :
    2 * (k : ℤ) + (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum ≤ X := by
  have he : (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum =
      (k : ℤ) * (R.map fun (r : ℕ) => (r : ℤ)).sum -
      (R.map fun (r : ℕ) => (2 * (r : ℤ) + 1)).sum := by
    clear hc hi
    induction R with
    | nil => simp
    | cons r R ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg k)
  nlinarith

theorem deltaStar_empty_right (G : SimpleGraph V) (S : Finset V) :
    deltaStar G S ∅ = 2 * (S.card : ℤ) - 2 * (components G (Finset.univ \ S)).card := by
  have he : ∀ C : Finset V, crossEdges G C ∅ = 0 := by
    intro C
    simp [crossEdges]
  simp [deltaStar, delta, oddCount, zeroCount, residualComponents, he]

theorem barrier_piece_lower_empty (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S : Finset V)
    (hbad : deltaStar G S ∅ < -2) :
    ∃ P : Finset (Finset V), Pieces G S P ∧ 2 * (k : ℤ) ≤ xi G k S P := by
  let P := components G (Finset.univ \ S)
  have hcount : S.card + 2 ≤ P.card := by
    rw [deltaStar_empty_right] at hbad
    dsimp [P]
    omega
  have hP : Pieces G S P := components_pieces G S
  have hb : ∀ C ∈ P, k ≤ (boundary G C ∩ S).card := by
    intro C hC
    have hex : ∃ D ∈ P, D ≠ C := by
      by_contra hn
      push Not at hn
      have hsub : P ⊆ {C} := by
        intro D hD
        exact Finset.mem_singleton.mpr (hn D hD)
      have := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨D, hD, hDC⟩ := hex
    have hbound := connectivity_le_boundary G C D (component_nonempty hC)
      (component_nonempty hD) (hP.2 C hC D hD hDC.symm)
    rw [Finset.inter_eq_left.mpr (component_boundary_subset G S C hC)]
    exact hk.trans hbound
  refine ⟨P, hP, ?_⟩
  unfold xi
  have he : (∑ C ∈ P, (min (boundary G C ∩ S).card k : ℤ)) = (P.card : ℤ) * k := by
    calc
      _ = ∑ C ∈ P, (k : ℤ) := Finset.sum_congr rfl (fun C hC => min_eq_right (by exact_mod_cast hb C hC))
      _ = _ := by simp
  rw [he]
  have hcZ : (S.card : ℤ) + 2 ≤ P.card := by exact_mod_cast hcount
  nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) by omega) (show 0 ≤ (P.card : ℤ) - S.card - 2 by omega)]

theorem barrier_piece_lower (G : SimpleGraph V) (k : ℕ)
    (hk : k ≤ vertexConnectivity G) (S T : Finset V)
    (hb : MinimalStarBarrier G S T) :
    ∃ P : Finset (Finset V), Pieces G S P ∧
      ∃ R : List ℕ, (∀ r ∈ R, 1 ≤ r) ∧
        2 * (k : ℤ) + (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum ≤ xi G k S P := by
  by_cases hT : T = ∅
  · subst T
    obtain ⟨P, hP, hlo⟩ := barrier_piece_lower_empty G k hk S hb.2.1
    exact ⟨P, hP, [], by simp, by simpa using hlo⟩
  · obtain ⟨hTI, hlocal, ho⟩ := minimal_barrier_structure G S T hb
    obtain ⟨hP, hcard⟩ := barrier_pieces_structure G S T hb.1 hTI hlocal ho
    let R : List ℕ := (largeComponents G S T).toList.map fun C => crossEdges G C T / 2
    have hR : ∀ r ∈ R, 1 ≤ r := by
      intro r hr
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hr
      have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2
      omega
    have hsum : (R.map fun (r : ℕ) => (r : ℤ)).sum =
        ∑ C ∈ largeComponents G S T, ((crossEdges G C T / 2 : ℕ) : ℤ) := by
      simp [R, List.map_map, Function.comp_def]
    have hcontacts : (R.map fun (r : ℕ) => 2 * (r : ℤ) + 1).sum =
        ∑ C ∈ largeComponents G S T, (crossEdges G C T : ℤ) := by
      calc
        _ = ∑ C ∈ largeComponents G S T, (2 * ((crossEdges G C T / 2 : ℕ) : ℤ) + 1) := by
          simp [R, List.map_map, Function.comp_def]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro C hC
          obtain ⟨hC, hpos⟩ := Finset.mem_filter.mp hC
          obtain ⟨r, hr⟩ := ho C hC (by omega)
          omega

    have hformula := barrier_deficiency_formula G S T hb.1 hTI ho
    have hcount : (S.card : ℤ) + 2 + (R.map fun (r : ℕ) => (r : ℤ)).sum ≤
        (barrierPieces G S T).card := by
      rw [hsum, hcard]
      rw [Nat.cast_add]
      have := minimal_barrier_le_neg_four G S T hb
      linarith
    have htwo : 2 ≤ (barrierPieces G S T).card := by
      have hn : 0 ≤ (R.map fun (r : ℕ) => (r : ℤ)).sum :=
        List.sum_nonneg (fun z hz => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
          exact Int.natCast_nonneg _)
      omega
    have hlower := pieces_xi_lower G k hk S _ hP htwo
    rw [barrier_pieces_incidence G S T hb.1 hTI hlocal ho, ← hcontacts] at hlower
    exact ⟨_, hP, R, hR, barrier_incidence_arithmetic k _ S.card R _ hcount hlower⟩

theorem deltaStar_ge_neg_two (G : SimpleGraph V) (hc : G.Connected)
    (k : ℕ) (hk : 3 ≤ k) (hconn : k ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ k + 2) :
    ∀ S T, Disjoint S T → -2 ≤ deltaStar G S T := by
  intro S T hST
  by_contra hn
  obtain ⟨T', hT'⟩ := minimal_star_barrier_exists G S T hST (by omega)
  obtain ⟨P, hP, R, hR, hlo⟩ := barrier_piece_lower G k hconn S T' hT'
  have hsum : 0 ≤ (R.map fun (r : ℕ) => (k : ℤ) * r - (2 * r + 1)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    exact barrier_summand_nonneg k r hk (hR r hr)
  have hhi := piece_bound G hc k (by omega) ht S P hP
  omega

theorem connectivity_le_degreeOutside (G : SimpleGraph V) (v : V) :
    vertexConnectivity G ≤ degreeOutside G ∅ v := by
  classical
  unfold vertexConnectivity
  split_ifs with hn
  · omega
  let N : Finset V := Finset.univ.filter (G.Adj v)
  have hcard : N.card = degreeOutside G ∅ v := by simp [N, degreeOutside]
  apply csInf_le'
  refine ⟨N, hcard, ?_⟩
  by_cases hu : ∀ w, w ≠ v → G.Adj v w
  · right
    have hN : N = Finset.univ.erase v := by
      ext w
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h.ne.symm, trivial⟩, fun h => hu w h.1⟩
    simp [hN]
  · left
    push Not at hu
    obtain ⟨w, hw, hnw⟩ := hu
    intro hc
    let v' : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
    let w' : ↥((N : Set V)ᶜ) := ⟨w, by simp [N, hnw]⟩
    have hne : v' ≠ w' := fun h => hw (congrArg Subtype.val h).symm
    obtain ⟨u, hu⟩ := (hc v' w').nonempty_neighborSet_left hne
    have hadj : G.Adj v u.val := hu
    have hnu : u.val ∉ N := u.property
    exact hnu (by simp [N, hadj])

theorem cover_local_bounds (G : SimpleGraph V) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    2 ≤ Fintype.card V ∧
    (∀ v, vertexConnectivity G ≤ degreeOutside G ∅ v) ∧
    (∀ v A, Independent G A → (∀ a ∈ A, G.Adj v a) →
      A.card ≤ vertexConnectivity G + 1) := by
  refine ⟨?_, connectivity_le_degreeOutside G, independent_neighbors_bound G _ ht⟩
  by_contra hn
  have hcard : Fintype.card V ≤ 1 := by omega
  have hzero : vertexConnectivity G = 0 := by simp [vertexConnectivity, hcard]
  omega

theorem cover_exists (G : SimpleGraph V) (hc : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) : Nonempty (Cover G) := by
  obtain ⟨hn, hdeg, hstar⟩ := cover_local_bounds G hk ht
  have hd : ∀ S T, Disjoint S T → -2 ≤ delta G S T := by
    intro S T hST
    exact (deltaStar_ge_neg_two G hc _ hk le_rfl ht S T hST).trans (deltaStar_le_delta G S T)
  have hp := plus_deficiency_nonneg G hc hn _ (by omega) hdeg hstar hd
  obtain ⟨F⟩ := (twoFactor_iff (plus G)).mpr hp
  exact cover_of_plus_factor G F

end
end K3.CoverProof

end

-- module K3.Imported
section

namespace K3.Imported
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem path_cycles_cover (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) : Nonempty (Cover G) := by
  exact CoverProof.cover_exists G hc hk ht

end K3.Imported

end

-- module K3.Factor
section

namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem TwoFactor.isCycles (F : TwoFactor G) : F.graph.IsCycles := by
  intro v _
  exact F.regular v

theorem TwoFactor.exists_minimum (h : Nonempty (TwoFactor G)) :
    ∃ F : TwoFactor G, F.Minimum := by
  classical
  have hex : ∃ n : ℕ, ∃ F : TwoFactor G, F.count = n :=
    ⟨h.some.count, h.some, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  refine ⟨F, fun F' => ?_⟩
  rw [hF]
  exact Nat.find_min' hex ⟨F', rfl⟩

theorem TwoFactor.replace_by_cycle (F : TwoFactor G) {v : V} (p : G.Walk v v)
    (hp : p.IsCycle)
    (hclosed : ∀ x ∈ p.support, ∀ y, F.graph.Adj x y → y ∈ p.support) :
    ∃ F' : TwoFactor G, ∀ x y, F'.graph.Adj x y ↔
      p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨hxy, hx⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hxy.symm, fun hy => hx (hclosed y hy x hxy.symm)⟩⟩
    loopless := ⟨by
      intro x h
      rcases h with h | h
      · exact G.irrefl (p.toSubgraph.adj_sub h)
      · exact F.graph.irrefl h.1⟩ }
  have hsub : H ≤ G := by
    intro x y h
    exact h.elim p.toSubgraph.adj_sub (fun h => F.subgraph h.1)
  have hreg : ∀ x, Nat.card {y // H.Adj x y} = 2 := by
    intro x
    by_cases hx : x ∈ p.support
    · have heq : H.neighborSet x = p.toSubgraph.neighborSet x := by
        ext y
        change (_ ∨ (_ ∧ x ∉ p.support)) ↔ _
        simp [hx]
      change (H.neighborSet x).ncard = 2
      rw [heq]
      exact hp.ncard_neighborSet_toSubgraph_eq_two hx
    · have heq : H.neighborSet x = F.graph.neighborSet x := by
        ext y
        change (_ ∨ (_ ∧ x ∉ p.support)) ↔ _
        have hn : ¬ p.toSubgraph.Adj x y := fun he =>
          hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he))
        simp [hx, hn]
      change (H.neighborSet x).ncard = 2
      rw [heq]
      exact F.regular x
  exact ⟨⟨H, hsub, hreg⟩, fun _ _ => Iff.rfl⟩

theorem cycle_replacement_reachable (F F' : TwoFactor G) {v : V} (p : G.Walk v v)
    (hclosed : ∀ x ∈ p.support, ∀ y, F.graph.Adj x y → y ∈ p.support)
    (hedges : ∀ x y, F'.graph.Adj x y ↔
      p.toSubgraph.Adj x y ∨ (F.graph.Adj x y ∧ x ∉ p.support)) (x y : V) :
    F'.graph.Reachable x y ↔ F.graph.Reachable x y ∨
      (x ∈ p.support ∧ y ∈ p.support) := by
  have hold : ∀ {x y}, F.graph.Reachable x y → x ∈ p.support → y ∈ p.support := by
    rintro x y ⟨w⟩ hx
    induction w with
    | nil => exact hx
    | cons he w ih => exact ih (hclosed _ hx _ he)
  have hnew : ∀ x ∈ p.support, ∀ y ∈ p.support, F'.graph.Reachable x y := by
    intro x hx y hy
    let f : p.toSubgraph.coe →g F'.graph := {
      toFun := Subtype.val
      map_rel' := fun he => (hedges _ _).mpr (Or.inl he) }
    exact (p.toSubgraph_connected.preconnected
      ⟨x, p.mem_verts_toSubgraph.mpr hx⟩ ⟨y, p.mem_verts_toSubgraph.mpr hy⟩).map f
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons x z y he w ih =>
      rcases (hedges x z).mp he with he | ⟨he, hx⟩
      · have hx := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he)
        have hz := p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he.symm)
        exact Or.inr ⟨hx, ih.elim (fun h => hold h hz) And.right⟩
      · rcases ih with ih | ⟨hz, _⟩
        · exact Or.inl (he.reachable.trans ih)
        · exact (hx (hclosed z hz x he.symm)).elim
  · intro h
    rcases h with h | ⟨hx, hy⟩
    · obtain ⟨w⟩ := h
      induction w with
      | nil => exact .rfl
      | @cons x z y he w ih =>
        by_cases hx : x ∈ p.support
        · exact (hnew x hx z (hclosed x hx z he)).trans ih
        · exact ((hedges x z).mpr (Or.inr ⟨he, hx⟩)).reachable.trans ih
    · exact hnew x hx y hy

theorem component_count_single_merge (H K : SimpleGraph V) (a b : V)
    (hne : ¬ H.Reachable a b)
    (hr : ∀ x y, K.Reachable x y ↔ H.Reachable x y ∨
      (H.Reachable x a ∧ H.Reachable y b) ∨
      (H.Reachable x b ∧ H.Reachable y a)) :
    Nat.card K.ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  let A := H.connectedComponentMk a
  let B := H.connectedComponentMk b
  have hAB : A ≠ B := fun h => hne (ConnectedComponent.exact h)
  let f : H.ConnectedComponent → K.ConnectedComponent :=
    ConnectedComponent.lift K.connectedComponentMk
      (fun x y p _ => ConnectedComponent.sound ((hr x y).mpr (Or.inl p.reachable)))
  have hf : ∀ C D, f C = f D ↔ C = D ∨ (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
    intro C D
    refine ConnectedComponent.ind₂ ?_ C D
    intro x y
    simpa only [f, A, B, ConnectedComponent.lift_mk, ConnectedComponent.eq] using hr x y
  have hsurj : Function.Surjective f := by
    intro C
    refine ConnectedComponent.ind ?_ C
    intro x
    exact ⟨H.connectedComponentMk x, rfl⟩
  let g : {C : H.ConnectedComponent // C ≠ B} → K.ConnectedComponent := fun C => f C
  have hg : Function.Bijective g := by
    constructor
    · intro C D he
      apply Subtype.ext
      rcases (hf C D).mp he with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (D.property h).elim
      · exact (C.property h).elim
    · intro D
      obtain ⟨C, rfl⟩ := hsurj D
      by_cases hC : C = B
      · refine ⟨⟨A, hAB⟩, ?_⟩
        exact (hf A C).mpr (Or.inr (Or.inl ⟨rfl, hC⟩))
      · exact ⟨⟨C, hC⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective g hg)
  letI := Fintype.ofFinite H.ConnectedComponent
  rw [← hcard]
  simp only [Nat.card_eq_fintype_card]
  have hc := Fintype.card_subtype_compl (fun C : H.ConnectedComponent => C = B)
  have hpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨B⟩
  rw [hc]
  simp only [Fintype.card_unique]
  omega

end K3

end

-- module K3.Closure
section

namespace K3
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem pathList_to_walk {q : List V} (hq : PathList G q) :
    ∃ a b, ∃ p : G.Walk a b, p.support = q ∧ p.IsPath := by
  have aux : ∀ (l : List V) (a : V), (a :: l).IsChain G.Adj →
      ∃ b, ∃ p : G.Walk a b, p.support = a :: l := by
    intro l
    induction l with
    | nil => intro a _; exact ⟨a, .nil, rfl⟩
    | cons c l ih =>
      intro a hc
      obtain ⟨b, p, hp⟩ := ih c (List.isChain_cons_cons.mp hc).2
      exact ⟨b, p.cons (List.isChain_cons_cons.mp hc).1, by simp [hp]⟩
  rcases q with _ | ⟨a, l⟩
  · exact (hq.1 rfl).elim
  · obtain ⟨b, p, hp⟩ := aux l a hq.2.2
    exact ⟨a, b, p, hp, by rw [SimpleGraph.Walk.isPath_def, hp]; exact hq.2.1⟩

theorem spanning_pathList_traceable {q : List V} (hq : PathList G q)
    (hs : ∀ v, v ∈ q) : Traceable G := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq
  exact ⟨a, b, p, hpath.isHamiltonian_of_mem (by simpa [hp] using hs)⟩

theorem cycleList_to_cycle {q : List V} (hq : CycleList G q) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ ∀ x, x ∈ p.support ↔ x ∈ q := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  refine ⟨b, p.cons hab, (p.cons_isCycle_iff hab).mpr ⟨hpath, ?_⟩, ?_⟩
  · intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  · intro x
    simp only [Walk.support_cons, hp, List.mem_cons]
    exact or_iff_right_of_imp (by rintro rfl; exact List.mem_of_mem_getLast? he.2)

theorem factor_of_cycle_partition (cs : List (List V))
    (hc : ∀ c ∈ cs, CycleList G c) (hd : cs.flatten.Nodup)
    (hspan : ∀ x, x ∈ cs.flatten) : Nonempty (TwoFactor G) := by
  classical
  have hw (i : Fin cs.length) := cycleList_to_cycle (hc cs[i] (by simp))
  choose v p hp hs using hw
  have unique (i j : Fin cs.length) {x : V} (hi : x ∈ cs[i]) (hj : x ∈ cs[j]) : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hij | hji
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hij) hi hj
    · exact ((List.nodup_flatten.mp hd).2.rel_get_of_lt hji) hj hi
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ i, (p i).toSubgraph.Adj x y
    symm := ⟨by rintro x y ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
    loopless := ⟨by rintro x ⟨i, h⟩; exact G.irrefl ((p i).toSubgraph.adj_sub h)⟩ }
  have hsub : H ≤ G := by
    rintro x y ⟨i, h⟩
    exact (p i).toSubgraph.adj_sub h
  have hreg : ∀ x, Nat.card {y // H.Adj x y} = 2 := by
    intro x
    obtain ⟨c, hc, hx⟩ := List.mem_flatten.mp (hspan x)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    let k : Fin cs.length := ⟨i, hi⟩
    have hxk : x ∈ (p k).support := (hs k x).mpr hx
    have heq : H.neighborSet x = (p k).toSubgraph.neighborSet x := by
      ext y
      change (∃ j, (p j).toSubgraph.Adj x y) ↔ (p k).toSubgraph.Adj x y
      constructor
      · rintro ⟨j, hj⟩
        have hxj := (hs j x).mp ((p j).mem_verts_toSubgraph.mp
          ((p j).toSubgraph.edge_vert hj))
        have hjk := unique j k hxj hx
        exact hjk ▸ hj
      · exact fun h => ⟨k, h⟩
    change (H.neighborSet x).ncard = 2
    rw [heq]
    exact (hp k).ncard_neighborSet_toSubgraph_eq_two hxk
  exact ⟨⟨H, hsub, hreg⟩⟩

theorem cycleList_path_from {q : List V} (hq : CycleList G q) {a : V} (ha : a ∈ q) :
    ∃ r : List V, PathList G r ∧ r.head? = some a ∧ r.Perm q := by
  classical
  obtain ⟨v, p, hp, hs⟩ := cycleList_to_cycle hq
  let c := p.rotate a ((hs a).mpr ha)
  have hc : c.IsCycle := hp.rotate _
  cases he : c with
  | nil => exact (by simpa [he] using hc.three_le_length : False).elim
  | @cons _ b _ e r =>
    have hr := ((r.cons_isCycle_iff e).mp (he ▸ hc)).1
    have hmem (x : V) : x ∈ r.reverse.support ↔ x ∈ q := by
      have hrot : x ∈ c.support ↔ x ∈ q := by
        exact (p.mem_support_rotate_iff _ _).trans (hs x)
      rw [he, Walk.support_cons, List.mem_cons] at hrot
      have hx : x = a → x ∈ r.support := by rintro rfl; exact r.end_mem_support
      simpa only [Walk.support_reverse, List.mem_reverse, or_iff_right_of_imp hx] using hrot
    refine ⟨r.reverse.support, ⟨r.reverse.support_ne_nil, hr.reverse.support_nodup,
      r.reverse.isChain_adj_support⟩, ?_, ?_⟩
    · simp [List.head?_eq_some_head]
    · exact (List.perm_ext_iff_of_nodup hr.reverse.support_nodup hq.2.1.2.1).mpr hmem

theorem cover_long_path [Nontrivial V] (hc : G.Connected) (C : Cover G) :
    ∃ C' : Cover G, 2 ≤ C'.path.length := by
  classical
  by_cases hl : 2 ≤ C.path.length
  · exact ⟨C, hl⟩
  have hp : ∃ v, C.path = [v] := by
    cases he : C.path with
    | nil => exact (C.path_valid.1 he).elim
    | cons v l =>
      have hlen : (v :: l).length < 2 := by rw [← he]; omega
      have : l.length = 0 := by simpa using hlen
      exact ⟨v, by simpa [List.length_eq_zero_iff.mp this] using he⟩
  obtain ⟨v, hv⟩ := hp
  have hvS : v ∈ G.support := by rw [hc.preconnected.support_eq_univ]; trivial
  obtain ⟨a, hva⟩ := hvS
  have ha : a ∈ C.cycles.flatten := by
    have := C.spanning a
    simpa [hv, hva.ne.symm] using this
  obtain ⟨c, hcC, hac⟩ := List.mem_flatten.mp ha
  obtain ⟨r, hr, hra, hrperm⟩ := cycleList_path_from (C.cycles_valid c hcC) hac
  have hperm : ((v :: r) ++ (C.cycles.erase c).flatten).Perm
      (C.path ++ C.cycles.flatten) := by
    rw [hv]
    have hh := (hrperm.append (List.Perm.refl (C.cycles.erase c).flatten)).trans
      (by simpa using (List.perm_cons_erase hcC).flatten.symm)
    simpa using hh.cons v
  have hnd := hperm.nodup_iff.mpr C.partition
  have hpath : PathList G (v :: r) := by
    refine ⟨by simp, (List.nodup_append.mp hnd).1, List.isChain_cons.mpr ⟨?_, hr.2.2⟩⟩
    intro y hy
    have : a = y := by simpa [hra] using hy
    exact this ▸ hva
  refine ⟨{
    path := v :: r
    cycles := C.cycles.erase c
    path_valid := hpath
    cycles_valid := fun c' hc' => C.cycles_valid c' (List.mem_of_mem_erase hc')
    partition := hnd
    spanning := fun x => hperm.mem_iff.mpr (C.spanning x) }, ?_⟩
  have := (C.cycles_valid c hcC).1
  have := hrperm.length_eq
  simp only [List.length_cons]
  omega

theorem pathList_plus_map {q : List V} (hq : PathList G q) :
    PathList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, hq.2.1.map (fun _ _ h => Option.some.inj h), ?_⟩
  simpa only [List.isChain_map, plus] using hq.2.2

theorem cycleList_plus_map {q : List V} (hq : CycleList G q) :
    CycleList (plus G) (q.map some) := by
  refine ⟨by simpa using hq.1, pathList_plus_map hq.2.1, ?_⟩
  intro x y he
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ he.1)
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp (List.getLast?_map .. ▸ he.2)
  exact hq.2.2 a b ⟨ha, hb⟩

theorem close_path_through_none {q : List V} (hq : PathList G q) (hl : 2 ≤ q.length) :
    CycleList (plus G) (none :: q.map some) := by
  have hmap := pathList_plus_map hq
  refine ⟨by simp only [List.length_cons, List.length_map]; omega, ?_, ?_⟩
  · refine ⟨by simp, by simpa using hmap.2.1, List.isChain_cons.mpr ⟨?_, hmap.2.2⟩⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp (List.head?_map .. ▸ hx)
    trivial
  · intro x y he
    have hx : x = none := by simpa using he.1.symm
    subst x
    have hy := he.2
    rw [List.getLast?_cons_of_ne_nil hmap.1, List.getLast?_map] at hy
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    trivial

theorem factor_of_long_cover (C : Cover G) (hl : 2 ≤ C.path.length) :
    Nonempty (TwoFactor (plus G)) := by
  let cs := (none :: C.path.map some) :: C.cycles.map (List.map some)
  apply factor_of_cycle_partition cs
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact close_path_through_none C.path_valid hl
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hc
      rw [← he]
      exact cycleList_plus_map (C.cycles_valid c' hc')
  · have hnd := C.partition.map (f := @Option.some V) (fun _ _ h => Option.some.inj h)
    simpa [cs, List.map_append, List.map_flatten] using
      (List.nodup_cons.mpr ⟨by simp, hnd⟩ : (none :: (C.path ++ C.cycles.flatten).map some).Nodup)
  · intro x
    cases x with
    | none => simp [cs]
    | some x =>
      have := C.spanning x
      simpa [cs, List.mem_flatten] using this

theorem factor_exists (hc : G.Connected) (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) :
    Nonempty (TwoFactor (plus G)) := by
  classical
  haveI : Nontrivial V := by
    by_contra hn
    haveI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    simp only [vertexConnectivity_of_subsingleton] at hk
    omega
  obtain ⟨C⟩ := Imported.path_cycles_cover G hc hk ht
  obtain ⟨C', hlong⟩ := cover_long_path hc C
  exact factor_of_long_cover C' hlong

theorem factor_cycle_closed (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x y : V} (hx : x ∈ q)
    (hxy : F.graph.Adj x y) : y ∈ q := by
  classical
  obtain ⟨v, p, hp, hsupport⟩ := cycleList_to_cycle hq
  have hx' : x ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr ((hsupport x).mpr hx)
  have he := (hp.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y).mpr hxy
  exact (hsupport y).mp (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert he.symm))

theorem factor_cycle_reachable_iff (F : TwoFactor G) {q : List V}
    (hq : CycleList F.graph q) {x : V} (hx : x ∈ q) (y : V) :
    F.graph.Reachable x y ↔ y ∈ q := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact hx
    | @cons u v w he p ih =>
      exact ih (factor_cycle_closed F hq hx he)
  · intro hy
    obtain ⟨v, p, _, hs⟩ := cycleList_to_cycle hq
    exact (p.takeUntil x ((hs x).mpr hx)).reachable.symm.trans
      (p.takeUntil y ((hs y).mpr hy)).reachable

theorem reverse_pathList {q : List V} (hq : PathList G q) : PathList G q.reverse := by
  refine ⟨by simpa using hq.1, by simpa using hq.2.1, ?_⟩
  exact List.isChain_reverse.mpr (hq.2.2.imp fun _ _ h => h.symm)

theorem rotate_pathList {q : List V} (hq : PathList G q) (i : ℕ)
    (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    PathList G (rotate q i) := by
  have hiq : i < q.length := by omega
  have hlast : q.length - 1 < q.length := by omega
  have hdrop : ¬ q.length ≤ i + 1 := by omega
  have hperm : (rotate q i).Perm q := by
    have hh := (List.Perm.refl (q.take (i + 1))).append (List.reverse_perm (q.drop (i + 1)))
    simpa [rotate] using hh
  refine ⟨?_, hperm.nodup_iff.mpr hq.2.1, ?_⟩
  · intro heq
    have hh := hperm.length_eq
    rw [heq] at hh
    have : q = [] := List.length_eq_zero_iff.mp hh.symm
    exact hq.1 this
  · apply List.isChain_append.mpr
    refine ⟨hq.2.2.take _, List.isChain_reverse.mpr ((hq.2.2.drop _).imp fun _ _ h => h.symm), ?_⟩
    intro x hx y hy
    have hx' : x = q[i] := by
      symm
      simpa [List.getLast?_take, List.getElem?_eq_getElem hiq] using hx
    have hy' : y = q[q.length - 1] := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg hdrop,
        List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast] at hy
      exact (Option.mem_some_iff.mp hy).symm
    simpa [hx', hy'] using he

theorem rotate_mem (q : List V) (i : ℕ) (v : V) : v ∈ rotate q i ↔ v ∈ q := by
  simp only [rotate, List.mem_append, List.mem_reverse]
  rw [← List.mem_append, List.take_append_drop]

theorem closure_pathList {q₀ q : List V} (h₀ : PathList G q₀)
    (h : Closure G q₀ q) : PathList G q := by
  induction h with
  | base => exact h₀
  | @step q r h hm ih =>
    cases hm with
    | reverse => exact reverse_pathList ih
    | rotation i hi he => exact rotate_pathList ih i hi he

theorem closure_vertices {q₀ q : List V} (h : Closure G q₀ q) : q.toFinset = q₀.toFinset := by
  induction h with
  | base => rfl
  | @step q r h hm ih =>
    cases hm with
    | reverse => simpa using ih
    | rotation i hi he =>
      have hh : (rotate q i).toFinset = q.toFinset := by
        ext v
        simpa using rotate_mem q i v
      exact hh.trans ih

theorem endSet_subset {q₀ : List V} : endSet G q₀ ⊆ q₀.toFinset := by
  intro x hx
  obtain ⟨q, hq, hx⟩ := (Finset.mem_filter.mp hx).2
  rw [← closure_vertices hq]
  apply List.mem_toFinset.mpr
  rcases hx with hx | hx
  · exact List.mem_of_mem_head? hx
  · exact List.mem_of_mem_getLast? hx

theorem endSet_ending {q₀ : List V} {v : V} (hv : v ∈ endSet G q₀) :
    ∃ q, Closure G q₀ q ∧ q.getLast? = some v := by
  obtain ⟨q, hq, hv⟩ := (Finset.mem_filter.mp hv).2
  rcases hv with hv | hv
  · exact ⟨q.reverse, .step hq (.reverse q), by simpa using hv⟩
  · exact ⟨q, hq, hv⟩

theorem rotate_getLast {q : List V} {i : ℕ} (hi : i + 1 < q.length) :
    (rotate q i).getLast? = some q[i + 1] := by
  simp [rotate, List.getLast?_append, List.getLast?_reverse,
    List.head?_drop, List.getElem?_eq_getElem hi]

theorem closure_endpoint_mem {q₀ q : List V} (hq : Closure G q₀ q) {x : V}
    (hx : q.head? = some x ∨ q.getLast? = some x) : x ∈ endSet G q₀ := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hx⟩

theorem rotation_successor_mem {q₀ q : List V} (hq : Closure G q₀ q)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    q[i + 1] ∈ endSet G q₀ := by
  exact closure_endpoint_mem (.step hq (.rotation q i hi he))
    (Or.inr (rotate_getLast (by omega)))

theorem rotation_preserves_infix {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {i : ℕ} (hi : i + 2 < q.length) (he : G.Adj q[i] q[q.length - 1]) :
    r.IsInfix (rotate q i) ∨ r.reverse.IsInfix (rotate q i) := by
  have hsplit : r.IsInfix (q.take (i + 1) ++ q.drop (i + 1)) := by simpa using hr
  rcases List.infix_append_iff_ne_nil.mp hsplit with h | h | ⟨a, b, ha, hb, hab, _, hpre⟩
  · exact Or.inl (List.infix_append_of_infix_left h)
  · exact Or.inr (List.infix_append_of_infix_right h.reverse)
  · obtain ⟨c, hc⟩ := hpre
    have hhead : b.head? = some q[i + 1] := by
      have hh := congrArg List.head? hc
      simpa [List.head?_append, hb, List.head?_drop,
        List.getElem?_eq_getElem (show i + 1 < q.length by omega)] using hh
    exact (havoid _ (hab ▸ List.mem_append_right a (List.mem_of_mem_head? hhead))
      (rotation_successor_mem hq hi he)).elim

theorem closure_preserves_infix {q₀ q r : List V} (hr : r.IsInfix q₀)
    (havoid : ∀ x ∈ r, x ∉ endSet G q₀) (hq : Closure G q₀ q) :
    r.IsInfix q ∨ r.reverse.IsInfix q := by
  induction hq with
  | base => exact Or.inl hr
  | @step q u hq hm ih =>
    cases hm with
    | reverse =>
      rcases ih with h | h
      · exact Or.inr h.reverse
      · exact Or.inl (by simpa using h.reverse)
    | rotation i hi he =>
      rcases ih with h | h
      · exact rotation_preserves_infix hq h havoid hi he
      · have hh := rotation_preserves_infix hq h
          (by simpa using havoid) hi he
        simpa only [List.reverse_reverse, or_comm] using hh

theorem infix_contact_last {q₀ q r : List V} (hq : Closure G q₀ q)
    (hr : r.IsInfix q) (havoid : ∀ x ∈ r, x ∉ endSet G q₀)
    {p x : V} (hend : q.getLast? = some p) (hx : x ∈ r) (he : G.Adj x p) :
    r.getLast? = some x := by
  obtain ⟨a, b, rfl⟩ := hr
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_contra hn
  have hk1 : k + 1 < r.length := by
    by_contra hn1
    have hkl : k = r.length - 1 := by omega
    exact hn (by simp [List.getLast?_eq_getElem?, ← hkl, List.getElem?_eq_getElem hk])
  let i := a.length + k
  have hi : i + 1 < (a ++ r ++ b).length := by simp only [List.length_append]; omega
  have hxi : (a ++ r ++ b)[i] = r[k] := by
    simp [i, List.getElem_append, hk]
  have hyi : (a ++ r ++ b)[i + 1] = r[k + 1] := by
    simp [i, List.getElem_append, hk1, Nat.add_assoc]
  have hy : (a ++ r ++ b)[i + 1] ∉ endSet G q₀ := by
    rw [hyi]; exact havoid _ (List.getElem_mem hk1)
  have hlast : (a ++ r ++ b)[(a ++ r ++ b).length - 1] = p := by
    have hl : (a ++ r ++ b).length - 1 < (a ++ r ++ b).length := by omega
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl, Option.some.injEq] using hend
  have hlegal : i + 2 < (a ++ r ++ b).length := by
    by_contra h
    have hieq : i + 1 = (a ++ r ++ b).length - 1 := by omega
    apply hy
    have hh : (a ++ r ++ b)[i + 1] = p := by simpa only [hieq] using hlast
    rw [hh]
    exact closure_endpoint_mem hq (Or.inr hend)
  apply hy
  exact rotation_successor_mem hq hlegal (by simpa only [hxi, hlast] using he)

theorem run_eq_of_overlap {q : List V} {H : Finset V} {i j k l n : ℕ}
    (h₁ : Setup.IsRun q H i j) (h₂ : Setup.IsRun q H k l)
    (hin : i ≤ n) (hnj : n < j) (hkn : k ≤ n) (hnl : n < l) :
    i = k ∧ j = l := by
  have hij := h₁.1
  have hkl := h₂.1
  have hj := h₁.2.1
  have hl := h₂.2.1
  have hik : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · exact (h₂.2.2.2.1 (k - 1) (by omega) (by omega)
        (h₁.2.2.1 _ (by omega) (by omega) (by omega))).elim
    · exact h
    · exact (h₁.2.2.2.1 (i - 1) (by omega) (by omega)
        (h₂.2.2.1 _ (by omega) (by omega) (by omega))).elim
  refine ⟨hik, ?_⟩
  rcases lt_trichotomy j l with h | h | h
  · exact (h₁.2.2.2.2 (by omega) (h₂.2.2.1 _ (by omega) (by omega) h)).elim
  · exact h
  · exact (h₂.2.2.2.2 (by omega) (h₁.2.2.1 _ (by omega) (by omega) h)).elim

theorem runs_nonempty {q : List V} {H : Finset V}
    (h : ∃ x ∈ q, x ∈ H) : (Setup.runs q H).Nonempty := by
  classical
  have hex : ∃ i, ∃ hi : i < q.length, q[i] ∈ H := by
    obtain ⟨x, hx, hxH⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, hxH⟩
  let i := Nat.find hex
  obtain ⟨hi, hiH⟩ := Nat.find_spec hex
  have hiex : i < q.length := hi
  have hjex : ∃ j, i < j ∧ (∀ hj : j < q.length, q[j] ∉ H) :=
    ⟨q.length, hiex, by omega⟩
  let j := Nat.find hjex
  obtain ⟨hij, hjH⟩ := Nat.find_spec hjex
  have hjle : j ≤ q.length := Nat.find_min' hjex ⟨hiex, by omega⟩
  unfold Setup.runs
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩
  · refine ⟨hij, hjle, ?_, ?_, hjH⟩
    · intro k hk hik hkj
      by_cases hki : k = i
      · subst k; exact hiH
      · by_contra hkH
        have : j ≤ k := Nat.find_min' hjex ⟨by omega, fun _ => hkH⟩
        omega
    · intro k hk hki hkH
      have : i ≤ k := Nat.find_min' hex ⟨hk, hkH⟩
      omega

theorem listEdge_getElem (q : List V) (i : ℕ) (hi : i + 1 < q.length) :
    ListEdge q q[i] q[i + 1] := by
  apply Or.inl
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simp; omega, ?_⟩
  simp

theorem cycleEdge_mem {q : List V} {x y : V} (h : CycleEdge q x y) : x ∈ q ∧ y ∈ q := by
  rcases h with h | h | h
  · rcases h with h | h
    · obtain ⟨hx, hy⟩ := List.of_mem_zip h
      exact ⟨hx, List.mem_of_mem_tail hy⟩
    · obtain ⟨hy, hx⟩ := List.of_mem_zip h
      exact ⟨List.mem_of_mem_tail hx, hy⟩
  · exact ⟨List.mem_of_mem_head? h.1, List.mem_of_mem_getLast? h.2⟩
  · exact ⟨List.mem_of_mem_getLast? h.2, List.mem_of_mem_head? h.1⟩

theorem cycleList_of_edges {q : List V} (hl : 3 ≤ q.length) (hn : q.Nodup)
    (he : ∀ x y, CycleEdge q x y → G.Adj x y) : CycleList G q := by
  refine ⟨hl, ⟨?_, hn, ?_⟩, ?_⟩
  · intro h; simp [h] at hl
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    exact he _ _ (Or.inl (listEdge_getElem q i hi))
  · intro x y h
    exact he _ _ (Or.inr (Or.inr h))

theorem listEdge_walk {a b : V} (p : G.Walk a b) (x y : V) :
    ListEdge p.support x y ↔ s(x, y) ∈ p.edges := by
  induction p with
  | nil => simp [ListEdge]
  | @cons a c b he p ih =>
    cases p with
    | nil => simp [ListEdge, Sym2.eq_iff, or_comm, and_comm]
    | cons hf p =>
      simp only [Walk.support_cons, Walk.edges_cons, List.tail_cons,
        List.zip_cons_cons, List.mem_cons] at ih ⊢
      simp only [ListEdge, Walk.support_cons, List.tail_cons,
        List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at ih ⊢
      rw [← ih]
      simp [Sym2.eq_iff, ListEdge, or_assoc, or_left_comm, or_comm, and_comm]

theorem factor_cycle_edges (F : TwoFactor G) {q : List V} (hq : CycleList F.graph q)
    {x : V} (hx : x ∈ q) (y : V) : F.graph.Adj x y ↔ CycleEdge q x y := by
  obtain ⟨a, b, p, hp, hpath⟩ := pathList_to_walk hq.2.1
  have he : Ends q a b := by
    rw [← hp]
    exact ⟨by simp [List.head?_eq_some_head], by simp [List.getLast?_eq_some_getLast]⟩
  have hab := hq.2.2 a b he
  have hcycle : (p.cons hab).IsCycle := by
    apply (p.cons_isCycle_iff hab).mpr
    refine ⟨hpath, ?_⟩
    intro hedge
    have hlen := hpath.length_eq_one_of_mem_edges (by simpa [Sym2.eq_swap] using hedge)
    have hsupport := p.length_support
    rw [hp] at hsupport
    have := hq.1
    omega
  have hx' : x ∈ (p.cons hab).toSubgraph.verts := by
    rw [Walk.mem_verts_toSubgraph, Walk.support_cons, hp]
    exact List.mem_cons_of_mem _ hx
  rw [← hcycle.adj_toSubgraph_iff_of_isCycles F.isCycles hx' y,
    Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons, List.mem_cons,
    ← listEdge_walk, hp]
  simp only [CycleEdge, Ends, he.1, he.2, Option.some.injEq, Sym2.eq_iff]
  tauto

theorem two_cycle_replace (F : TwoFactor G) {a b r : List V}
    (ha : CycleList F.graph a) (hb : CycleList F.graph b)
    (hd : Disjoint a.toFinset b.toFinset) (hr : CycleList G r)
    (hmem : ∀ x, x ∈ r ↔ x ∈ a ∨ x ∈ b) :
    ∃ F' : TwoFactor G, F'.count + 1 = F.count := by
  obtain ⟨p, hp⟩ : ∃ p, p ∈ a := List.exists_mem_of_ne_nil a ha.2.1.1
  obtain ⟨d, hd'⟩ : ∃ d, d ∈ b := List.exists_mem_of_ne_nil b hb.2.1.1
  obtain ⟨v, w, hw, hs⟩ := cycleList_to_cycle hr
  have hs' (x : V) : x ∈ w.support ↔ x ∈ a ∨ x ∈ b := (hs x).trans (hmem x)
  have hclosed : ∀ x ∈ w.support, ∀ y, F.graph.Adj x y → y ∈ w.support := by
    intro x hx y hxy
    apply (hs' y).mpr
    rcases (hs' x).mp hx with hx | hx
    · exact Or.inl (factor_cycle_closed F ha hx hxy)
    · exact Or.inr (factor_cycle_closed F hb hx hxy)
  obtain ⟨F', he⟩ := F.replace_by_cycle w hw hclosed
  refine ⟨F', component_count_single_merge F.graph F'.graph p d ?_ ?_⟩
  · intro hpd
    exact Finset.disjoint_left.mp hd
      (List.mem_toFinset.mpr ((factor_cycle_reachable_iff F ha hp d).mp hpd))
      (List.mem_toFinset.mpr hd')
  · intro x y
    have ha' (z : V) : z ∈ a ↔ F.graph.Reachable z p :=
      (factor_cycle_reachable_iff F ha hp z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    have hb' (z : V) : z ∈ b ↔ F.graph.Reachable z d :=
      (factor_cycle_reachable_iff F hb hd' z).symm.trans ⟨Reachable.symm, Reachable.symm⟩
    rw [cycle_replacement_reachable F F' w hclosed he]
    simp only [hs', ha', hb']
    constructor
    · rintro (h | ⟨hx | hx, hy | hy⟩)
      · exact Or.inl h
      · exact Or.inl (hx.trans hy.symm)
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (hx.trans hy.symm)
    · rintro (h | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩

theorem pathList_append {a b : List V} (ha : PathList G a) (hb : PathList G b)
    (hd : Disjoint a.toFinset b.toFinset) {x y : V}
    (hx : a.getLast? = some x) (hy : b.head? = some y) (he : G.Adj x y) :
    PathList G (a ++ b) := by
  refine ⟨by simp [ha.1], ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ha.2.1, hb.2.1, ?_⟩
    intro u hu v hv huv
    subst v
    exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  · apply List.isChain_append.mpr
    refine ⟨ha.2.2, hb.2.2, ?_⟩
    intro u hu v hv
    have hu' : x = u := by simpa only [hx, Option.mem_some_iff] using hu
    have hv' : y = v := by simpa only [hy, Option.mem_some_iff] using hv
    simpa only [← hu', ← hv'] using he

theorem exists_run_index {q : List V} {H : Finset V} {k : ℕ}
    (hk : k < q.length) (hkH : q[k] ∈ H) :
    ∃ i j, Setup.IsRun q H i j ∧ i ≤ k ∧ k < j := by
  have hstart : ∃ i, i ≤ k ∧ ∀ n (hn : n < q.length), i ≤ n → n ≤ k → q[n] ∈ H := by
    refine ⟨k, le_rfl, ?_⟩
    intro n hn hkn hnk
    have he : n = k := by omega
    simpa only [he] using hkH
  let i := Nat.find hstart
  obtain ⟨hik, hiH⟩ := Nat.find_spec hstart
  have hfinish : ∃ j, k < j ∧ ∀ hj : j < q.length, q[j] ∉ H :=
    ⟨q.length, hk, by omega⟩
  let j := Nat.find hfinish
  obtain ⟨hkj, hjH⟩ := Nat.find_spec hfinish
  have hjle : j ≤ q.length := Nat.find_min' hfinish ⟨hk, by omega⟩
  refine ⟨i, j, ⟨by omega, hjle, ?_, ?_, hjH⟩, hik, hkj⟩
  · intro n hn hin hnj
    by_cases hnk : n ≤ k
    · exact hiH n hn hin hnk
    · by_contra hnH
      have hh : j ≤ n := Nat.find_min' hfinish ⟨by omega, fun _ => hnH⟩
      omega
  · intro n hn hni hnH
    have hh : i ≤ n := Nat.find_min' hstart ⟨by omega, by
      intro m hm hnm hmk
      by_cases hmn : m = n
      · simpa only [hmn] using hnH
      · exact hiH m hm (by omega) hmk⟩
    omega

theorem cycleList_mono {H : SimpleGraph V} (hGH : G ≤ H) {q : List V}
    (hq : CycleList G q) : CycleList H q := by
  exact ⟨hq.1, ⟨hq.2.1.1, hq.2.1.2.1, hq.2.1.2.2.imp (fun _ _ h => hGH h)⟩,
    fun x y h => hGH (hq.2.2 x y h)⟩

theorem factor_component_list (F : TwoFactor G) (C : F.graph.ConnectedComponent)
    (v : V) (hv : v ∈ C.supp) :
    ∃ q, CycleList F.graph q ∧ q.head? = some v ∧ ∀ x, x ∈ q ↔ x ∈ C.supp := by
  exact CoverProof.factor_component_cycle F.graph ⟨F.graph, le_rfl, F.regular⟩ C v hv

theorem cover_with_factor_edges (F : TwoFactor (plus G)) :
    ∃ C : Cover G, 2 ≤ C.path.length ∧ ∀ x y, F.graph.Adj x y ↔
      CycleEdge (none :: C.path.map some) x y ∨
        ∃ c ∈ C.cycles, CycleEdge (c.map some) x y := by
  classical
  let C₀ := F.graph.connectedComponentMk none
  obtain ⟨l₀, hl₀, hhead, hmem₀⟩ := factor_component_list F C₀ none rfl
  have hform : l₀ = none :: l₀.tail := by
    cases l₀ with
    | nil => simp at hhead
    | cons a l => simp only [List.head?_cons, Option.some.injEq] at hhead; simp [hhead]
  have hn : none ∉ l₀.tail := by
    have h := hl₀.2.1.2.1
    rw [hform, List.nodup_cons] at h
    exact h.1
  obtain ⟨p, hp⟩ := CoverProof.list_eq_map_some l₀.tail hn
  have hform' : l₀ = none :: p.map some := by rw [hp]; exact hform
  have hpLong : 2 ≤ p.length := by
    have hh := hl₀.1
    rw [hform'] at hh
    simpa using hh
  have hpvalid : PathList G p := by
    apply CoverProof.pathList_of_map_some
    rw [hp]
    refine ⟨?_, hl₀.2.1.2.1.tail, ?_⟩
    · intro hh
      have := hl₀.1
      rw [hform, hh] at this
      simp at this
    · exact hl₀.2.1.2.2.tail.imp (fun _ _ h => F.subgraph h)
  have pmem (v : V) : v ∈ p ↔ some v ∈ C₀.supp := by
    simpa [hform'] using hmem₀ (some v)
  let T := {C : F.graph.ConnectedComponent // C ≠ C₀}
  have hex : ∀ C : T, ∃ q : List V, CycleList F.graph (q.map some) ∧
      ∀ v, v ∈ q ↔ some v ∈ C.val.supp := by
    intro C
    obtain ⟨v, hv⟩ := C.val.nonempty_supp
    obtain ⟨l, hl, _, hmem⟩ := factor_component_list F C.val v hv
    have hn : none ∉ l := by
      intro h
      exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem none).mp h)
        (show none ∈ C₀.supp from rfl))
    obtain ⟨q, hq⟩ := CoverProof.list_eq_map_some l hn
    refine ⟨q, hq ▸ hl, ?_⟩
    intro v
    simpa [← hq] using hmem (some v)
  choose q hq hmem using hex
  let ts : List T := Finset.univ.toList
  let qs := ts.map q
  have hvalid : ∀ l ∈ qs, CycleList G l := by
    intro l hl
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact CoverProof.cycleList_of_map_some G (q C) (cycleList_mono F.subgraph (hq C))
  have hnd : qs.flatten.Nodup := by
    apply List.nodup_flatten.mpr
    refine ⟨fun l hl => (hvalid l hl).2.1.2.1, ?_⟩
    apply List.pairwise_map.mpr
    apply (Finset.nodup_toList (Finset.univ : Finset T)).imp
    intro C D hne v hv hw
    exact hne (Subtype.ext (ConnectedComponent.eq_of_common_vertex
      ((hmem C v).mp hv) ((hmem D v).mp hw)))
  have hpart : (p ++ qs.flatten).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨hpvalid.2.1, hnd, ?_⟩
    intro v hv hw
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hw
    obtain ⟨C, _, rfl⟩ := List.mem_map.mp hl
    exact C.property (ConnectedComponent.eq_of_common_vertex ((hmem C v).mp hvl) ((pmem v).mp hv))
  have hspan : ∀ v, v ∈ p ++ qs.flatten := by
    intro v
    by_cases hv : F.graph.connectedComponentMk (some v) = C₀
    · exact List.mem_append_left _ ((pmem v).mpr hv)
    · apply List.mem_append_right
      apply List.mem_flatten.mpr
      let C : T := ⟨F.graph.connectedComponentMk (some v), hv⟩
      exact ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩, (hmem C v).mpr rfl⟩
  refine ⟨⟨p, qs, hpvalid, hvalid, hpart, hspan⟩, hpLong, ?_⟩
  intro x y
  change F.graph.Adj x y ↔ CycleEdge (none :: p.map some) x y ∨
    ∃ c ∈ qs, CycleEdge (c.map some) x y
  constructor
  · intro hxy
    by_cases hx : x ∈ C₀.supp
    · exact Or.inl (hform' ▸ (factor_cycle_edges F hl₀ ((hmem₀ x).mpr hx) y).mp hxy)
    · have hxnone : x ≠ none := by intro he; subst x; exact hx rfl
      cases x with
      | none => exact (hxnone rfl).elim
      | some v =>
        let C : T := ⟨F.graph.connectedComponentMk (some v), hx⟩
        have hvc : some v ∈ (q C).map some := by
          exact List.mem_map.mpr ⟨v, (hmem C v).mpr rfl, rfl⟩
        exact Or.inr ⟨q C, List.mem_map.mpr ⟨C, by simp [ts], rfl⟩,
          (factor_cycle_edges F (hq C) hvc y).mp hxy⟩
  · rintro (h | ⟨c, hc, he⟩)
    · have h' : CycleEdge l₀ x y := hform'.symm ▸ h
      exact (factor_cycle_edges F hl₀ (cycleEdge_mem h').1 y).mpr h'
    · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hc
      exact (factor_cycle_edges F (hq C) (cycleEdge_mem he).1 y).mpr he

theorem run_reverse {q : List V} {H : Finset V} {i j : ℕ}
    (h : Setup.IsRun q H i j) :
    Setup.IsRun q.reverse H (q.length - j) (q.length - i) := by
  have hij := h.1
  have hj := h.2.1
  refine ⟨by omega, by simp, ?_, ?_, ?_⟩
  · intro k hk hleft hright
    have hk' : k < q.length := by simpa using hk
    simpa only [List.getElem_reverse] using
      h.2.2.1 (q.length - 1 - k) (by omega) (by omega) (by omega)
  · intro k hk hki
    have hk' : k < q.length := by simpa using hk
    have hj' : j < q.length := by omega
    have heq : q.length - 1 - k = j := by omega
    simpa only [List.getElem_reverse, heq] using h.2.2.2.2 hj'
  · intro hk
    have hi : 0 < i := by simp only [List.length_reverse] at hk; omega
    have hidx : i - 1 < q.length := by omega
    have heq : q.length - 1 - (q.length - i) = i - 1 := by omega
    simpa only [List.getElem_reverse, heq] using h.2.2.2.1 (i - 1) hidx (by omega)

theorem blocks_reverse (H : Finset V) (q : List V) :
    Setup.blocks H q.reverse = Setup.blocks H q := by
  classical
  symm
  unfold Setup.blocks
  apply Finset.card_bij (fun t _ => (q.length - t.2, q.length - t.1))
  · intro t ht
    have hr := run_reverse (Finset.mem_filter.mp ht).2
    apply Finset.mem_filter.mpr
    refine ⟨?_, hr⟩
    apply Finset.mem_product.mpr
    constructor <;> simp only [Finset.mem_range, List.length_reverse] <;> omega
  · intro t ht u hu he
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have ht₁ := ht'.1
    have ht₂ := ht'.2.1
    have hu₁ := hu'.1
    have hu₂ := hu'.2.1
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    apply Prod.ext <;> dsimp at h₁ h₂ ⊢ <;> omega
  · intro t ht
    have ht' : Setup.IsRun q.reverse H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have ht₁ := ht'.1
    have ht₂ : t.2 ≤ q.length := by simpa using ht'.2.1
    have hr := run_reverse ht'
    refine ⟨(q.length - t.2, q.length - t.1), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨?_, by simpa using hr⟩
      apply Finset.mem_product.mpr
      constructor <;> simp only [Finset.mem_range] <;> omega
    · apply Prod.ext <;> dsimp <;> omega

private def inMask (H : Finset V) (o : Option V) : Prop :=
  ∃ x, o = some x ∧ x ∈ H

private noncomputable def runEnds (H : Finset V) (q : List V) : Finset ℕ :=
  (Finset.range q.length).filter fun i => inMask H q[i]? ∧ ¬ inMask H q[i + 1]?

private theorem blocks_eq_runEnds (H : Finset V) (q : List V) :
    Setup.blocks H q = (runEnds H q).card := by
  unfold Setup.blocks
  apply Finset.card_bij (fun t _ => t.2 - 1)
  · intro t ht
    have hr : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have h₁ := hr.1
    have h₂ := hr.2.1
    have hk : t.2 - 1 < q.length := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hk, ?_, ?_⟩
    · exact ⟨q[t.2 - 1], List.getElem?_eq_getElem hk,
        hr.2.2.1 _ hk (by omega) (by omega)⟩
    · rintro ⟨x, hx, hxH⟩
      have heq : t.2 - 1 + 1 = t.2 := by omega
      rw [heq] at hx
      by_cases hj : t.2 < q.length
      · rw [List.getElem?_eq_getElem hj] at hx
        exact hr.2.2.2.2 hj (Option.some.inj hx ▸ hxH)
      · simp [List.getElem?_eq_none (by omega : q.length ≤ t.2)] at hx
  · intro t ht u hu he
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have h₁ := ht'.1
    have h₂ := hu'.1
    have hj : t.2 = u.2 := by omega
    have hh := run_eq_of_overlap ht' hu' (n := t.2 - 1)
      (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext hh.1 hh.2
  · intro k hk
    obtain ⟨hk, hmem, hnext⟩ := Finset.mem_filter.mp hk
    have hk : k < q.length := Finset.mem_range.mp hk
    obtain ⟨x, hx, hxH⟩ := hmem
    rw [List.getElem?_eq_getElem hk] at hx
    have hkH : q[k] ∈ H := Option.some.inj hx ▸ hxH
    obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk hkH
    have hj : j = k + 1 := by
      by_contra hn
      have hbound : k + 1 < q.length := by have := hr.2.1; omega
      exact hnext ⟨q[k + 1], List.getElem?_eq_getElem hbound,
        hr.2.2.1 _ hbound (by omega) (by omega)⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, by dsimp; omega⟩
    have h₁ := hr.1
    have h₂ := hr.2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩

private noncomputable def endCount (H : Finset V) (q : List V) : ℕ :=
  ∑ i ∈ Finset.range q.length, if inMask H q[i]? ∧ ¬ inMask H q[i + 1]? then 1 else 0

private theorem blocks_eq_endCount (H : Finset V) (q : List V) :
    Setup.blocks H q = endCount H q := by
  rw [blocks_eq_runEnds]
  simp only [runEnds, endCount, Finset.card_filter]

private theorem component_end_sum (S : Finset V) (x : V) (o : Option V)
    (he : ∀ y, o = some y → G.Adj x y) :
    (∑ H ∈ components G S, if x ∈ H ∧ ¬ inMask H o then 1 else 0) =
      if x ∈ S ∧ ¬ inMask S o then 1 else 0 := by
  by_cases hx : x ∈ S
  · obtain ⟨H, hH, hxH⟩ := CoverProof.component_cover S x hx
    have hc : IsComponent G S H := (Finset.mem_filter.mp hH).2
    have ho : inMask H o ↔ inMask S o := by
      constructor
      · rintro ⟨y, hy, hyH⟩; exact ⟨y, hy, hc.1 hyH⟩
      · rintro ⟨y, hy, hyS⟩; exact ⟨y, hy, hc.2.2 x hxH y hyS (he y hy)⟩
    rw [Finset.sum_eq_single H]
    · simp only [hxH, hx, true_and, ho]
    · intro K hK hne
      have hn : x ∉ K := fun hxK =>
        Finset.disjoint_left.mp ((CoverProof.components_partition G S).2 hK hH hne) hxK hxH
      simp [hn]
    · exact fun hn => (hn hH).elim
  · rw [if_neg (by tauto)]
    apply Finset.sum_eq_zero
    intro H hH
    have hn : x ∉ H := fun h => hx ((Finset.mem_filter.mp hH).2.1 h)
    simp [hn]

theorem blocks_components (S : Finset V) {q : List V} (hq : q.IsChain G.Adj) :
    (∑ H ∈ components G S, Setup.blocks H q) = Setup.blocks S q := by
  simp only [blocks_eq_endCount, endCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi : i < q.length := Finset.mem_range.mp hi
  have hs (H : Finset V) : inMask H q[i]? ↔ q[i] ∈ H := by
    simp [List.getElem?_eq_getElem hi, inMask]
  simp only [hs]
  apply component_end_sum S q[i] q[i + 1]?
  intro y hy
  have hj : i + 1 < q.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hy
    contradiction
  rw [List.getElem?_eq_getElem hj] at hy
  simpa only [← Option.some.inj hy] using List.isChain_iff_getElem.mp hq i hj

theorem exists_nonsuffix_run {H : Finset V} {q : List V}
    (hb : 2 ≤ Setup.blocks H q) :
    ∃ i j, Setup.IsRun q H i j ∧ j < q.length := by
  by_contra hn
  have hend : ∀ t ∈ Setup.runs q H, t.2 = q.length := by
    intro t ht
    have hr : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have := hr.2.1
    have : ¬ t.2 < q.length := fun hj => hn ⟨t.1, t.2, hr, hj⟩
    omega
  have hcard : (Setup.runs q H).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have htend := hend t ht
    have huend := hend u hu
    have htlt := ht'.1
    have hult := hu'.1
    have he := run_eq_of_overlap ht' hu' (n := q.length - 1)
      (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext he.1 he.2
  change 2 ≤ (Setup.runs q H).card at hb
  omega

end K3

end

-- module ThmA.GenSetup
section

open SimpleGraph K3
namespace ThmA
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
open scoped Classical

def K2P3Free (G : SimpleGraph V) : Prop :=
  ∀ a b x y z : V,
    a ≠ b → a ≠ x → a ≠ y → a ≠ z →
    b ≠ x → b ≠ y → b ≠ z →
    x ≠ y → x ≠ z → y ≠ z →
    G.Adj a b → G.Adj x y → G.Adj y z →
    ¬ G.Adj x z →
    ¬ G.Adj a x → ¬ G.Adj a y → ¬ G.Adj a z →
    ¬ G.Adj b x → ¬ G.Adj b y → ¬ G.Adj b z → False

def GenCounterexample (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 3 ≤ vertexConnectivity G ∧
    largestInducedTreeSize G ≤ vertexConnectivity G + 2 ∧ ¬ Traceable G

structure GenSetup (G : SimpleGraph V) where
  bad : GenCounterexample G
  factor : TwoFactor (plus G)
  minimal : factor.Minimum
  cover : Cover G
  path_long : 2 ≤ cover.path.length
  residual : cover.cycles ≠ []
  factor_edges : ∀ x y, factor.graph.Adj x y ↔
    CycleEdge (none :: cover.path.map some) x y ∨
      ∃ c ∈ cover.cycles, CycleEdge (c.map some) x y

namespace GenSetup
variable {G : SimpleGraph V} (s : GenSetup G)

def Q₀ : List V := s.cover.path
def W : Finset V := s.Q₀.toFinset
def P : Finset V := endSet G s.Q₀
def intervals : Finset (ℕ × ℕ) := Setup.runs s.Q₀ (s.W \ s.P)
def interval (t : ℕ × ℕ) : List V := (s.Q₀.drop t.1).take (t.2 - t.1)
def portals (t : ℕ × ℕ) : Finset V :=
  ((s.interval t).head?.toList ++ (s.interval t).getLast?.toList).toFinset
def Sall : Finset V := s.intervals.biUnion s.portals
def type1 (t : ℕ × ℕ) : Prop := t ∈ s.intervals ∧ (s.interval t).length = 1
def type2 (t : ℕ × ℕ) : Prop := t ∈ s.intervals ∧ 2 ≤ (s.interval t).length
def Hs : Finset (Finset V) := components G s.P
def b (H : Finset V) : ℕ := Setup.blocks H s.Q₀
def support (x : V) : Finset (Finset V) := s.Hs.filter fun H => (mask G H x).Nonempty

end GenSetup

variable {G : SimpleGraph V}

theorem genSetup_exists (h : GenCounterexample G) : Nonempty (GenSetup G) := by
  obtain ⟨F, hF⟩ := TwoFactor.exists_minimum (factor_exists h.1 h.2.1 h.2.2.1)
  obtain ⟨C, hlong, hedges⟩ := cover_with_factor_edges F
  have hres : C.cycles ≠ [] := by
    intro he
    apply h.2.2.2
    apply spanning_pathList_traceable C.path_valid
    intro v
    simpa [he] using C.spanning v
  exact ⟨⟨h, F, hF, C, hlong, hres, hedges⟩⟩

theorem interval_mem (s : GenSetup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) : x ∈ s.W \ s.P := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [GenSetup.interval] using hk
  have hidx : t.1 + k < s.Q₀.length := by omega
  simpa [GenSetup.interval, List.getElem_take, List.getElem_drop] using
    hr.2.2.1 (t.1 + k) hidx (by omega) (by omega)

theorem interval_infix (s : GenSetup G) (t : ℕ × ℕ) : (s.interval t).IsInfix s.Q₀ :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem interval_infix_closure (s : GenSetup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals)
    {q : List V} (hq : Closure G s.Q₀ q) :
    (s.interval t).IsInfix q ∨ (s.interval t).reverse.IsInfix q :=
  closure_preserves_infix (interval_infix s t)
    (fun _ hx => (Finset.mem_sdiff.mp (interval_mem s ht hx)).2) hq

theorem interval_interior_no_contact (s : GenSetup G) {t : ℕ × ℕ}
    (ht : t ∈ s.intervals) {x : V}
    (hx : x ∈ (s.interval t).toFinset \ s.portals t) {p : V} (hp : p ∈ s.P) :
    ¬ G.Adj x p := by
  intro he
  obtain ⟨q, hq, hend⟩ := endSet_ending hp
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht hy)).2
  have hxm := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
  have hxn := (Finset.mem_sdiff.mp hx).2
  apply hxn
  rcases interval_infix_closure s ht hq with hr | hr
  · have hh := infix_contact_last hq hr havoid hend hxm he
    simp [GenSetup.portals, hh]
  · have hh := infix_contact_last hq hr (by simpa using havoid) hend
      (by simpa using hxm) he
    simp only [List.getLast?_reverse] at hh
    simp [GenSetup.portals, hh]

theorem interval_portals_disjoint (s : GenSetup G) {t : ℕ × ℕ} (ht : s.type2 t)
    {w u : V} (hu : Ends (s.interval t) w u) :
    Disjoint (mask G s.P w) (mask G s.P u) := by
  apply Finset.disjoint_left.mpr
  intro p hpw hpu
  have hw := Finset.mem_filter.mp hpw
  have hu' := Finset.mem_filter.mp hpu
  obtain ⟨q, hq, hend⟩ := endSet_ending hw.1
  have havoid : ∀ y ∈ s.interval t, y ∉ endSet G s.Q₀ :=
    fun _ hy => (Finset.mem_sdiff.mp (interval_mem s ht.1 hy)).2
  have hwmem := List.mem_of_mem_head? hu.1
  have humem := List.mem_of_mem_getLast? hu.2
  have hwu : w ≠ u := by
    have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
    intro heq
    have h0 : 0 < (s.interval t).length := by have := ht.2; omega
    have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
    have hh : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have hh' : (s.interval t)[(s.interval t).length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hu.2
    have := (List.Nodup.getElem_inj_iff hnd).mp (hh.trans (heq.trans hh'.symm))
    have := ht.2
    omega
  apply hwu
  rcases interval_infix_closure s ht.1 hq with hr | hr
  · have hh := infix_contact_last hq hr havoid hend hwmem hw.2
    exact Option.some.inj (hh.symm.trans hu.2)
  · have hh := infix_contact_last hq hr (by simpa using havoid) hend
      (by simpa using humem) hu'.2
    simp only [List.getLast?_reverse] at hh
    exact Option.some.inj (hu.1.symm.trans hh)

theorem interval_index (s : GenSetup G) {t : ℕ × ℕ} (_ht : t ∈ s.intervals)
    {x : V} (hx : x ∈ s.interval t) :
    ∃ k, ∃ hk : k < s.Q₀.length, t.1 ≤ k ∧ k < t.2 ∧ s.Q₀[k] = x := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have hk' : k < t.2 - t.1 ∧ k < s.Q₀.length - t.1 := by
    simpa [GenSetup.interval] using hk
  refine ⟨t.1 + k, by omega, by omega, by omega, ?_⟩
  simp [GenSetup.interval]

theorem intervals_disjoint (s : GenSetup G) {t u : ℕ × ℕ}
    (ht : t ∈ s.intervals) (hu : u ∈ s.intervals) (hne : t ≠ u) :
    Disjoint (s.interval t).toFinset (s.interval u).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k, hk, htk, hkt, hke⟩ := interval_index s ht (List.mem_toFinset.mp hx)
  obtain ⟨l, hl, hul, hlu, hle⟩ := interval_index s hu (List.mem_toFinset.mp hy)
  have hkl := (List.Nodup.getElem_inj_iff s.cover.path_valid.2.1).mp (hke.trans hle.symm)
  subst l
  have he := run_eq_of_overlap (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
    htk hkt hul hlu
  exact hne (Prod.ext he.1 he.2)

theorem portal_mem_interval (s : GenSetup G) {t : ℕ × ℕ} {x : V}
    (hx : x ∈ s.portals t) : x ∈ s.interval t := by
  have hh : (s.interval t).head? = some x ∨ (s.interval t).getLast? = some x := by
    simpa [GenSetup.portals] using hx
  exact hh.elim List.mem_of_mem_head? List.mem_of_mem_getLast?

theorem component_block_pos (s : GenSetup G) {H : Finset V} (hH : H ∈ s.Hs) :
    0 < s.b H := by
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨x, hx⟩ := hcomp.2.1.nonempty
  apply Finset.card_pos.mpr
  exact runs_nonempty ⟨x, List.mem_toFinset.mp (endSet_subset (hcomp.1 hx)), hx⟩

theorem setup_main_cycle (s : GenSetup G) :
    CycleList s.factor.graph (none :: s.Q₀.map some) := by
  have hh := close_path_through_none s.cover.path_valid s.path_long
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inl he))

theorem setup_residual_cycle (s : GenSetup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    CycleList s.factor.graph (c.map some) := by
  have hh := cycleList_plus_map (s.cover.cycles_valid c hc)
  exact cycleList_of_edges hh.1 hh.2.1.2.1
    (fun x y he => (s.factor_edges x y).mpr (Or.inr ⟨c, hc, he⟩))

theorem setup_cycle_disjoint (s : GenSetup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    Disjoint s.Q₀.toFinset c.toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp s.cover.partition).2.2
    x (List.mem_toFinset.mp hx) x (List.mem_flatten.mpr ⟨c, hc, List.mem_toFinset.mp hy⟩) rfl

theorem setup_forbids_spanning_two_cycles (s : GenSetup G) {c r : List V}
    (hc : c ∈ s.cover.cycles) (hr : PathList G r)
    (hm : ∀ x, x ∈ r ↔ x ∈ s.Q₀ ∨ x ∈ c) : False := by
  have hrl : 2 ≤ r.length := by
    have hsub : s.Q₀ ⊆ r := fun x hx => (hm x).mpr (Or.inl hx)
    have hle := s.cover.path_valid.2.1.length_le_of_subset hsub
    change s.Q₀.length ≤ r.length at hle
    have hl : 2 ≤ s.Q₀.length := s.path_long
    omega
  have hd : Disjoint (none :: s.Q₀.map some).toFinset (c.map some).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hcy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have hx' : y ∈ s.Q₀ := by simpa using hx
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr hx') (List.mem_toFinset.mpr hcy)
  obtain ⟨F', he⟩ := two_cycle_replace s.factor (setup_main_cycle s)
    (setup_residual_cycle s hc) hd (close_path_through_none hr hrl) (by
      intro x
      cases x with
      | none => simp
      | some x => simpa using hm x)
  have hmin := s.minimal F'
  omega

theorem setup_no_endpoint_outside (s : GenSetup G) {q : List V}
    (hq : Closure G s.Q₀ q) {v y : V} (hend : q.getLast? = some v)
    (he : G.Adj v y) : y ∈ s.W := by
  by_contra hy
  have hyC : y ∈ s.cover.cycles.flatten := by
    have hh := s.cover.spanning y
    exact (List.mem_append.mp hh).resolve_left (by simpa [GenSetup.W, GenSetup.Q₀] using hy)
  obtain ⟨c, hc, hyc⟩ := List.mem_flatten.mp hyC
  obtain ⟨r, hr, hhead, hperm⟩ := cycleList_path_from (s.cover.cycles_valid c hc) hyc
  have hqmem (x : V) : x ∈ q ↔ x ∈ s.Q₀ := by
    have hh := congrArg (fun S : Finset V => x ∈ S) (closure_vertices hq)
    simpa using hh
  have hd : Disjoint q.toFinset r.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (setup_cycle_disjoint s hc)
      (List.mem_toFinset.mpr ((hqmem x).mp (List.mem_toFinset.mp hx)))
      (List.mem_toFinset.mpr (hperm.mem_iff.mp (List.mem_toFinset.mp hy)))
  exact setup_forbids_spanning_two_cycles s hc
    (pathList_append (closure_pathList s.cover.path_valid hq) hr hd hend hhead he)
    (fun x => by simp only [List.mem_append, hqmem, hperm.mem_iff])

theorem endpoint_neighbors_mem (s : GenSetup G) {x : V} (hx : x ∈ s.P)
    {y : V} (he : G.Adj x y) : y ∈ s.W := by
  obtain ⟨q, hq, hend⟩ := endSet_ending hx
  exact setup_no_endpoint_outside s hq hend he

theorem interval_cover (s : GenSetup G) {x : V} (hx : x ∈ s.W \ s.P) :
    ∃ t ∈ s.intervals, x ∈ s.interval t := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
  obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk (hke ▸ hx)
  have hij := hr.1
  have hjle := hr.2.1
  refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · apply List.mem_iff_getElem.mpr
    refine ⟨k - i, by simp [GenSetup.interval]; omega, ?_⟩
    simpa [GenSetup.interval, Nat.add_sub_of_le hik] using hke

theorem boundary_mem_portals (s : GenSetup G) : boundary G s.P ⊆ s.Sall := by
  intro x hx
  obtain ⟨hxP, p, hp, hxp⟩ := (Finset.mem_filter.mp hx).2
  have hxW := endpoint_neighbors_mem s hp hxp.symm
  obtain ⟨t, ht, hxt⟩ := interval_cover s (Finset.mem_sdiff.mpr ⟨hxW, hxP⟩)
  have hxportal : x ∈ s.portals t := by
    by_contra hn
    exact interval_interior_no_contact s ht
      (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxt, hn⟩) hp hxp
  exact Finset.mem_biUnion.mpr ⟨t, ht, hxportal⟩

theorem residual_anticomplete_P (s : GenSetup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    Anticomplete G s.P c.toFinset := by
  have hd := setup_cycle_disjoint s hc
  refine ⟨hd.mono_left endSet_subset, ?_⟩
  intro x hx y hy he
  exact Finset.disjoint_left.mp hd (endpoint_neighbors_mem s hx he) hy

private def inMask (H : Finset V) (o : Option V) : Prop :=
  ∃ x, o = some x ∧ x ∈ H

private noncomputable def runEnds (H : Finset V) (q : List V) : Finset ℕ :=
  (Finset.range q.length).filter fun i => inMask H q[i]? ∧ ¬ inMask H q[i + 1]?

private theorem blocks_eq_runEnds (H : Finset V) (q : List V) :
    Setup.blocks H q = (runEnds H q).card := by
  unfold Setup.blocks
  apply Finset.card_bij (fun t _ => t.2 - 1)
  · intro t ht
    have hr : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have h₁ := hr.1; have h₂ := hr.2.1
    have hk : t.2 - 1 < q.length := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hk,
      ⟨q[t.2 - 1], List.getElem?_eq_getElem hk, hr.2.2.1 _ hk (by omega) (by omega)⟩, ?_⟩
    rintro ⟨x, hx, hxH⟩
    have heq : t.2 - 1 + 1 = t.2 := by omega
    rw [heq] at hx
    by_cases hj : t.2 < q.length
    · rw [List.getElem?_eq_getElem hj] at hx
      exact hr.2.2.2.2 hj (Option.some.inj hx ▸ hxH)
    · simp [List.getElem?_eq_none (by omega : q.length ≤ t.2)] at hx
  · intro t ht u hu he
    have ht' : Setup.IsRun q H t.1 t.2 := (Finset.mem_filter.mp ht).2
    have hu' : Setup.IsRun q H u.1 u.2 := (Finset.mem_filter.mp hu).2
    have h₁ := ht'.1; have h₂ := hu'.1
    have hj : t.2 = u.2 := by omega
    have hh := run_eq_of_overlap ht' hu' (n := t.2 - 1) (by omega) (by omega) (by omega) (by omega)
    exact Prod.ext hh.1 hh.2
  · intro k hk
    obtain ⟨hk, hmem, hnext⟩ := Finset.mem_filter.mp hk
    have hk : k < q.length := Finset.mem_range.mp hk
    obtain ⟨x, hx, hxH⟩ := hmem
    rw [List.getElem?_eq_getElem hk] at hx
    have hkH : q[k] ∈ H := Option.some.inj hx ▸ hxH
    obtain ⟨i, j, hr, hik, hkj⟩ := exists_run_index hk hkH
    have hj : j = k + 1 := by
      by_contra hn
      have hbound : k + 1 < q.length := by have := hr.2.1; omega
      exact hnext ⟨q[k + 1], List.getElem?_eq_getElem hbound, hr.2.2.1 _ hbound (by omega) (by omega)⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨?_, hr⟩, by dsimp; omega⟩
    have h₁ := hr.1; have h₂ := hr.2.1
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private noncomputable def endCount (H : Finset V) (q : List V) : ℕ :=
  ∑ i ∈ Finset.range q.length, if inMask H q[i]? ∧ ¬ inMask H q[i + 1]? then 1 else 0

private theorem blocks_eq_endCount (H : Finset V) (q : List V) :
    Setup.blocks H q = endCount H q := by
  rw [blocks_eq_runEnds]; simp only [runEnds, endCount, Finset.card_filter]

omit [Fintype V] [DecidableEq V] in
private theorem endCount_nil (H : Finset V) : endCount H [] = 0 := by simp [endCount]

omit [Fintype V] in
private theorem endCount_cons (H : Finset V) (a : V) (q : List V) :
    endCount H (a :: q) = endCount H q + if a ∈ H ∧ ¬ inMask H q.head? then 1 else 0 := by
  simp only [endCount, List.length_cons, Finset.sum_range_succ',
    List.getElem?_cons_succ, ← List.head?_eq_getElem?]
  have hs : inMask H (some a) ↔ a ∈ H := by simp [inMask]
  simp only [List.head?_cons, hs, Nat.add_comm]

omit [Fintype V] in
private theorem endCount_append (H : Finset V) (a b : List V) :
    endCount H (a ++ b) + (if inMask H a.getLast? ∧ inMask H b.head? then 1 else 0) =
      endCount H a + endCount H b := by
  induction a with
  | nil => simp [endCount_nil, inMask]
  | cons x a ih =>
    cases a with
    | nil =>
      simp only [List.singleton_append, endCount_cons, endCount_nil,
        List.getLast?_singleton, List.head?_nil]
      have hs : inMask H (some x) ↔ x ∈ H := by simp [inMask]
      have hn : ¬ inMask H none := by simp [inMask]
      simp only [hs, hn, not_false_eq_true, and_true, zero_add]
      by_cases hx : x ∈ H <;> by_cases hb : inMask H b.head? <;> simp_all <;> omega
    | cons y a =>
      rw [List.cons_append, endCount_cons, endCount_cons]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons] at ih ⊢
      simp_all [inMask]
      omega

private theorem blocks_append (H : Finset V) (a b : List V) :
    Setup.blocks H (a ++ b) + (if inMask H a.getLast? ∧ inMask H b.head? then 1 else 0) =
      Setup.blocks H a + Setup.blocks H b := by
  simpa only [blocks_eq_endCount] using endCount_append H a b

omit [Fintype V] in
private theorem endCount_complement (W H : Finset V) (q : List V) (hq : ∀ x ∈ q, x ∈ W) :
    endCount H q + (if inMask (W \ H) q.head? then 1 else 0) =
      endCount (W \ H) q + (if inMask H q.getLast? then 1 else 0) := by
  induction q with
  | nil => simp [endCount_nil, inMask]
  | cons a q ih =>
    have ha : a ∈ W := hq a (by simp)
    have ih := ih (fun x hx => hq x (List.mem_cons_of_mem a hx))
    cases q with
    | nil =>
      by_cases haH : a ∈ H <;> simp [endCount_cons, endCount_nil, inMask, ha, haH]
    | cons b q =>
      have hb : b ∈ W := hq b (by simp)
      rw [endCount_cons H a, endCount_cons (W \ H) a]
      simp only [List.head?_cons, List.getLast?_cons_cons] at ih ⊢
      simp only [inMask, Option.some.injEq, exists_eq_left', Finset.mem_sdiff, ha, hb,
        true_and] at ih ⊢
      by_cases haH : a ∈ H <;> by_cases hbH : b ∈ H <;> (simp_all; try omega)

theorem nonsuffix_block_nonadjacent (s : GenSetup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) {v : V} (hv : v ∈ H)
    (hend : q.getLast? = some v) {i j : ℕ} (hr : Setup.IsRun q H i j)
    (hj : j < q.length) (hj' : j - 1 < q.length) : ¬ G.Adj q[j - 1] v := by
  intro he
  have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hij := hr.1
  have hendP : v ∈ s.P := hc.1 hv
  have hlast : q[q.length - 1] = v := by
    simpa only [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega),
      Option.some.injEq] using hend
  have hlegal : (j - 1) + 2 < q.length := by
    by_contra hn
    have heq : j = q.length - 1 := by omega
    have heq' : q[j] = v := by simpa only [heq] using hlast
    exact hr.2.2.2.2 hj (heq' ▸ hv)
  have hsucc : q[j] ∈ s.P := by
    have hh := rotation_successor_mem hq hlegal (by simpa only [hlast] using he)
    have heq : j - 1 + 1 = j := by omega
    change q[j] ∈ endSet G s.Q₀
    simpa only [heq] using hh
  have hx : q[j - 1] ∈ H := hr.2.2.1 _ hj' (by omega) (by omega)
  have hedge := List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hq).2.2
    (j - 1) (by omega)
  have heq : j - 1 + 1 = j := by omega
  have hadj : G.Adj q[j - 1] q[j] := by simpa only [heq] using hedge
  exact hr.2.2.2.2 hj (hc.2.2 _ hx _ hsucc hadj)

theorem blocks_rotation (s : GenSetup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) (i : ℕ) (hi : i + 2 < q.length)
    (he : G.Adj q[i] q[q.length - 1]) :
    Setup.blocks H (rotate q i) = Setup.blocks H q := by
  have hc : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hs : q[i + 1] ∈ s.P := rotation_successor_mem hq hi he
  have hv : q[q.length - 1] ∈ s.P := closure_endpoint_mem hq
    (Or.inr (by simp [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show q.length - 1 < q.length by omega)]))
  have ha := blocks_append H (q.take (i + 1)) (q.drop (i + 1))
  have hb := blocks_append H (q.take (i + 1)) (q.drop (i + 1)).reverse
  have hpivot : (q.take (i + 1)).getLast? = some q[i] := by
    simp [List.getLast?_take, List.getElem?_eq_getElem (show i < q.length by omega)]
  have hsucc : (q.drop (i + 1)).head? = some q[i + 1] := by
    simp [List.getElem?_eq_getElem (show i + 1 < q.length by omega)]
  have hlast : (q.drop (i + 1)).reverse.head? = some q[q.length - 1] := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rw [List.take_append_drop, hpivot, hsucc] at ha
  rw [blocks_reverse, hpivot, hlast] at hb
  have hsame : (inMask H (some q[i]) ∧ inMask H (some q[i + 1])) ↔
      (inMask H (some q[i]) ∧ inMask H (some q[q.length - 1])) := by
    simp only [inMask, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨hp, _⟩; exact ⟨hp, hc.2.2 _ hp _ hv he⟩
    · rintro ⟨hp, _⟩
      have hedge := List.isChain_iff_getElem.mp (closure_pathList s.cover.path_valid hq).2.2
        i (by omega)
      exact ⟨hp, hc.2.2 _ hp _ hs hedge⟩
  simp only [hsame] at ha
  change Setup.blocks H (q.take (i + 1) ++ (q.drop (i + 1)).reverse) = _
  omega

theorem blocks_invariant (s : GenSetup G) {H : Finset V} (hH : H ∈ s.Hs)
    {q : List V} (hq : Closure G s.Q₀ q) : Setup.blocks H q = s.b H := by
  induction hq with
  | base => rfl
  | @step q r hq hm ih =>
    cases hm with
    | reverse => simpa only [blocks_reverse] using ih
    | rotation i hi he => exact (blocks_rotation s hH hq i hi he).trans ih

theorem interval_block_count (s : GenSetup G) :
    s.intervals.card + 1 = ∑ H ∈ s.Hs, s.b H := by
  have h := endCount_complement s.W s.P s.Q₀ (fun x hx => List.mem_toFinset.mpr hx)
  have hn := s.cover.path_valid.1
  let a := s.Q₀.head hn
  have ha : s.Q₀.head? = some a := List.head?_eq_some_head hn
  have hlast : inMask s.P s.Q₀.getLast? :=
    ⟨s.Q₀.getLast hn, List.getLast?_eq_some_getLast hn,
      closure_endpoint_mem Closure.base (Or.inr (List.getLast?_eq_some_getLast hn))⟩
  have hnot : ¬ inMask (s.W \ s.P) s.Q₀.head? := by
    rintro ⟨b, hb, hbW⟩
    have heq := Option.some.inj (ha.symm.trans hb)
    exact (Finset.mem_sdiff.mp hbW).2 (heq ▸ (closure_endpoint_mem Closure.base (Or.inl ha)))
  simp only [hnot, hlast, if_false, if_true, Nat.add_zero] at h
  have hc := blocks_components s.P (q := s.Q₀) s.cover.path_valid.2.2
  change _ = ∑ H ∈ components G s.P, Setup.blocks H s.Q₀
  rw [hc]
  change Setup.blocks (s.W \ s.P) s.Q₀ + 1 = _
  simpa only [blocks_eq_endCount] using h.symm

theorem clique_one_block (s : GenSetup G) (H : Finset V) (hH : H ∈ s.Hs)
    (hc : Clique G H) : s.b H = 1 := by
  have hpos := component_block_pos s hH
  by_contra hn
  have hb : 2 ≤ s.b H := by omega
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨v, hv⟩ := CoverProof.component_nonempty hH
  obtain ⟨q, hq, hend⟩ := endSet_ending (hcomp.1 hv)
  have hbq : 2 ≤ Setup.blocks H q := by rw [blocks_invariant s hH hq]; exact hb
  obtain ⟨i, j, hr, hj⟩ := exists_nonsuffix_run hbq
  have hij := hr.1
  have hidx : j - 1 < q.length := by omega
  have hx : q[j - 1] ∈ H := hr.2.2.1 _ hidx (by omega) (by omega)
  have hne : q[j - 1] ≠ v := by
    intro heq
    have hl : q[q.length - 1] = v := by
      simpa only [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show q.length - 1 < q.length by omega), Option.some.injEq] using hend
    have he := (List.Nodup.getElem_inj_iff (closure_pathList s.cover.path_valid hq).2.1).mp
      (heq.trans hl.symm)
    omega
  exact nonsuffix_block_nonadjacent s hH hq hv hend hr hj hidx (hc _ hx _ hv hne)

end
end ThmA

end

-- module ThmA.K2P3Free
section

open SimpleGraph K3
namespace ThmA
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
open scoped Classical

omit [Fintype V] [DecidableEq V] in
lemma treeOn_singleton (G : SimpleGraph V) (x : V) : TreeOn G {x} := by
  unfold TreeOn
  have : Nonempty ↥(({x} : Finset V) : Set V) := ⟨⟨x, by simp⟩⟩
  have : Subsingleton ↥(({x} : Finset V) : Set V) := ⟨fun a b => by
    apply Subtype.ext
    have ha : a.val = x := by simpa using a.property
    have hb : b.val = x := by simpa using b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
lemma treeOn_add_leaves {G : SimpleGraph V} {T L : Finset V} (hT : TreeOn G T)
    (hdisj : Disjoint T L) (hind : Independent G L)
    (f : V → V)
    (hf : ∀ z ∈ L, f z ∈ T ∧ G.Adj z (f z) ∧ ∀ b ∈ T, G.Adj z b → b = f z) :
    TreeOn G (T ∪ L) := by
  induction L using Finset.induction_on with
  | empty => simpa using hT
  | @insert z L' hz ih =>
    have hdisj' : Disjoint T L' := hdisj.mono_right (Finset.subset_insert z L')
    have hind' : Independent G L' := fun a ha b hb =>
      hind a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have hf' : ∀ w ∈ L', f w ∈ T ∧ G.Adj w (f w) ∧ ∀ b ∈ T, G.Adj w b → b = f w :=
      fun w hw => hf w (Finset.mem_insert_of_mem hw)
    have hTL' : TreeOn G (T ∪ L') := ih hdisj' hind' hf'
    have hfz := hf z (Finset.mem_insert_self z L')
    have hz_not : z ∉ T ∪ L' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.disjoint_left.mp hdisj h1 (Finset.mem_insert_self z L')
      · exact hz h2
    have huniq : ∀ ⦃b : V⦄, b ∈ T ∪ L' → G.Adj z b → b = f z := by
      intro b hb hzb
      rcases Finset.mem_union.mp hb with hbT | hbL'
      · exact hfz.2.2 b hbT hzb
      · exact (hind z (Finset.mem_insert_self z L') b (Finset.mem_insert_of_mem hbL') hzb).elim
    have hEq : T ∪ insert z L' = insert z (T ∪ L') := by
      ext x; simp
    rw [hEq]
    exact hTL'.induce_insert_of_unique_adj hz_not (Finset.mem_union_left L' hfz.1) hfz.2.1 huniq

omit [Fintype V] in
lemma nonclique_has_induced_P3 {G : SimpleGraph V} {H : Finset V}
    (hc : ConnectedOn G H) (hnc : ¬ Clique G H) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj y z ∧ ¬ G.Adj x z := by
  have hex : ∃ u ∈ H, ∃ v ∈ H, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hn
    apply hnc
    intro u hu v hv huv
    by_contra hadj
    exact hn ⟨u, hu, v, hv, huv, hadj⟩
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := hex
  let GH := G.induce (H : Set V)
  obtain ⟨p, hpath, hpdist⟩ := hc.exists_path_of_dist ⟨u, hu⟩ ⟨v, hv⟩
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt
    have hle : p.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have : (⟨u, hu⟩ : ↥(H : Set V)) = ⟨v, hv⟩ := p.eq_of_length_eq_zero h0
      exact huv (congrArg Subtype.val this)
    · have : GH.Adj ⟨u, hu⟩ ⟨v, hv⟩ := p.adj_of_length_eq_one h1
      exact hnuv this
  let x : ↥(H : Set V) := p.getVert 0
  let y : ↥(H : Set V) := p.getVert 1
  let z : ↥(H : Set V) := p.getVert 2
  have hxy : GH.Adj x y := p.adj_getVert_succ (by omega)
  have hyz : GH.Adj y z := p.adj_getVert_succ (by omega)
  have hx0 : x = ⟨u, hu⟩ := p.getVert_zero
  have hxz_nadj : ¬ GH.Adj x z := by
    intro hxz
    have hxz' : GH.Adj ⟨u, hu⟩ (p.getVert 2) := by simpa only [x, z, hx0] using hxz
    let q : GH.Walk ⟨u, hu⟩ ⟨v, hv⟩ := (p.drop 2).cons hxz'
    have hdle : GH.dist ⟨u, hu⟩ ⟨v, hv⟩ ≤ q.length := GH.dist_le q
    rw [← hpdist] at hdle
    simp only [q, Walk.length_cons, Walk.drop_length] at hdle
    omega
  have hne_xy : x.val ≠ y.val := G.ne_of_adj hxy
  have hne_yz : y.val ≠ z.val := G.ne_of_adj hyz
  have hne_xz : x.val ≠ z.val := by
    intro heq
    have h0 : 0 < p.support.length := by rw [p.length_support]; omega
    have h2 : 2 < p.support.length := by rw [p.length_support]; omega
    have hx' : p.support[0] = x := p.support_getElem_eq_getVert h0
    have hz' : p.support[2] = z := p.support_getElem_eq_getVert h2
    have hsub : x = z := Subtype.ext heq
    have := (List.Nodup.getElem_inj_iff hpath.support_nodup).mp (hx'.trans (hsub.trans hz'.symm))
    omega
  exact ⟨x.val, x.property, y.val, y.property, z.val, z.property,
    hne_xy, hne_xz, hne_yz, hxy, hyz, hxz_nadj⟩

section InSetup
variable {G : SimpleGraph V}

lemma residual_cycle_exists (s : GenSetup G) : ∃ c ∈ s.cover.cycles, True := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil s.cover.cycles s.residual
  exact ⟨c, hc, trivial⟩

lemma residual_edge (s : GenSetup G) {c : List V} (hc : c ∈ s.cover.cycles) :
    ∃ d₁ ∈ c.toFinset, ∃ d₂ ∈ c.toFinset, d₁ ≠ d₂ ∧ G.Adj d₁ d₂ := by
  have hcv := s.cover.cycles_valid c hc
  have hlen := hcv.1
  have h0 : 0 < c.length := by omega
  have h1 : 1 < c.length := by omega
  have hadj : G.Adj (c)[0] (c)[1] := List.isChain_iff_getElem.mp hcv.2.1.2.2 0 (by omega)
  exact ⟨(c)[0], List.mem_toFinset.mpr (List.getElem_mem h0),
    (c)[1], List.mem_toFinset.mpr (List.getElem_mem h1), hadj.ne, hadj⟩

lemma distinct_components_anticomplete (s : GenSetup G) {H₁ H₂ : Finset V}
    (h1 : H₁ ∈ s.Hs) (h2 : H₂ ∈ s.Hs) (hne : H₁ ≠ H₂) :
    Anticomplete G H₁ H₂ := by
  have hd := (CoverProof.components_partition G s.P).2 h1 h2 hne
  refine ⟨hd, ?_⟩
  intro x hx y hy hxy
  have hc1 : IsComponent G s.P H₁ := (Finset.mem_filter.mp h1).2
  have hc2 : IsComponent G s.P H₂ := (Finset.mem_filter.mp h2).2
  have hy1 : y ∈ H₁ := hc1.2.2 x hx y (hc2.1 hy) hxy
  exact Finset.disjoint_left.mp hd hy1 hy

lemma portal_mem_W_sdiff_P (s : GenSetup G) {x : V} (hx : x ∈ s.Sall) : x ∈ s.W \ s.P := by
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
  exact interval_mem s ht (portal_mem_interval s hxt)

lemma all_components_clique (s : GenSetup G) (hfree : K2P3Free G) (H : Finset V) (hH : H ∈ s.Hs) :
    Clique G H := by
  by_contra hnc
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  obtain ⟨x, hx, y, hy, z, hz, hxy_ne, hxz_ne, hyz_ne, hxy, hyz, hxz⟩ :=
    nonclique_has_induced_P3 hcomp.2.1 hnc
  obtain ⟨c, hc, _⟩ := residual_cycle_exists s
  obtain ⟨a, ha, b, hb, hab_ne, hab⟩ := residual_edge s hc
  have hanti := residual_anticomplete_P s hc
  have hxP := hcomp.1 hx; have hyP := hcomp.1 hy; have hzP := hcomp.1 hz
  have hne_ax : a ≠ x := fun h => Finset.disjoint_left.mp hanti.1 hxP (h ▸ ha)
  have hne_ay : a ≠ y := fun h => Finset.disjoint_left.mp hanti.1 hyP (h ▸ ha)
  have hne_az : a ≠ z := fun h => Finset.disjoint_left.mp hanti.1 hzP (h ▸ ha)
  have hne_bx : b ≠ x := fun h => Finset.disjoint_left.mp hanti.1 hxP (h ▸ hb)
  have hne_by : b ≠ y := fun h => Finset.disjoint_left.mp hanti.1 hyP (h ▸ hb)
  have hne_bz : b ≠ z := fun h => Finset.disjoint_left.mp hanti.1 hzP (h ▸ hb)
  exact hfree a b x y z hab_ne hne_ax hne_ay hne_az hne_bx hne_by hne_bz
    hxy_ne hxz_ne hyz_ne hab hxy hyz hxz
    (fun h => hanti.2 x hxP a ha h.symm)
    (fun h => hanti.2 y hyP a ha h.symm)
    (fun h => hanti.2 z hzP a ha h.symm)
    (fun h => hanti.2 x hxP b hb h.symm)
    (fun h => hanti.2 y hyP b hb h.symm)
    (fun h => hanti.2 z hzP b hb h.symm)

lemma intervals_card_add_one (s : GenSetup G) (hfree : K2P3Free G) :
    s.intervals.card + 1 = s.Hs.card := by
  rw [interval_block_count s]
  calc ∑ H ∈ s.Hs, s.b H = ∑ H ∈ s.Hs, 1 :=
        Finset.sum_congr rfl (fun H hH => clique_one_block s H hH (all_components_clique s hfree H hH))
    _ = s.Hs.card := by simp

lemma high_support_hits_residual (s : GenSetup G) (hfree : K2P3Free G) {x : V} (hx : x ∈ s.Sall)
    (h2 : 2 ≤ (s.support x).card) {c : List V} (hc : c ∈ s.cover.cycles) :
    ∃ d ∈ c.toFinset, G.Adj x d := by
  obtain ⟨H₁, hH₁, H₂, hH₂, hne⟩ := Finset.one_lt_card.mp (show 1 < (s.support x).card by omega)
  have h1 := Finset.mem_filter.mp hH₁
  have h2' := Finset.mem_filter.mp hH₂
  obtain ⟨y₁, hy₁⟩ := h1.2
  obtain ⟨y₂, hy₂⟩ := h2'.2
  have hy₁' := Finset.mem_filter.mp hy₁
  have hy₂' := Finset.mem_filter.mp hy₂
  have hantiH := distinct_components_anticomplete s h1.1 h2'.1 hne
  have hy₁P : y₁ ∈ s.P := (Finset.mem_filter.mp h1.1).2.1 hy₁'.1
  have hy₂P : y₂ ∈ s.P := (Finset.mem_filter.mp h2'.1).2.1 hy₂'.1
  have hxWP := portal_mem_W_sdiff_P s hx
  have hxW : x ∈ s.W := (Finset.mem_sdiff.mp hxWP).1
  have hxP : x ∉ s.P := (Finset.mem_sdiff.mp hxWP).2
  obtain ⟨a, ha, b, hb, hab_ne, hab⟩ := residual_edge s hc
  have hdisjW := setup_cycle_disjoint s hc
  have hantiP := residual_anticomplete_P s hc
  by_contra hno
  push Not at hno
  have hna : ¬ G.Adj a x := fun h => hno a ha h.symm
  have hnb : ¬ G.Adj b x := fun h => hno b hb h.symm
  have hne_ax : a ≠ x := fun h => Finset.disjoint_left.mp hdisjW hxW (h ▸ ha)
  have hne_bx : b ≠ x := fun h => Finset.disjoint_left.mp hdisjW hxW (h ▸ hb)
  have hne_ay₁ : a ≠ y₁ := fun h => Finset.disjoint_left.mp hantiP.1 hy₁P (h ▸ ha)
  have hne_ay₂ : a ≠ y₂ := fun h => Finset.disjoint_left.mp hantiP.1 hy₂P (h ▸ ha)
  have hne_by₁ : b ≠ y₁ := fun h => Finset.disjoint_left.mp hantiP.1 hy₁P (h ▸ hb)
  have hne_by₂ : b ≠ y₂ := fun h => Finset.disjoint_left.mp hantiP.1 hy₂P (h ▸ hb)
  have hne_y₁y₂ : y₁ ≠ y₂ := fun h => Finset.disjoint_left.mp hantiH.1 hy₁'.1 (h ▸ hy₂'.1)
  have hne_y₁x : y₁ ≠ x := fun h => hxP (h ▸ hy₁P)
  have hne_xy₂ : x ≠ y₂ := fun h => hxP (h.symm ▸ hy₂P)
  exact hfree a b y₁ x y₂ hab_ne hne_ay₁ hne_ax hne_ay₂ hne_by₁ hne_bx hne_by₂
    hne_y₁x hne_y₁y₂ hne_xy₂ hab hy₁'.2.symm hy₂'.2 (hantiH.2 y₁ hy₁'.1 y₂ hy₂'.1)
    (fun h => hantiP.2 y₁ hy₁P a ha h.symm) hna (fun h => hantiP.2 y₂ hy₂P a ha h.symm)
    (fun h => hantiP.2 y₁ hy₁P b hb h.symm) hnb (fun h => hantiP.2 y₂ hy₂P b hb h.symm)

lemma claim1_multi_subset (s : GenSetup G) (hfree : K2P3Free G) {x : V} (hx : x ∈ s.Sall)
    (h2 : 2 ≤ (s.support x).card) {H : Finset V} (hH : H ∈ s.Hs) (hcard : 2 ≤ H.card) :
    H ∈ s.support x := by
  by_contra hnot
  obtain ⟨H₁, hH₁, H₂, hH₂, hne⟩ := Finset.one_lt_card.mp (show 1 < (s.support x).card by omega)
  have h1 := Finset.mem_filter.mp hH₁
  have h2' := Finset.mem_filter.mp hH₂
  obtain ⟨y₁, hy₁⟩ := h1.2
  obtain ⟨y₂, hy₂⟩ := h2'.2
  have hy₁' := Finset.mem_filter.mp hy₁
  have hy₂' := Finset.mem_filter.mp hy₂
  have hH_ne1 : H ≠ H₁ := fun h => hnot (h ▸ hH₁)
  have hH_ne2 : H ≠ H₂ := fun h => hnot (h ▸ hH₂)
  have hanti12 := distinct_components_anticomplete s h1.1 h2'.1 hne
  have hantiH1 := distinct_components_anticomplete s hH h1.1 hH_ne1
  have hantiH2 := distinct_components_anticomplete s hH h2'.1 hH_ne2
  obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
  have hab : G.Adj a b := all_components_clique s hfree H hH a ha b hb hab_ne
  have hno_xH : ∀ v ∈ H, ¬ G.Adj x v := by
    intro v hv hxv
    exact hnot (Finset.mem_filter.mpr ⟨hH, ⟨v, Finset.mem_filter.mpr ⟨hv, hxv⟩⟩⟩)
  have hxP : x ∉ s.P := (Finset.mem_sdiff.mp (portal_mem_W_sdiff_P s hx)).2
  have haP : a ∈ s.P := (Finset.mem_filter.mp hH).2.1 ha
  have hbP : b ∈ s.P := (Finset.mem_filter.mp hH).2.1 hb
  have hy₁P : y₁ ∈ s.P := (Finset.mem_filter.mp h1.1).2.1 hy₁'.1
  have hy₂P : y₂ ∈ s.P := (Finset.mem_filter.mp h2'.1).2.1 hy₂'.1
  exact hfree a b y₁ x y₂ hab_ne
    (fun h => Finset.disjoint_left.mp hantiH1.1 ha (h ▸ hy₁'.1))
    (fun h => hxP (h ▸ haP))
    (fun h => Finset.disjoint_left.mp hantiH2.1 ha (h ▸ hy₂'.1))
    (fun h => Finset.disjoint_left.mp hantiH1.1 hb (h ▸ hy₁'.1))
    (fun h => hxP (h ▸ hbP))
    (fun h => Finset.disjoint_left.mp hantiH2.1 hb (h ▸ hy₂'.1))
    (fun h => hxP (h ▸ hy₁P))
    (fun h => Finset.disjoint_left.mp hanti12.1 hy₁'.1 (h ▸ hy₂'.1))
    (fun h => hxP (h.symm ▸ hy₂P))
    hab hy₁'.2.symm hy₂'.2 (hanti12.2 y₁ hy₁'.1 y₂ hy₂'.1)
    (hantiH1.2 a ha y₁ hy₁'.1) (fun h => hno_xH a ha h.symm) (hantiH2.2 a ha y₂ hy₂'.1)
    (hantiH1.2 b hb y₁ hy₁'.1) (fun h => hno_xH b hb h.symm) (hantiH2.2 b hb y₂ hy₂'.1)

lemma support_card_le_kappa (s : GenSetup G) (hfree : K2P3Free G) {x : V} (hx : x ∈ s.Sall) :
    (s.support x).card ≤ vertexConnectivity G := by
  by_cases h2 : 2 ≤ (s.support x).card
  · obtain ⟨c, hc, _⟩ := residual_cycle_exists s
    obtain ⟨d, hd, hxd⟩ := high_support_hits_residual s hfree hx h2 hc
    have hpick : ∀ H : Finset V, H ∈ s.support x → ∃ y, y ∈ H ∧ G.Adj x y := by
      intro H hH
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hH).2
      exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    let pick : Finset V → V := fun H =>
      if h : H ∈ s.support x then Classical.choose (hpick H h) else x
    have hpick_mem : ∀ H (hH : H ∈ s.support x), pick H ∈ H ∧ G.Adj x (pick H) := by
      intro H hH; simp only [pick, dif_pos hH]; exact Classical.choose_spec (hpick H hH)
    let L₀ : Finset V := (s.support x).image pick
    have hinj : Set.InjOn pick (s.support x : Set (Finset V)) := by
      intro H₁ h₁ H₂ h₂ heq
      by_contra hne
      have hd12 := (distinct_components_anticomplete s (Finset.mem_filter.mp h₁).1
        (Finset.mem_filter.mp h₂).1 hne).1
      exact Finset.disjoint_left.mp hd12 (hpick_mem H₁ h₁).1 (heq ▸ (hpick_mem H₂ h₂).1)
    have hL₀_card : L₀.card = (s.support x).card := Finset.card_image_of_injOn hinj
    have hL₀_P : ∀ v ∈ L₀, v ∈ s.P := by
      intro v hv
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.1 (hpick_mem H hH).1
    have hantiP := residual_anticomplete_P s hc
    have hd_notL₀ : d ∉ L₀ := fun hdL => Finset.disjoint_left.mp hantiP.1 (hL₀_P d hdL) hd
    let L : Finset V := insert d L₀
    have hxP : x ∉ s.P := (Finset.mem_sdiff.mp (portal_mem_W_sdiff_P s hx)).2
    have hxW : x ∈ s.W := (Finset.mem_sdiff.mp (portal_mem_W_sdiff_P s hx)).1
    have hdisjW := setup_cycle_disjoint s hc
    have hdisj : Disjoint ({x} : Finset V) L := by
      apply Finset.disjoint_singleton_left.mpr
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hL₀
      · exact Finset.disjoint_left.mp hdisjW hxW hd
      · exact hxP (hL₀_P x hL₀)
    have hind : Independent G L := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu₀ <;> rcases Finset.mem_insert.mp hv with rfl | hv₀
      · exact G.irrefl huv
      · exact hantiP.2 v (hL₀_P v hv₀) u hd huv.symm
      · exact hantiP.2 u (hL₀_P u hu₀) v hd huv
      · obtain ⟨H₁, h₁, rfl⟩ := Finset.mem_image.mp hu₀
        obtain ⟨H₂, h₂, rfl⟩ := Finset.mem_image.mp hv₀
        by_cases h12 : H₁ = H₂
        · subst h12; exact G.irrefl huv
        · exact (distinct_components_anticomplete s (Finset.mem_filter.mp h₁).1
            (Finset.mem_filter.mp h₂).1 h12).2 _ (hpick_mem H₁ h₁).1 _ (hpick_mem H₂ h₂).1 huv
    have htree : TreeOn G ({x} ∪ L) := by
      apply treeOn_add_leaves (treeOn_singleton G x) hdisj hind (fun _ => x)
      intro z hz
      refine ⟨Finset.mem_singleton_self x, ?_, fun b hb _ => Finset.mem_singleton.mp hb⟩
      rcases Finset.mem_insert.mp hz with rfl | hz₀
      · exact hxd.symm
      · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hz₀
        exact (hpick_mem H hH).2.symm
    have hle := card_le_largestInducedTreeSize htree
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      Finset.card_insert_of_notMem hd_notL₀, hL₀_card] at hle
    have ht := s.bad.2.2.1
    omega
  · have hk := s.bad.2.1; omega

lemma spider_bound_of_disjoint_masks (s : GenSetup G) (hfree : K2P3Free G) {w u : V}
    (hwS : w ∈ s.Sall) (hdisj_mask : Disjoint (mask G s.P w) (mask G s.P u))
    (hw2 : 2 ≤ (s.support w).card) :
    ((s.support w) \ (s.support u)).card + 2 * ((s.support w) ∩ (s.support u)).card ≤
      vertexConnectivity G := by
  obtain ⟨c, hc, _⟩ := residual_cycle_exists s
  obtain ⟨d, hd, hwd⟩ := high_support_hits_residual s hfree hwS hw2 hc
  have hpick_w : ∀ H : Finset V, H ∈ s.support w → ∃ y, y ∈ H ∧ G.Adj w y := by
    intro H hH; obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hH).2
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  have hpick_u : ∀ H : Finset V, H ∈ s.support u → ∃ y, y ∈ H ∧ G.Adj u y := by
    intro H hH; obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hH).2
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  let pw : Finset V → V := fun H => if h : H ∈ s.support w then Classical.choose (hpick_w H h) else w
  let pu : Finset V → V := fun H => if h : H ∈ s.support u then Classical.choose (hpick_u H h) else u
  have hpw : ∀ H (hH : H ∈ s.support w), pw H ∈ H ∧ G.Adj w (pw H) := by
    intro H hH; simp only [pw, dif_pos hH]; exact Classical.choose_spec (hpick_w H hH)
  have hpu : ∀ H (hH : H ∈ s.support u), pu H ∈ H ∧ G.Adj u (pu H) := by
    intro H hH; simp only [pu, dif_pos hH]; exact Classical.choose_spec (hpick_u H hH)
  let Sw := s.support w
  let C := Sw ∩ s.support u
  let L₁₀ : Finset V := Sw.image pw
  have hinj1 : Set.InjOn pw (Sw : Set (Finset V)) := by
    intro H₁ h₁ H₂ h₂ heq; by_contra hne
    exact Finset.disjoint_left.mp (distinct_components_anticomplete s
      (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne).1
      (hpw H₁ h₁).1 (heq ▸ (hpw H₂ h₂).1)
  have hL₁₀_card : L₁₀.card = Sw.card := Finset.card_image_of_injOn hinj1
  have hL₁₀_P : ∀ v ∈ L₁₀, v ∈ s.P := by
    intro v hv; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2.1 (hpw H hH).1
  have hantiP := residual_anticomplete_P s hc
  have hd_notL₁₀ : d ∉ L₁₀ := fun h => Finset.disjoint_left.mp hantiP.1 (hL₁₀_P d h) hd
  let L₁ : Finset V := insert d L₁₀
  have hwP : w ∉ s.P := (Finset.mem_sdiff.mp (portal_mem_W_sdiff_P s hwS)).2
  have hwW : w ∈ s.W := (Finset.mem_sdiff.mp (portal_mem_W_sdiff_P s hwS)).1
  have hdisjW := setup_cycle_disjoint s hc
  have hdisj1 : Disjoint ({w} : Finset V) L₁ := by
    apply Finset.disjoint_singleton_left.mpr
    intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | h0
    · exact Finset.disjoint_left.mp hdisjW hwW hd
    · exact hwP (hL₁₀_P w h0)
  have hind1 : Independent G L₁ := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx₀ <;> rcases Finset.mem_insert.mp hy with rfl | hy₀
    · exact G.irrefl hxy
    · exact hantiP.2 y (hL₁₀_P y hy₀) x hd hxy.symm
    · exact hantiP.2 x (hL₁₀_P x hx₀) y hd hxy
    · obtain ⟨H₁, h₁, rfl⟩ := Finset.mem_image.mp hx₀
      obtain ⟨H₂, h₂, rfl⟩ := Finset.mem_image.mp hy₀
      by_cases h12 : H₁ = H₂
      · subst h12; exact G.irrefl hxy
      · exact (distinct_components_anticomplete s (Finset.mem_filter.mp h₁).1
          (Finset.mem_filter.mp h₂).1 h12).2 _ (hpw H₁ h₁).1 _ (hpw H₂ h₂).1 hxy
  have hT₁ : TreeOn G ({w} ∪ L₁) := by
    apply treeOn_add_leaves (treeOn_singleton G w) hdisj1 hind1 (fun _ => w)
    intro z hz
    refine ⟨Finset.mem_singleton_self w, ?_, fun b hb _ => Finset.mem_singleton.mp hb⟩
    rcases Finset.mem_insert.mp hz with rfl | hz₀
    · exact hwd.symm
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hz₀
      exact (hpw H hH).2.symm

  let L₂ : Finset V := C.image pu
  have hinj2 : Set.InjOn pu (C : Set (Finset V)) := by
    intro H₁ h₁ H₂ h₂ heq; by_contra hne
    have h₁u := (Finset.mem_inter.mp h₁).2; have h₂u := (Finset.mem_inter.mp h₂).2
    exact Finset.disjoint_left.mp (distinct_components_anticomplete s
      (Finset.mem_filter.mp h₁u).1 (Finset.mem_filter.mp h₂u).1 hne).1
      (hpu H₁ h₁u).1 (heq ▸ (hpu H₂ h₂u).1)
  have hL₂_card : L₂.card = C.card := Finset.card_image_of_injOn hinj2
  have hpu_not_adj_w : ∀ H (hH : H ∈ C), ¬ G.Adj w (pu H) := by
    intro H hH hwa
    have hHu := (Finset.mem_inter.mp hH).2
    have hpuP : pu H ∈ s.P := (Finset.mem_filter.mp (Finset.mem_filter.mp hHu).1).2.1 (hpu H hHu).1
    exact Finset.disjoint_left.mp hdisj_mask
      (Finset.mem_filter.mpr ⟨hpuP, hwa⟩) (Finset.mem_filter.mpr ⟨hpuP, (hpu H hHu).2⟩)
  have hdisj2 : Disjoint ({w} ∪ L₁) L₂ := by
    apply Finset.disjoint_left.mpr
    intro v hv1 hv2
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hv2
    have hHu := (Finset.mem_inter.mp hH).2
    have hpuP : pu H ∈ s.P := (Finset.mem_filter.mp (Finset.mem_filter.mp hHu).1).2.1 (hpu H hHu).1
    rcases Finset.mem_union.mp hv1 with hwv | hvL₁
    · exact hwP (Finset.mem_singleton.mp hwv ▸ hpuP)
    · rcases Finset.mem_insert.mp hvL₁ with rfl | hvL₁₀
      · exact Finset.disjoint_left.mp hantiP.1 hpuP hd
      · obtain ⟨H', hH', heq⟩ := Finset.mem_image.mp hvL₁₀
        exact hpu_not_adj_w H hH (heq ▸ (hpw H' hH').2)
  have hind2 : Independent G L₂ := by
    intro x hx y hy hxy
    obtain ⟨H₁, h₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨H₂, h₂, rfl⟩ := Finset.mem_image.mp hy
    have h₁u := (Finset.mem_inter.mp h₁).2; have h₂u := (Finset.mem_inter.mp h₂).2
    by_cases h12 : H₁ = H₂
    · subst h12; exact G.irrefl hxy
    · exact (distinct_components_anticomplete s (Finset.mem_filter.mp h₁u).1
        (Finset.mem_filter.mp h₂u).1 h12).2 _ (hpu H₁ h₁u).1 _ (hpu H₂ h₂u).1 hxy
  have hcomp_of : ∀ v ∈ L₂, ∃ H ∈ C, pu H = v := fun v hv => Finset.mem_image.mp hv
  let f₂ : V → V := fun v => if h : v ∈ L₂ then pw (Classical.choose (hcomp_of v h)) else w
  have hT₂ : TreeOn G (({w} ∪ L₁) ∪ L₂) := by
    apply treeOn_add_leaves hT₁ hdisj2 hind2 f₂
    intro z hz
    simp only [f₂, dif_pos hz]
    set H := Classical.choose (hcomp_of z hz)
    have hHspec := Classical.choose_spec (hcomp_of z hz)
    have hHC : H ∈ C := hHspec.1
    have hz_eq : pu H = z := hHspec.2
    have hHw : H ∈ Sw := (Finset.mem_inter.mp hHC).1
    have hHu : H ∈ s.support u := (Finset.mem_inter.mp hHC).2
    have hH_Hs : H ∈ s.Hs := (Finset.mem_filter.mp hHw).1
    have hne_pq : pu H ≠ pw H := fun h => hpu_not_adj_w H hHC (h ▸ (hpw H hHw).2)
    have hadj_pq : G.Adj z (pw H) := by
      rw [← hz_eq]
      exact all_components_clique s hfree H hH_Hs _ (hpu H hHu).1 _ (hpw H hHw).1 hne_pq
    refine ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pw hHw)),
      hadj_pq, ?_⟩
    intro b hb hzb
    have hpuP : z ∈ s.P := hz_eq ▸ (Finset.mem_filter.mp hH_Hs).2.1 (hpu H hHu).1
    rcases Finset.mem_union.mp hb with hbw | hbL₁
    · rw [Finset.mem_singleton.mp hbw] at hzb
      exact (hpu_not_adj_w H hHC (hz_eq ▸ hzb.symm)).elim
    · rcases Finset.mem_insert.mp hbL₁ with rfl | hbL₁₀
      · exact (hantiP.2 z hpuP b hd hzb).elim
      · obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hbL₁₀
        by_cases hEq : H = H'
        · subst hEq; rfl
        · exact ((distinct_components_anticomplete s hH_Hs (Finset.mem_filter.mp hH').1 hEq).2
            z (hz_eq ▸ (hpu H hHu).1) (pw H') (hpw H' hH').1 hzb).elim
  have hle := card_le_largestInducedTreeSize hT₂
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_singleton, Finset.card_insert_of_notMem hd_notL₁₀, hL₁₀_card, hL₂_card] at hle
  have hsplit : (Sw \ s.support u).card + C.card = Sw.card := Finset.card_sdiff_add_card_inter Sw (s.support u)
  have ht_le := s.bad.2.2.1
  change (Sw \ s.support u).card + 2 * C.card ≤ vertexConnectivity G
  omega

lemma type2_union_bound (s : GenSetup G) {t : ℕ × ℕ} (ht : s.type2 t) {w u : V}
    (hu : Ends (s.interval t) w u) :
    ((s.support w) ∪ (s.support u)).card ≤ vertexConnectivity G := by
  let Iset : Finset V := (s.interval t).toFinset
  have hwI : w ∈ Iset := List.mem_toFinset.mpr (List.mem_of_mem_head? hu.1)
  have huI : u ∈ Iset := List.mem_toFinset.mpr (List.mem_of_mem_getLast? hu.2)
  have hwu : w ≠ u := by
    have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
    intro heq
    have h0 : 0 < (s.interval t).length := by have := ht.2; omega
    have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
    have hh : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have hh' : (s.interval t)[(s.interval t).length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hu.2
    have := (List.Nodup.getElem_inj_iff hnd).mp (hh.trans (heq.trans hh'.symm))
    have := ht.2; omega

  have hpathI : PathList G (s.interval t) := by
    have hinf := interval_infix s t
    have hne : s.interval t ≠ [] := by intro h; have h2 := ht.2; rw [h] at h2; simp at h2
    have hnd := hinf.sublist.nodup s.cover.path_valid.2.1
    have hch : (s.interval t).IsChain G.Adj := by
      obtain ⟨l₁, l₂, hEq⟩ := hinf
      have hch0 : s.Q₀.IsChain G.Adj := s.cover.path_valid.2.2
      rw [← hEq] at hch0
      exact (List.isChain_append.mp (List.isChain_append.mp hch0).1).2.1
    exact ⟨hne, hnd, hch⟩
  have hreachI : (G.induce (Iset : Set V)).Reachable ⟨w, hwI⟩ ⟨u, huI⟩ := by
    obtain ⟨a, b, p, hp, _⟩ := pathList_to_walk hpathI
    have ha : a = w := by
      have hh : p.support.head? = some a := by
        rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
      rw [hp] at hh; exact Option.some.inj (hh.symm.trans hu.1)
    have hb : b = u := by
      have hh : p.support.getLast? = some b := by
        rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
      rw [hp] at hh; exact Option.some.inj (hh.symm.trans hu.2)
    subst ha; subst hb
    refine ⟨p.induce (Iset : Set V) (fun x hx => ?_)⟩
    exact List.mem_toFinset.mpr (hp ▸ hx)
  obtain ⟨r, _, hrdist⟩ := hreachI.exists_path_of_dist
  have hrTree_ind : ((G.induce (Iset : Set V)).induce (r.support.toFinset : Set ↥(Iset : Set V))).IsTree :=
    Walk.induce_support_isTree_of_length_eq_dist r hrdist
  let TR : Finset V := r.support.toFinset.image Subtype.val
  have hTR_sub : TR ⊆ Iset := by
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.property
  have hwTR : w ∈ TR := Finset.mem_image.mpr ⟨⟨w, hwI⟩, List.mem_toFinset.mpr r.start_mem_support, rfl⟩
  have huTR : u ∈ TR := Finset.mem_image.mpr ⟨⟨u, huI⟩, List.mem_toFinset.mpr r.end_mem_support, rfl⟩
  have hTR_card : 2 ≤ TR.card := by
    have hsub : ({w, u} : Finset V) ⊆ TR := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact hwTR
      · exact Finset.mem_singleton.mp h ▸ huTR
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hwu] at this
    exact this
  have hTR_tree : TreeOn G TR := by
    unfold TreeOn
    let e : (G.induce (Iset : Set V)).induce (r.support.toFinset : Set ↥(Iset : Set V)) ≃g
        G.induce (TR : Set V) := {
      toFun := fun x => ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, hTR_sub x.property⟩, by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp x.property
          have : y = ⟨x.val, hTR_sub x.property⟩ := Subtype.ext hyx
          exact this ▸ hy⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl
      map_rel_iff' := Iff.rfl }
    exact e.isTree_iff.mp hrTree_ind

  have hdisj_mask := interval_portals_disjoint s ht hu
  let U := (s.support w) ∪ (s.support u)
  have hpick : ∀ H ∈ U, ∃ y ∈ H, (H ∈ s.support w ∧ G.Adj w y) ∨ (H ∉ s.support w ∧ H ∈ s.support u ∧ G.Adj u y) := by
    intro H hH
    by_cases hw : H ∈ s.support w
    · obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨y, (Finset.mem_filter.mp hy).1, Or.inl ⟨hw, (Finset.mem_filter.mp hy).2⟩⟩
    · have huH : H ∈ s.support u := (Finset.mem_union.mp hH).resolve_left hw
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp huH).2
      exact ⟨y, (Finset.mem_filter.mp hy).1, Or.inr ⟨hw, huH, (Finset.mem_filter.mp hy).2⟩⟩
  let pick : Finset V → V := fun H => if h : H ∈ U then Classical.choose (hpick H h) else w
  have hpick_spec : ∀ H (hH : H ∈ U), pick H ∈ H ∧
      ((H ∈ s.support w ∧ G.Adj w (pick H)) ∨ (H ∉ s.support w ∧ H ∈ s.support u ∧ G.Adj u (pick H))) := by
    intro H hH; simp only [pick, dif_pos hH]; exact Classical.choose_spec (hpick H hH)
  have hU_Hs : ∀ H ∈ U, H ∈ s.Hs := by
    intro H hH; rcases Finset.mem_union.mp hH with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  let L : Finset V := U.image pick
  have hinj : Set.InjOn pick (U : Set (Finset V)) := by
    intro H₁ h₁ H₂ h₂ heq; by_contra hne
    exact Finset.disjoint_left.mp (distinct_components_anticomplete s (hU_Hs H₁ h₁) (hU_Hs H₂ h₂) hne).1
      (hpick_spec H₁ h₁).1 (heq ▸ (hpick_spec H₂ h₂).1)
  have hL_card : L.card = U.card := Finset.card_image_of_injOn hinj
  have hL_P : ∀ v ∈ L, v ∈ s.P := by
    intro v hv; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp (hU_Hs H hH)).2.1 (hpick_spec H hH).1
  have hdisj : Disjoint TR L := by
    apply Finset.disjoint_left.mpr
    intro x hxTR hxL
    exact (Finset.mem_sdiff.mp (interval_mem s ht.1 (List.mem_toFinset.mp (hTR_sub hxTR)))).2 (hL_P x hxL)
  have hind : Independent G L := by
    intro x hx y hy hxy
    obtain ⟨H₁, h₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨H₂, h₂, rfl⟩ := Finset.mem_image.mp hy
    by_cases h12 : H₁ = H₂
    · subst h12; exact G.irrefl hxy
    · exact (distinct_components_anticomplete s (hU_Hs H₁ h₁) (hU_Hs H₂ h₂) h12).2
        _ (hpick_spec H₁ h₁).1 _ (hpick_spec H₂ h₂).1 hxy
  have hportals_eq : s.portals t = {w, u} := by
    ext x; simp [GenSetup.portals, hu.1, hu.2]
  have hcomp_of : ∀ v ∈ L, ∃ H ∈ U, pick H = v := fun v hv => Finset.mem_image.mp hv
  let f : V → V := fun v =>
    if h : v ∈ L then
      if Classical.choose (hcomp_of v h) ∈ s.support w then w else u
    else w
  have hTree : TreeOn G (TR ∪ L) := by
    apply treeOn_add_leaves hTR_tree hdisj hind f
    intro z hz
    simp only [f, dif_pos hz]
    set H := Classical.choose (hcomp_of z hz)
    have hHspec := Classical.choose_spec (hcomp_of z hz)
    have hHU : H ∈ U := hHspec.1
    have hz_eq : pick H = z := hHspec.2
    have hsp := hpick_spec H hHU
    have hzP : z ∈ s.P := hL_P z hz
    have hno_int : ∀ b ∈ TR, G.Adj z b → b = w ∨ b = u := by
      intro b hb hzb
      by_contra hne
      have hb_not_port : b ∉ s.portals t := by rw [hportals_eq]; simp; tauto
      exact interval_interior_no_contact s ht.1
        (Finset.mem_sdiff.mpr ⟨hTR_sub hb, hb_not_port⟩) hzP hzb.symm
    rcases hsp.2 with ⟨hHw, hadj⟩ | ⟨hnotw, hHu, hadj⟩
    · rw [if_pos hHw]
      refine ⟨hwTR, hz_eq ▸ hadj.symm, fun b hb hzb => ?_⟩
      rcases hno_int b hb hzb with rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hdisj_mask
          (Finset.mem_filter.mpr ⟨hzP, hz_eq ▸ hadj⟩)
          (Finset.mem_filter.mpr ⟨hzP, hzb.symm⟩)).elim
    · rw [if_neg hnotw]
      refine ⟨huTR, hz_eq ▸ hadj.symm, fun b hb hzb => ?_⟩
      rcases hno_int b hb hzb with rfl | rfl
      · exact (hnotw (Finset.mem_filter.mpr ⟨hU_Hs H hHU,
          ⟨z, Finset.mem_filter.mpr ⟨hz_eq ▸ hsp.1, hzb.symm⟩⟩⟩)).elim
      · rfl
  have hle := card_le_largestInducedTreeSize hTree
  rw [Finset.card_union_of_disjoint hdisj, hL_card] at hle
  have ht_le := s.bad.2.2.1
  change U.card ≤ vertexConnectivity G
  omega

lemma component_portal_ge_kappa (s : GenSetup G) {H : Finset V} (hH : H ∈ s.Hs) :
    vertexConnectivity G ≤ (s.Sall.filter fun x => H ∈ s.support x).card := by
  obtain ⟨c, hc, _⟩ := residual_cycle_exists s
  have hH_ne : H.Nonempty := CoverProof.component_nonempty hH
  have hc_ne : c.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c (s.cover.cycles_valid c hc).2.1.1
    exact ⟨v, List.mem_toFinset.mpr hv⟩
  have hcomp : IsComponent G s.P H := (Finset.mem_filter.mp hH).2
  have hanti : Anticomplete G H c.toFinset := by
    have hP := residual_anticomplete_P s hc
    exact ⟨hP.1.mono_left hcomp.1, fun x hx y hy => hP.2 x (hcomp.1 hx) y hy⟩
  have hkap := CoverProof.connectivity_le_boundary G H c.toFinset hH_ne hc_ne hanti
  have hsub : boundary G H ⊆ s.Sall.filter fun x => H ∈ s.support x := by
    intro x hx
    obtain ⟨hxH, y, hyH, hxy⟩ := (Finset.mem_filter.mp hx).2
    have hxP : x ∉ s.P := fun hxP => hxH (hcomp.2.2 y hyH x hxP hxy.symm)
    have hxS : x ∈ s.Sall := boundary_mem_portals s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, y, hcomp.1 hyH, hxy⟩)
    exact Finset.mem_filter.mpr ⟨hxS, Finset.mem_filter.mpr ⟨hH, ⟨y, Finset.mem_filter.mpr ⟨hyH, hxy⟩⟩⟩⟩
  exact hkap.trans (Finset.card_le_card hsub)

lemma interval_ends_exists (s : GenSetup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals) :
    ∃ w u, Ends (s.interval t) w u := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hne : s.interval t ≠ [] := by
    intro h
    have hlen : (s.interval t).length = t.2 - t.1 := by
      simp [GenSetup.interval]; have := hr.1; have := hr.2.1; omega
    rw [h] at hlen; simp at hlen; have := hr.1; omega
  exact ⟨(s.interval t).head hne, (s.interval t).getLast hne,
    List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne⟩

lemma type1_portals_card (s : GenSetup G) {t : ℕ × ℕ} (ht : s.type1 t) : (s.portals t).card = 1 := by
  obtain ⟨w, u, hu⟩ := interval_ends_exists s ht.1
  have hwu : w = u := by
    have hl := ht.2
    have h0 : 0 < (s.interval t).length := by omega
    have h1 : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have h2 : (s.interval t)[0] = u := by
      simpa [List.getLast?_eq_getElem?, hl, List.getElem?_eq_getElem h0] using hu.2
    exact h1.symm.trans h2
  have hEq : s.portals t = {w} := by ext x; simp [GenSetup.portals, hu.1, hu.2, hwu]
  rw [hEq, Finset.card_singleton]

lemma type2_portals_eq (s : GenSetup G) {t : ℕ × ℕ} (ht : s.type2 t) {w u : V}
    (hu : Ends (s.interval t) w u) :
    w ≠ u ∧ s.portals t = {w, u} := by
  have hwu : w ≠ u := by
    have hnd := (interval_infix s t).sublist.nodup s.cover.path_valid.2.1
    intro heq
    have h0 : 0 < (s.interval t).length := by have := ht.2; omega
    have hl : (s.interval t).length - 1 < (s.interval t).length := by omega
    have hh : (s.interval t)[0] = w := by
      simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] using hu.1
    have hh' : (s.interval t)[(s.interval t).length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hl] using hu.2
    have := (List.Nodup.getElem_inj_iff hnd).mp (hh.trans (heq.trans hh'.symm))
    have := ht.2; omega
  exact ⟨hwu, by ext x; simp [GenSetup.portals, hu.1, hu.2]⟩

lemma portals_pairwiseDisjoint (s : GenSetup G) :
    (s.intervals : Set (ℕ × ℕ)).PairwiseDisjoint s.portals := by
  intro t₁ ht₁ t₂ ht₂ hne
  exact (intervals_disjoint s ht₁ ht₂ hne).mono
    (fun x hx => List.mem_toFinset.mpr (portal_mem_interval s hx))
    (fun x hx => List.mem_toFinset.mpr (portal_mem_interval s hx))

lemma type1_or_type2 (s : GenSetup G) {t : ℕ × ℕ} (ht : t ∈ s.intervals) :
    s.type1 t ∨ s.type2 t := by
  have hr : Setup.IsRun s.Q₀ (s.W \ s.P) t.1 t.2 := (Finset.mem_filter.mp ht).2
  have hlen : (s.interval t).length = t.2 - t.1 := by
    simp [GenSetup.interval]; have := hr.1; have := hr.2.1; omega
  have hpos : 1 ≤ (s.interval t).length := by have := hr.1; omega
  by_cases h1 : (s.interval t).length = 1
  · exact Or.inl ⟨ht, h1⟩
  · exact Or.inr ⟨ht, by omega⟩

theorem genSetup_k2p3_false (s : GenSetup G) (hfree : K2P3Free G) : False := by
  let κ : ℕ := vertexConnectivity G
  have hκ3 : 3 ≤ κ := s.bad.2.1

  let nH : Finset V → ℕ := fun H => (s.Sall.filter fun x => H ∈ s.support x).card
  have hnH_ge : ∀ H ∈ s.Hs, κ ≤ nH H := fun H hH => component_portal_ge_kappa s hH

  let Iwt : (ℕ × ℕ) → ℕ := fun t => ∑ x ∈ s.portals t, (s.support x).card

  have hdouble : (∑ H ∈ s.Hs, nH H) = ∑ t ∈ s.intervals, Iwt t := by
    calc (∑ H ∈ s.Hs, nH H)
        = ∑ H ∈ s.Hs, ∑ x ∈ s.Sall, if H ∈ s.support x then 1 else 0 := by
          apply Finset.sum_congr rfl; intro H _; simp only [nH, Finset.card_filter]
      _ = ∑ x ∈ s.Sall, ∑ H ∈ s.Hs, if H ∈ s.support x then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ s.Sall, (s.support x).card := by
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.card_filter]
          congr 1; ext H; simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
      _ = ∑ t ∈ s.intervals, Iwt t := by
          simp only [GenSetup.Sall, Iwt]
          exact Finset.sum_biUnion (portals_pairwiseDisjoint s)

  let M : Finset (Finset V) := s.Hs.filter fun H => 2 ≤ H.card
  let c : ℕ := M.card

  let B2plus : Finset (ℕ × ℕ) := s.intervals.filter fun t => κ < Iwt t
  let Bnon : Finset (ℕ × ℕ) := s.intervals.filter fun t => Iwt t ≤ κ
  have hpart_non : (∑ t ∈ s.intervals, Iwt t) =
      (∑ t ∈ B2plus, Iwt t) + (∑ t ∈ Bnon, Iwt t) := by
    have hu : B2plus ∪ Bnon = s.intervals := by
      ext t; simp only [B2plus, Bnon, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro ht; by_cases hlt : κ < Iwt t
        · exact Or.inl ⟨ht, hlt⟩
        · exact Or.inr ⟨ht, by omega⟩
    have hd : Disjoint B2plus Bnon := by
      apply Finset.disjoint_left.mpr; intro t h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← hu, Finset.sum_union hd]
  have hcard_part : B2plus.card + Bnon.card = s.intervals.card := by
    have hu : B2plus ∪ Bnon = s.intervals := by
      ext t; simp only [B2plus, Bnon, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro ht; by_cases hlt : κ < Iwt t
        · exact Or.inl ⟨ht, hlt⟩
        · exact Or.inr ⟨ht, by omega⟩
    have hd : Disjoint B2plus Bnon := by
      apply Finset.disjoint_left.mpr; intro t h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]

  have hB2plus_type2 : ∀ t ∈ B2plus, s.type2 t := by
    intro t ht
    have htI := (Finset.mem_filter.mp ht).1
    have hgt := (Finset.mem_filter.mp ht).2
    rcases type1_or_type2 s htI with ht1 | ht2
    · exfalso
      obtain ⟨w, u, hu⟩ := interval_ends_exists s htI
      have hcard1 := type1_portals_card s ht1
      have hwP : w ∈ s.portals t := by simp [GenSetup.portals, hu.1]
      have hpeq : s.portals t = {w} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hwP, fun y hy => Finset.card_le_one.mp hcard1.le y hy w hwP⟩
      have hwS : w ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, htI, hwP⟩
      have hle := support_card_le_kappa s hfree hwS
      simp only [Iwt, hpeq, Finset.sum_singleton] at hgt
      omega
    · exact ht2

  have hBAL : κ + (∑ H ∈ s.Hs, (nH H - κ)) + (∑ t ∈ Bnon, (κ - Iwt t)) =
      ∑ t ∈ B2plus, (Iwt t - κ) := by
    have hsumH : (∑ H ∈ s.Hs, nH H) = s.Hs.card * κ + ∑ H ∈ s.Hs, (nH H - κ) := by
      have : ∀ H ∈ s.Hs, nH H = κ + (nH H - κ) := fun H hH => by have := hnH_ge H hH; omega
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsumBnon : (∑ t ∈ Bnon, Iwt t) + (∑ t ∈ Bnon, (κ - Iwt t)) = Bnon.card * κ := by
      rw [← Finset.sum_add_distrib]
      have : ∀ t ∈ Bnon, Iwt t + (κ - Iwt t) = κ := fun t ht => by
        have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have hsumB2 : (∑ t ∈ B2plus, Iwt t) = B2plus.card * κ + ∑ t ∈ B2plus, (Iwt t - κ) := by
      have : ∀ t ∈ B2plus, Iwt t = κ + (Iwt t - κ) := fun t ht => by
        have := (Finset.mem_filter.mp ht).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hm := intervals_card_add_one s hfree
    have hmul : s.Hs.card * κ = κ + B2plus.card * κ + Bnon.card * κ := by
      rw [← hm, ← hcard_part]; ring
    linarith [hdouble, hpart_non, hsumH, hsumBnon, hsumB2, hmul]

  have hB2plus_props : ∀ t ∈ B2plus, ∀ w u, Ends (s.interval t) w u →
      2 ≤ (s.support w).card ∧ 2 ≤ (s.support u).card ∧
      (s.support w) ∩ (s.support u) = M ∧ Iwt t - κ ≤ c ∧ 2 * c ≤ κ := by
    intro t ht w u hu
    have ht2 := hB2plus_type2 t ht
    have hgt : κ < Iwt t := (Finset.mem_filter.mp ht).2
    obtain ⟨hwu, hpeq⟩ := type2_portals_eq s ht2 hu
    have hIwt : Iwt t = (s.support w).card + (s.support u).card := by
      simp only [Iwt, hpeq, Finset.sum_pair hwu]
    have hwS : w ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht2.1, hpeq ▸ Finset.mem_insert_self w {u}⟩
    have huS : u ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, ht2.1, hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩
    have hUnion := type2_union_bound s ht2 hu
    have hIE : ((s.support w) ∪ (s.support u)).card + ((s.support w) ∩ (s.support u)).card =
        (s.support w).card + (s.support u).card := Finset.card_union_add_card_inter _ _
    have hCpos : 1 ≤ ((s.support w) ∩ (s.support u)).card := by omega

    have hCsubM : (s.support w) ∩ (s.support u) ⊆ M := by
      intro H hH
      have hHw := (Finset.mem_inter.mp hH).1
      have hHu := (Finset.mem_inter.mp hH).2
      have hHHs := (Finset.mem_filter.mp hHw).1
      obtain ⟨pw, hpw⟩ := (Finset.mem_filter.mp hHw).2
      obtain ⟨pu, hpu⟩ := (Finset.mem_filter.mp hHu).2
      have hpw' := Finset.mem_filter.mp hpw
      have hpu' := Finset.mem_filter.mp hpu
      have hcomp := (Finset.mem_filter.mp hHHs).2
      have hne_pq : pw ≠ pu := by
        intro heq; subst heq
        exact Finset.disjoint_left.mp (interval_portals_disjoint s ht2 hu)
          (Finset.mem_filter.mpr ⟨hcomp.1 hpw'.1, hpw'.2⟩)
          (Finset.mem_filter.mpr ⟨hcomp.1 hpu'.1, hpu'.2⟩)
      have hcard2 : 2 ≤ H.card := by
        have hsub : ({pw, pu} : Finset V) ⊆ H := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
          · exact hpw'.1
          · exact Finset.mem_singleton.mp h ▸ hpu'.1
        simpa [Finset.card_pair hne_pq] using Finset.card_le_card hsub
      exact Finset.mem_filter.mpr ⟨hHHs, hcard2⟩

    have hdisj_wu := interval_portals_disjoint s ht2 hu
    have hw2 : 2 ≤ (s.support w).card := by
      by_contra hlt
      have hCw : ((s.support w) ∩ (s.support u)).card ≤ (s.support w).card :=
        Finset.card_le_card Finset.inter_subset_left
      have hCeq1 : ((s.support w) ∩ (s.support u)).card = 1 := by omega
      have hw1 : (s.support w).card = 1 := by omega
      have hu2 : 2 ≤ (s.support u).card := by omega
      have hsp := spider_bound_of_disjoint_masks s hfree huS hdisj_wu.symm hu2
      have hsplit : ((s.support u) \ (s.support w)).card + ((s.support u) ∩ (s.support w)).card =
          (s.support u).card := Finset.card_sdiff_add_card_inter _ _
      rw [Finset.inter_comm] at hsp hsplit
      omega
    have hu2 : 2 ≤ (s.support u).card := by
      by_contra hlt
      have hCu : ((s.support w) ∩ (s.support u)).card ≤ (s.support u).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hCeq1 : ((s.support w) ∩ (s.support u)).card = 1 := by omega
      have hu1 : (s.support u).card = 1 := by omega
      have hsp := spider_bound_of_disjoint_masks s hfree hwS hdisj_wu hw2
      have hsplit : ((s.support w) \ (s.support u)).card + ((s.support w) ∩ (s.support u)).card =
          (s.support w).card := Finset.card_sdiff_add_card_inter _ _
      omega

    have hMsubC : M ⊆ (s.support w) ∩ (s.support u) := by
      intro H hH
      have hH' := Finset.mem_filter.mp hH
      exact Finset.mem_inter.mpr ⟨claim1_multi_subset s hfree hwS hw2 hH'.1 hH'.2,
        claim1_multi_subset s hfree huS hu2 hH'.1 hH'.2⟩
    have hCeqM : (s.support w) ∩ (s.support u) = M := Finset.Subset.antisymm hCsubM hMsubC
    have hspw := spider_bound_of_disjoint_masks s hfree hwS hdisj_wu hw2
    rw [hCeqM] at hspw hIE
    refine ⟨hw2, hu2, hCeqM, ?_, ?_⟩
    · change Iwt t - κ ≤ M.card; omega
    · change 2 * M.card ≤ κ; omega

  have hB2plus_ne : B2plus.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hBAL
    omega

  have hc_pos_and_le : 1 ≤ c ∧ 2 * c ≤ κ ∧ c + 2 ≤ κ := by
    obtain ⟨t₀, ht₀⟩ := hB2plus_ne
    obtain ⟨w₀, u₀, hu₀⟩ := interval_ends_exists s (Finset.mem_filter.mp ht₀).1
    obtain ⟨_, _, hCeq, hle_c, h2c⟩ := hB2plus_props t₀ ht₀ w₀ u₀ hu₀
    have hgt : κ < Iwt t₀ := (Finset.mem_filter.mp ht₀).2
    refine ⟨by omega, h2c, by omega⟩

  have hRHS_le : (∑ t ∈ B2plus, (Iwt t - κ)) ≤ B2plus.card * c := by
    calc (∑ t ∈ B2plus, (Iwt t - κ))
        ≤ ∑ _t ∈ B2plus, c := by
          apply Finset.sum_le_sum
          intro t ht
          obtain ⟨w, u, hu⟩ := interval_ends_exists s (Finset.mem_filter.mp ht).1
          exact (hB2plus_props t ht w u hu).2.2.2.1
      _ = B2plus.card * c := by simp

  have hm_ge_kappa : κ ≤ s.intervals.card := by
    have hsing : ∃ H₀ ∈ s.Hs, H₀.card = 1 := by
      by_contra hno
      have hHs_eq_M : s.Hs = M := by
        apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
        intro H hH
        have hpos : 1 ≤ H.card := Finset.card_pos.mpr (CoverProof.component_nonempty hH)
        have hne1 : H.card ≠ 1 := fun h1 => hno ⟨H, hH, h1⟩
        exact Finset.mem_filter.mpr ⟨hH, by omega⟩
      have hSall_le : s.Sall.card ≤ 2 * s.intervals.card := by
        calc s.Sall.card
            = ∑ t ∈ s.intervals, (s.portals t).card := by
              simp only [GenSetup.Sall]; exact Finset.card_biUnion (portals_pairwiseDisjoint s)
          _ ≤ ∑ _t ∈ s.intervals, 2 := by
              apply Finset.sum_le_sum; intro t ht
              rcases type1_or_type2 s ht with ht1 | ht2
              · rw [type1_portals_card s ht1]; omega
              · obtain ⟨w, u, hu⟩ := interval_ends_exists s ht
                obtain ⟨hwu, hpeq⟩ := type2_portals_eq s ht2 hu
                rw [hpeq, Finset.card_pair hwu]
          _ = 2 * s.intervals.card := by simp [Nat.mul_comm]
      obtain ⟨H₁, hH₁⟩ := Finset.card_pos.mp (show 0 < M.card by exact hc_pos_and_le.1)
      have hH₁_Hs : H₁ ∈ s.Hs := (Finset.mem_filter.mp hH₁).1
      have hn1 := hnH_ge H₁ hH₁_Hs
      have hn1_le : nH H₁ ≤ s.Sall.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hm := intervals_card_add_one s hfree
      have hc_eq : s.Hs.card = c := by rw [hHs_eq_M]
      omega
    obtain ⟨H₀, hH₀, hcard1⟩ := hsing
    obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hp₀P : p₀ ∈ s.P := (Finset.mem_filter.mp hH₀).2.1 (Finset.mem_singleton_self p₀)
    have hn0 := hnH_ge {p₀} hH₀
    have hcount : nH {p₀} = ∑ t ∈ s.intervals, ((s.portals t).filter fun x => {p₀} ∈ s.support x).card := by
      simp only [nH, GenSetup.Sall, Finset.filter_biUnion]
      apply Finset.card_biUnion
      intro t₁ ht₁ t₂ ht₂ hne
      exact (portals_pairwiseDisjoint s ht₁ ht₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle1 : ∀ t ∈ s.intervals, ((s.portals t).filter fun x => {p₀} ∈ s.support x).card ≤ 1 := by
      intro t ht
      rcases type1_or_type2 s ht with ht1 | ht2
      · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (type1_portals_card s ht1).le
      · obtain ⟨w, u, hu⟩ := interval_ends_exists s ht
        obtain ⟨hwu, hpeq⟩ := type2_portals_eq s ht2 hu
        have hdisj := interval_portals_disjoint s ht2 hu
        apply Finset.card_le_one.mpr
        intro x hx y hy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hadj_of : ∀ v, {p₀} ∈ s.support v → G.Adj v p₀ := by
          intro v hv
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hv).2
          have hq' := Finset.mem_filter.mp hq
          exact (Finset.mem_singleton.mp hq'.1) ▸ hq'.2
        have hxw : x = w ∨ x = u := by rw [hpeq] at hx'; simpa using hx'.1
        have hyw : y = w ∨ y = u := by rw [hpeq] at hy'; simpa using hy'.1
        rcases hxw with rfl | rfl <;> rcases hyw with rfl | rfl
        · rfl
        · exfalso; exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨hp₀P, hadj_of x hx'.2⟩)
            (Finset.mem_filter.mpr ⟨hp₀P, hadj_of y hy'.2⟩)
        · exfalso; exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mpr ⟨hp₀P, hadj_of y hy'.2⟩)
            (Finset.mem_filter.mpr ⟨hp₀P, hadj_of x hx'.2⟩)
        · rfl
    have hn0_le : nH {p₀} ≤ s.intervals.card := by
      rw [hcount]
      calc ∑ t ∈ s.intervals, ((s.portals t).filter fun x => {p₀} ∈ s.support x).card
          ≤ ∑ _t ∈ s.intervals, 1 := Finset.sum_le_sum hle1
        _ = s.intervals.card := by simp
    omega

  let Ilow : Finset (ℕ × ℕ) := Bnon.filter fun t => ∀ x ∈ s.portals t, (s.support x).card ≤ 1
  let Ihit : Finset (ℕ × ℕ) := Bnon.filter fun t => ¬ (∀ x ∈ s.portals t, (s.support x).card ≤ 1)
  have hBnon_card : Ilow.card + Ihit.card = Bnon.card := by
    have hu : Ilow ∪ Ihit = Bnon := by
      ext t; simp only [Ilow, Ihit, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint Ilow Ihit := by
      apply Finset.disjoint_left.mpr; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hu, Finset.card_union_of_disjoint hd]

  have hIlow_sum : Ilow.card * (κ - 2) ≤ ∑ t ∈ Bnon, (κ - Iwt t) := by
    have hsub : Ilow ⊆ Bnon := Finset.filter_subset _ _
    calc Ilow.card * (κ - 2)
        = ∑ _t ∈ Ilow, (κ - 2) := by simp
      _ ≤ ∑ t ∈ Ilow, (κ - Iwt t) := by
          apply Finset.sum_le_sum; intro t ht
          have htB := (Finset.mem_filter.mp ht).1
          have htI := (Finset.mem_filter.mp htB).1
          have hall := (Finset.mem_filter.mp ht).2
          have hIwt_le2 : Iwt t ≤ 2 := by
            calc Iwt t = ∑ x ∈ s.portals t, (s.support x).card := rfl
              _ ≤ ∑ _x ∈ s.portals t, 1 := Finset.sum_le_sum (fun x hx => hall x hx)
              _ = (s.portals t).card := by simp
              _ ≤ 2 := by
                  rcases type1_or_type2 s htI with ht1 | ht2
                  · rw [type1_portals_card s ht1]; omega
                  · obtain ⟨w, u, hu⟩ := interval_ends_exists s htI
                    obtain ⟨hwu, hpeq⟩ := type2_portals_eq s ht2 hu
                    rw [hpeq, Finset.card_pair hwu]
          omega
      _ ≤ ∑ t ∈ Bnon, (κ - Iwt t) := Finset.sum_le_sum_of_subset hsub

  have hM_nH_ge : ∀ H ∈ M, 2 * B2plus.card + Ihit.card ≤ nH H := by
    intro H hH
    have hH_Hs := (Finset.mem_filter.mp hH).1
    have hH_card2 := (Finset.mem_filter.mp hH).2
    have hcount : nH H = ∑ t ∈ s.intervals, ((s.portals t).filter fun x => H ∈ s.support x).card := by
      simp only [nH, GenSetup.Sall, Finset.filter_biUnion]
      apply Finset.card_biUnion
      intro t₁ ht₁ t₂ ht₂ hne
      exact (portals_pairwiseDisjoint s ht₁ ht₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj_BI : Disjoint B2plus Ihit := by
      apply Finset.disjoint_left.mpr; intro t h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      omega
    have hsub_BI : B2plus ∪ Ihit ⊆ s.intervals := by
      apply Finset.union_subset (Finset.filter_subset _ _)
      exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    rw [hcount]
    calc 2 * B2plus.card + Ihit.card
        = (∑ _t ∈ B2plus, 2) + (∑ _t ∈ Ihit, 1) := by simp [Nat.mul_comm]
      _ ≤ (∑ t ∈ B2plus, ((s.portals t).filter fun x => H ∈ s.support x).card) +
          (∑ t ∈ Ihit, ((s.portals t).filter fun x => H ∈ s.support x).card) := by
          apply Nat.add_le_add
          · apply Finset.sum_le_sum; intro t ht
            obtain ⟨w, u, hu⟩ := interval_ends_exists s (Finset.mem_filter.mp ht).1
            have ht2 := hB2plus_type2 t ht
            obtain ⟨hwu, hpeq⟩ := type2_portals_eq s ht2 hu
            obtain ⟨_, _, hCeq, _, _⟩ := hB2plus_props t ht w u hu
            have hHin : H ∈ (s.support w) ∩ (s.support u) := hCeq.symm ▸ hH
            have hfilt : (s.portals t).filter (fun x => H ∈ s.support x) = {w, u} := by
              rw [hpeq]; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact And.left
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, (Finset.mem_inter.mp hHin).1⟩
                · exact ⟨Or.inr rfl, (Finset.mem_inter.mp hHin).2⟩
            rw [hfilt, Finset.card_pair hwu]
          · apply Finset.sum_le_sum; intro t ht
            have htB := (Finset.mem_filter.mp ht).1
            have htI := (Finset.mem_filter.mp htB).1
            have hnot := (Finset.mem_filter.mp ht).2
            push Not at hnot
            obtain ⟨x, hxp, hx2⟩ := hnot
            have hxS : x ∈ s.Sall := Finset.mem_biUnion.mpr ⟨t, htI, hxp⟩
            have hHx : H ∈ s.support x := claim1_multi_subset s hfree hxS hx2 hH_Hs hH_card2
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxp, hHx⟩⟩
      _ = ∑ t ∈ B2plus ∪ Ihit, ((s.portals t).filter fun x => H ∈ s.support x).card :=
          (Finset.sum_union hdisj_BI).symm
      _ ≤ ∑ t ∈ s.intervals, ((s.portals t).filter fun x => H ∈ s.support x).card :=
          Finset.sum_le_sum_of_subset hsub_BI

  have hsigma_M : ∀ H ∈ M, B2plus.card ≤ (nH H - κ) + Ilow.card := by
    intro H hH
    have h1 := hM_nH_ge H hH
    have h2 := hnH_ge H (Finset.mem_filter.mp hH).1
    omega
  have hsigma_sum : c * B2plus.card ≤ (∑ H ∈ s.Hs, (nH H - κ)) + c * Ilow.card := by
    have hMsub : M ⊆ s.Hs := Finset.filter_subset _ _
    calc c * B2plus.card
        = ∑ _H ∈ M, B2plus.card := by simp [c]
      _ ≤ ∑ H ∈ M, ((nH H - κ) + Ilow.card) := Finset.sum_le_sum hsigma_M
      _ = (∑ H ∈ M, (nH H - κ)) + c * Ilow.card := by rw [Finset.sum_add_distrib]; simp [c]
      _ ≤ (∑ H ∈ s.Hs, (nH H - κ)) + c * Ilow.card :=
          Nat.add_le_add_right (Finset.sum_le_sum_of_subset hMsub) _

  have hc_le : c ≤ κ - 2 := by omega
  have hmul_le : Ilow.card * c ≤ Ilow.card * (κ - 2) := Nat.mul_le_mul_left Ilow.card hc_le
  nlinarith [hBAL, hRHS_le, hIlow_sum, hsigma_sum, hmul_le, hκ3]

end InSetup

theorem theoremA_K2P3_free (G : SimpleGraph V) (hc : G.Connected)
    (hk : 3 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hfree : K2P3Free G) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_contra hnt
  have ht' : largestInducedTreeSize G ≤ vertexConnectivity G + 2 := by omega
  obtain ⟨s⟩ := genSetup_exists ⟨hc, hk, ht', hnt⟩
  exact genSetup_k2p3_false s hfree

end
end ThmA

end

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro V _ _ G hc hk ht hfree
  exact ThmA.theoremA_K2P3_free G hc hk ht hfree
