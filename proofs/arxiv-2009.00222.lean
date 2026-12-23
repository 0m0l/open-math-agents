import OMAStatements.S_arxiv_2009_00222
import Mathlib

/-!
Disproof of Conjecture 4.1 of Li and Li (arXiv:2009.00222): md(G) ≤ ⌊n/k⌋ for k-connected G.

Counterexample: the cube Q3 (vertices 0..7, x ~ y iff x xor y ∈ {1, 2, 4}). It is 3-connected
and has n = 8, so the conjecture says md(Q3) ≤ ⌊8/3⌋ = 2. Coloring each edge by its direction
(the bit in which its ends differ) uses 3 colors and is an MD-coloring: if u ≠ v differ in bit
c, the edges of color c form a cut separating them (bit c is constant along the other edges).
In fact md(Q3) = 3 by the paper's own Theorem 1.3 (md(G □ H) = md(G) + md(H)).

3-connectivity is certified by BFS trees of Q3 - {a, b} for all a, b (tables below, made by
work/desk/pairs/scratch/arxiv-2009.00222/gen_tables.py), checked by `decide`.
-/

namespace OMA.Arxiv200900222Disproof

open OMA.S_arxiv_2009_00222

def qAdj (x y : Fin 8) : Prop :=
  x.val ^^^ y.val = 1 ∨ x.val ^^^ y.val = 2 ∨ x.val ^^^ y.val = 4

instance : DecidableRel qAdj := fun x y => by unfold qAdj; infer_instance

theorem qAdj_symm : ∀ x y : Fin 8, qAdj x y → qAdj y x := by decide

theorem qAdj_irrefl : ∀ x : Fin 8, ¬ qAdj x x := by decide

def Q3 : SimpleGraph (Fin 8) where
  Adj := qAdj
  symm := ⟨qAdj_symm⟩
  loopless := ⟨qAdj_irrefl⟩

instance : DecidableRel Q3.Adj := fun x y => inferInstanceAs (Decidable (qAdj x y))

/-- Direction of an edge: the index of the highest bit in which its ends differ. -/
def col (x y : Fin 8) : ℕ := Nat.log2 (x.val ^^^ y.val)

def f : Sym2 (Fin 8) → ℕ := Sym2.lift ⟨col, fun x y => by unfold col; rw [Nat.xor_comm]⟩

/-- Adjacency in Q3 with both ends different from a and b. -/
def R (a b : Fin 8) (x y : Fin 8) : Prop := x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ Q3.Adj x y

instance (a b : Fin 8) : DecidableRel (R a b) := fun x y => by unfold R; infer_instance

def stp (a b : Fin 8) (T : Finset (Fin 8)) : Finset (Fin 8) :=
  T ∪ Finset.univ.filter fun y => ∃ x ∈ T, R a b x y

theorem stp_ok (a b u : Fin 8) : ∀ n : ℕ, ∀ y ∈ (stp a b)^[n] {u}, Relation.ReflTransGen (R a b) u y := by
  intro n
  induction n with
  | zero => intro y hy; simp at hy; subst hy; exact .refl
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    simp only [stp, Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with hy | ⟨-, x, hx, hxy⟩
    · exact ih y hy
    · exact (ih x hx).tail hxy

theorem all_reach : ∀ a b u v : Fin 8, u ≠ a → u ≠ b → v ≠ a → v ≠ b → v ∈ (stp a b)^[7] {u} := by
  decide +kernel

theorem to_walk {a b u v : Fin 8} (h : Relation.ReflTransGen (R a b) u v) (hu : u ≠ a ∧ u ≠ b) :
    ∃ p : Q3.Walk u v, ∀ x ∈ p.support, x ≠ a ∧ x ≠ b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using hu⟩
  | head hxy _ ih =>
    obtain ⟨p, hp⟩ := ih ⟨hxy.2.2.1, hxy.2.2.2.1⟩
    refine ⟨SimpleGraph.Walk.cons hxy.2.2.2.2 p, ?_⟩
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hxy.1, hxy.2.1⟩
    · exact hp x hx

theorem avoid_two (a b u v : Fin 8) (hu : u ≠ a ∧ u ≠ b) (hv : v ≠ a ∧ v ≠ b) :
    ∃ p : Q3.Walk u v, ∀ x ∈ p.support, x ≠ a ∧ x ≠ b :=
  to_walk (stp_ok a b u _ _ (all_reach a b u v hu.1 hu.2 hv.1 hv.2)) hu

theorem third (u v : Fin 8) : ∃ a : Fin 8, u ≠ a ∧ v ≠ a := by
  revert u v; decide

theorem kconn : KConnected Q3 3 := by
  refine ⟨by simp, ?_⟩
  intro S hS u v hu hv
  have key : ∃ a b : Fin 8, (∀ x ∈ S, x = a ∨ x = b) ∧ (u ≠ a ∧ u ≠ b) ∧ (v ≠ a ∧ v ≠ b) := by
    have : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases this with h | h | h
    · rw [Finset.card_eq_zero] at h
      subst h
      obtain ⟨a, ha⟩ := third u v
      exact ⟨a, a, by simp, ⟨ha.1, ha.1⟩, ⟨ha.2, ha.2⟩⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨a, a, by simp, ⟨hu, hu⟩, ⟨hv, hv⟩⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
      exact ⟨a, b, by simp, hu, hv⟩
  obtain ⟨a, b, hS, hu', hv'⟩ := key
  obtain ⟨p, hp⟩ := avoid_two a b u v hu' hv'
  refine ⟨p, fun x hx hxS => ?_⟩
  rcases hS x hxS with h | h
  · exact (hp x hx).1 h
  · exact (hp x hx).2 h

theorem no_reach {W : Type} {H : SimpleGraph W} (P : W → Prop) (h : ∀ x y, H.Adj x y → P x → P y)
    {u v : W} (hu : P u) (hv : ¬ P v) : ¬ H.Reachable u v := by
  rintro ⟨p⟩
  revert hu
  induction p with
  | nil => intro hu; exact hv hu
  | cons hadj _ ih => intro hu; exact ih hv (h _ _ hadj hu)

theorem bit_step : ∀ u v x y : Fin 8, u ≠ v → qAdj x y → col x y ≠ col u v →
    x.val / 2 ^ col u v % 2 = u.val / 2 ^ col u v % 2 →
    y.val / 2 ^ col u v % 2 = u.val / 2 ^ col u v % 2 := by
  decide

theorem bit_differ : ∀ u v : Fin 8, u ≠ v →
    ¬ (v.val / 2 ^ col u v % 2 = u.val / 2 ^ col u v % 2) := by
  decide

theorem md : IsMDColoring Q3 f := by
  intro u v huv
  refine ⟨{e | e ∈ Q3.edgeSet ∧ f e = col u v}, fun e he => he.1, ⟨col u v, fun e he => he.2⟩, ?_⟩
  refine no_reach (fun x : Fin 8 => x.val / 2 ^ col u v % 2 = u.val / 2 ^ col u v % 2)
    (fun x y hxy hx => ?_) rfl (bit_differ u v huv)
  rw [SimpleGraph.deleteEdges_adj] at hxy
  obtain ⟨hxy, hn⟩ := hxy
  have hc : col x y ≠ col u v := fun hc => hn ⟨hxy, hc⟩
  exact bit_step u v x y huv hxy hc hx

theorem three_colors : 3 ≤ (Q3.edgeFinset.image f).card := by
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Q3.edgeFinset.image f := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_image]
    rcases hc with rfl | rfl | rfl
    · exact ⟨s(0, 1), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; decide, rfl⟩
    · exact ⟨s(0, 2), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; decide, rfl⟩
    · exact ⟨s(0, 4), by rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; decide, rfl⟩
  exact le_trans (by decide) (Finset.card_le_card hsub)

end OMA.Arxiv200900222Disproof

open OMA.Arxiv200900222Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2009_00222.main) := by
  intro h
  have := h (Fin 8) Q3 3 (by norm_num) kconn f md
  have h3 := three_colors
  simp only [Fintype.card_fin] at this
  omega
