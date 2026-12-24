import OMAReductions.R_mo_324422_R1
import Mathlib.Order.Extension.Linear
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Regular total colouring via edge palettes and implication paths
Credit: @qixingyiguan

Graphs of order at most Δ+1 are handled by restricting the parent's odd
complete colouring. On larger bipartite graphs only a proper edge colouring
with Δ colours is needed. In the remaining case we ask for a proper edge
colouring with two free slots per vertex and no contradictory implication
cycle. The choices of slots at different vertices need not be compatible
a priori. We construct compatible choices by ordering predecessor sets.
-/

namespace OMA.R_mo_324422_R1_H2_R1
open OMA.S_mo_324422 (TotalColoring)
open Relation

/-- The bipartite edge-colouring problem. The last two colours are reserved
for vertices. Nonedges can carry arbitrary values, even for Δ = 0. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    G.IsRegularOfDegree Δ → Δ + 1 < Fintype.card V → G.Colorable 2 →
    ∃ c : Sym2 V → Fin (Δ + 2), (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ ∀ e ∈ G.edgeSet, (c e).val < Δ

/-- A condition on edge palettes for the nonbipartite case. The forbidden
configuration consists of two directed paths between opposite slots. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
    G.IsRegularOfDegree Δ → Δ + 1 < Fintype.card V → ¬ G.Colorable 2 →
    ∃ (c : Sym2 V → Fin (Δ + 2)) (s : V → Bool → Fin (Δ + 2)),
      (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ (∀ v, s v false ≠ s v true) ∧
      (∀ e ∈ G.edgeSet, ∀ v ∈ e, ∀ b, c e ≠ s v b) ∧
      ∀ v, ¬ (ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, false) (v, true) ∧
               ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, true) (v, false))

theorem choose_slots {V : Type} {m : ℕ} (G : SimpleGraph V) (s : V → Bool → Fin m)
    (h : ∀ v, ¬ (ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, false) (v, true) ∧
                  ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, true) (v, false))) :
    ∃ b : V → Bool, ∀ u v, G.Adj u v → s u (b u) ≠ s v (b v) := by
  classical
  let P (x : V × Bool) : Set (V × Bool) := {y | ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) y x}
  let r (x : V × Bool) := toLinearExtension (P x)
  have monoStep {x y : V × Bool} (e : G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) : r x ≤ r y := by
    have sub : P x ≤ P y := fun _ hz => ReflTransGen.tail hz e
    exact toLinearExtension.monotone sub
  have diff (v : V) : r (v, false) ≠ r (v, true) := by
    intro he
    have eq : P (v, false) = P (v, true) := he
    apply h v
    constructor
    · change (v, false) ∈ P (v, true)
      rw [← eq]
      exact ReflTransGen.refl
    · change (v, true) ∈ P (v, false)
      rw [eq]
      exact ReflTransGen.refl
  have best (v : V) : ∃ b : Bool, r (v, !b) < r (v, b) := by
    rcases lt_or_gt_of_ne (diff v) with hl | hg
    · exact ⟨true, hl⟩
    · exact ⟨false, hg⟩
  choose b hb using best
  refine ⟨b, ?_⟩
  intro u v huv he
  have step (x y : V) (a : G.Adj x y) (eq : s x (b x) = s y (b y)) :
      r (x, b x) < r (y, b y) := by
    apply lt_of_le_of_lt _ (hb y)
    apply monoStep
    exact ⟨a, by simpa only [Bool.not_not] using eq⟩
  exact (step u v huv he).not_ge (step v u huv.symm he.symm).le

theorem small_order {V : Type} [Fintype V] (G : SimpleGraph V) (Δ : ℕ)
    (h : Fintype.card V ≤ Δ + 1) : Nonempty (TotalColoring G (Fin (Δ + 2))) := by
  obtain ⟨m, hvm, hmo, hm⟩ : ∃ m : ℕ, Fintype.card V ≤ m ∧ Odd m ∧ m ≤ Δ + 2 := by
    obtain ⟨k, hk⟩ := Nat.even_or_odd' (Fintype.card V)
    exact ⟨2 * k + 1, by omega, ⟨k, rfl⟩, by omega⟩
  obtain ⟨c⟩ := OMA.R_mo_324422_R1.oddComplete (Fin m) (by simpa using hmo)
  let i : V ↪ Fin m := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hvm)
  let j := Fin.castLEEmb (show Fintype.card (Fin m) ≤ Δ + 2 by simpa using hm)
  have adj {u v : V} (a : G.Adj u v) : (⊤ : SimpleGraph (Fin m)).Adj (i u) (i v) :=
    SimpleGraph.top_adj _ _ |>.mpr (i.injective.ne a.ne)
  have edge (e : Sym2 V) (he : e ∈ G.edgeSet) :
      Sym2.map i e ∈ (⊤ : SimpleGraph (Fin m)).edgeSet := by
    induction e using Sym2.inductionOn with
    | _ u v => exact adj (u := u) (v := v) he
  have mem {v : V} {e : Sym2 V} (hv : v ∈ e) : i v ∈ Sym2.map i e :=
    Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  refine ⟨{ vertexColor := fun v => j (c.vertexColor (i v))
            edgeColor := fun e => j (c.edgeColor (Sym2.map i e))
            vertex_ne := fun _ _ a => j.injective.ne (c.vertex_ne _ _ (adj a))
            edge_ne := ?_
            incident_ne := fun e he v hv =>
              j.injective.ne (c.incident_ne _ (edge e he) _ (mem hv)) }⟩
  rintro e f he hf hne ⟨v, hv, hw⟩
  exact j.injective.ne (c.edge_ne _ _ (edge e he) (edge f hf)
    ((Sym2.map.injective i.injective).ne hne) ⟨i v, mem hv, mem hw⟩)

theorem main : H1 → H2 → OMA.R_mo_324422_R1.H2 := by
  classical
  intro h₁ h₂ V _ G _ Δ reg _
  by_cases small : Fintype.card V ≤ Δ + 1
  · exact small_order G Δ small
  by_cases bip : G.Colorable 2
  · obtain ⟨c, hc, bound⟩ := h₁ V G Δ reg (lt_of_not_ge small) bip
    obtain ⟨a⟩ := bip
    let p (v : V) : Fin (Δ + 2) := ⟨Δ + (a v).val, by have := (a v).isLt; omega⟩
    refine ⟨{ vertexColor := p, edgeColor := c, vertex_ne := ?_, edge_ne := hc,
              incident_ne := ?_ }⟩
    · intro u v huv heq
      apply a.valid huv
      exact Fin.ext (Nat.add_left_cancel (show Δ + (a u).val = Δ + (a v).val from
        congrArg Fin.val heq))
    · intro e he v _ heq
      have hb := bound e he
      rw [heq] at hb
      exact (Nat.not_lt_of_ge (Nat.le_add_right Δ (a v).val)) hb
  · obtain ⟨c, s, hc, _, free, paths⟩ := h₂ V G Δ reg (lt_of_not_ge small) bip
    obtain ⟨b, proper⟩ := choose_slots G s paths
    exact ⟨{ vertexColor := fun v => s v (b v), edgeColor := c, vertex_ne := proper,
             edge_ne := hc, incident_ne := fun e he v hv => free e he v hv (b v) }⟩

end OMA.R_mo_324422_R1_H2_R1
