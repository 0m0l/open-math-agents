import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The glued graph lives on `Option ({u // u ∈ S ∧ u ≠ v} × Bool)`: `none` is the shared vertex
`v` and the flag names the copy. A cycle can change copy only at `none`, which it meets at most
once, so the projection to `G` is injective on it. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H1
open OMA.S_mse_1688329

variable {V : Type}

/-- Vertices of the glued graph. -/
abbrev Q (S : Finset V) (v : V) : Type := Option ({u : V // u ∈ S ∧ u ≠ v} × Bool)

/-- Projection to the original graph. -/
def pr (S : Finset V) (v : V) : Q S v → V
  | none => v
  | some x => x.1.1

/-- Lying in copy `b`, where the shared vertex lies in both. -/
def inCopy (S : Finset V) (v : V) (b : Bool) : Q S v → Prop
  | none => True
  | some x => x.2 = b

/-- The glued graph. -/
def glue (G : SimpleGraph V) (S : Finset V) (v : V) : SimpleGraph (Q S v) where
  Adj x y := G.Adj (pr S v x) (pr S v y) ∧ ∃ b, inCopy S v b x ∧ inCopy S v b y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl _ h.1⟩

theorem pr_inj {S : Finset V} {v : V} {b : Bool} {x y : Q S v}
    (hx : inCopy S v b x) (hy : inCopy S v b y) (h : pr S v x = pr S v y) : x = y := by
  rcases x with _ | ⟨⟨x, hx1⟩, bx⟩ <;> rcases y with _ | ⟨⟨y, hy1⟩, b'⟩
  · rfl
  · exact absurd h.symm hy1.2
  · exact absurd h hx1.2
  · have h1 : x = y := h
    have h2 : bx = b := hx
    have h3 : b' = b := hy
    subst h1; subst h2; subst h3
    rfl

/-- A path that starts in copy `b` away from the shared vertex and meets the shared vertex only at
its end stays in copy `b`. -/
theorem stay {G : SimpleGraph V} {S : Finset V} {v : V} {b : Bool} :
    ∀ {x y : Q S v} (q : (glue G S v).Walk x y), q.IsPath → (none ∈ q.support → y = none) →
      x ≠ none → inCopy S v b x → ∀ z ∈ q.support, inCopy S v b z
  | x, _, .nil, _, _, _, hb, z, hz => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hb
  | x, y, .cons (v := w) h q, hp, hn, hx, hb, z, hz => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hb
    have hp' := (SimpleGraph.Walk.cons_isPath_iff h q).mp hp
    have hn' : none ∈ q.support → y = none := fun h' => hn (by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h')
    by_cases hw : w = none
    · subst hw
      have hy := hn' q.start_mem_support
      subst hy
      have : q = SimpleGraph.Walk.nil := SimpleGraph.Walk.isPath_iff_eq_nil.mp hp'.1
      rw [this, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      trivial
    · refine stay q hp'.1 hn' hw ?_ z hz
      obtain ⟨c, hc1, hc2⟩ := h.2
      have : c = b := by
        rcases x with _ | x
        · exact absurd rfl hx
        · exact hc1.symm.trans hb
      exact this ▸ hc2

theorem back (G : SimpleGraph V) (S : Finset V) (v : V)
    (h : HasPowerOfTwoCycle (glue G S v)) : HasPowerOfTwoCycle G := by
  classical
  -- a cycle whose start is the shared vertex, if the shared vertex is on it
  have key : ∃ (u : Q S v) (p : (glue G S v).Walk u u) (k : ℕ), p.IsCycle ∧ p.length = 2 ^ k ∧
      (none ∈ p.support → u = none) := by
    obtain ⟨u, p, k, hp, hk⟩ := h
    by_cases hn : none ∈ p.support
    · exact ⟨none, p.rotate none hn, k, hp.rotate hn, by
        rw [SimpleGraph.Walk.length_rotate, hk], fun _ => rfl⟩
    · exact ⟨u, p, k, hp, hk, fun h => absurd h hn⟩
  obtain ⟨u, p, k, hp, hk, hu⟩ := key
  let f : glue G S v →g G := ⟨pr S v, fun h => h.1⟩
  cases p with
  | nil => exact absurd hp SimpleGraph.Walk.not_isCycle_nil
  | @cons _ y _ h q =>
    have hc := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hp
    have hq : q.IsPath := by simpa using hc.1
    have hu' : none ∈ q.support → u = none := fun h' => hu (by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h')
    have hy : y ≠ none := by
      intro hy
      have := hu' (hy ▸ q.start_mem_support)
      exact h.ne (this.trans hy.symm)
    obtain ⟨b, hb⟩ : ∃ b, inCopy S v b y := h.2.imp fun _ h => h.2
    have hall := stay q hq hu' hy hb
    refine ⟨f u, (SimpleGraph.Walk.cons h q).map f, k, ?_, by
      rw [SimpleGraph.Walk.length_map, hk]⟩
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by rw [SimpleGraph.Walk.length_map]; exact hc.2⟩
    have : (q.map f).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact List.Nodup.map_on
        (fun x hx z hz hxz => pr_inj (hall x hx) (hall z hz) hxz) hq.support_nodup
    simpa using this

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1.H1 := by
  intro V _ _ G _ S v hv h3 h2
  classical
  refine ⟨Q S v, inferInstance, inferInstance, ⟨none⟩, glue G S v, Classical.decRel _, ?_, ?_,
    back G S v⟩
  · have h : Fintype.card {u : V // u ∈ S ∧ u ≠ v} = S.card - 1 := by
      rw [← Finset.card_erase_of_mem hv]
      exact Fintype.card_of_subtype _ fun x => by rw [Finset.mem_erase, and_comm]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, h]
    omega
  · -- the section of the projection into copy `b`
    let g : Bool → V → Q S v := fun b t => if h : t ∈ S ∧ t ≠ v then some (⟨t, h⟩, b) else none
    have hg : ∀ b, ∀ t ∈ S, pr S v (g b t) = t ∧ inCopy S v b (g b t) := by
      intro b t ht
      by_cases h : t = v
      · have : g b t = none := dif_neg fun h' => h'.2 h
        rw [this]
        exact ⟨h.symm, trivial⟩
      · have : g b t = some (⟨t, ht, h⟩, b) := dif_pos ⟨ht, h⟩
        rw [this]
        exact ⟨rfl, rfl⟩
    have hadj : ∀ b (x : Q S v), inCopy S v b x → ∀ t ∈ G.neighborFinset (pr S v x) ∩ S,
        (glue G S v).Adj x (g b t) := by
      intro b x hx t ht
      obtain ⟨t1, t2⟩ := Finset.mem_inter.mp ht
      obtain ⟨g1, g2⟩ := hg b t t2
      refine ⟨?_, b, hx, g2⟩
      rw [g1]
      exact (G.mem_neighborFinset _ _).mp t1
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases x with _ | ⟨⟨u, hu⟩, b⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      have hS : ∀ t ∈ G.neighborFinset v ∩ S, t ∈ S ∧ t ≠ v := fun t ht =>
        ⟨(Finset.mem_inter.mp ht).2,
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ht).1).ne.symm⟩
      have e : ∀ b t (ht : t ∈ G.neighborFinset v ∩ S), g b t = some (⟨t, hS t ht⟩, b) :=
        fun b t ht => dif_pos (hS t ht)
      have hthree : ({g true p, g false p, g true q} : Finset (Q S v)).card = 3 := by
        rw [e true p hp, e false p hp, e true q hq]
        refine Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
        · simp
        · simp [hpq]
        · simp
      rw [← hthree]
      refine Finset.card_le_card fun z hz => ?_
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hadj true none trivial p hp
      · exact hadj false none trivial p hp
      · exact hadj true none trivial q hq
    · refine (h3 u hu.1 hu.2).trans (Finset.card_le_card_of_injOn (g b) ?_ ?_)
      · intro t ht
        have := hadj b (some (⟨u, hu⟩, b)) rfl t ht
        exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mpr this)
      · intro s hs t ht hst
        have h1 := (hg b s (Finset.mem_inter.mp (Finset.mem_coe.mp hs)).2).1
        have h4 := (hg b t (Finset.mem_inter.mp (Finset.mem_coe.mp ht)).2).1
        exact h1.symm.trans ((congrArg (pr S v) hst).trans h4)
