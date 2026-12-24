import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! All cycles are followed in one graph `M` on `V`: the graph `G` with the two new edges. The reduced
graph is `M` induced on the vertices other than `u, v`. A cycle through a new edge is cut open there
and closed through the deleted vertex. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_mse_1688329

/-- Cut a cycle open at one of its edges. -/
theorem cut_open {W : Type} [DecidableEq W] {J : SimpleGraph W} {a c u : W} (w : J.Walk u u)
    (hw : w.IsCycle) (he : s(a, c) ∈ w.edges) :
    ∃ q : J.Walk a c, q.IsPath ∧ s(a, c) ∉ q.edges ∧ q.length + 1 = w.length ∧
      ∀ e, e ∈ w.edges ↔ e = s(a, c) ∨ e ∈ q.edges := by
  have ha : a ∈ w.support := w.fst_mem_support_of_mem_edges he
  have hw' := hw.rotate ha
  have hiff : ∀ e, e ∈ (w.rotate a ha).edges ↔ e ∈ w.edges :=
    fun e => (w.rotate_edges a ha).perm.mem_iff
  have he' : s(a, c) ∈ (w.rotate a ha).edges := (hiff _).mpr he
  have hl : (w.rotate a ha).length = w.length := SimpleGraph.Walk.length_rotate _ _ _
  simp only [← hiff]
  clear hiff
  generalize w.rotate a ha = d at hw' he' hl
  cases d with
  | nil => simp at he'
  | @cons _ v _ hv p =>
    obtain ⟨hp, hvp⟩ := (SimpleGraph.Walk.cons_isCycle_iff p hv).mp hw'
    rw [SimpleGraph.Walk.length_cons] at hl
    by_cases hvc : v = c
    · subst hvc
      exact ⟨p.reverse, hp.reverse, by simpa using hvp, by simpa using hl, by simp⟩
    · have hep : s(a, c) ∈ p.edges := by
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
        rcases he' with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd h.symm hvc
          · exact absurd h hv.ne
        · exact h
      have hr : p.reverse.IsPath := hp.reverse
      have hrl : p.reverse.length = p.length := p.length_reverse
      have hre : s(a, c) ∈ p.reverse.edges := by simpa using hep
      have hri : ∀ e, e ∈ p.edges ↔ e ∈ p.reverse.edges := by simp
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, hri]
      clear hri
      generalize p.reverse = r at hr hrl hre
      cases r with
      | nil => simp at hre
      | @cons _ x _ hx r =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hr
        have har : s(a, c) ∉ r.edges := fun h => hr.2 (r.fst_mem_support_of_mem_edges h)
        obtain rfl : c = x := by
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hre
          rcases hre with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact absurd h hx.ne
          · exact absurd h har
        refine ⟨.cons hv r.reverse, ?_, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨hr.1.reverse, by simpa using hr.2⟩
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun h => ?_, by simpa using har⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvc h.symm
          · exact hv.ne h
        · rw [SimpleGraph.Walk.length_cons] at hrl ⊢
          rw [SimpleGraph.Walk.length_reverse]
          omega
        · intro e
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_reverse, List.mem_cons,
            List.mem_reverse]
          tauto

/-- Replace the edge `ab` of a cycle by the path `a z b` through a new vertex `z`. -/
theorem detour {W : Type} [DecidableEq W] {M : SimpleGraph W} {a b z x : W} (w : M.Walk x x)
    (hw : w.IsCycle) (he : s(a, b) ∈ w.edges) (hz : z ∉ w.support) (haz : M.Adj z a)
    (hzb : M.Adj b z) :
    ∃ (y : W) (p : M.Walk y y), p.IsCycle ∧ p.length = w.length + 1 ∧
      ∀ e, e ∈ p.edges ↔ e = s(z, a) ∨ e = s(b, z) ∨ (e ∈ w.edges ∧ e ≠ s(a, b)) := by
  obtain ⟨q, hq, hqe, hql, hqi⟩ := cut_open w hw he
  have hab : a ≠ b := (w.adj_of_mem_edges he).ne
  have hzq : z ∉ q.support := by
    intro h
    have hnn : ¬ q.Nil := fun h => hab h.eq
    obtain ⟨e, he1, he2⟩ := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hnn).mp h
    have := (hqi e).mpr (Or.inr he1)
    obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp he2
    exact hz (w.fst_mem_support_of_mem_edges this)
  have hzqe : ∀ t, s(z, t) ∉ q.edges := fun t h => hzq (q.fst_mem_support_of_mem_edges h)
  have hbz : z ≠ b := hzb.ne.symm
  refine ⟨z, .cons haz (q.concat hzb), ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hq.concat hzq hzb, ?_⟩
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hzqe a h
    · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hbz h
      · exact hab h
  · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, ← hql]
  · intro e
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat, List.concat_eq_append,
      List.mem_cons, List.mem_append, List.mem_singleton, hqi e]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨Or.inr h, fun h' => hqe (h' ▸ h)⟩)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨h | h, h'⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact absurd h h'
      · exact Or.inr (Or.inl h)

variable {V : Type}

/-- `G` with the edges `ab` and `cd`. -/
def M (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
  G ⊔ (SimpleGraph.edge a b ⊔ SimpleGraph.edge c d)

theorem M_old (G : SimpleGraph V) (a b c d : V) (e : Sym2 V) (he : e ∈ (M G a b c d).edgeSet)
    (h1 : e ≠ s(a, b)) (h2 : e ≠ s(c, d)) : e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ x y =>
    have h : (M G a b c d).Adj x y := he
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
    · exact h
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with h | h
    · exact absurd ((SimpleGraph.adj_edge a b).mp h).1.symm h1
    · exact absurd ((SimpleGraph.adj_edge c d).mp h).1.symm h2

/-- A vertex on an edge of a cycle is on the cycle. -/
theorem supp_edge {G : SimpleGraph V} {x z : V} (p : G.Walk x x) (hp : p.IsCycle)
    (h : z ∈ p.support) : ∃ t, s(z, t) ∈ p.edges := by
  obtain ⟨e, he1, he2⟩ :=
    (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp h
  obtain ⟨t, rfl⟩ := Sym2.mem_iff_exists.mp he2
  exact ⟨t, he1⟩

theorem cycles [DecidableEq V] (G : SimpleGraph V) {u v a b c d : V} (huv : G.Adj u v)
    (hua : G.Adj u a) (hub : G.Adj u b) (hvc : G.Adj v c) (hvd : G.Adj v d) (hav : a ≠ v)
    (hbv : b ≠ v) (hcu : c ≠ u) (hdu : d ≠ u) (hne : s(a, b) ≠ s(c, d)) {x : V}
    (w : (M G a b c d).Walk x x) (hw : w.IsCycle) (hu : u ∉ w.support) (hv : v ∉ w.support)
    {k : ℕ} (hk : w.length = 2 ^ k) :
    HasPowerOfTwoCycle G ∨ ∃ (x : V) (p : G.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧
      s(u, v) ∉ p.edges ∧ ((p.length = 2 ^ k + 1 ∧ (u ∉ p.support ∨ v ∉ p.support)) ∨
        (p.length = 2 ^ k + 2 ∧ u ∈ p.support ∧ v ∈ p.support)) := by
  have hGM : ∀ {x y}, G.Adj x y → (M G a b c d).Adj x y :=
    fun h => (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)
  have hk2 : 2 ≤ k := by
    have h3 := hw.three_le_length
    by_contra h
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hue : ∀ t, s(u, t) ∉ w.edges := fun t h => hu (w.fst_mem_support_of_mem_edges h)
  have hve : ∀ t, s(v, t) ∉ w.edges := fun t h => hv (w.fst_mem_support_of_mem_edges h)
  -- a cycle of `M` without new edges is a cycle of `G`
  have back : ∀ (y : V) (p : (M G a b c d).Walk y y), p.IsCycle → s(a, b) ∉ p.edges →
      s(c, d) ∉ p.edges → ∃ p' : G.Walk y y, p'.IsCycle ∧ p'.length = p.length ∧
        p'.edges = p.edges ∧ p'.support = p.support := by
    intro y p hp h1 h2
    have ht : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e h =>
      M_old G a b c d e (p.edges_subset_edgeSet h) (fun h' => h1 (h' ▸ h)) (fun h' => h2 (h' ▸ h))
    exact ⟨p.transfer G ht, hp.transfer ht, p.length_transfer ht, p.edges_transfer ht,
      p.support_transfer ht⟩
  by_cases h1 : s(a, b) ∈ w.edges
  · obtain ⟨y, p, hp, hpl, hpe⟩ := detour w hw h1 hu (hGM hua) (hGM hub.symm)
    have hvp : v ∉ p.support := by
      intro h
      obtain ⟨t, ht⟩ := supp_edge p hp h
      rcases (hpe _).mp ht with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact huv.ne h.symm
        · exact hav h.symm
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hbv h.symm
        · exact huv.ne h.symm
      · exact hve t h.1
    have habp : s(a, b) ∉ p.edges := by
      intro h
      rcases (hpe _).mp h with h | h | h
      · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
        · exact hua.ne h.symm
        · exact hub.ne h.symm
      · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hub.ne h.symm
        · exact hua.ne h.symm
      · exact h.2 rfl
    by_cases h2 : s(c, d) ∈ w.edges
    · have h2' : s(c, d) ∈ p.edges := (hpe _).mpr (Or.inr (Or.inr ⟨h2, hne.symm⟩))
      obtain ⟨z, r, hr, hrl, hre⟩ := detour p hp h2' hvp (hGM hvc) (hGM hvd.symm)
      have hcv := hvc.ne
      have hdv := hvd.ne
      have hab' : s(a, b) ∉ r.edges := by
        intro h
        rcases (hre _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hav h
          · exact hbv h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hbv h
          · exact hav h
        · exact habp h.1
      have hcd' : s(c, d) ∉ r.edges := by
        intro h
        rcases (hre _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hcv h.symm
          · exact hdv h.symm
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hdv h.symm
          · exact hcv h.symm
        · exact h.2 rfl
      obtain ⟨r', hr', hl', he', hs'⟩ := back z r hr hab' hcd'
      refine Or.inr ⟨z, r', k, hr', hk2, ?_, Or.inr ⟨by omega, ?_, ?_⟩⟩
      · rw [he']
        intro h
        rcases (hre _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact huv.ne h
          · exact hcu h.symm
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hdu h.symm
          · exact huv.ne h
        · exact hvp (p.snd_mem_support_of_mem_edges h.1)
      · rw [hs']
        have h3 : s(u, a) ∈ r.edges := by
          refine (hre _).mpr (Or.inr (Or.inr ⟨(hpe _).mpr (Or.inl rfl), ?_⟩))
          intro h
          rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hcu h.symm
          · exact hdu h.symm
        exact r.fst_mem_support_of_mem_edges h3
      · rw [hs']
        have h3 : s(v, c) ∈ r.edges := (hre _).mpr (Or.inl rfl)
        exact r.fst_mem_support_of_mem_edges h3
    · have h2' : s(c, d) ∉ p.edges := by
        intro h
        rcases (hpe _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hcu h
          · exact hdu h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hdu h
          · exact hcu h
        · exact h2 h.1
      obtain ⟨p', hp', hl', he', hs'⟩ := back y p hp habp h2'
      refine Or.inr ⟨y, p', k, hp', hk2, ?_, Or.inl ⟨by omega, Or.inr (by rwa [hs'])⟩⟩
      rw [he']
      exact fun h => hvp (p.snd_mem_support_of_mem_edges h)
  · by_cases h2 : s(c, d) ∈ w.edges
    · obtain ⟨y, p, hp, hpl, hpe⟩ := detour w hw h2 hv (hGM hvc) (hGM hvd.symm)
      have hup : u ∉ p.support := by
        intro h
        obtain ⟨t, ht⟩ := supp_edge p hp h
        rcases (hpe _).mp ht with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact huv.ne h
          · exact hcu h.symm
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hdu h.symm
          · exact huv.ne h
        · exact hue t h.1
      have hcd' : s(c, d) ∉ p.edges := by
        intro h
        rcases (hpe _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hvc.ne h.symm
          · exact hvd.ne h.symm
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvd.ne h.symm
          · exact hvc.ne h.symm
        · exact h.2 rfl
      have hab' : s(a, b) ∉ p.edges := by
        intro h
        rcases (hpe _).mp h with h | h | h
        · rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hav h
          · exact hbv h
        · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
          · exact hbv h
          · exact hav h
        · exact h1 h.1
      obtain ⟨p', hp', hl', he', hs'⟩ := back y p hp hab' hcd'
      refine Or.inr ⟨y, p', k, hp', hk2, ?_, Or.inl ⟨by omega, Or.inl (by rwa [hs'])⟩⟩
      rw [he']
      exact fun h => hup (p.fst_mem_support_of_mem_edges h)
    · obtain ⟨w', hw', hl', -, -⟩ := back x w hw h1 h2
      exact Or.inl ⟨x, w', k, hw', hl'.trans hk⟩

/-- The two ends of a new edge replace the deleted neighbours. -/
theorem degree_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v a b c d : V} (hNu : ∀ t, G.Adj u t ↔ t = v ∨ t = a ∨ t = b)
    (hNv : ∀ t, G.Adj v t ↔ t = u ∨ t = c ∨ t = d) (habn : a ≠ b) (hcdn : c ≠ d)
    (hav : a ≠ v) (hbv : b ≠ v) (hcu : c ≠ u) (hdu : d ≠ u) (hab : ¬ G.Adj a b)
    (hcd : ¬ G.Adj c d) (hne : s(a, b) ≠ s(c, d))
    (J : SimpleGraph {x // x ≠ u ∧ x ≠ v}) [DecidableRel J.Adj]
    (hJ : ∀ x y, J.Adj x y ↔ (M G a b c d).Adj x.1 y.1) (x : {x // x ≠ u ∧ x ≠ v}) :
    G.degree x.1 ≤ J.degree x := by
  obtain ⟨x, hxu, hxv⟩ := x
  have hua : G.Adj u a := (hNu a).mpr (Or.inr (Or.inl rfl))
  have hub : G.Adj u b := (hNu b).mpr (Or.inr (Or.inr rfl))
  have hvc : G.Adj v c := (hNv c).mpr (Or.inr (Or.inl rfl))
  have hvd : G.Adj v d := (hNv d).mpr (Or.inr (Or.inr rfl))
  have hMG : ∀ {x y}, G.Adj x y → (M G a b c d).Adj x y :=
    fun h => (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl h)
  have hMab : (M G a b c d).Adj a b := (SimpleGraph.sup_adj _ _ _ _).mpr
    (Or.inr ((SimpleGraph.sup_adj _ _ _ _).mpr
      (Or.inl ((SimpleGraph.adj_edge a b).mpr ⟨rfl, habn⟩))))
  have hMcd : (M G a b c d).Adj c d := (SimpleGraph.sup_adj _ _ _ _).mpr
    (Or.inr ((SimpleGraph.sup_adj _ _ _ _).mpr
      (Or.inr ((SimpleGraph.adj_edge c d).mpr ⟨rfl, hcdn⟩))))
  -- the partner of `x` at `u`, and at `v`
  have pu : G.Adj x u → ∃ t, (t ≠ u ∧ t ≠ v) ∧ (M G a b c d).Adj x t ∧ ¬ G.Adj x t ∧
      s(x, t) = s(a, b) := by
    intro h
    rcases (hNu x).mp h.symm with rfl | rfl | rfl
    · exact absurd rfl hxv
    · exact ⟨b, ⟨hub.ne.symm, hbv⟩, hMab, hab, rfl⟩
    · exact ⟨a, ⟨hua.ne.symm, hav⟩, hMab.symm, fun h => hab h.symm, Sym2.eq_swap⟩
  have pv : G.Adj x v → ∃ t, (t ≠ u ∧ t ≠ v) ∧ (M G a b c d).Adj x t ∧ ¬ G.Adj x t ∧
      s(x, t) = s(c, d) := by
    intro h
    rcases (hNv x).mp h.symm with rfl | rfl | rfl
    · exact absurd rfl hxu
    · exact ⟨d, ⟨hdu, hvd.ne.symm⟩, hMcd, hcd, rfl⟩
    · exact ⟨c, ⟨hcu, hvc.ne.symm⟩, hMcd.symm, fun h => hcd h.symm, Sym2.eq_swap⟩
  have key : ∀ t : V, ∃ t' : V, G.Adj x t → ((t' ≠ u ∧ t' ≠ v) ∧ (M G a b c d).Adj x t') ∧
      ((t = u ∧ ¬ G.Adj x t' ∧ s(x, t') = s(a, b)) ∨
        (t = v ∧ ¬ G.Adj x t' ∧ s(x, t') = s(c, d)) ∨ (t' = t ∧ G.Adj x t')) := by
    intro t
    by_cases h : G.Adj x t
    · by_cases htu : t = u
      · subst htu
        obtain ⟨t', h1, h2, h3, h4⟩ := pu h
        exact ⟨t', fun _ => ⟨⟨h1, h2⟩, Or.inl ⟨rfl, h3, h4⟩⟩⟩
      by_cases htv : t = v
      · subst htv
        obtain ⟨t', h1, h2, h3, h4⟩ := pv h
        exact ⟨t', fun _ => ⟨⟨h1, h2⟩, Or.inr (Or.inl ⟨rfl, h3, h4⟩)⟩⟩
      · exact ⟨t, fun _ => ⟨⟨⟨htu, htv⟩, hMG h⟩, Or.inr (Or.inr ⟨rfl, h⟩)⟩⟩
    · exact ⟨t, fun h' => absurd h' h⟩
  choose f hf using key
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t ht
    have ht' : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_coe.mp ht)
    obtain ⟨⟨h1, h2⟩, -⟩ := hf t ht'
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr
      ⟨⟨f t, h1⟩, (J.mem_neighborFinset _ _).mpr ((hJ _ _).mpr h2), rfl⟩)
  · intro s hs t ht hst
    have hs' : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_coe.mp hs)
    have ht' : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_coe.mp ht)
    have h1 := (hf s hs').2
    have h2 := (hf t ht').2
    rw [← hst] at h2
    rcases h1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;>
      rcases h2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · exact a1.trans b1.symm
    · exact absurd (a3.symm.trans b3) hne
    · exact absurd b2 a2
    · exact absurd (b3.symm.trans a3) hne
    · exact a1.trans b1.symm
    · exact absurd b2 a2
    · exact absurd a2 b2
    · exact absurd a2 b2
    · exact a1.symm.trans b1

theorem three_distinct [DecidableEq V] {x y z : V} (h : ({x, y, z} : Finset V).card = 3) :
    y ≠ x ∧ z ≠ x ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at h
    have := Finset.card_le_two (a := y) (b := z)
    omega
  · rintro rfl
    rw [Finset.insert_eq_of_mem (by simp)] at h
    have := Finset.card_le_two (a := y) (b := z)
    omega
  · rintro rfl
    rw [Finset.pair_eq_singleton] at h
    have := Finset.card_le_two (a := x) (b := y)
    omega

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ u v a b c d hdeg hu hv hNu hNv hab hcd hne
  have hu3 := hu
  have hv3 := hv
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu] at hu3
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv] at hv3
  obtain ⟨hav, hbv, habn⟩ := three_distinct hu3
  obtain ⟨hcu, hdu, hcdn⟩ := three_distinct hv3
  have hNu' : ∀ t, G.Adj u t ↔ t = v ∨ t = a ∨ t = b := by
    intro t
    rw [← SimpleGraph.mem_neighborFinset, hNu]
    simp
  have hNv' : ∀ t, G.Adj v t ↔ t = u ∨ t = c ∨ t = d := by
    intro t
    rw [← SimpleGraph.mem_neighborFinset, hNv]
    simp
  have huv : G.Adj u v := (hNu' v).mpr (Or.inl rfl)
  have hua : G.Adj u a := (hNu' a).mpr (Or.inr (Or.inl rfl))
  have hub : G.Adj u b := (hNu' b).mpr (Or.inr (Or.inr rfl))
  have hvc : G.Adj v c := (hNv' c).mpr (Or.inr (Or.inl rfl))
  have hvd : G.Adj v d := (hNv' d).mpr (Or.inr (Or.inr rfl))
  refine ⟨{x // x ≠ u ∧ x ≠ v}, inferInstance, inferInstance, ⟨⟨a, hua.ne.symm, hav⟩⟩,
    (M G a b c d).comap Subtype.val, Classical.decRel _, ?_, ?_, ?_⟩
  · have h1 : Fintype.card {x // x ≠ u ∧ x ≠ v} = (Finset.univ \ ({u, v} : Finset V)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext t
      simp
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset V))
    rw [Finset.card_pair huv.ne, Finset.card_univ] at h2
    rw [h1, h2]
  · intro x
    exact (hdeg x.1 x.2.1 x.2.2).trans (degree_le G hNu' hNv' habn hcdn hav hbv hcu hdu hab hcd hne
      _ (fun _ _ => Iff.rfl) x)
  · rintro ⟨x, w, k, hw, hk⟩
    let f : (M G a b c d).comap (Subtype.val : {x // x ≠ u ∧ x ≠ v} → V) →g M G a b c d :=
      ⟨Subtype.val, fun h => h⟩
    have hs : ∀ z ∈ (w.map f).support, z ≠ u ∧ z ≠ v := by
      intro z hz
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact y.2
    exact cycles G huv hua hub hvc hvd hav hbv hcu hdu hne (w.map f)
      (hw.map Subtype.val_injective) (fun h => (hs u h).1 rfl) (fun h => (hs v h).2 rfl)
      (by rw [SimpleGraph.Walk.length_map, hk])
