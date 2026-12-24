import OMAReductions.R_Erdos639_erdos_639_variants_exact_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

-- Step Erdos639.erdos_639.variants.exact.R1.H2 of reduction Erdos639.erdos_639.variants.exact.R1.
-- The body below is the ACCEPTED root proof proofs/Erdos639.erdos_639.variants.exact.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported FormalConjectures.ErdosProblems.«639», which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_Erdos639_erdos_639_variants_exact).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).
-- Shortened: only the upper-bound half of the root proof is kept (the attainment half is not needed for H2).

/-! The extremal result is due to Peter Keevash and Benny Sudakov,
“On the number of edges not covered by monochromatic copies of a fixed graph,”
J. Combin. Theory Ser. B 90 (2004), 41–53.
https://people.maths.ox.ac.uk/keevash/papers/nim-edges-journal.pdf

The induction below uses their observation about the colors from the apex
of an uncovered triangle. It counts the remaining edges using a four-vertex core.
-/

namespace OMA

open Finset SimpleGraph Classical

variable {V : Type} {C : Sym2 V → Fin 2} {a b c t u v x y z : V} {r k : Fin 2}

def ClearEdge (C : Sym2 V → Fin 2) (a b : V) : Prop :=
  a ≠ b ∧ ¬ ∃ t, t ≠ a ∧ t ≠ b ∧ C s(a, t) = C s(a, b) ∧ C s(b, t) = C s(a, b)

lemma color_symm : C s(a, b) = C s(b, a) := congrArg C Sym2.eq_swap

lemma clear_symm (h : ClearEdge C a b) : ClearEdge C b a :=
  ⟨h.1.symm, fun ⟨t, p, q, i, j⟩ => h.2 ⟨t, q, p, j.trans color_symm, i.trans color_symm⟩⟩

def uncoveredGraph (C : Sym2 V → Fin 2) : SimpleGraph V where
  Adj := ClearEdge C
  symm.symm _ _ := clear_symm
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma color_eq_of_ne : ∀ r b c : Fin 2, r ≠ b → c ≠ r → c = b := by decide

lemma color_eq_or_eq : ∀ r b c : Fin 2, r ≠ b → c = r ∨ c = b := by decide

lemma no_clear_of_mono (hta : t ≠ a) (htb : t ≠ b) (hab : C s(a, b) = k)
    (hat : C s(a, t) = k) (hbt : C s(b, t) = k) : ¬ ClearEdge C a b :=
  fun h => h.2 ⟨t, hta, htb, hat.trans hab.symm, hbt.trans hab.symm⟩

lemma clear_forces_color (h : ClearEdge C a b) (hta : t ≠ a) (htb : t ≠ b)
    (hab : C s(a, b) = r) (hat : C s(a, t) = r) (hrk : r ≠ k) : C s(b, t) = k :=
  color_eq_of_ne r k _ hrk fun hbt => no_clear_of_mono hta htb hab hat hbt h

lemma uncovered_le {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (Erdos639.uncoveredEdges C).ncard ≤ (uncoveredGraph C).edgeFinset.card := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact Set.ncard_le_ncard fun e => e.ind fun a b h => (mem_edgeSet _).2 ⟨h.1, h.2 a b rfl⟩

lemma clear_pull {W : Type} (f : W ↪ V) {a b : W} (h : ClearEdge C (f a) (f b)) :
    ClearEdge (C ∘ Sym2.map f) a b :=
  ⟨ne_of_apply_ne f h.1, fun ⟨t, p, q, i, j⟩ =>
    h.2 ⟨f t, f.injective.ne p, f.injective.ne q, i, j⟩⟩

theorem mantel_bound [Fintype V] (G : SimpleGraph V) (h : G.CliqueFree 3) :
    G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  have := h.card_edgeFinset_le (r := 2)
  have : (Fintype.card V % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp_all
  omega

/-- At the vertex incident to the two red edges, every edge leaving the triangle is blue. -/
lemma apex_color (hxy : ClearEdge C x y) (hxz : ClearEdge C x z) (hyz : ClearEdge C y z)
    (cxy : C s(x, y) = r) (cxz : C s(x, z) = r) (cyz : C s(y, z) = k)
    (hrk : r ≠ k) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) : C s(x, v) = k :=
  color_eq_of_ne r k _ hrk fun cxv => no_clear_of_mono hvy hvz cyz
    (clear_forces_color hxy hvx hvy cxy cxv hrk) (clear_forces_color hxz hvx hvz cxz cxv hrk) hyz

lemma card_core_edges [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    (G.edgeFinset ∩ S.sym2).card ≤ S.card.choose 2 := by
  rw [← G.filter_edgeFinset_toFinset_subset S, G.card_filter_edgeFinset_toFinset_subset S,
    ← Fintype.card_coe S]
  exact card_edgeFinset_le_card_choose_two

lemma card_core_edges_strict [Fintype V] (G : SimpleGraph V) (S : Finset V) (ha : a ∈ S)
    (hb : b ∈ S) (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    (G.edgeFinset ∩ S.sym2).card < S.card.choose 2 := by
  rw [← G.filter_edgeFinset_toFinset_subset S, G.card_filter_edgeFinset_toFinset_subset S,
    ← Fintype.card_coe S, ← card_edgeFinset_top_eq_card_choose_two]
  refine card_lt_card (edgeFinset_ssubset_edgeFinset.2 (lt_top_iff_ne_top.2 fun h => hn ?_))
  have : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    rw [h]
    exact fun he => hab (congrArg Subtype.val he)
  exact this

lemma card_edges_of_cut [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.edgeFinset.card ≤ (G.edgeFinset ∩ S.sym2).card + ∑ a ∈ Sᶜ, G.degree a := by
  refine (card_le_card fun e he => ?_).trans ((card_union_le _ (Sᶜ.biUnion fun a => G.incidenceFinset a)).trans
    (Nat.add_le_add_left (card_biUnion_le.trans
      (sum_le_sum fun a _ => (G.card_incidenceFinset_eq_degree a).le)) _))
  by_cases hs : e ∈ S.sym2
  · exact mem_union_left _ (mem_inter.2 ⟨he, hs⟩)
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ e, a ∉ S := by simpa [mem_sym2_iff] using hs
  exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_compl.2 haS,
    (mem_incidenceFinset ..).2 ⟨mem_edgeFinset.1 he, ha⟩⟩)

lemma outside_at_most_one_of_same_pair (hrk : r ≠ k) (hva : v ≠ a) (hvb : v ≠ b) (hvu : v ≠ u)
    (cau : C s(a, u) = r) (cav : C s(a, v) = r) (cbu : C s(b, u) = k) (cbv : C s(b, v) = k) :
    ¬ (ClearEdge C a u ∧ ClearEdge C b u) := fun ⟨hau, hbu⟩ =>
  (color_eq_or_eq r k _ hrk).elim (fun c => no_clear_of_mono hva hvu cau cav c hau)
    fun c => no_clear_of_mono hvb hvu cbu cbv c hbu

/-- An additional uncovered edge at the apex leaves at most two edges per outside vertex,
with a possible extra edge offset by a missing edge inside the core. -/
lemma four_core_bound_oriented [Fintype V] (hn : 6 ≤ Fintype.card V)
    (hxy : ClearEdge C x y) (hxz : ClearEdge C x z) (hyz : ClearEdge C y z)
    (hxt : ClearEdge C x t) (hty : t ≠ y) (htz : t ≠ z)
    (cxy : C s(x, y) = r) (cxz : C s(x, z) = r) (cyz : C s(y, z) = k)
    (cyt : C s(y, t) = r) (hrk : r ≠ k) :
    (uncoveredGraph C).edgeFinset.card ≤ 2 * (Fintype.card V - 4) + 6 := by
  let S : Finset V := {x, y, z, t}
  have hS : S.card = 4 := by
    simp [S, card_insert_of_notMem, hxy.1, hxz.1, hyz.1, hxt.1, hty.symm, htz.symm]
  have hU : (Sᶜ).card = Fintype.card V - 4 := by rw [card_compl, hS]
  have outside (s : V) (hs : s ∈ Sᶜ) : s ≠ x ∧ s ≠ y ∧ s ≠ z ∧ s ≠ t := by simpa [S] using hs
  have cxt := apex_color hxy hxz hyz cxy cxz cyz hrk hxt.1.symm hty htz
  have colors (s : V) (hs : s ∈ Sᶜ) : C s(x, s) = k ∧ C s(t, s) = r := by
    obtain ⟨hsx, hsy, hsz, hst⟩ := outside s hs
    have cxs := apex_color hxy hxz hyz cxy cxz cyz hrk hsx hsy hsz
    exact ⟨cxs, clear_forces_color hxt hsx hst cxt cxs hrk.symm⟩
  have no_inside (s : V) (hs : s ∈ Sᶜ) (v : V) (hv : v ∈ Sᶜ) : ¬ (uncoveredGraph C).Adj s v := by
    obtain ⟨hsx, _, _, hst⟩ := outside s hs
    obtain ⟨hvx, _, _, hvt⟩ := outside v hv
    obtain ⟨cxs, cts⟩ := colors s hs
    obtain ⟨cxv, ctv⟩ := colors v hv
    rcases color_eq_or_eq r k _ hrk with c | c
    · exact no_clear_of_mono hst.symm hvt.symm c (color_symm.trans cts) (color_symm.trans ctv)
    · exact no_clear_of_mono hsx.symm hvx.symm c (color_symm.trans cxs) (color_symm.trans cxv)
  have other (s : V) : ∃ u ∈ Sᶜ, u ≠ s := exists_mem_ne (by omega) s
  have max_one_xt (s : V) (hs : s ∈ Sᶜ) : ¬ (ClearEdge C x s ∧ ClearEdge C t s) := by
    obtain ⟨u, hu, hsu⟩ := other s
    exact outside_at_most_one_of_same_pair hrk.symm (outside u hu).1 (outside u hu).2.2.2 hsu
      (colors s hs).1 (colors u hu).1 (colors s hs).2 (colors u hu).2
  let exceptional (s : V) := ClearEdge C y s ∧ ClearEdge C z s
  let E := Sᶜ.filter exceptional
  have exceptional_colors (s : V) (hs : s ∈ Sᶜ) (he : exceptional s) :
      C s(y, s) = k ∧ C s(z, s) = r := by
    obtain ⟨_, hsy, hsz, hst⟩ := outside s hs
    have cys : C s(y, s) = k := color_eq_of_ne r k _ hrk fun cys =>
      no_clear_of_mono hty hst.symm cys cyt (color_symm.trans (colors s hs).2) he.1
    exact ⟨cys, clear_forces_color hyz hsy hsz cyz cys hrk.symm⟩
  have exceptional_forces_red (s : V) (hs : s ∈ Sᶜ) (he : exceptional s)
      (u : V) (hu : u ∈ Sᶜ) (hsu : u ≠ s) : C s(y, u) = r := by
    obtain ⟨_, huy, huz, _⟩ := outside u hu
    obtain ⟨cys, czs⟩ := exceptional_colors s hs he
    exact color_eq_of_ne k r _ hrk.symm fun cyu => outside_at_most_one_of_same_pair hrk.symm
      huy huz hsu cys cyu czs (clear_forces_color hyz huy huz cyz cyu hrk.symm) he
  have hE : E.card ≤ 1 := card_le_one.2 fun s hs u hu => by_contra fun hsu =>
    hrk ((exceptional_forces_red u (mem_filter.1 hu).1 (mem_filter.1 hu).2 s (mem_filter.1 hs).1
      hsu).symm.trans (exceptional_colors s (mem_filter.1 hs).1 (mem_filter.1 hs).2).1)
  have hcore := card_core_edges (uncoveredGraph C) S
  rw [hS] at hcore
  change _ ≤ 6 at hcore
  have hcore_sum : ((uncoveredGraph C).edgeFinset ∩ S.sym2).card + E.card ≤ 6 := by
    rcases E.eq_empty_or_nonempty with he | ⟨s, hs⟩
    · simpa [he] using hcore
    obtain ⟨hs, hes⟩ := mem_filter.1 hs
    obtain ⟨u, hu, hsu⟩ := other s
    have := card_core_edges_strict (uncoveredGraph C) S (a := y) (b := t) (by simp [S]) (by simp [S]) hty.symm
      (no_clear_of_mono (outside u hu).2.1 (outside u hu).2.2.2 cyt
        (exceptional_forces_red s hs hes u hu hsu) (colors u hu).2)
    rw [hS] at this
    change _ < 6 at this
    omega
  have hdeg (s : V) (hs : s ∈ Sᶜ) : (uncoveredGraph C).degree s ≤ 2 + if exceptional s then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := S.filter fun a => ClearEdge C a s) fun a ha => ?_).trans ?_
    · have h := (mem_neighborFinset ..).1 ha
      exact mem_filter.2 ⟨by_contra fun h' => no_inside s hs a (mem_compl.2 h') h, clear_symm h⟩
    rw [card_filter]
    simp only [S, sum_insert (show x ∉ ({y, z, t} : Finset V) by simp [hxy.1, hxz.1, hxt.1]),
      sum_insert (show y ∉ ({z, t} : Finset V) by simp [hyz.1, hty.symm]),
      sum_insert (show z ∉ ({t} : Finset V) by simp [htz.symm]), sum_singleton]
    have hxt' := max_one_xt s hs
    by_cases a : ClearEdge C x s <;> by_cases q : ClearEdge C t s <;>
      by_cases c : ClearEdge C y s <;> by_cases d : ClearEdge C z s <;>
      simp [a, q, c, d, exceptional] at hxt' ⊢
  have hsum : (∑ s ∈ Sᶜ, (uncoveredGraph C).degree s) ≤ 2 * (Sᶜ).card + E.card :=
    (sum_le_sum hdeg).trans_eq (by rw [sum_add_distrib, ← card_filter]; simp [E, Nat.mul_comm])
  have htotal := card_edges_of_cut (uncoveredGraph C) S
  omega

lemma four_core_bound [Fintype V] (hn : 6 ≤ Fintype.card V)
    (hxy : ClearEdge C x y) (hxz : ClearEdge C x z) (hyz : ClearEdge C y z)
    (hxt : ClearEdge C x t) (hty : t ≠ y) (htz : t ≠ z)
    (cxy : C s(x, y) = r) (cxz : C s(x, z) = r) (cyz : C s(y, z) = k) (hrk : r ≠ k) :
    (uncoveredGraph C).edgeFinset.card ≤ 2 * (Fintype.card V - 4) + 6 := by
  by_cases c : C s(y, t) = r
  · exact four_core_bound_oriented hn hxy hxz hyz hxt hty htz cxy cxz cyz c hrk
  · exact four_core_bound_oriented hn hxz hxy (clear_symm hyz) hxt htz hty cxz cxy
      (color_symm.trans cyz) (clear_forces_color hyz hty htz cyz (color_eq_of_ne r k _ hrk c)
        hrk.symm) hrk

def MonoTriangle (C : Sym2 V → Fin 2) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ k, C s(a, b) = k ∧ C s(a, c) = k ∧ C s(b, c) = k

lemma one_triangle_six [Fintype V] (hV : Fintype.card V = 6) (C : Sym2 V → Fin 2) :
    ∃ a b c, MonoTriangle C a b c := by
  let g : Fin 6 ≃ V := Fintype.equivOfCardEq (by simp [hV])
  have hp : ∀ k : Fin 5 → Fin 2, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      k a = k b ∧ k a = k c := by decide
  obtain ⟨i, j, l, hij, hil, hjl, cij, cil⟩ := hp fun i => C s(g 0, g i.succ)
  have hx (i : Fin 5) : g 0 ≠ g i.succ := g.injective.ne (Fin.succ_ne_zero i).symm
  have hne {i j : Fin 5} (h : i ≠ j) : g i.succ ≠ g j.succ :=
    g.injective.ne ((Fin.succ_injective _).ne h)
  let a := g i.succ
  let b := g j.succ
  let c := g l.succ
  let r := C s(g 0, a)
  by_cases cab : C s(a, b) = r
  · exact ⟨_, a, b, hx i, hx j, hne hij, r, rfl, cij.symm, cab⟩
  by_cases cac : C s(a, c) = r
  · exact ⟨_, a, c, hx i, hx l, hne hil, r, rfl, cil.symm, cac⟩
  by_cases cbc : C s(b, c) = r
  · exact ⟨_, b, c, hx j, hx l, hne hjl, r, cij.symm, cil.symm, cbc⟩
  exact ⟨a, b, c, hne hij, hne hil, hne hjl, _, rfl,
    color_eq_of_ne r _ _ (Ne.symm cab) cac, color_eq_of_ne r _ _ (Ne.symm cab) cbc⟩

lemma shared_opposite : ∀ r a b c a' b' c' : Fin 2,
      ((¬ (a = r ∧ b = r)) ∧ (¬ (a = r ∧ c = r)) ∧ (¬ (b = r ∧ c = r))) →
      ((¬ (a' = r ∧ b' = r)) ∧ (¬ (a' = r ∧ c' = r)) ∧ (¬ (b' = r ∧ c' = r))) →
      (a ≠ r ∧ a' ≠ r) ∨ (b ≠ r ∧ b' ≠ r) ∨ (c ≠ r ∧ c' ≠ r) := by
  intros
  tauto

/-- If the first triangle were unique, every outside vertex would have at least two links
of the other color to it. The three outside vertices would then form a second triangle. -/
lemma two_triangles_six [Fintype V] (hV : Fintype.card V = 6) (C : Sym2 V → Fin 2)
    (hT : MonoTriangle C a b c) : ∃ d e f, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ MonoTriangle C d e f := by
  obtain ⟨hab, hac, hbc, r, cab, cac, cbc⟩ := hT
  let U : Finset V := {a, b, c}ᶜ
  have hU : U.card = 3 := by
    rw [card_compl, hV]
    simp [card_insert_of_notMem, hab, hac, hbc]
  have hout (d : V) (hd : d ∈ U) : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [U] using hd
  by_contra hnone
  have hno (d e f : V) (hd : d ∈ U) : ¬ MonoTriangle C d e f := fun ht =>
    hnone ⟨d, e, f, (hout d hd).1, (hout d hd).2.1, (hout d hd).2.2, ht⟩
  have at_most_one (d : V) (hd : d ∈ U) :
      (¬ (C s(d, a) = r ∧ C s(d, b) = r)) ∧ (¬ (C s(d, a) = r ∧ C s(d, c) = r)) ∧
      (¬ (C s(d, b) = r ∧ C s(d, c) = r)) := by
    obtain ⟨hda, hdb, hdc⟩ := hout d hd
    exact ⟨fun ⟨cda, cdb⟩ => hno d a b hd ⟨hda, hdb, hab, r, cda, cdb, cab⟩,
      fun ⟨cda, cdc⟩ => hno d a c hd ⟨hda, hdc, hac, r, cda, cdc, cac⟩,
      fun ⟨cdb, cdc⟩ => hno d b c hd ⟨hdb, hdc, hbc, r, cdb, cdc, cbc⟩⟩
  have cout (d e : V) (hd : d ∈ U) (he : e ∈ U) (hne : d ≠ e) : C s(d, e) = r := by
    by_contra hk
    obtain ⟨hda, hdb, hdc⟩ := hout d hd
    obtain ⟨hea, heb, hec⟩ := hout e he
    have hcommon (v : V) (hdv : d ≠ v) (hev : e ≠ v)
        (cdv : C s(d, v) ≠ r) (cev : C s(e, v) ≠ r) : False :=
      hno d e v hd ⟨hne, hdv, hev, _, rfl,
        color_eq_of_ne r _ _ (Ne.symm hk) cdv, color_eq_of_ne r _ _ (Ne.symm hk) cev⟩
    rcases shared_opposite r _ _ _ _ _ _ (at_most_one d hd) (at_most_one e he) with h | h | h
    · exact hcommon a hda hea h.1 h.2
    · exact hcommon b hdb heb h.1 h.2
    · exact hcommon c hdc hec h.1 h.2
  obtain ⟨d, e, f, hde, hdf, hef, hUE⟩ := card_eq_three.1 hU
  have hd : d ∈ U := by simp [hUE]
  have he : e ∈ U := by simp [hUE]
  have hf : f ∈ U := by simp [hUE]
  exact hno d e f hd ⟨hde, hdf, hef, r, cout d e hd he hde, cout d f hd hf hdf,
    cout e f he hf hef⟩

lemma six_upper [Fintype V] (hV : Fintype.card V = 6) (C : Sym2 V → Fin 2) :
    (uncoveredGraph C).edgeFinset.card ≤ 10 := by
  obtain ⟨a, b, c, ht⟩ := one_triangle_six hV C
  obtain ⟨d, e, f, hda, hdb, hdc, hde, hdf, hef, k, cde, cdf, cef⟩ := two_triangles_six hV C ht
  obtain ⟨hab, hac, hbc, r, cab, cac, cbc⟩ := ht
  let D : Finset (Sym2 V) := {s(a, b), s(a, c), s(b, c), s(d, e), s(d, f)}
  have hD : D.card = 5 := by
    simp [D, card_insert_of_notMem, hab, hac, hbc, hda.symm, hdb.symm, hdc.symm, hdf, hef]
  have hdisj : Disjoint (uncoveredGraph C).edgeFinset D := by
    refine disjoint_left.2 fun g hg hDg => ?_
    simp only [D, mem_insert, mem_singleton] at hDg
    rcases hDg with rfl | rfl | rfl | rfl | rfl
    · exact no_clear_of_mono hac.symm hbc.symm cab cac cbc (mem_edgeFinset.1 hg)
    · exact no_clear_of_mono hab.symm hbc cac cab (color_symm.trans cbc) (mem_edgeFinset.1 hg)
    · exact no_clear_of_mono hab hac cbc (color_symm.trans cab) (color_symm.trans cac)
        (mem_edgeFinset.1 hg)
    · exact no_clear_of_mono hdf.symm hef.symm cde cdf cef (mem_edgeFinset.1 hg)
    · exact no_clear_of_mono hde.symm hef cdf cde (color_symm.trans cef) (mem_edgeFinset.1 hg)
  have hle := card_le_card (union_subset (edgeFinset_mono (le_top : uncoveredGraph C ≤ ⊤))
    (show D ⊆ (⊤ : SimpleGraph V).edgeFinset by simp [D, insert_subset_iff, hab, hac, hbc, hde, hdf]))
  rw [card_union_of_disjoint hdisj, hD, card_edgeFinset_top_eq_card_choose_two, hV] at hle
  change _ + 5 ≤ 15 at hle
  omega

lemma mixed_triangle_colors : ∀ p q r : Fin 2, ¬ (p = q ∧ p = r) →
      (p = q ∧ p ≠ r) ∨ (p = r ∧ p ≠ q) ∨ (q = r ∧ q ≠ p) := by decide

lemma uncovered_triangle (h : ¬ (uncoveredGraph C).CliqueFree 3) :
    ∃ x y z, ClearEdge C x y ∧ ClearEdge C x z ∧ ClearEdge C y z ∧
      C s(x, y) = C s(x, z) ∧ C s(x, y) ≠ C s(y, z) := by
  obtain ⟨T, hT⟩ : ∃ T, (uncoveredGraph C).IsNClique 3 T := by simpa [CliqueFree] using h
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 hT
  have hab : ClearEdge C a b := hab
  have hac : ClearEdge C a c := hac
  have hbc : ClearEdge C b c := hbc
  rcases mixed_triangle_colors _ _ _ fun ⟨h₁, h₂⟩ =>
    no_clear_of_mono hac.1.symm hbc.1.symm rfl h₁.symm h₂.symm hab with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨a, b, c, hab, hac, hbc, h₁, h₂⟩
  · exact ⟨b, a, c, clear_symm hab, hbc, hac, color_symm.trans h₁,
      fun he => h₂ (color_symm.trans he)⟩
  · exact ⟨c, a, b, clear_symm hac, clear_symm hbc, hab, color_symm.trans (h₁.trans color_symm),
      fun he => h₂ (color_symm.trans he)⟩

theorem upper (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ C : Sym2 V → Fin 2,
    (uncoveredGraph C).edgeFinset.card ≤
      if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro V _ hV C
  split_ifs with h5 h6
  · exact hV ▸ card_edgeFinset_le_card_choose_two
  · exact six_upper (hV.trans h6) C
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hf : (uncoveredGraph C).CliqueFree 3
  · exact hV ▸ mantel_bound _ hf
  obtain ⟨x, y, z, hxy, hxz, hyz, hsame, hdiff⟩ := uncovered_triangle hf
  by_cases he : ∃ t, ClearEdge C x t ∧ t ≠ y ∧ t ≠ z
  · obtain ⟨t, hxt, hty, htz⟩ := he
    have := four_core_bound (by omega) hxy hxz hyz hxt hty htz rfl hsame.symm rfl hdiff
    have : 8 * m ≤ (m + 1) ^ 2 := by nlinarith [show 6 ≤ m by omega]
    omega
  -- Deleting the apex loses at most two edges. The smaller coloring may uncover more.
  have hdegree : (uncoveredGraph C).degree x ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    exact (card_le_card fun t ht => by_contra fun h =>
      he ⟨t, (mem_neighborFinset ..).1 ht, by simpa using h⟩).trans card_le_two
  let S : Set V := {x}ᶜ
  let f : S ↪ V := Function.Embedding.subtype _
  have hS : Fintype.card S = m := by
    change Fintype.card ↥(({x} : Set V)ᶜ) = m
    rw [Fintype.card_compl_set, hV, Fintype.card_unique, Nat.add_sub_cancel]
  have hle := card_le_card (edgeFinset_mono (show (uncoveredGraph C).induce S ≤ uncoveredGraph (C ∘ Sym2.map f)
    from fun _ _ => clear_pull f))
  have hdel := (uncoveredGraph C).card_edgeFinset_induce_compl_singleton x
  rw [card_edgeFinset_deleteIncidenceSet] at hdel
  change #(induce S _).edgeFinset = _ at hdel
  have hp := ih m (by omega) S hS (C ∘ Sym2.map f)
  have : m ^ 2 + 8 ≤ (m + 1) ^ 2 := by nlinarith
  split_ifs at hp with h h'
  · omega
  · subst h'
    omega
  · omega

end OMA

theorem OMA.solution : OMA.R_Erdos639_erdos_639_variants_exact_R1.H2 := by
  exact fun n C => (OMA.uncovered_le C).trans (OMA.upper n _ (Fintype.card_fin n) C)
