import OMAStatements.S_mo_481653
import Mathlib

namespace MO481653

open SimpleGraph Set
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem trail_length_le {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  have he : hp.edgesFinset ⊆ G.edgeFinset := by
    intro e he
    change e ∈ p.edges at he
    exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  rw [← p.length_edges]
  exact Finset.card_le_card he

private theorem exists_longest_trail (G : SimpleGraph V) (x : V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length := by
  let P (n : ℕ) := ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n
  have h0 : P 0 := ⟨x, x, .nil, by simp, rfl⟩
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec
    (n := G.edgeFinset.card) (Nat.zero_le _) h0
  refine ⟨u, v, p, hp, ?_⟩
  intro a b q hq
  rw [hlen]
  exact Nat.le_findGreatest (trail_length_le hq) (show P q.length from ⟨a, b, q, hq, rfl⟩)

omit [Fintype V] in
private theorem longest_trail_start_incident {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (hm : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length)
    {w : V} (h : G.Adj u w) : s(u, w) ∈ p.edges := by
  by_contra hn
  have htrail : (Walk.cons h.symm p).IsTrail := by
    rw [Walk.isTrail_cons]
    refine ⟨hp, ?_⟩
    rwa [Sym2.eq_swap]
  have hle := hm w v (.cons h.symm p) htrail
  simp at hle

private theorem longest_trail_closed {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (he : Even (G.degree u))
    (hm : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length) : u = v := by
  have hfin : hp.edgesFinset.filter (u ∈ ·) = G.incidenceFinset u := by
    ext e
    rw [Finset.mem_filter, G.mem_incidenceFinset]
    change e ∈ p.edges ∧ u ∈ e ↔ e ∈ G.edgeSet ∧ u ∈ e
    constructor
    · exact fun ⟨ha, hb⟩ => ⟨p.edges_subset_edgeSet ha, hb⟩
    · rintro ⟨he, hu⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
      exact ⟨longest_trail_start_incident hp hm (G.mem_edgeSet.mp he), hu⟩
  have hc : p.edges.countP (fun e => u ∈ e) = G.degree u := by
    rw [← G.card_incidenceFinset_eq_degree, ← hfin]
    change _ = (Multiset.filter (fun e => u ∈ e) (↑p.edges : Multiset (Sym2 V))).card
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  have h := (hp.even_countP_edges_iff u).mp (hc ▸ he)
  by_contra huv
  exact (h huv).1 rfl

theorem exists_eulerCircuit_of_even_degrees (G : SimpleGraph V) (x : V)
    (hconn : G.Preconnected) (he : ∀ v, Even (G.degree v)) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsEulerian := by
  obtain ⟨u, v, p, hp, hm⟩ := exists_longest_trail G x
  have huv := longest_trail_closed hp (he u) hm
  subst v
  have hcover {a b : V} (ha : a ∈ p.support) (hab : G.Adj a b) : s(a, b) ∈ p.edges := by
    let q := p.rotate a ha
    have hr : q.edges ~r p.edges := p.rotate_edges a ha
    have ht : q.IsTrail := by
      rw [Walk.isTrail_def]
      exact hr.perm.nodup_iff.mpr hp.edges_nodup
    have hlen : q.length = p.length := by
      simpa only [Walk.length_edges] using hr.perm.length_eq
    have hmax (c d : V) (w : G.Walk c d) (hw : w.IsTrail) : w.length ≤ q.length :=
      hlen.symm ▸ hm c d w hw
    exact hr.perm.mem_iff.mp (longest_trail_start_incident ht hmax hab)
  have hall (a : V) : a ∈ p.support := by
    have hreach := hconn u a
    rw [reachable_eq_reflTransGen] at hreach
    induction hreach with
    | refl => simp
    | tail _ hab ha =>
      have hm := hcover ha hab
      exact p.snd_mem_support_of_mem_edges hm
  refine ⟨u, p, hp.isEulerian_of_forall_mem ?_⟩
  intro e he
  induction e using Sym2.ind with
  | h a b => exact hcover (hall a) (G.mem_edgeSet.mp he)

private def alternateEdges {α : Type*} : List α → List α
  | [] => []
  | [e] => [e]
  | e :: _ :: es => e :: alternateEdges es

private theorem alternateEdges_sublist {α : Type*} (es : List α) : List.Sublist (alternateEdges es) es := by
  match es with
  | [] => exact .slnil
  | [_] => exact List.Sublist.refl _
  | e :: d :: es => exact ((alternateEdges_sublist es).cons d).cons_cons e

omit [Fintype V] in
private theorem count_alternate_edges {u v : V} (p : G.Walk u v) (h : Even p.length) (x : V) :
    2 * (alternateEdges p.edges).countP (fun e => x ∈ e) + (if x = v then 1 else 0) =
      p.edges.countP (fun e => x ∈ e) + (if x = u then 1 else 0) := by
  have aux (n : ℕ) : ∀ {a c : V} (q : G.Walk a c), q.length = n → Even n →
      2 * (alternateEdges q.edges).countP (fun e => x ∈ e) + (if x = c then 1 else 0) =
        q.edges.countP (fun e => x ∈ e) + (if x = a then 1 else 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a c q hn he
      cases q with
      | nil => simp [alternateEdges]
      | cons hab q =>
        rename_i b
        cases q with
        | nil => subst n; simp at he
        | cons hbd q =>
          rename_i d
          have hlt : q.length < n := by simp at hn; omega
          have hev : Even q.length := by simpa [← hn, Nat.even_add_one] using he
          have hq := ih q.length hlt q rfl hev
          simp only [Walk.edges_cons]
          rw [alternateEdges]
          simp only [List.countP_cons, decide_eq_true_eq, Sym2.mem_iff]
          have hstep : (if x = a ∨ x = b then 1 else 0 : ℕ) + (if x = d then 1 else 0) =
              (if x = b ∨ x = d then 1 else 0) + (if x = a then 1 else 0) := by
            have hne1 := hab.ne
            have hne2 := hbd.ne
            by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hd : x = d <;> simp_all
          omega
  exact aux p.length p rfl h

private theorem degree_eq_countP_of_edges (H : SimpleGraph V) (es : List (Sym2 V))
    (hn : es.Nodup) (he : ∀ e, e ∈ es ↔ e ∈ H.edgeSet) (x : V) :
    H.degree x = es.countP (fun e => x ∈ e) := by
  let s : Finset (Sym2 V) := ⟨es, hn⟩
  have hh : s.filter (x ∈ ·) = H.incidenceFinset x := by
    ext e
    rw [Finset.mem_filter, H.mem_incidenceFinset]
    change e ∈ es ∧ x ∈ e ↔ e ∈ H.edgeSet ∧ x ∈ e
    rw [he e]
  rw [← H.card_incidenceFinset_eq_degree, ← hh]
  change (Multiset.filter (fun e => x ∈ e) (es : Multiset (Sym2 V))).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]

theorem halfDegrees_of_even_eulerCircuit {v : V} {p : G.Walk v v}
    (hp : p.IsEulerian) (he : Even G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, 2 * H.degree x = G.degree x := by
  let es := alternateEdges p.edges
  have hsub := alternateEdges_sublist p.edges
  have hs : {e | e ∈ es} ⊆ G.edgeSet :=
    fun e he => p.edges_subset_edgeSet (hsub.subset he)
  let H := fromEdgeSet {e | e ∈ es}
  have hle : H ≤ G := by
    change fromEdgeSet {e | e ∈ es} ≤ G
    rw [SimpleGraph.fromEdgeSet_le]
    exact sdiff_subset.trans hs
  have heH : ∀ e, e ∈ es ↔ e ∈ H.edgeSet := by
    intro e
    change e ∈ es ↔ e ∈ (fromEdgeSet {e | e ∈ es}).edgeSet
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => ⟨h, G.edgeSet_subset_compl_diagSet (hs h)⟩, fun h => h.1⟩
  have hlen : p.length = G.edgeFinset.card := by
    rw [← hp.edgesFinset_eq, ← p.length_edges]
    rfl
  refine ⟨H, hle, fun x => ?_⟩
  rw [degree_eq_countP_of_edges H es (hsub.nodup hp.isTrail.edges_nodup) heH,
    degree_eq_countP_of_edges G p.edges hp.isTrail.edges_nodup (fun _ => hp.mem_edges_iff)]
  have hcount := count_alternate_edges p (hlen.symm ▸ he) x
  exact Nat.add_right_cancel hcount

private theorem degree_as_natCard {W : Type*} (J : SimpleGraph W) (x : W)
    [Fintype (J.neighborSet x)] : J.degree x = Nat.card (J.neighborSet x) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem component_degree_eq (C : G.ConnectedComponent) (x : C) :
    C.toSimpleGraph.degree x = G.degree x := by
  have hc : G.neighborSet (x : V) ⊆ C.supp := fun _ h =>
    (C.mem_supp_congr_adj ((G.mem_neighborSet _ _).mp h)).mp x.property
  have he := degree_induce_of_neighborSet_subset (v := x) hc
  rw [degree_as_natCard C.toSimpleGraph x, degree_as_natCard G (x : V)]
  simp only [degree_as_natCard] at he
  change Nat.card ((G.induce (C : Set V)).neighborSet x) = Nat.card (G.neighborSet x)
  exact he

theorem halfDegrees_of_even_components (G : SimpleGraph V)
    (hd : ∀ x, Even (G.degree x))
    (he : ∀ C : G.ConnectedComponent, Even C.toSimpleGraph.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, 2 * H.degree x = G.degree x := by
  have hC (C : G.ConnectedComponent) :
      ∃ H : SimpleGraph C, H ≤ C.toSimpleGraph ∧ ∀ x, 2 * H.degree x = C.toSimpleGraph.degree x := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨v, p, hp⟩ := exists_eulerCircuit_of_even_degrees C.toSimpleGraph ⟨x, hx⟩
      (C.connected_toSimpleGraph.preconnected) (fun y => by rw [component_degree_eq]; exact hd y)
    exact halfDegrees_of_even_eulerCircuit hp (he C)
  choose K hKle hKd using hC
  let H : SimpleGraph V := ⨆ C, (K C).spanningCoe
  have hHG : H ≤ G := iSup_le fun C =>
    (map_monotone _ (hKle C)).trans (G.spanningCoe_induce_le C.supp)
  have hind (C : G.ConnectedComponent) : H.induce C.supp = K C := by
    ext x y
    change H.Adj (x : V) (y : V) ↔ (K C).Adj x y
    change (⨆ D, (K D).spanningCoe).Adj (x : V) (y : V) ↔ (K C).Adj x y
    rw [iSup_adj]
    constructor
    · rintro ⟨D, hD⟩
      have hmem : (x : V) ∈ D.supp := by
        have hsupport : (x : V) ∈ (K D).spanningCoe.support := ⟨y, hD⟩
        rw [support_spanningCoe] at hsupport
        obtain ⟨z, _, hz⟩ := hsupport
        exact hz ▸ z.property
      have hDC : D = C :=
        ((D.mem_supp_iff x).mp hmem).symm.trans ((C.mem_supp_iff x).mp x.property)
      rw [hDC] at hD
      change ((K C).spanningCoe.induce C.supp).Adj x y at hD
      rwa [induce_spanningCoe] at hD
    · intro h
      refine ⟨C, ?_⟩
      change ((K C).spanningCoe.induce C.supp).Adj x y
      rwa [induce_spanningCoe]
  refine ⟨H, hHG, fun x => ?_⟩
  let C := G.connectedComponentMk x
  let z : C := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  have hz : (H.induce C.supp).degree z = H.degree x := by
    apply degree_induce_of_neighborSet_subset
    intro w hw
    exact (C.mem_supp_congr_adj (hHG ((H.mem_neighborSet _ _).mp hw))).mp z.property
  have hKz : (H.induce C.supp).degree z = (K C).degree z := by
    rw [degree_as_natCard, degree_as_natCard, hind]
  rw [← hz, hKz, hKd, component_degree_eq]

end MO481653

namespace MO481653

open OMA.S_mo_481653
open scoped Classical

private theorem degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degree G v = G.degree v := by
  classical
  rw [degree, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem sum_profile_constants (m a b : ℕ) :
    (∑ v : Fin (2 * m), if v.val < m then a else b) = m * a + m * b := by
  rw [two_mul, Fin.sum_univ_add]
  have hi (i : Fin m) : ¬ m + i.val < m := by omega
  simp [Fin.castAdd, Fin.natAdd, hi]

theorem halfFactor_even {m : ℕ} {G : SimpleGraph (Fin (2 * m))} (h : HasHalfFactor m G) :
    Even m := by
  classical
  obtain ⟨H, _, hH⟩ := h
  have hh := H.sum_degrees_eq_twice_card_edges
  have hc : (∑ v, degree H v) = 2 * H.edgeFinset.card := by
    simpa only [degree_eq] using hh
  simp_rw [hH, sum_profile_constants] at hc
  exact ⟨H.edgeFinset.card - 2 * m, by omega⟩

theorem probability_odd (m : ℕ) (hm : Odd m) : probability m = 0 := by
  have : IsEmpty {G : Profile m // HasHalfFactor m G.val} := ⟨fun G => by
    obtain ⟨k, hk⟩ := hm
    obtain ⟨l, hl⟩ := halfFactor_even G.property
    omega⟩
  simp [probability]

theorem componentDegreeSum_dvd_four {n : ℕ} {G H : SimpleGraph (Fin n)} (hHG : H ≤ G)
    (hdeg : ∀ w, 2 * degree H w = degree G w) (v : Fin n) : 4 ∣ componentDegreeSum G v := by
  let C : Set (Fin n) := {w | G.Reachable v w}
  have hclosed (w : C) : H.neighborSet w ⊆ C := by
    intro z hz
    change G.Reachable v z
    exact w.property.trans ((SimpleGraph.le_iff_adj.mp hHG _ _
      ((H.mem_neighborSet _ _).mp hz)).reachable)
  have he (w : C) : degree G w = 2 * (H.induce C).degree w := by
    rw [SimpleGraph.degree_induce_of_neighborSet_subset (hclosed w), ← degree_eq, hdeg w]
  have hsum : componentDegreeSum G v = ∑ w : C, degree G w := by
    unfold componentDegreeSum
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun w => by simp [C]) _
  rw [hsum]
  simp_rw [he]
  rw [← Finset.mul_sum, (H.induce C).sum_degrees_eq_twice_card_edges]
  simp [← mul_assoc]

theorem connected_componentDegreeSum {m : ℕ} (G : Profile m) (hG : G.val.Connected)
    (v : Fin (2 * m)) : componentDegreeSum G.val v = 10 * m := by
  unfold componentDegreeSum
  have hr (w : Fin (2 * m)) : G.val.Reachable v w := hG.preconnected v w
  simp_rw [hr, if_true, G.property, sum_profile_constants]
  omega

theorem halfDegrees_iff_componentDegreeSum {n : ℕ} (G : SimpleGraph (Fin n))
    (hd : ∀ v, Even (degree G v)) :
    (∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ v, 2 * degree H v = degree G v) ↔
      ∀ v, 4 ∣ componentDegreeSum G v := by
  constructor
  · rintro ⟨H, hHG, hH⟩ v
    exact componentDegreeSum_dvd_four hHG hH v
  · intro hm
    have hg (C : G.ConnectedComponent) (w : C) : C.toSimpleGraph.degree w = degree G w := by
      rw [degree_eq]
      exact component_degree_eq C w
    have he (C : G.ConnectedComponent) : Even C.toSimpleGraph.edgeFinset.card := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hsum : componentDegreeSum G v = ∑ w : C, degree G w := by
        unfold componentDegreeSum
        rw [← Finset.sum_filter]
        apply Finset.sum_subtype
        intro w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← SimpleGraph.ConnectedComponent.eq, (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv]
        exact eq_comm
      have hh := C.toSimpleGraph.sum_degrees_eq_twice_card_edges
      simp_rw [hg] at hh
      obtain ⟨k, hk⟩ := hm v
      rw [hsum, hh] at hk
      exact ⟨k, by omega⟩
    obtain ⟨H, hHG, hH⟩ := halfDegrees_of_even_components G (fun x => by
      rw [← degree_eq]; exact hd x) he
    exact ⟨H, hHG, fun x => by simpa only [degree_eq] using hH x⟩

theorem connected_hasHalfFactor_iff_even {m : ℕ} (G : Profile m) (hG : G.val.Connected) :
    HasHalfFactor m G.val ↔ Even m := by
  refine ⟨halfFactor_even, fun hm => ?_⟩
  have hd (v : Fin (2 * m)) : Even (degree G.val v) := by
    rw [G.property v]
    split <;> decide
  have hdiv (v : Fin (2 * m)) : 4 ∣ componentDegreeSum G.val v := by
    rw [connected_componentDegreeSum G hG]
    obtain ⟨k, hk⟩ := hm
    exact ⟨5 * k, by omega⟩
  obtain ⟨H, hHG, hH⟩ := (halfDegrees_iff_componentDegreeSum G.val hd).mpr hdiv
  refine ⟨H, hHG, fun v => ?_⟩
  have h := hH v
  rw [G.property v] at h
  by_cases hv : v.val < m <;> simp [hv] at h ⊢ <;> omega

noncomputable def connectedProbability (m : ℕ) : ℝ :=
  (Nat.card {G : Profile m // G.val.Connected} : ℝ) / (Nat.card (Profile m) : ℝ)

theorem connectedProbability_le_probability {m : ℕ} (hm : Even m) :
    connectedProbability m ≤ probability m := by
  let f (G : {G : Profile m // G.val.Connected}) :
      {G : Profile m // HasHalfFactor m G.val} :=
    ⟨G.val, (connected_hasHalfFactor_iff_even G.val G.property).mpr hm⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {G : Profile m // HasHalfFactor m G.val} => z.val) h)
  have hc := Nat.card_le_card_of_injective f hf
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem probability_le_one (m : ℕ) : probability m ≤ 1 := by
  have hc := Nat.card_le_card_of_injective
    (fun G : {G : Profile m // HasHalfFactor m G.val} => G.val) Subtype.val_injective
  by_cases h : Nat.card (Profile m) = 0
  · simp only [probability, h, Nat.cast_zero, div_zero, zero_le_one]
  · have hpos : (0 : ℝ) < Nat.card (Profile m) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_one hpos).mpr (by exact_mod_cast hc)

theorem probability_even_limit_of_connected_limit
    (h : Filter.Tendsto (fun k : ℕ => connectedProbability (2 * k)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k : ℕ => probability (2 * k)) Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun k => connectedProbability_le_probability ⟨k, two_mul k⟩) (fun k => probability_le_one (2 * k))

end MO481653

namespace MO481653

open Equiv Finset
open scoped Classical

/-- A pairing of the labelled stubs is a fixed-point-free involution. -/
def Pairing (α : Type*) :=
  {p : Perm α // Function.Involutive p ∧ ∀ x, p x ≠ x}

private def restrictPairing {α : Type*} (p : Pairing α) (s : α → Prop)
    (hs : ∀ x, s (p.val x) ↔ s x) : Pairing {x // s x} :=
  ⟨p.val.subtypePerm hs, fun x => Subtype.ext (p.property.1 x.val),
    fun x h => p.property.2 x.val (congrArg Subtype.val h)⟩

private noncomputable def gluedPairing {α : Type*} (s : α → Prop)
    (a : Pairing {x // s x}) (b : Pairing {x // ¬ s x}) :
    {p : Pairing α // ∀ x, s (p.val x) ↔ s x} := by
  let f (x : α) := if hx : s x then (a.val ⟨x, hx⟩).val else (b.val ⟨x, hx⟩).val
  have hf (x : α) : s (f x) ↔ s x := by
    by_cases hx : s x
    · dsimp only [f]
      rw [dif_pos hx]
      exact iff_of_true (a.val ⟨x, hx⟩).property hx
    · dsimp only [f]
      rw [dif_neg hx]
      exact iff_of_false (b.val ⟨x, hx⟩).property hx
  have hi : Function.Involutive f := by
    intro x
    by_cases hx : s x
    · simpa only [f, dif_pos hx, dif_pos (a.val ⟨x, hx⟩).property] using
        congrArg Subtype.val (a.property.1 ⟨x, hx⟩)
    · simpa only [f, dif_neg hx, dif_neg (b.val ⟨x, hx⟩).property] using
        congrArg Subtype.val (b.property.1 ⟨x, hx⟩)
  refine ⟨⟨hi.toPerm f, hi, ?_⟩, hf⟩
  intro x h
  change f x = x at h
  by_cases hx : s x
  · exact a.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_pos hx] using h))
  · exact b.property.2 ⟨x, hx⟩ (Subtype.ext (by simpa only [f, dif_neg hx] using h))

noncomputable def cutPairingEquiv {α : Type*} (s : α → Prop) :
    {p : Pairing α // ∀ x, s (p.val x) ↔ s x} ≃ (Pairing {x // s x} × Pairing {x // ¬s x}) where
  toFun p := ⟨restrictPairing p.val s p.property,
    restrictPairing p.val (fun x => ¬s x) (fun x => not_congr (p.property x))⟩
  invFun p := gluedPairing s p.1 p.2
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases s x <;> simp [gluedPairing, restrictPairing, *]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      ext x
      simp [gluedPairing, restrictPairing, x.property]
    · apply Subtype.ext
      ext x
      simp [gluedPairing, restrictPairing, x.property]

private theorem pairing_iff_cycleType {α : Type*} [Fintype α] {p : Perm α} {n : ℕ}
    (hn : Fintype.card α = 2 * n) :
    (Function.Involutive p ∧ ∀ x, p x ≠ x) ↔ p.cycleType = Multiset.replicate n 2 := by
  constructor
  · rintro ⟨hi, hf⟩
    have hs : p.support = univ := by ext x; simp [hf x]
    have hpow : p ^ 2 = 1 := by
      ext x
      simpa [pow_two] using hi x
    have hrep := Perm.cycleType_of_pow_prime_eq_one hpow
    have hsum := p.sum_cycleType
    rw [hs, card_univ, hn, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rwa [show p.cycleType.card = n by omega] at hrep
  · intro h
    have hpow : p ^ 2 = 1 := (Perm.pow_prime_eq_one_iff).mpr (by
      rw [h]
      exact fun _ hc => Multiset.eq_of_mem_replicate hc)
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simpa [pow_two] using congrArg (fun q : Perm α => q x) hpow
    · have hsum := p.sum_cycleType
      rw [h, Multiset.sum_replicate, smul_eq_mul] at hsum
      have hs : p.support = univ := Finset.eq_univ_of_card _ (by omega)
      have hm : x ∈ p.support := hs.symm ▸ mem_univ x
      exact (Perm.mem_support.mp hm) hx

theorem pairing_card_mul {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = 2 * n) :
    Nat.card (Pairing α) * (2 ^ n * n.factorial) = (2 * n).factorial := by
  let m := Multiset.replicate n (2 : ℕ)
  let s : Finset (Perm α) := univ.filter (fun p => p.cycleType = m)
  have he : Nat.card (Pairing α) = s.card := by
    rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
    change Nat.card (Pairing α) = Nat.card {p : Perm α // p ∈ s}
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp [s, m, pairing_iff_cycleType hn])
  have hc := Perm.card_of_cycleType_mul_eq α m
  change s.card * ((Fintype.card α - m.sum).factorial * m.prod *
    (∏ k ∈ m.toFinset, (m.count k).factorial)) = _ at hc
  have hp : (∏ k ∈ m.toFinset, (m.count k).factorial) = n.factorial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [m]
    · have hset : m.toFinset = {2} := by
        ext k
        simp [m, hn.ne']
      rw [hset, prod_singleton]
      simp [m]
  rw [hp, hn] at hc
  simp only [m, Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate] at hc
  have ht : 2 * n - n * 2 = 0 := by omega
  rw [ht, Nat.factorial_zero, one_mul, ← he] at hc
  have hcond : n * 2 ≤ 2 * n ∧ ∀ k ∈ Multiset.replicate n 2, 2 ≤ k := by
    constructor
    · omega
    · intro k hk
      exact (Multiset.eq_of_mem_replicate hk).ge
  simpa only [if_pos hcond] using hc

theorem pairing_card_real {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = 2 * n) :
    (Nat.card (Pairing α) : ℝ) = ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ)) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast pairing_card_mul hn

private theorem pairing_card_split_ratio {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {a b : ℕ} (ha : Fintype.card α = 2 * a) (hb : Fintype.card β = 2 * b)
    (hc : Fintype.card γ = 2 * (a + b)) :
    (Nat.card (Pairing α) : ℝ) * (Nat.card (Pairing β) : ℝ) /
        (Nat.card (Pairing γ) : ℝ) =
      ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) := by
  have hchoose (u v : ℕ) : ((u + v).choose u : ℝ) =
      ((u + v).factorial : ℝ) / ((u.factorial : ℝ) * (v.factorial : ℝ)) := by
    exact Nat.cast_add_choose ℝ
  rw [pairing_card_real ha, pairing_card_real hb, pairing_card_real hc, hchoose, mul_add 2,
    hchoose, pow_add]
  field_simp

theorem cutPairing_ratio {α : Type*} [Fintype α] (s : α → Prop) {a b : ℕ}
    (ha : Nat.card {x // s x} = 2 * a) (hb : Nat.card {x // ¬s x} = 2 * b) :
    (Nat.card {p : Pairing α // ∀ x, s (p.val x) ↔ s x} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) := by
  rw [Nat.card_eq_fintype_card] at ha hb
  have hc := Fintype.card_congr (Equiv.sumCompl s).symm
  rw [Fintype.card_sum, ha, hb, ← mul_add] at hc
  rw [Nat.card_congr (cutPairingEquiv s), Nat.card_prod, Nat.cast_mul]
  exact pairing_card_split_ratio ha hb hc

/-- The pairing agrees with a prescribed pairing on the selected stubs. -/
def ExtendsPairing {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) (p : Pairing α) : Prop :=
  ∀ x : {x // s x}, p.val x.val = (q.val x).val

private theorem extends_preserves {α : Type*} {s : α → Prop}
    {q : Pairing {x // s x}} {p : Pairing α} (h : ExtendsPairing s q p) (x : α) :
    s (p.val x) ↔ s x := by
  have hf (y : α) (hy : s y) : s (p.val y) := by
    rw [h ⟨y, hy⟩]
    exact (q.val ⟨y, hy⟩).property
  exact ⟨fun hx => p.property.1 x ▸ hf _ hx, hf x⟩

noncomputable def extendsPairingEquiv {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) :
    {p : Pairing α // ExtendsPairing s q p} ≃ Pairing {x // ¬ s x} where
  toFun p := restrictPairing p.val (fun x => ¬s x) (fun x => not_congr (extends_preserves p.property x))
  invFun r := ⟨(gluedPairing s q r).val, by
    intro x
    simp [gluedPairing, x.property]⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    by_cases hx : s x
    · simpa [gluedPairing, hx] using (p.property ⟨x, hx⟩).symm
    · simp [gluedPairing, restrictPairing, hx]
  right_inv r := by
    apply Subtype.ext
    ext x
    simp [gluedPairing, restrictPairing, x.property]

theorem extendsPairing_card {α : Type*} (s : α → Prop) (q : Pairing {x // s x}) :
    Nat.card {p : Pairing α // ExtendsPairing s q p} = Nat.card (Pairing {x // ¬s x}) :=
  Nat.card_congr (extendsPairingEquiv s q)

theorem extendsPairing_fraction_one {α : Type*} [Fintype α] (s : α → Prop)
    (q : Pairing {x // s x}) {n : ℕ} (hn : Fintype.card α = 2 * (n + 1))
    (hc : Nat.card {x // ¬s x} = 2 * n) :
    (Nat.card {p : Pairing α // ExtendsPairing s q p} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  rw [Nat.card_eq_fintype_card] at hc
  rw [extendsPairing_card, pairing_card_real hc, pairing_card_real hn,
    show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ (2 : ℝ)]
  push_cast
  field_simp; ring

theorem extendsPairing_fraction_two {α : Type*} [Fintype α] (s : α → Prop)
    (q : Pairing {x // s x}) {n : ℕ} (hn : Fintype.card α = 2 * (n + 2))
    (hc : Nat.card {x // ¬s x} = 2 * n) :
    (Nat.card {p : Pairing α // ExtendsPairing s q p} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  rw [Nat.card_eq_fintype_card] at hc
  rw [extendsPairing_card, pairing_card_real hc, pairing_card_real hn,
    show 2 * (n + 2) = 2 * n + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ (2 * n + 1 + 1 + 1), Nat.factorial_succ (2 * n + 1 + 1),
    Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
    show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
    pow_succ (2 : ℝ) (n + 1), pow_succ (2 : ℝ) n]
  push_cast
  field_simp; ring

private def pairingMap {α β : Type*} (e : α ≃ β) (p : Pairing α) : Pairing β :=
  ⟨e.symm.trans (p.val.trans e), fun x => by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [p.property.1 (e.symm x), e.apply_symm_apply],
    fun x h => p.property.2 (e.symm x) (by simpa using congrArg e.symm h)⟩

private theorem agrees_on_embedding_iff {α β : Type*} (f : β ↪ α) (q : Pairing β)
    (p : Pairing α) :
    (∀ x, p.val (f x) = f (q.val x)) ↔
      ExtendsPairing (· ∈ Set.range f) (pairingMap (Equiv.ofInjective f f.injective) q) p := by
  let e := Equiv.ofInjective f f.injective
  change _ ↔ ExtendsPairing (· ∈ Set.range f) (pairingMap e q) p
  have he (x : β) : (e x).val = f x := rfl
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := e.surjective x
    change p.val (f y) = (e (q.val (e.symm (e y)))).val
    rw [e.symm_apply_apply, he]
    exact h y
  · intro h x
    have hh := h (e x)
    change p.val (f x) = (e (q.val (e.symm (e x)))).val at hh
    rwa [e.symm_apply_apply, he] at hh

private theorem complement_range_card {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) {k : ℕ} (h : Fintype.card α = Fintype.card β + k) :
    Nat.card {x : α // x ∉ Set.range f} = k := by
  have hs := Fintype.card_congr (Equiv.sumCompl (· ∈ Set.range f))
  have hr := Fintype.card_congr (Equiv.ofInjective f f.injective)
  rw [Fintype.card_sum, ← hr, h] at hs
  rw [Nat.card_eq_fintype_card]
  omega

theorem pairing_fraction_of_one_pair {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) (q : Pairing β) {n : ℕ} (hn : Fintype.card α = 2 * (n + 1))
    (hβ : Fintype.card β = 2) :
    (Nat.card {p : Pairing α // ∀ x, p.val (f x) = f (q.val x)} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (agrees_on_embedding_iff f q))]
  exact extendsPairing_fraction_one _ _ hn (complement_range_card f (by omega))

theorem pairing_fraction_of_two_pairs {α β : Type*} [Fintype α] [Fintype β]
    (f : β ↪ α) (q : Pairing β) {n : ℕ} (hn : Fintype.card α = 2 * (n + 2))
    (hβ : Fintype.card β = 4) :
    (Nat.card {p : Pairing α // ∀ x, p.val (f x) = f (q.val x)} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (agrees_on_embedding_iff f q))]
  exact extendsPairing_fraction_two _ _ hn (complement_range_card f (by omega))

theorem pairing_fraction_of_partner {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y)
    {n : ℕ} (hn : Fintype.card α = 2 * (n + 1)) :
    (Nat.card {p : Pairing α // p.val x = y} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ := by
  let f : Bool ↪ α := ⟨fun b => if b then y else x, by
    intro b c h
    cases b <;> cases c <;> simp_all⟩
  let q : Pairing Bool := ⟨Equiv.boolNot, Bool.involutive_not, by intro b; cases b <;> decide⟩
  have he (p : Pairing α) : p.val x = y ↔ ∀ b, p.val (f b) = f (q.val b) := by
    constructor
    · intro h b
      cases b
      · exact h
      · change p.val y = x
        rw [← h, p.property.1]
    · exact fun h => h false
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact pairing_fraction_of_one_pair f q hn (by decide)

theorem pairing_fraction_of_two_partners {α : Type*} [Fintype α] {x y z w : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    {n : ℕ} (hn : Fintype.card α = 2 * (n + 2)) :
    (Nat.card {p : Pairing α // p.val x = y ∧ p.val z = w} : ℝ) / (Nat.card (Pairing α) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  let f : Bool × Bool ↪ α :=
    ⟨fun (a, b) => if a then (if b then w else z) else (if b then y else x), by
      rintro ⟨a,b⟩ ⟨c,e⟩ h
      cases a <;> cases b <;> cases c <;> cases e <;> simp_all⟩
  let q : Pairing (Bool × Bool) :=
    ⟨(Equiv.refl Bool).prodCongr Equiv.boolNot, by
      rintro ⟨a,b⟩; cases b <;> rfl, by
      rintro ⟨a,b⟩ h
      have hh := congrArg Prod.snd h
      cases b <;> contradiction⟩
  have he (p : Pairing α) : (p.val x = y ∧ p.val z = w) ↔
      ∀ b, p.val (f b) = f (q.val b) := by
    constructor
    · rintro ⟨h₁,h₂⟩ ⟨a,b⟩
      cases a <;> cases b
      · exact h₁
      · change p.val y = x
        rw [← h₁, p.property.1]
      · exact h₂
      · change p.val w = z
        rw [← h₂, p.property.1]
    · exact fun h => ⟨h (false, false), h (true, false)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact pairing_fraction_of_two_pairs f q hn (by decide)

end MO481653

namespace MO481653

open Finset Finset.Nat Filter
open scoped Topology

private theorem choose_mul_choose_le (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun z : ℕ × ℕ => a.choose z.1 * b.choose z.2)
    (fun _ _ => Nat.zero_le _) (show (i, j) ∈ antidiagonal (i + j) by simp)

private theorem choose_add_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    (a + b).choose a ≤ (c + d).choose c := by
  calc
    (a + b).choose a ≤ (a + d).choose a := Nat.choose_le_choose _ (by omega)
    _ = (a + d).choose d := Nat.choose_symm_add
    _ ≤ (c + d).choose d := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_add.symm

/-- Here `a` and `b` are half the numbers of stubs on the two sides of the cut. -/
theorem cut_ratio_le {a b s t : ℕ} (ha : 2 * s ≤ a) (hb : 2 * t ≤ b) :
    ((a + b).choose a : ℝ) / ((2 * (a + b)).choose (2 * a) : ℝ) ≤
      (((s + t).choose s : ℝ) ^ 2)⁻¹ := by
  have hp : 0 < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b)
  have hq : 0 < ((2 * (a + b)).choose (2 * a) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * a ≤ 2 * (a + b))
  have hr : 0 < ((s + t).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ s + t)
  have h₁ := choose_mul_choose_le (a + b) (a + b) a a
  have h₁' : ((a + b).choose a : ℝ) ^ 2 ≤ ((2 * (a + b)).choose (2 * a) : ℝ) := by
    rw [sq, two_mul (a + b), two_mul a]
    exact_mod_cast h₁
  have h₂ := choose_mul_choose_le (s + t) (s + t) s s
  have h₂' : ((s + t).choose s : ℝ) ^ 2 ≤ ((a + b).choose a : ℝ) := by
    rw [sq]
    exact_mod_cast h₂.trans (by
      simpa only [two_mul, add_add_add_comm] using choose_add_mono ha hb)
  calc
    _ ≤ ((a + b).choose a : ℝ) / (((a + b).choose a : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hp.le (by positivity) h₁'
    _ = ((a + b).choose a : ℝ)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) h₂'

private theorem choose_mono_to_middle {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

noncomputable def cutUnionBound (n : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 (n / 2), (n.choose s : ℝ)⁻¹

theorem cutUnionBound_le {n : ℕ} (hn : 2 ≤ n) : cutUnionBound n ≤ 5 / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hn1 : 0 < (n - 1 : ℝ) := by exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hc : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hsets : Icc 1 (n / 2) = insert 1 (Icc 2 (n / 2)) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hcard : (Icc 2 (n / 2)).card ≤ n := by simp; omega
  have htwo : (n.choose 2 : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    have h : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]
    have hr : (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr
    linarith
  rw [cutUnionBound, hsets, sum_insert (by simp), Nat.choose_one_right]
  calc
    _ ≤ (n : ℝ)⁻¹ + ∑ _s ∈ Icc 2 (n / 2), (n.choose 2 : ℝ)⁻¹ := by
      apply add_le_add_right
      apply sum_le_sum
      intro s hs
      have hh : (n.choose 2 : ℝ) ≤ (n.choose s : ℝ) := by
        exact_mod_cast choose_mono_to_middle (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
      exact inv_anti₀ hc hh
    _ ≤ (n : ℝ)⁻¹ + (n : ℝ) * (n.choose 2 : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ _ := by
      rw [htwo]
      field_simp [hn0.ne', hn1.ne']
      linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]

theorem cutUnionBound_tendsto : Tendsto cutUnionBound atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 5 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (5 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => by positivity
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact cutUnionBound_le hn

end MO481653

namespace MO481653

open Finset Filter
open scoped Classical Topology

abbrev Stub {V : Type*} (d : V → ℕ) := Σ v, Fin (d v)

def PreservesCut {V : Type*} {d : V → ℕ} (p : Pairing (Stub d)) (S : Finset V) : Prop :=
  ∀ x, (p.val x).1 ∈ S ↔ x.1 ∈ S

private def stubCutEquiv {V : Type*} (d : V → ℕ) (Q : V → Prop) :
    {x : Stub d // Q x.1} ≃ (Σ v : {v // Q v}, Fin (d v.val)) where
  toFun x := ⟨⟨x.val.1, x.property⟩, x.val.2⟩
  invFun x := ⟨⟨x.1.val, x.2⟩, x.1.property⟩
  left_inv := by rintro ⟨⟨v, i⟩, h⟩; rfl
  right_inv := by rintro ⟨⟨v, h⟩, i⟩; rfl

theorem stubCut_card {V : Type*} [Fintype V] (d : V → ℕ) (S : Finset V) :
    Fintype.card {x : Stub d // x.1 ∈ S} = ∑ v ∈ S, d v := by
  rw [Fintype.card_congr (stubCutEquiv d (· ∈ S)), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) d).symm

theorem preservesCut_fraction_le {V : Type*} [Fintype V] (d : V → ℕ)
    (he : ∀ v, Even (d v)) (hd : ∀ v, 4 ≤ d v) (S : Finset V) :
    (Nat.card {p : Pairing (Stub d) // PreservesCut p S} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) ≤
      ((Fintype.card V).choose S.card : ℝ)⁻¹ ^ 2 := by
  choose e heq using he
  let a := ∑ v ∈ S, e v
  let b := ∑ v ∈ Sᶜ, e v
  have ha : Nat.card {x : Stub d // x.1 ∈ S} = 2 * a := by
    rw [Nat.card_eq_fintype_card, stubCut_card]
    simp_rw [heq, ← two_mul]
    exact (mul_sum S e 2).symm
  have hb : Nat.card {x : Stub d // ¬ x.1 ∈ S} = 2 * b := by
    rw [Nat.card_eq_fintype_card]
    have h := stubCut_card d (Sᶜ)
    simp only [mem_compl] at h
    rw [h]
    simp_rw [heq, ← two_mul]
    exact (mul_sum Sᶜ e 2).symm
  have ha' : 2 * S.card ≤ a := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    have hv := hd v
    rw [heq] at hv
    omega
  have hb' : 2 * Sᶜ.card ≤ b := by
    rw [mul_comm, ← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    have hv := hd v
    rw [heq] at hv
    omega
  have hcard : S.card + Sᶜ.card = Fintype.card V := by simp
  change (Nat.card {p : Pairing (Stub d) // ∀ x, (p.val x).1 ∈ S ↔ x.1 ∈ S} : ℝ) / _ ≤ _
  rw [cutPairing_ratio (fun x : Stub d => x.1 ∈ S) ha hb, inv_pow, ← hcard]
  exact cut_ratio_le ha' hb'

noncomputable local instance pairingFintype {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

def pairingGraph {V : Type*} {d : V → ℕ} (p : Pairing (Stub d)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x, x.1 = u ∧ (p.val x).1 = v
  symm := ⟨by
    rintro u v ⟨hne, x, hx, hp⟩
    exact ⟨hne.symm, p.val x, hp, by rw [p.property.1 x, hx]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem exists_small_preserved_cut {V : Type*} [Fintype V] {d : V → ℕ}
    (p : Pairing (Stub d)) (h : ¬ (pairingGraph p).Preconnected) :
    ∃ S : Finset V, S.card ∈ Icc 1 (Fintype.card V / 2) ∧ PreservesCut p S := by
  change ¬∀ u v, (pairingGraph p).Reachable u v at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  let G := pairingGraph p
  let S : Finset V := univ.filter (G.Reachable u)
  have hu : u ∈ S := by simp [S]
  have hv : v ∈ Sᶜ := by simpa [S, G] using huv
  have hc : S.card + Sᶜ.card = Fintype.card V := by simp
  have hs : PreservesCut p S := by
    intro x
    simp only [S, mem_filter, mem_univ, true_and]
    by_cases hx : x.1 = (p.val x).1
    · rw [hx]
    · have ha : G.Adj x.1 (p.val x).1 := ⟨hx, x, rfl, rfl⟩
      exact ⟨fun h => h.trans ha.symm.reachable, fun h => h.trans ha.reachable⟩
  by_cases hn : S.card ≤ Fintype.card V / 2
  · exact ⟨S, mem_Icc.mpr ⟨card_pos.mpr ⟨u, hu⟩, hn⟩, hs⟩
  · refine ⟨Sᶜ, mem_Icc.mpr ⟨card_pos.mpr ⟨v, hv⟩, by omega⟩, ?_⟩
    intro x
    simpa only [mem_compl] using not_congr (hs x)

private abbrev CutSize (V : Type*) [Fintype V] := ↥(Icc 1 (Fintype.card V / 2))

private abbrev CutOfSize (V : Type*) [Fintype V] (k : CutSize V) :=
  ↥(powersetCard k.val (univ : Finset V))

theorem disconnectedPairing_fraction_le {V : Type*} [Fintype V] (d : V → ℕ)
    (he : ∀ v, Even (d v)) (hd : ∀ v, 4 ≤ d v) :
    (Nat.card {p : Pairing (Stub d) // ¬ (pairingGraph p).Preconnected} : ℝ) /
        (Nat.card (Pairing (Stub d)) : ℝ) ≤ cutUnionBound (Fintype.card V) := by
  let P := Pairing (Stub d)
  let Bad := {p : P // ¬ (pairingGraph p).Preconnected}
  let Cases := Σ k : CutSize V, Σ S : CutOfSize V k, {p : P // PreservesCut p S.val}
  have hw (p : Bad) : ∃ S : Finset V, S.card ∈ Icc 1 (Fintype.card V / 2) ∧
      PreservesCut p.val S := exists_small_preserved_cut p.val p.property
  choose S hS hpres using hw
  let f (p : Bad) : Cases :=
    ⟨⟨(S p).card, hS p⟩, ⟨S p, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩, ⟨p.val, hpres p⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun z : Cases => z.2.2.val) hpq)
  have hc : Nat.card Bad ≤ Nat.card Cases := Nat.card_le_card_of_injective f hf
  have hcount : (Nat.card Cases : ℝ) =
      ∑ k : CutSize V, ∑ S : CutOfSize V k, (Nat.card {p : P // PreservesCut p S.val} : ℝ) := by
    simp only [Cases, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  have hP : (0 : ℝ) ≤ Nat.card P := by positivity
  change (Nat.card Bad : ℝ) / (Nat.card P : ℝ) ≤ _
  calc
    _ ≤ (Nat.card Cases : ℝ) / (Nat.card P : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) hP
    _ = ∑ k : CutSize V, ∑ S : CutOfSize V k,
        (Nat.card {p : P // PreservesCut p S.val} : ℝ) / (Nat.card P : ℝ) := by
      rw [hcount]
      simp_rw [sum_div]
    _ ≤ ∑ k : CutSize V, ∑ _S : CutOfSize V k,
        ((Fintype.card V).choose k.val : ℝ)⁻¹ ^ 2 := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro S _
      have hSk := (mem_powersetCard.mp S.property).2
      simpa only [hSk] using preservesCut_fraction_le d he hd S.val
    _ = ∑ k : CutSize V, ((Fintype.card V).choose k.val : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro k _
      have hk : 0 < ((Fintype.card V).choose k.val : ℝ) := by
        exact_mod_cast Nat.choose_pos ((mem_Icc.mp k.property).2.trans (Nat.div_le_self _ _))
      rw [sum_const, nsmul_eq_mul]
      simp only [CutOfSize, Fintype.card_coe, card_powersetCard, card_univ]
      field_simp
    _ = _ := by
      unfold cutUnionBound
      exact sum_coe_sort (Icc 1 (Fintype.card V / 2))
        (fun k : ℕ => ((Fintype.card V).choose k : ℝ)⁻¹)


def profileStubDegree (m : ℕ) (v : Fin (2 * m)) : ℕ :=
  if v.val < m then 6 else 4

noncomputable def disconnectedProfilePairingFraction (m : ℕ) : ℝ :=
  (Nat.card {p : Pairing (Stub (profileStubDegree m)) // ¬ (pairingGraph p).Preconnected} : ℝ) /
    (Nat.card (Pairing (Stub (profileStubDegree m))) : ℝ)

theorem disconnectedProfilePairingFraction_tendsto :
    Tendsto disconnectedProfilePairingFraction atTop (𝓝 0) := by
  have hscale : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m; omega) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cutUnionBound_tendsto.comp hscale) (fun _ => by unfold disconnectedProfilePairingFraction; positivity) ?_
  intro m
  have he (v : Fin (2 * m)) : Even (profileStubDegree m v) := by
    unfold profileStubDegree
    split <;> decide
  have hd (v : Fin (2 * m)) : 4 ≤ profileStubDegree m v := by
    unfold profileStubDegree
    split <;> decide
  simpa only [Function.comp_apply, Fintype.card_fin, disconnectedProfilePairingFraction] using
    disconnectedPairing_fraction_le (profileStubDegree m) he hd

end MO481653

namespace MO481653

open SimpleGraph
open scoped Classical

variable {V : Type*} {d : V → ℕ}

def SimplePairing (p : Pairing (Stub d)) : Prop :=
  (∀ x, (p.val x).1 ≠ x.1) ∧
  ∀ v, Function.Injective (fun i : Fin (d v) => (p.val ⟨v, i⟩).1)

abbrev StubLabels (d : V → ℕ) (G : SimpleGraph V) :=
  ∀ v, Fin (d v) ≃ G.neighborSet v

private noncomputable def labelsOfPairing (p : Pairing (Stub d)) (hp : SimplePairing p) :
    StubLabels d (pairingGraph p) := fun v =>
  Equiv.ofBijective
    (fun i => ⟨(p.val ⟨v, i⟩).1, (hp.1 ⟨v, i⟩).symm, ⟨v, i⟩, rfl, rfl⟩)
    ⟨fun _ _ h => hp.2 v (congrArg Subtype.val h), by
      rintro ⟨w, _, ⟨⟨u,i⟩, rfl, hi⟩⟩
      exact ⟨i, Subtype.ext hi⟩⟩

private def labelDartEquiv {G : SimpleGraph V} (L : StubLabels d G) : Stub d ≃ G.Dart where
  toFun x := ⟨⟨x.1, (L x.1 x.2).val⟩, (L x.1 x.2).property⟩
  invFun x := ⟨x.fst, (L x.fst).symm ⟨x.snd, x.adj⟩⟩
  left_inv := by
    rintro ⟨v, i⟩
    change (⟨v, (L v).symm (L v i)⟩ : Stub d) = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    intro x
    apply Dart.ext
    apply Prod.ext
    · rfl
    · change (L x.fst ((L x.fst).symm ⟨x.snd, x.adj⟩)).val = x.snd
      rw [Equiv.apply_symm_apply]

private def pairingOfLabels {G : SimpleGraph V} (L : StubLabels d G) : Pairing (Stub d) := by
  let e := labelDartEquiv L
  let f (x : Stub d) := e.symm (e x).symm
  have hi : Function.Involutive f := by
    intro x
    simp [f]
  exact ⟨hi.toPerm f, hi, fun x h =>
    (e x).symm_ne (by simpa [f] using congrArg e h)⟩

private theorem pairingOfLabels_apply {G : SimpleGraph V} (L : StubLabels d G)
    (v : V) (i : Fin (d v)) :
    (pairingOfLabels L).val ⟨v, i⟩ =
      ⟨(L v i).val, (L (L v i).val).symm ⟨v, (L v i).property.symm⟩⟩ := rfl

private theorem pairingOfLabels_simple {G : SimpleGraph V} (L : StubLabels d G) :
    SimplePairing (pairingOfLabels L) := by
  constructor
  · rintro ⟨v, i⟩
    exact (L v i).property.ne.symm
  · intro v i j h
    exact (L v).injective (Subtype.ext h)

private theorem pairingOfLabels_graph {G : SimpleGraph V} (L : StubLabels d G) :
    pairingGraph (pairingOfLabels L) = G := by
  ext u v
  change (u ≠ v ∧ ∃ x : Stub d, x.1 = u ∧ ((pairingOfLabels L).val x).1 = v) ↔ G.Adj u v
  constructor
  · rintro ⟨_, ⟨⟨x,i⟩, rfl, hi⟩⟩
    rw [pairingOfLabels_apply] at hi
    exact hi ▸ (L x i).property
  · intro h
    refine ⟨h.ne, ⟨u, (L u).symm ⟨v, h⟩⟩, rfl, ?_⟩
    rw [pairingOfLabels_apply]
    change (L u ((L u).symm ⟨v, h⟩)).val = v
    rw [Equiv.apply_symm_apply]

private theorem transport_label_value {G H : SimpleGraph V} (h : G = H)
    (L : StubLabels d G) (v : V) (i : Fin (d v)) :
    (((h ▸ L : StubLabels d H) v i).val) = (L v i).val := by
  subst H
  rfl

private noncomputable def pairingLabelsEquiv (d : V → ℕ) (G : SimpleGraph V) :
    {p : Pairing (Stub d) // SimplePairing p ∧ pairingGraph p = G} ≃ StubLabels d G where
  toFun p := p.property.2 ▸ labelsOfPairing p.val p.property.1
  invFun L := ⟨pairingOfLabels L, pairingOfLabels_simple L, pairingOfLabels_graph L⟩
  left_inv := by
    rintro ⟨p, hp, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    let e := labelDartEquiv (labelsOfPairing p hp)
    change e.symm (e x).symm = p.val x
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Dart.ext
    apply Prod.ext
    · rfl
    · change x.1 = (p.val (p.val x)).1
      rw [p.property.1]
  right_inv L := by
    funext v
    ext i
    exact transport_label_value (pairingOfLabels_graph L)
      (labelsOfPairing (pairingOfLabels L) (pairingOfLabels_simple L)) v i

abbrev DegreeProfile (d : V → ℕ) :=
  {G : SimpleGraph V // ∀ v, Nat.card (G.neighborSet v) = d v}

private theorem profileOfLabels {G : SimpleGraph V} (L : StubLabels d G) (v : V) :
    Nat.card (G.neighborSet v) = d v := by
  rw [← Nat.card_congr (L v), Nat.card_fin]

private theorem label_card [Fintype V] (G : DegreeProfile d) :
    Nat.card (StubLabels d G.val) = ∏ v, (d v).factorial := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro v _
  let e : Fin (d v) ≃ G.val.neighborSet v :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, G.property])
  rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl _) e.symm)]
  change Nat.card (Equiv.Perm (Fin (d v))) = (d v).factorial
  rw [Nat.card_perm, Nat.card_fin]

noncomputable local instance pairingFintype' {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

theorem simplePairings_card [Fintype V] (d : V → ℕ) (Q : SimpleGraph V → Prop) :
    Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} =
      Nat.card {G : DegreeProfile d // Q G.val} * ∏ v, (d v).factorial := by
  let A := {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)}
  let B := {G : DegreeProfile d // Q G.val}
  let f (p : A) : B :=
    ⟨⟨pairingGraph p.val, profileOfLabels (labelsOfPairing p.val p.property.1)⟩, p.property.2⟩
  have he (G : B) : {p : A // f p = G} ≃ StubLabels d G.val.val :=
    (show {p : A // f p = G} ≃ {p : Pairing (Stub d) // SimplePairing p ∧ pairingGraph p = G.val.val} from
      { toFun := fun p => ⟨p.val.val, p.val.property.1,
          congrArg (fun g : B => g.val.val) p.property⟩
        invFun := fun p => ⟨⟨p.val, p.property.1, p.property.2.symm ▸ G.property⟩,
          Subtype.ext (Subtype.ext p.property.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (pairingLabelsEquiv d G.val.val)
  change Nat.card A = Nat.card B * _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [fun G : B => Nat.card_congr (he G), fun G : B => label_card G.val]
  simp [Nat.card_eq_fintype_card]

noncomputable def degreeGraphFraction (d : V → ℕ) (Q : SimpleGraph V → Prop) : ℝ :=
  (Nat.card {G : DegreeProfile d // Q G.val} : ℝ) / (Nat.card (DegreeProfile d) : ℝ)

noncomputable def simplePairingFraction (d : V → ℕ) : ℝ :=
  (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ)

theorem simplePairings_card_all [Fintype V] (d : V → ℕ) :
    Nat.card {p : Pairing (Stub d) // SimplePairing p} =
      Nat.card (DegreeProfile d) * ∏ v, (d v).factorial := by
  calc
    _ = Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ True} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    _ = _ := by
      rw [simplePairings_card d (fun _ => True)]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]

theorem degreeGraphFraction_eq_conditioned [Fintype V] (d : V → ℕ) (Q : SimpleGraph V → Prop) :
    degreeGraphFraction d Q =
      (Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} : ℝ) /
        (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) := by
  rw [degreeGraphFraction, simplePairings_card d Q, simplePairings_card_all, Nat.cast_mul, Nat.cast_mul]
  have hpos : 0 < (∏ v, (d v).factorial : ℕ) :=
    Finset.prod_pos fun _ _ => Nat.factorial_pos _
  exact (mul_div_mul_right _ _ (by exact_mod_cast hpos.ne')).symm

theorem degreeGraphFraction_mul_simplePairingFraction_le [Fintype V] (d : V → ℕ)
    (Q : SimpleGraph V → Prop) :
    degreeGraphFraction d Q * simplePairingFraction d ≤
      (Nat.card {p : Pairing (Stub d) // Q (pairingGraph p)} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) := by
  rw [degreeGraphFraction_eq_conditioned, simplePairingFraction]
  let a := (Nat.card {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} : ℝ)
  let b := (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ)
  let c := (Nat.card (Pairing (Stub d)) : ℝ)
  let e := (Nat.card {p : Pairing (Stub d) // Q (pairingGraph p)} : ℝ)
  change a / b * (b / c) ≤ e / c
  have h : a ≤ e := by
    dsimp only [a, e]
    exact_mod_cast Nat.card_le_card_of_injective
      (fun p : {p : Pairing (Stub d) // SimplePairing p ∧ Q (pairingGraph p)} =>
        (⟨p.val, p.property.2⟩ : {p : Pairing (Stub d) // Q (pairingGraph p)}))
      (fun _ _ hp => Subtype.ext (congrArg (fun z : {p : Pairing (Stub d) // Q (pairingGraph p)} => z.val) hp))
  by_cases hb : b = 0
  · rw [hb, div_zero, zero_mul]
    exact div_nonneg (by dsimp [e]; positivity) (by dsimp [c]; positivity)
  · calc
      _ = a / c := by rw [← mul_div_assoc, div_mul_cancel₀ _ hb]
      _ ≤ _ := div_le_div_of_nonneg_right h (by dsimp [c]; positivity)

end MO481653

namespace MO481653

open Finset
open scoped Classical

variable {V : Type*} (d : V → ℕ)

abbrev LoopWitness := Σ x : Stub d, {i : Fin (d x.1) // i ≠ x.2}

abbrev ParallelWitness :=
  {z : LoopWitness d × LoopWitness d // z.1.1.1 ≠ z.2.1.1}

def LoopOccurs (p : Pairing (Stub d)) (w : LoopWitness d) : Prop :=
  p.val w.1 = ⟨w.1.1, w.2.val⟩

def ParallelOccurs (p : Pairing (Stub d)) (w : ParallelWitness d) : Prop :=
  p.val w.val.1.1 = w.val.2.1 ∧
  p.val ⟨w.val.1.1.1, w.val.1.2.val⟩ = ⟨w.val.2.1.1, w.val.2.2.val⟩

private theorem loop_partner_ne (w : LoopWitness d) : w.1 ≠ (⟨w.1.1, w.2.val⟩ : Stub d) := by
  rintro h
  exact w.2.property.symm (Sigma.mk.inj_iff.mp h).2.eq

theorem loopWitness_fraction {V : Type*} [Fintype V] (d : V → ℕ) {n : ℕ}
    (hn : Fintype.card (Stub d) = 2 * (n + 1)) (w : LoopWitness d) :
    (Nat.card {p : Pairing (Stub d) // LoopOccurs d p w} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) =
      (2 * (n : ℝ) + 1)⁻¹ :=
  pairing_fraction_of_partner (loop_partner_ne d w) hn

theorem parallelWitness_fraction {V : Type*} [Fintype V] (d : V → ℕ) {n : ℕ}
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) (w : ParallelWitness d) :
    (Nat.card {p : Pairing (Stub d) // ParallelOccurs d p w} : ℝ) / (Nat.card (Pairing (Stub d)) : ℝ) =
      ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1))⁻¹ := by
  have hc := w.property
  apply pairing_fraction_of_two_partners
    (x := w.val.1.1) (y := w.val.2.1)
    (z := ⟨w.val.1.1.1, w.val.1.2.val⟩) (w := ⟨w.val.2.1.1, w.val.2.2.val⟩) _ _ _ _ _ _ hn
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh
  · exact loop_partner_ne d w.val.1
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh.symm
  · exact loop_partner_ne d w.val.2
  · intro h
    have hh := congrArg (fun z : Stub d => z.1) h
    exact hc hh

variable [Fintype V]

theorem loopWitness_card_le {D : ℕ} (h : ∀ v, d v ≤ D) :
    Fintype.card (LoopWitness d) ≤ Fintype.card (Stub d) * D := by
  rw [Fintype.card_sigma, ← Finset.card_univ, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply sum_le_sum
  intro x _
  refine (Fintype.card_le_of_injective _ Subtype.val_injective).trans ?_
  simpa only [Fintype.card_fin] using h x.1

theorem parallelWitness_card_le {D : ℕ} (h : ∀ v, d v ≤ D) :
    Fintype.card (ParallelWitness d) ≤ (Fintype.card (Stub d) * D) ^ 2 := by
  calc
    _ ≤ Fintype.card (LoopWitness d × LoopWitness d) :=
      Fintype.card_le_of_injective _ Subtype.val_injective
    _ ≤ _ := by
      rw [Fintype.card_prod, ← sq]
      gcongr
      exact loopWitness_card_le d h

noncomputable local instance pairingFintype'' {α : Type*} [Fintype α] : Fintype (Pairing α) := by
  unfold Pairing
  infer_instance

private noncomputable def averageWitnesses {α W : Type*} [Fintype α] [Fintype W] (R : α → W → Prop) : ℝ :=
  (∑ p : α, ((univ.filter (R p)).card : ℝ)) / (Nat.card α : ℝ)

private theorem averageWitnesses_eq_sum {α W : Type*} [Fintype α] [Fintype W] (R : α → W → Prop) :
    averageWitnesses R =
      ∑ w : W, (Nat.card {p : α // R p w} : ℝ) / (Nat.card α : ℝ) := by
  unfold averageWitnesses
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm, sum_div]

theorem averageLoops_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 1)) :
    averageWitnesses (LoopOccurs d) ≤ 2 * (D : ℝ) := by
  rw [averageWitnesses_eq_sum]
  simp_rw [loopWitness_fraction d hn]
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hc := loopWitness_card_le d h
  rw [hn] at hc
  have hc' : (Fintype.card (LoopWitness d) : ℝ) ≤ (2 * ((n : ℝ) + 1)) * D := by
    exact_mod_cast hc
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem averageParallel_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    averageWitnesses (ParallelOccurs d) ≤ 6 * (D : ℝ) ^ 2 := by
  rw [averageWitnesses_eq_sum]
  simp_rw [parallelWitness_fraction d hn]
  rw [sum_const, nsmul_eq_mul, card_univ]
  have hc := parallelWitness_card_le d h
  rw [hn] at hc
  have hc' : (Fintype.card (ParallelWitness d) : ℝ) ≤ ((2 * ((n : ℝ) + 2)) * D) ^ 2 := by
    exact_mod_cast hc
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  have hpoly : (2 * ((n : ℝ) + 2)) ^ 2 ≤ 6 * ((2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 1)) := by
    nlinarith [show (0 : ℝ) ≤ n by positivity, sq_nonneg (n : ℝ)]
  calc
    _ ≤ _ := hc'
    _ = (2 * ((n : ℝ) + 2)) ^ 2 * (D : ℝ) ^ 2 := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hpoly (sq_nonneg (D : ℝ))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

noncomputable def defectWitnessCount (d : V → ℕ) (p : Pairing (Stub d)) : ℕ :=
  (univ.filter (LoopOccurs d p)).card + (univ.filter (ParallelOccurs d p)).card

theorem defectWitnessCount_eq_zero_iff (p : Pairing (Stub d)) :
    defectWitnessCount d p = 0 ↔ SimplePairing p := by
  unfold defectWitnessCount
  rw [Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨hl, hp⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨v, i⟩ h
      obtain ⟨u, j, hj⟩ : ∃ (u : V) (j : Fin (d u)), p.val ⟨v, i⟩ = ⟨u, j⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      rw [hj] at h
      change u = v at h
      subst u
      have hji : j ≠ i := fun he => p.property.2 ⟨v, i⟩ (hj.trans (by rw [he]))
      exact hl (x := ⟨⟨v, i⟩, j, hji⟩) hj
    · intro v i j hij
      by_contra hne
      obtain ⟨a, k, hk⟩ : ∃ (a : V) (k : Fin (d a)), p.val ⟨v, i⟩ = ⟨a, k⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      obtain ⟨b, l, hl'⟩ : ∃ (b : V) (l : Fin (d b)), p.val ⟨v, j⟩ = ⟨b, l⟩ :=
        ⟨_, _, (Sigma.eta _).symm⟩
      dsimp only at hij
      rw [hk, hl'] at hij
      change a = b at hij
      subst b
      have hkl : l ≠ k := fun he => hne
        ((Sigma.mk.inj_iff.mp (p.val.injective (hk.trans (by rw [he] at hl'; exact hl'.symm)))).2.eq)
      have hva : v ≠ a := by
        intro he
        subst a
        have hki : k ≠ i := fun hki => p.property.2 ⟨v, i⟩ (hk.trans (by rw [hki]))
        exact hl (x := ⟨⟨v, i⟩, k, hki⟩) hk
      exact hp (x := ⟨⟨⟨⟨v, i⟩, j, fun h => hne h.symm⟩, ⟨⟨a, k⟩, l, hkl⟩⟩, hva⟩) ⟨hk, hl'⟩
  · rintro ⟨hl, hp⟩
    constructor
    · intro w hw
      change p.val w.1 = (⟨w.1.1, w.2.val⟩ : Stub d) at hw
      have hh := congrArg (fun z : Stub d => z.1) hw
      exact hl w.1 hh
    · rintro ⟨⟨⟨⟨v, i⟩, j, hj⟩, ⟨⟨u, k⟩, l, _⟩⟩, _⟩ ⟨h₁, h₂⟩
      have he : (p.val ⟨v, i⟩).1 = (p.val ⟨v, j⟩).1 := by rw [h₁, h₂]
      exact hj (hp v he).symm

theorem averageDefectWitnessCount_le {D n : ℕ} (h : ∀ v, d v ≤ D)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    (∑ p : Pairing (Stub d), (defectWitnessCount d p : ℝ)) / (Nat.card (Pairing (Stub d)) : ℝ) ≤
      2 * (D : ℝ) + 6 * (D : ℝ) ^ 2 := by
  have h₁ := averageLoops_le d h (n := n + 1) (by simpa [Nat.add_assoc] using hn)
  have h₂ := averageParallel_le d h hn
  simpa only [defectWitnessCount, Nat.cast_add, Finset.sum_add_distrib, add_div, averageWitnesses]
    using add_le_add h₁ h₂

private theorem bounded_fraction_of_average_le {P : Type*} [Fintype P]
    (f : P → ℕ) {K : ℕ} (hP : 0 < (Nat.card P : ℝ))
    (havg : (∑ p : P, (f p : ℝ)) / (Nat.card P : ℝ) ≤ K) :
    (1 / 2 : ℝ) ≤ (Nat.card {p : P // f p ≤ 2 * K} : ℝ) / (Nat.card P : ℝ) := by
  classical
  have hsum : (∑ p : P, (f p : ℝ)) ≤ K * (Nat.card P : ℝ) :=
    (div_le_iff₀ hP).mp havg
  let s : Finset P := univ.filter (fun p => 2 * K < f p)
  have hlow : (∑ p ∈ s, (f p : ℝ)) ≤ ∑ p : P, (f p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hhigh : (s.card : ℝ) * (2 * (K : ℝ) + 1) ≤ ∑ p ∈ s, (f p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact_mod_cast (show 2 * K + 1 ≤ f p by omega)
  have hcompl : Nat.card {p : P // f p ≤ 2 * K} + s.card = Nat.card P := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype (fun p => f p ≤ 2 * K)]
    have he : sᶜ = univ.filter (fun p : P => f p ≤ 2 * K) := by
      ext p
      simp [s]
    rw [← he]
    simp
  have hc : (Nat.card {p : P // f p ≤ 2 * K} : ℝ) + s.card = (Nat.card P : ℝ) := by
    exact_mod_cast hcompl
  apply (le_div_iff₀ hP).mpr
  have hh := (hhigh.trans (hlow.trans hsum))
  have hs : (s.card : ℝ) ≤ (Nat.card P : ℝ) / 2 := by
    by_contra! hbad
    have hpos : 0 < 2 * (K : ℝ) + 1 := by positivity
    have hlt := mul_lt_mul_of_pos_right hbad hpos
    nlinarith
  linarith

theorem boundedDefectWitness_fraction {n : ℕ} (h : ∀ v, d v ≤ 6)
    (hn : Fintype.card (Stub d) = 2 * (n + 2)) :
    (1 / 2 : ℝ) ≤
      (Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} : ℝ) /
        (Nat.card (Pairing (Stub d)) : ℝ) := by
  have hP : (0 : ℝ) < Nat.card (Pairing (Stub d)) := by
    rw [pairing_card_real hn]
    positivity
  apply bounded_fraction_of_average_le (defectWitnessCount d) (K := 228) hP
  convert averageDefectWitnessCount_le d h hn using 1
  norm_num

theorem profile_boundedDefectWitness_fraction {m : ℕ} (hm : 0 < m) :
    (1 / 2 : ℝ) ≤
      (Nat.card {p : Pairing (Stub (profileStubDegree m)) //
        defectWitnessCount (profileStubDegree m) p ≤ 456} : ℝ) /
        (Nat.card (Pairing (Stub (profileStubDegree m))) : ℝ) := by
  have hd (x : Fin (2 * m)) : profileStubDegree m x ≤ 6 := by
    unfold profileStubDegree
    split <;> decide
  apply boundedDefectWitness_fraction (profileStubDegree m) hd (n := 5 * m - 2)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  change (∑ x : Fin (2 * m), if x.val < m then 6 else 4) = _
  have hsum : (∑ x : Fin (2 * m), if x.val < m then 6 else 4) = 10 * m := by
    rw [two_mul, Fin.sum_univ_add]
    have hi (i : Fin m) : ¬ m + i.val < m := by omega
    simp [Fin.castAdd, Fin.natAdd, hi]
    omega
  rw [hsum]
  omega

end MO481653

namespace MO481653

open Filter OMA.S_mo_481653
open scoped Classical Topology

theorem connectedProbability_eq_one_sub {m : ℕ} (hm : 0 < m)
    (hs : 0 < simplePairingFraction (profileStubDegree m)) :
    connectedProbability m =
      1 - degreeGraphFraction (profileStubDegree m) (fun G => ¬ G.Preconnected) := by
  have hn : Nat.card (Profile m) ≠ 0 := by
    intro hz
    unfold simplePairingFraction at hs
    rw [simplePairings_card_all] at hs
    change Nat.card (DegreeProfile (profileStubDegree m)) = 0 at hz
    rw [hz] at hs
    simp at hs
  have hpos : (0 : ℝ) < Nat.card (Profile m) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hV : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have he (G : Profile m) : ¬ G.val.Preconnected ↔ ¬ G.val.Connected := by
    rw [SimpleGraph.connected_iff]
    exact not_congr (and_iff_left hV).symm
  have hbad : Nat.card {G : Profile m // ¬ G.val.Preconnected} =
      Nat.card (Profile m) - Nat.card {G : Profile m // G.val.Connected} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    simp [Nat.card_eq_fintype_card]
  have hle : Nat.card {G : Profile m // G.val.Connected} ≤ Nat.card (Profile m) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  change _ = 1 - (Nat.card {G : Profile m // ¬ G.val.Preconnected} : ℝ) / (Nat.card (Profile m) : ℝ)
  rw [connectedProbability, hbad, Nat.cast_sub hle]
  field_simp
  ring

theorem probability_even_limit_of_simple_lower_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ k : ℕ in atTop, ε ≤ simplePairingFraction (profileStubDegree (2 * k))) :
    Tendsto (fun k : ℕ => probability (2 * k)) atTop (𝓝 1) := by
  apply probability_even_limit_of_connected_limit
  let B (k : ℕ) := degreeGraphFraction (profileStubDegree (2 * k)) (fun G => ¬ G.Preconnected)
  have hlo : ∀ᶠ k : ℕ in atTop, 0 ≤ B k :=
    Eventually.of_forall fun _ => by unfold B degreeGraphFraction; positivity
  have hup : ∀ᶠ k : ℕ in atTop, B k ≤ disconnectedProfilePairingFraction (2 * k) / ε := by
    filter_upwards [h] with k hk
    apply (le_div_iff₀ hε).mpr
    have hB : 0 ≤ B k := by unfold B degreeGraphFraction; positivity
    exact (mul_le_mul_of_nonneg_left hk hB).trans
      (degreeGraphFraction_mul_simplePairingFraction_le (profileStubDegree (2 * k))
        (fun G => ¬ G.Preconnected))
  have hscale : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2 * k; omega) tendsto_id
  have hupper : Tendsto (fun k => disconnectedProfilePairingFraction (2 * k) / ε) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using
      (disconnectedProfilePairingFraction_tendsto.comp hscale).div_const ε
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hlo hup
  have hlimit : Tendsto (fun k => 1 - B k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hB
  apply hlimit.congr'
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with k hk hkn
  exact (connectedProbability_eq_one_sub (by omega) (hε.trans_le hk)).symm

theorem solution_of_simple_lower_bound {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ k : ℕ in atTop, ε ≤ simplePairingFraction (profileStubDegree (2 * k))) :
    type_of% @OMA.S_mo_481653.main :=
  ⟨fun _ G => halfDegrees_iff_componentDegreeSum G,
    fun _ G => connected_hasHalfFactor_iff_even G,
    probability_odd, probability_even_limit_of_simple_lower_bound hε h⟩

end MO481653

namespace MO481653

open Equiv Finset
open scoped Classical

variable {α V : Type*} {d : V → ℕ}

/-- Swap two stubs in the names of all matched pairs. When they belong to
different pairs this interchanges their partners. -/
noncomputable def switchPairing (p : Pairing α) (a b : α) : Pairing α := by
  let e := Equiv.swap a b
  let f (x : α) := e (p.val (e x))
  have hi : Function.Involutive f := by
    intro x
    dsimp only [f, e]
    rw [swap_apply_self, p.property.1, swap_apply_self]
  refine ⟨hi.toPerm f, hi, fun x h => p.property.2 (e x) (e.injective ?_)⟩
  change f x = x at h
  change f x = e (e x)
  rw [h]
  exact (swap_apply_self a b x).symm

theorem switchPairing_apply (p : Pairing α) (a b x : α) :
    (switchPairing p a b).val x = swap a b (p.val (swap a b x)) := rfl

theorem switchPairing_involutive (a b : α) :
    Function.Involutive (fun p : Pairing α => switchPairing p a b) := by
  intro p
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [switchPairing_apply, switchPairing_apply, swap_apply_self, swap_apply_self]

def Touched (p : Pairing α) (a b x : α) : Prop :=
  x = a ∨ x = p.val a ∨ x = b ∨ x = p.val b

variable {p : Pairing (Stub d)} {a b : Stub d}

/-- The two original pairs lie on disjoint vertex sets, there is no edge
between those sets, and the second pair is not a loop. -/
structure LegalSwitch (p : Pairing (Stub d)) (a b : Stub d) : Prop where
  disjoint : ∀ u v : Stub d, (u = a ∨ u = p.val a) → (v = b ∨ v = p.val b) → u.1 ≠ v.1
  noCross : ∀ x : Stub d,
    (x.1 = a.1 ∨ x.1 = (p.val a).1) → (p.val x).1 ≠ b.1 ∧ (p.val x).1 ≠ (p.val b).1
  ordinary : b.1 ≠ (p.val b).1

private theorem LegalSwitch.ne (h : LegalSwitch p a b) : a ≠ b :=
  fun hab => h.disjoint a b (Or.inl rfl) (Or.inl rfl) (congrArg (fun z : Stub d => z.1) hab)

private theorem LegalSwitch.left_ne_partner (h : LegalSwitch p a b) : a ≠ p.val b :=
  fun hab => h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) (congrArg (fun z : Stub d => z.1) hab)

private theorem LegalSwitch.partner_ne_right (h : LegalSwitch p a b) : p.val a ≠ b :=
  fun hab => h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) (congrArg (fun z : Stub d => z.1) hab)

theorem switch_at_left (h : LegalSwitch p a b) :
    (switchPairing p a b).val a = p.val b := by
  rw [switchPairing_apply, @swap_apply_left (Stub d) (Classical.decEq _) a b]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val b)
    h.left_ne_partner.symm (p.property.2 b)

theorem switch_at_right (h : LegalSwitch p a b) :
    (switchPairing p a b).val b = p.val a := by
  rw [switchPairing_apply, @swap_apply_right (Stub d) (Classical.decEq _) a b]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val a)
    (p.property.2 a) h.partner_ne_right

theorem switch_at_left_partner (h : LegalSwitch p a b) :
    (switchPairing p a b).val (p.val a) = b := by
  rw [← switch_at_right h, (switchPairing p a b).property.1]

theorem switch_at_right_partner (h : LegalSwitch p a b) :
    (switchPairing p a b).val (p.val b) = a := by
  rw [← switch_at_left h, (switchPairing p a b).property.1]

theorem switch_untouched (x : Stub d) (hx : ¬ Touched p a b x) :
    (switchPairing p a b).val x = p.val x := by
  have ha : x ≠ a := fun e => hx (Or.inl e)
  have hb : x ≠ b := fun e => hx (Or.inr (Or.inr (Or.inl e)))
  have hpa : p.val x ≠ a := fun e => hx (Or.inr (Or.inl (by rw [← e, p.property.1])))
  have hpb : p.val x ≠ b := fun e => hx (Or.inr (Or.inr (Or.inr (by rw [← e, p.property.1]))))
  rw [switchPairing_apply, @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b x ha hb]
  exact @swap_apply_of_ne_of_ne (Stub d) (Classical.decEq _) a b (p.val x) hpa hpb

theorem switch_at_touched_ne (h : LegalSwitch p a b) (x : Stub d) (hx : Touched p a b x) :
    ((switchPairing p a b).val x).1 ≠ x.1 := by
  rcases hx with hx | hx | hx | hx <;> subst x
  · rw [switch_at_left h]
    exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl)).symm
  · rw [switch_at_left_partner h]
    exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl)).symm
  · rw [switch_at_right h]
    exact h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl)
  · rw [switch_at_right_partner h]
    exact h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl)

private theorem LegalSwitch.noCross_rev (h : LegalSwitch p a b) (x : Stub d)
    (hx : x.1 = b.1 ∨ x.1 = (p.val b).1) :
    (p.val x).1 ≠ a.1 ∧ (p.val x).1 ≠ (p.val a).1 := by
  constructor <;> intro hy
  · have hh := h.noCross (p.val x) (Or.inl hy)
    rw [p.property.1] at hh
    exact hx.elim hh.1 hh.2
  · have hh := h.noCross (p.val x) (Or.inr hy)
    rw [p.property.1] at hh
    exact hx.elim hh.1 hh.2

private theorem new_left_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = a.1) (hq : ((switchPairing p a b).val y).1 = (p.val b).1) : y = a := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · rfl
    · rw [switch_at_left_partner h] at hq
      exact (h.ordinary hq).elim
    · exact (h.disjoint a b (Or.inl rfl) (Or.inl rfl) hy.symm).elim
    · exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross y (Or.inl hy)).2 hq).elim

private theorem new_left_partner_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = (p.val a).1) (hq : ((switchPairing p a b).val y).1 = b.1) : y = p.val a := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · rw [switch_at_left h] at hq
      exact (h.ordinary hq.symm).elim
    · rfl
    · exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) hy.symm).elim
    · exact (h.disjoint (p.val a) (p.val b) (Or.inr rfl) (Or.inr rfl) hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross y (Or.inr hy)).1 hq).elim

private theorem new_right_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = b.1) (hq : ((switchPairing p a b).val y).1 = (p.val a).1) : y = b := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · exact (h.disjoint a b (Or.inl rfl) (Or.inl rfl) hy).elim
    · exact (h.disjoint (p.val a) b (Or.inr rfl) (Or.inl rfl) hy).elim
    · rfl
    · exact (h.ordinary hy.symm).elim
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross_rev y (Or.inl hy)).2 hq).elim

private theorem new_right_partner_unique (h : LegalSwitch p a b) (y : Stub d)
    (hy : y.1 = (p.val b).1) (hq : ((switchPairing p a b).val y).1 = a.1) : y = p.val b := by
  by_cases ht : Touched p a b y
  · rcases ht with ht | ht | ht | ht <;> subst y
    · exact (h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) hy).elim
    · exact (h.disjoint (p.val a) (p.val b) (Or.inr rfl) (Or.inr rfl) hy).elim
    · exact (h.ordinary hy).elim
    · rfl
  · rw [switch_untouched y ht] at hq
    exact ((h.noCross_rev y (Or.inr hy)).1 hq).elim

theorem switch_touched_unique (h : LegalSwitch p a b) {x y : Stub d}
    (hx : Touched p a b x) (hxy : x.1 = y.1)
    (he : ((switchPairing p a b).val x).1 = ((switchPairing p a b).val y).1) :
    x = y := by
  rcases hx with hx | hx | hx | hx <;> subst x
  · rw [switch_at_left h] at he
    exact (new_left_unique h y hxy.symm he.symm).symm
  · rw [switch_at_left_partner h] at he
    exact (new_left_partner_unique h y hxy.symm he.symm).symm
  · rw [switch_at_right h] at he
    exact (new_right_unique h y hxy.symm he.symm).symm
  · rw [switch_at_right_partner h] at he
    exact (new_right_partner_unique h y hxy.symm he.symm).symm

def BadStub (p : Pairing (Stub d)) (a : Stub d) : Prop :=
  (p.val a).1 = a.1 ∨
    ∃ x : Stub d, x ≠ a ∧ x.1 = a.1 ∧ (p.val x).1 = (p.val a).1

theorem exists_badStub (p : Pairing (Stub d)) (h : ¬SimplePairing p) :
    ∃ a : Stub d, BadStub p a := by
  by_contra hn
  apply h
  constructor
  · intro a ha
    exact hn ⟨a, Or.inl ha⟩
  · intro v i j hij
    by_contra hi
    have hne : (⟨v,j⟩ : Stub d) ≠ ⟨v,i⟩ := fun hh =>
      hi ((Sigma.mk.inj_iff.mp hh).2.eq.symm)
    exact hn ⟨⟨v,i⟩, Or.inr ⟨⟨v,j⟩, hne, rfl, hij.symm⟩⟩

private theorem loop_after_switch_old (h : LegalSwitch p a b) (w : LoopWitness d)
    (hw : LoopOccurs d (switchPairing p a b) w) : LoopOccurs d p w := by
  by_cases ht : Touched p a b w.1
  · change (switchPairing p a b).val w.1 = (⟨w.1.1, w.2.val⟩ : Stub d) at hw
    have hh := congrArg (fun z : Stub d => z.1) hw
    exact (switch_at_touched_ne h _ ht hh).elim
  · unfold LoopOccurs at *
    rwa [switch_untouched _ ht] at hw

private theorem parallel_after_switch_old (h : LegalSwitch p a b) (w : ParallelWitness d)
    (hw : ParallelOccurs d (switchPairing p a b) w) : ParallelOccurs d p w := by
  rcases w with ⟨⟨⟨⟨v,i⟩, j, hj⟩, ⟨⟨u,k⟩, l, hl⟩⟩, huv⟩
  change (switchPairing p a b).val ⟨v,i⟩ = ⟨u,k⟩ ∧
    (switchPairing p a b).val ⟨v,j⟩ = ⟨u,l⟩ at hw
  have he : ((switchPairing p a b).val ⟨v,i⟩).1 = ((switchPairing p a b).val ⟨v,j⟩).1 := by
    rw [hw.1, hw.2]
  have hi : ¬Touched p a b ⟨v,i⟩ := fun ht =>
    hj (Sigma.mk.inj_iff.mp (switch_touched_unique h (y := ⟨v,j⟩) ht rfl he).symm).2.eq
  have hj' : ¬Touched p a b ⟨v,j⟩ := fun ht =>
    hj (Sigma.mk.inj_iff.mp (switch_touched_unique h (y := ⟨v,i⟩) ht rfl he.symm)).2.eq
  rw [switch_untouched _ hi, switch_untouched _ hj'] at hw
  exact hw

theorem defectWitnessCount_switch_lt [Fintype V] (h : LegalSwitch p a b) (ha : BadStub p a) :
    defectWitnessCount d (switchPairing p a b) < defectWitnessCount d p := by
  let L (r : Pairing (Stub d)) : Finset (LoopWitness d) := univ.filter (LoopOccurs d r)
  let P (r : Pairing (Stub d)) : Finset (ParallelWitness d) := univ.filter (ParallelOccurs d r)
  let q := switchPairing p a b
  have hL : L q ⊆ L p := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, loop_after_switch_old h w (mem_filter.mp hw).2⟩
  have hP : P q ⊆ P p := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, parallel_after_switch_old h w (mem_filter.mp hw).2⟩
  change (L q).card + (P q).card < (L p).card + (P p).card
  by_cases hl : (p.val a).1 = a.1
  · obtain ⟨j, hj⟩ : ∃ j : Fin (d a.1), p.val a = ⟨a.1, j⟩ := by
      cases ha : p.val a with
      | mk u j =>
        rw [ha] at hl
        change u = a.1 at hl
        subst u
        exact ⟨j, rfl⟩
    have hja : j ≠ a.2 := fun e => p.property.2 a (hj.trans (by rw [e]))
    let w : LoopWitness d := ⟨a, j, hja⟩
    have hw : w ∈ L p := mem_filter.mpr ⟨mem_univ _, hj⟩
    have hwn : w ∉ L q := by
      intro hw'
      have hq : q.val a = ⟨a.1, j⟩ := (mem_filter.mp hw').2
      have hh := congrArg (fun z : Stub d => z.1) hq
      exact switch_at_touched_ne h a (Or.inl rfl) hh
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hL, fun e => hwn (e.symm ▸ hw)⟩)) (card_le_card hP)
  · obtain ⟨x, hxa, hx, hpx⟩ := ha.resolve_left hl
    obtain ⟨j, hj⟩ : ∃ j : Fin (d a.1), x = ⟨a.1, j⟩ := by
      cases x with
      | mk u i =>
        change u = a.1 at hx
        subst u
        exact ⟨i, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin (d (p.val a).1), p.val x = ⟨(p.val a).1, k⟩ := by
      cases hpx' : p.val x with
      | mk u i =>
        rw [hpx'] at hpx
        change u = (p.val a).1 at hpx
        subst u
        exact ⟨i, rfl⟩
    have hja : j ≠ a.2 := fun e => hxa (hj.trans (by rw [e]))
    have hka : k ≠ (p.val a).2 := fun e =>
      hxa (p.val.injective (hk.trans (by rw [e])))
    let w : ParallelWitness d := ⟨⟨⟨a, j, hja⟩, ⟨p.val a, k, hka⟩⟩, (fun he => hl he.symm)⟩
    have hw : w ∈ P p := by
      refine mem_filter.mpr ⟨mem_univ _, rfl, ?_⟩
      rw [← hj]
      exact hk
    have hwn : w ∉ P q := by
      intro hw'
      have hh : q.val a = p.val a := (mem_filter.mp hw').2.1
      rw [switch_at_left h] at hh
      exact h.ne (p.val.injective hh.symm)
    exact Nat.add_lt_add_of_le_of_lt (card_le_card hL) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hP, fun e => hwn (e.symm ▸ hw)⟩))

theorem switch_recover (h : LegalSwitch p a b) :
    let q := switchPairing p a b
    q.val (p.val a) = b ∧ switchPairing q a (q.val (p.val a)) = p := by
  dsimp only
  rw [switch_at_left_partner h]
  exact ⟨rfl, switchPairing_involutive a b p⟩

theorem parallel_companion_untouched (h : LegalSwitch p a b) {x : Stub d}
    (hn : (p.val a).1 ≠ a.1) (hx : x ≠ a) (howner : x.1 = a.1) :
    ¬Touched p a b x := by
  rintro (he | he | he | he)
  · exact hx he
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact hn (hh.symm.trans howner)
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact h.disjoint a b (Or.inl rfl) (Or.inl rfl) (howner.symm.trans hh)
  · have hh := congrArg (fun z : Stub d => z.1) he
    exact h.disjoint a (p.val b) (Or.inl rfl) (Or.inr rfl) (howner.symm.trans hh)

section ForwardCount

variable [Fintype V]

private theorem card_stubs_at_le (S : Finset V) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    (univ.filter (fun x : Stub d => x.1 ∈ S)).card ≤ S.card * D := by
  rw [← Fintype.card_subtype, stubCut_card]
  calc
    _ ≤ ∑ _v ∈ S, D := sum_le_sum fun v _ => hD v
    _ = _ := by simp

private theorem card_loopStubs_le (p : Pairing (Stub d)) :
    (univ.filter (fun x : Stub d => (p.val x).1 = x.1)).card ≤ defectWitnessCount d p := by
  let S : Finset (Stub d) := univ.filter (fun x : Stub d => (p.val x).1 = x.1)
  let W : Finset (LoopWitness d) := univ.filter (LoopOccurs d p)
  have he (x : S) : ∃ w ∈ W, w.1 = x.val := by
    have hx := (mem_filter.mp x.property).2
    obtain ⟨j, hj⟩ : ∃ j : Fin (d x.val.1), p.val x.val = ⟨x.val.1, j⟩ := by
      cases h : p.val x.val with
      | mk u j =>
        rw [h] at hx
        change u = x.val.1 at hx
        subst u
        exact ⟨j, rfl⟩
    have hn : j ≠ x.val.2 := fun h => p.property.2 x.val (hj.trans (by rw [h]))
    exact ⟨⟨x.val, j, hn⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  choose w hw hh using he
  let f (x : S) : W := ⟨w x, hw x⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have h := congrArg (fun z : W => z.val.1) he
    exact (hh x).symm.trans (h.trans (hh y))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc.trans (Nat.le_add_right _ _)

theorem legalSwitch_card_lower (p : Pairing (Stub d)) (a : Stub d) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    Fintype.card (Stub d) - (2 * ((2 + 2 * D) * D) + defectWitnessCount d p) ≤
      (univ.filter (LegalSwitch p a)).card := by
  let side : Finset V := {a.1, (p.val a).1}
  let source : Finset (Stub d) := univ.filter (fun x : Stub d => x.1 ∈ side)
  let forbidden := side ∪ source.image (fun x => (p.val x).1)
  let B : Finset (Stub d) := univ.filter (fun x : Stub d => x.1 ∈ forbidden)
  let loops : Finset (Stub d) := univ.filter (fun x : Stub d => (p.val x).1 = x.1)
  let bad := B ∪ B.image p.val ∪ loops
  have hs : side.card ≤ 2 := by dsimp [side]; exact card_insert_le _ _ |>.trans (by simp)
  have hsource : source.card ≤ 2 * D := (card_stubs_at_le side hD).trans (Nat.mul_le_mul_right _ hs)
  have hforbidden : forbidden.card ≤ 2 + 2 * D :=
    (card_union_le side (source.image _)).trans (Nat.add_le_add hs (card_image_le.trans hsource))
  have hB : B.card ≤ (2 + 2 * D) * D :=
    (card_stubs_at_le forbidden hD).trans (Nat.mul_le_mul_right _ hforbidden)
  have hbad : bad.card ≤ 2 * ((2 + 2 * D) * D) + defectWitnessCount d p := by
    refine (card_union_le (B ∪ B.image p.val) loops).trans (Nat.add_le_add ?_ (card_loopStubs_le p))
    have hh := (card_union_le B (B.image p.val)).trans (Nat.add_le_add hB (card_image_le.trans hB) :
      B.card + (B.image p.val).card ≤ (2 + 2 * D) * D + (2 + 2 * D) * D)
    omega
  have hgood : badᶜ ⊆ univ.filter (LegalSwitch p a) := by
    intro b hb
    have hnb : b.1 ∉ forbidden := by
      intro hx
      exact (mem_compl.mp hb) (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩)))
    have hnp : (p.val b).1 ∉ forbidden := by
      intro hx
      apply mem_compl.mp hb
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨p.val b, mem_filter.mpr ⟨mem_univ _, hx⟩, p.property.1 b⟩))
    have hnb' : (p.val b).1 ≠ b.1 := by
      intro e
      exact (mem_compl.mp hb) (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, e⟩))
    refine mem_filter.mpr ⟨mem_univ _, ⟨?_, ?_, Ne.symm hnb'⟩⟩
    · intro u v hu hv he
      have hside : u.1 ∈ side := by
        rcases hu with hu | hu <;> simp [side, hu]
      have hfor : u.1 ∈ forbidden := mem_union_left _ hside
      rcases hv with hv | hv
      · exact hnb ((he.trans (congrArg (fun t : Stub d => t.1) hv)) ▸ hfor)
      · exact hnp ((he.trans (congrArg (fun t : Stub d => t.1) hv)) ▸ hfor)
    · intro x hx
      have hside : x.1 ∈ side := mem_insert.mpr (hx.imp id (fun e => mem_singleton.mpr e))
      have hfor : (p.val x).1 ∈ forbidden := mem_union_right _
        (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hside⟩, rfl⟩)
      exact ⟨fun e => hnb (e ▸ hfor), fun e => hnp (e ▸ hfor)⟩
  have h := card_le_card hgood
  rw [card_compl] at h
  exact (Nat.sub_le_sub_left hbad _).trans h

end ForwardCount

section ReverseCount

variable [Fintype V]

private noncomputable local instance pairingFintypeSwitch {β : Type*} [Fintype β] : Fintype (Pairing β) := by
  unfold Pairing
  infer_instance

abbrev IncomingSwitch (q : Pairing (Stub d)) :=
  {z : Pairing (Stub d) × Stub d × Stub d //
    BadStub z.1 z.2.1 ∧ LegalSwitch z.1 z.2.1 z.2.2 ∧ switchPairing z.1 z.2.1 z.2.2 = q}

private abbrev ReverseCode (q : Pairing (Stub d)) :=
  (Σ a : Stub d, Fin (d a.1)) ⊕ (Σ x : Stub d, Fin (d x.1) × Fin (d (q.val x).1))

private def reverseEndpoints (q : Pairing (Stub d)) : ReverseCode q → Stub d × Stub d
  | .inl ⟨a, j⟩ => (a, ⟨a.1, j⟩)
  | .inr ⟨x, i, j⟩ => (⟨x.1, i⟩, ⟨(q.val x).1, j⟩)

private noncomputable def decodeReverse (q : Pairing (Stub d)) (k : ReverseCode q) :
    Pairing (Stub d) × Stub d × Stub d :=
  let (a, c) := reverseEndpoints q k
  let b := q.val c
  (switchPairing q a b, a, b)

omit [Fintype V] in
private theorem stub_of_owner {x : Stub d} {v : V} (h : x.1 = v) :
    ∃ i : Fin (d v), x = ⟨v, i⟩ := by
  cases x with
  | mk u j =>
    change u = v at h
    subst u
    exact ⟨j, rfl⟩

omit [Fintype V] in
private theorem reverseCode_exists (q : Pairing (Stub d)) (z : IncomingSwitch q) :
    ∃ k : ReverseCode q, decodeReverse q k = z.val := by
  obtain ⟨⟨p, a, b⟩, ha, hab, rfl⟩ := z
  let q := switchPairing p a b
  have hb : q.val (p.val a) = b := (switch_recover hab).1
  have hp : switchPairing q a b = p := switchPairing_involutive a b p
  have hkey : ∃ k : ReverseCode q, reverseEndpoints q k = (a, p.val a) := by
    by_cases hloop : (p.val a).1 = a.1
    · obtain ⟨j, hj⟩ := stub_of_owner hloop
      exact ⟨.inl ⟨a, j⟩, congrArg (Prod.mk a) hj.symm⟩
    · obtain ⟨x, hx, hxa, hpx⟩ := ha.resolve_left hloop
      have hqx : q.val x = p.val x := switch_untouched x (parallel_companion_untouched hab hloop hx hxa)
      obtain ⟨i, hi⟩ := stub_of_owner hxa.symm
      have hc : (p.val a).1 = (q.val x).1 := by rw [hqx, hpx]
      obtain ⟨j, hj⟩ := stub_of_owner hc
      exact ⟨.inr ⟨x, i, j⟩, Prod.ext hi.symm hj.symm⟩
  obtain ⟨k, hk⟩ := hkey
  refine ⟨k, ?_⟩
  change decodeReverse q k = (p, a, b)
  rw [decodeReverse, hk]
  dsimp only
  rw [hb, hp]

theorem incomingSwitch_card_le (q : Pairing (Stub d)) {D : ℕ} (hD : ∀ v, d v ≤ D) :
    Fintype.card (IncomingSwitch q) ≤ Fintype.card (Stub d) * (D + D ^ 2) := by
  choose f hf using reverseCode_exists q
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf x, ← hf y, he]
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, mul_add]
  apply Nat.add_le_add
  · simp only [Fintype.card_fin]
    calc
      _ ≤ ∑ _x : Stub d, D := sum_le_sum fun x _ => hD x.1
      _ = _ := by simp
  · simp only [Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ ∑ _x : Stub d, D ^ 2 := sum_le_sum fun x _ =>
        (Nat.mul_le_mul (hD x.1) (hD (q.val x).1)).trans_eq (sq D).symm
      _ = _ := by simp

private noncomputable def defectLevel (d : V → ℕ) (k : ℕ) : Finset (Pairing (Stub d)) :=
  univ.filter (fun p => defectWitnessCount d p = k)

private noncomputable def defectAtMost (d : V → ℕ) (k : ℕ) : Finset (Pairing (Stub d)) :=
  univ.filter (fun p => defectWitnessCount d p ≤ k)

private theorem defectLevel_le (d : V → ℕ) (hD : ∀ v, d v ≤ 6)
    (hsize : 1248 ≤ Fintype.card (Stub d)) {k : ℕ} (hk : k + 1 ≤ 456) :
    (defectLevel d (k + 1)).card ≤ 84 * (defectAtMost d k).card := by
  let L := Fintype.card (Stub d)
  let A := defectLevel d (k + 1)
  let B := defectAtMost d k
  have hex (p : A) : ∃ a : Stub d, BadStub p.val a := by
    apply exists_badStub
    intro hs
    have hh := (defectWitnessCount_eq_zero_iff d p.val).mpr hs
    have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
    omega
  choose a ha using hex
  let F := Σ p : A, ↥(univ.filter (LegalSwitch p.val (a p)))
  let R := Σ q : B, IncomingSwitch q.val
  let f (z : F) : R := by
    obtain ⟨p, b⟩ := z
    have hab := (mem_filter.mp b.property).2
    let q := switchPairing p.val (a p) b.val
    have hq : q ∈ B := by
      have hh := defectWitnessCount_switch_lt hab (ha p)
      change defectWitnessCount d q < defectWitnessCount d p.val at hh
      have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    exact ⟨⟨q, hq⟩, ⟨(p.val, a p, b.val), ha p, hab, rfl⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨p,b⟩ ⟨p',b'⟩ h
    have h₁ := congrArg (fun z : R => z.2.val.1) h
    change p.val = p'.val at h₁
    have hp : p = p' := Subtype.ext h₁
    subst p'
    have h₂ := congrArg (fun z : R => z.2.val.2.2) h
    change b.val = b'.val at h₂
    exact congrArg (Sigma.mk p) (Subtype.ext h₂)
  have hc := Fintype.card_le_of_injective f hf
  have hforward : L * A.card ≤ 2 * Fintype.card F := by
    rw [Fintype.card_sigma, mul_sum]
    calc
      _ = ∑ _p : A, L := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        rw [Fintype.card_coe]
        have hl := legalSwitch_card_lower p.val (a p) hD
        have hp : defectWitnessCount d p.val = k + 1 := (mem_filter.mp p.property).2
        rw [hp] at hl
        change L - (2 * ((2 + 2 * 6) * 6) + (k + 1)) ≤ _ at hl
        change 1248 ≤ L at hsize
        omega
  have hreverse : Fintype.card R ≤ B.card * (42 * L) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _q : B, 42 * L := by
        apply sum_le_sum
        intro q _
        simpa [L, Nat.mul_comm] using incomingSwitch_card_le q.val hD
      _ = _ := by simp
  have hbal : L * A.card ≤ L * (84 * B.card) := by
    calc
      _ ≤ 2 * Fintype.card F := hforward
      _ ≤ 2 * Fintype.card R := Nat.mul_le_mul_left _ hc
      _ ≤ 2 * (B.card * (42 * L)) := Nat.mul_le_mul_left _ hreverse
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hbal (by change 0 < Fintype.card (Stub d); omega)

private theorem defectAtMost_le (d : V → ℕ) (hD : ∀ v, d v ≤ 6)
    (hsize : 1248 ≤ Fintype.card (Stub d)) (k : ℕ) (hk : k ≤ 456) :
    (defectAtMost d k).card ≤ 85 ^ k * (defectAtMost d 0).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : defectAtMost d (k + 1) = defectAtMost d k ∪ defectLevel d (k + 1) := by
      ext p
      simp only [defectAtMost, defectLevel, mem_filter, mem_univ, true_and, mem_union]
      omega
    rw [he, pow_succ]
    calc
      _ ≤ _ := card_union_le _ _
      _ ≤ (defectAtMost d k).card + 84 * (defectAtMost d k).card :=
        Nat.add_le_add_left (defectLevel_le d hD hsize hk) _
      _ = 85 * (defectAtMost d k).card := by ring
      _ ≤ 85 * (85 ^ k * (defectAtMost d 0).card) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by ring

theorem profile_simplePairing_lower {m : ℕ} (hm : 156 ≤ m) :
    (1 / (2 * 85 ^ (456 : ℕ)) : ℝ) ≤ simplePairingFraction (profileStubDegree m) := by
  let d := profileStubDegree m
  have hD (v : Fin (2 * m)) : d v ≤ 6 := by dsimp [d, profileStubDegree]; split <;> decide
  have hd (v : Fin (2 * m)) : 4 ≤ d v := by dsimp [d, profileStubDegree]; split <;> decide
  have hsize : 1248 ≤ Fintype.card (Stub d) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc
      _ ≤ (2 * m) * 4 := by omega
      _ = ∑ _v : Fin (2 * m), 4 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => hd v)
  have hcount := defectAtMost_le d hD hsize 456 le_rfl
  have hzero : (defectAtMost d 0).card = Nat.card {p : Pairing (Stub d) // SimplePairing p} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp [defectAtMost, defectWitnessCount_eq_zero_iff]
  have h456 : (defectAtMost d 456).card =
      Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [h456, hzero] at hcount
  have hcount' : (Nat.card {p : Pairing (Stub d) // defectWitnessCount d p ≤ 456} : ℝ) ≤
      85 ^ (456 : ℕ) * (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) := by
    exact_mod_cast hcount
  have hf := profile_boundedDefectWitness_fraction (show 0 < m by omega)
  change 1 / 2 ≤ _ / (Nat.card (Pairing (Stub d)) : ℝ) at hf
  have hf' := hf.trans (div_le_div_of_nonneg_right hcount' (by positivity))
  rw [mul_div_assoc] at hf'
  change _ ≤ (Nat.card {p : Pairing (Stub d) // SimplePairing p} : ℝ) / _
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * 85 ^ (456 : ℕ))).mpr
  have hh := mul_le_mul_of_nonneg_left hf' (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

end ReverseCount

end MO481653

theorem OMA.solution : type_of% @OMA.S_mo_481653.main := by
  apply MO481653.solution_of_simple_lower_bound
      (ε := 1 / (2 * 85 ^ (456 : ℕ))) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (78 : ℕ)] with k hk
  exact MO481653.profile_simplePairing_lower (m := 2 * k) (by omega)
