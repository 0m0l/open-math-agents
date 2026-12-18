import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1

/-!
# Edge sets of maximum degree two: one path plus disjoint cycles

In a graph whose vertices have degree three except two vertices `x`, `y` of degree two,
an edge set whose odd-degree vertices are `x` and `y` (or none) has all degrees at most two.
By induction on its size it is an `x`-`y` path plus cycles, or only cycles. The even
subsets are the unions of the cycles: removing an edge of a cycle halves their number,
by the bijection `T ↦ (T.erase e) ∆ P` with the remaining path `P` of that cycle.
-/

namespace CycleLeaf
open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- Degree of a vertex in an edge set. -/
noncomputable def dg (A : Finset (Sym2 V)) (v : V) : ℕ := (A.filter fun e => v ∈ e).card

/-- The even subsets of an edge set. -/
noncomputable def ev (S : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  S.powerset.filter fun T => ∀ v : V, Even (dg T v)

lemma card_symmDiff_add (X Y : Finset (Sym2 V)) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  have hd : Disjoint (X \ Y) (Y \ X) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb; exact ha.2 hb.1
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hd, Finset.inter_comm Y X] at *
  omega

lemma dg_symmDiff (A B : Finset (Sym2 V)) (v : V) :
    Even (dg (symmDiff A B) v) ↔ (Even (dg A v) ↔ Even (dg B v)) := by
  have hf : ((symmDiff A B).filter fun e => v ∈ e) =
      symmDiff (A.filter fun e => v ∈ e) (B.filter fun e => v ∈ e) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  unfold dg
  rw [hf]
  have := card_symmDiff_add (A.filter fun e => v ∈ e) (B.filter fun e => v ∈ e)
  have key : Even ((symmDiff (A.filter fun e => v ∈ e) (B.filter fun e => v ∈ e)).card) ↔
      Even ((A.filter fun e => v ∈ e).card + (B.filter fun e => v ∈ e).card) := by
    rw [← this]; simp [Nat.even_add]
  rw [key, Nat.even_add]

lemma dg_erase (S : Finset (Sym2 V)) (e : Sym2 V) (he : e ∈ S) (v : V) :
    dg (S.erase e) v + (if v ∈ e then 1 else 0) = dg S v := by
  unfold dg
  rw [Finset.filter_erase]
  split_ifs with hv
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨he, hv⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [hv])]; simp

lemma dg_insert (S : Finset (Sym2 V)) (e : Sym2 V) (he : e ∉ S) (v : V) :
    dg (insert e S) v = dg S v + (if v ∈ e then 1 else 0) := by
  have := dg_erase (insert e S) e (Finset.mem_insert_self e S) v
  rw [Finset.erase_insert he] at this
  omega

lemma dg_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) (v : V) : dg A v ≤ dg B v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma path_parity {u w : V} (p : G.Walk u w) (hp : p.IsPath) (huw : u ≠ w) (v : V) :
    Even (dg p.edges.toFinset v) ↔ ¬ (v = u ∨ v = w) := by
  have h := hp.isTrail.even_countP_edges_iff v
  have hset : (p.edges.toFinset.filter fun f => v ∈ f) =
      (p.edges.filter fun f => decide (v ∈ f)).toFinset := by
    ext f; simp
  unfold dg
  rw [hset, List.toFinset_card_of_nodup (hp.isTrail.edges_nodup.filter _),
    ← List.countP_eq_length_filter, h]
  constructor
  · intro h' hv; rcases hv with hv | hv
    · exact (h' huw).1 hv
    · exact (h' huw).2 hv
  · intro h' _; exact ⟨fun hv => h' (Or.inl hv), fun hv => h' (Or.inr hv)⟩

lemma mem_edge_of_mem_support : ∀ {u w : V} (p : G.Walk u w) (z : V), z ∈ p.support →
    0 < p.length → ∃ e ∈ p.edges, z ∈ e
  | _, _, .nil, z, _, h => by simp at h
  | u, _, @Walk.cons _ _ _ v _ h q, z, hz, _ => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨s(z, v), by simp, Sym2.mem_mk_left _ _⟩
    · by_cases hq : 0 < q.length
      · obtain ⟨e, he, hze⟩ := mem_edge_of_mem_support q z hz hq
        exact ⟨e, by simp [he], hze⟩
      · cases q with
        | nil =>
          simp at hz
          subst hz
          exact ⟨s(u, z), by simp, Sym2.mem_mk_right _ _⟩
        | cons h' q' => simp at hq

lemma sym2_of_mem {e : Sym2 V} {a : V} (h : a ∈ e) : ∃ x, e = s(a, x) := by
  induction e using Sym2.ind with
  | h p q =>
    rcases Sym2.mem_iff.1 h with rfl | rfl
    · exact ⟨q, rfl⟩
    · exact ⟨p, Sym2.eq_swap⟩

theorem claim (n : ℕ) : ∀ S : Finset (Sym2 V), S.card = n → (∀ e ∈ S, e ∈ G.edgeSet) →
    (∀ v, dg S v ≤ 2) →
    (∀ u w, u ≠ w → (∀ v, Odd (dg S v) ↔ v = u ∨ v = w) →
      ∃ (cs : List ℕ) (p : G.Walk u w),
        (∀ d ∈ cs, ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = d) ∧
        (ev S).card = 2 ^ cs.length ∧ p.IsPath ∧ (∀ e ∈ p.edges, e ∈ S) ∧
        S.card = p.length + cs.sum) ∧
    ((∀ v, Even (dg S v)) →
      ∃ cs : List ℕ, (∀ d ∈ cs, ∃ (z : V) (c : G.Walk z z), c.IsCycle ∧ c.length = d) ∧
        (ev S).card = 2 ^ cs.length ∧ S.card = cs.sum) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hS hdeg
  constructor
  · -- mode with endpoints
    intro u w huw hodd
    have hu1 : dg S u = 1 := by
      have h1 := (hodd u).2 (Or.inl rfl)
      have h2 := hdeg u
      obtain ⟨k, hk⟩ := h1
      omega
    obtain ⟨e, he⟩ : (S.filter fun e => u ∈ e).Nonempty := by
      rw [← Finset.card_pos]; unfold dg at hu1; omega
    rw [Finset.mem_filter] at he
    obtain ⟨heS, hue⟩ := he
    obtain ⟨u', rfl⟩ := sym2_of_mem hue
    have hadj : G.Adj u u' := by simpa using hS _ heS
    have hsing : (S.filter fun f => u ∈ f) = {s(u, u')} := by
      apply Finset.eq_singleton_iff_unique_mem.2
      refine ⟨Finset.mem_filter.2 ⟨heS, hue⟩, fun f hf => ?_⟩
      by_contra hne
      have : 2 ≤ (S.filter fun f => u ∈ f).card := by
        have hsub : ({f, s(u, u')} : Finset (Sym2 V)) ⊆ S.filter fun f => u ∈ f := by
          intro g hg; simp at hg; rcases hg with rfl | rfl
          · exact hf
          · exact Finset.mem_filter.2 ⟨heS, hue⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at this; exact this
      unfold dg at hu1; omega
    set S' := S.erase s(u, u') with hS'def
    have hsub : S' ⊆ S := Finset.erase_subset _ _
    have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one heS
    have hdeg' : ∀ v, dg S' v + (if v ∈ s(u, u') then 1 else 0) = dg S v :=
      dg_erase S s(u, u') heS
    have hevS : ev S = ev S' := by
      ext T
      simp only [ev, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hT, hTe⟩
        refine ⟨?_, hTe⟩
        intro f hf
        refine Finset.mem_erase.2 ⟨?_, hT hf⟩
        rintro rfl
        have hTu : (T.filter fun g => u ∈ g) = {s(u, u')} := by
          apply Finset.eq_singleton_iff_unique_mem.2
          refine ⟨Finset.mem_filter.2 ⟨hf, hue⟩, fun g hg => ?_⟩
          have : g ∈ S.filter fun f => u ∈ f :=
            Finset.mem_filter.2 ⟨hT (Finset.mem_filter.1 hg).1, (Finset.mem_filter.1 hg).2⟩
          rw [hsing] at this; simpa using this
        have := hTe u
        unfold dg at this
        rw [hTu] at this
        simp at this
      · rintro ⟨hT, hTe⟩
        exact ⟨hT.trans hsub, hTe⟩
    have hdegS' : ∀ v, dg S' v ≤ 2 := fun v => (dg_mono hsub v).trans (hdeg v)
    have hS'e : ∀ e ∈ S', e ∈ G.edgeSet := fun e he => hS e (hsub he)
    by_cases hu'w : u' = w
    · subst hu'w
      have heven : ∀ v, Even (dg S' v) := by
        intro v
        have h1 := hdeg' v
        by_cases hv : v = u ∨ v = u'
        · have h2 := (hodd v).2 hv
          rw [if_pos (Sym2.mem_iff.2 hv)] at h1
          rw [← h1] at h2
          rcases Nat.even_or_odd (dg S' v) with h | h
          · exact h
          · exact absurd h2 (Nat.not_odd_iff_even.2 (Odd.add_one h))
        · rw [if_neg (fun h => hv (Sym2.mem_iff.1 h)), add_zero] at h1
          rw [h1]
          exact Nat.not_odd_iff_even.mp (fun h => hv ((hodd v).1 h))
      obtain ⟨cs, hcs, hev', hsum⟩ := (ih S'.card (by omega) S' rfl hS'e hdegS').2 heven
      refine ⟨cs, Walk.cons hadj Walk.nil, hcs, by rw [hevS]; exact hev', ?_, ?_, ?_⟩
      · simp [Walk.cons_isPath_iff, huw]
      · intro f hf; simp at hf; rw [hf]; exact heS
      · simp only [Walk.length_cons, Walk.length_nil]; omega
    · have hu'u : u' ≠ u := hadj.ne.symm
      have hodd' : ∀ v, Odd (dg S' v) ↔ v = u' ∨ v = w := by
        intro v
        have h1 := hdeg' v
        by_cases hvu : v = u
        · subst hvu
          rw [if_pos (Sym2.mem_mk_left v u'), hu1] at h1
          have : dg S' v = 0 := by omega
          rw [this]
          simp only [Nat.not_odd_zero, false_iff]
          rintro (h | h)
          · exact hu'u h.symm
          · exact huw h
        · by_cases hvu' : v = u'
          · subst hvu'
            rw [if_pos (Sym2.mem_mk_right u v)] at h1
            have hS2 : ¬ Odd (dg S v) := fun h => by
              rcases (hodd v).1 h with h | h
              · exact hvu h
              · exact hu'w h
            rw [← h1] at hS2
            simp only [true_or, iff_true]
            rcases Nat.even_or_odd (dg S' v) with h | h
            · exact absurd (Even.add_one h) hS2
            · exact h
          · rw [if_neg (fun h => by rcases Sym2.mem_iff.1 h with h | h <;> contradiction),
              add_zero] at h1
            rw [h1, hodd v]
            constructor
            · rintro (h | h)
              · exact absurd h hvu
              · exact Or.inr h
            · rintro (h | h)
              · exact absurd h hvu'
              · exact Or.inr h
      obtain ⟨cs, p', hcs, hev', hp', hpe', hsum⟩ :=
        (ih S'.card (by omega) S' rfl hS'e hdegS').1 u' w hu'w hodd'
      have hunot : u ∉ p'.support := by
        intro hmem
        have hlen : 0 < p'.length := by
          rcases Nat.eq_zero_or_pos p'.length with h | h
          · exact absurd (Walk.eq_of_length_eq_zero h) hu'w
          · exact h
        obtain ⟨f, hf, huf⟩ := mem_edge_of_mem_support p' u hmem hlen
        have h0 : dg S' u = 0 := by
          have h1 := hdeg' u
          rw [if_pos (Sym2.mem_mk_left u u'), hu1] at h1; omega
        have : 0 < dg S' u := Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hpe' f hf, huf⟩⟩
        omega
      refine ⟨cs, Walk.cons hadj p', hcs, by rw [hevS]; exact hev', ?_, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]; exact ⟨hp', hunot⟩
      · intro f hf
        rw [Walk.edges_cons, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact heS
        · exact hsub (hpe' f hf)
      · rw [Walk.length_cons]; omega
  · -- closed mode
    intro heven
    by_cases hSe : S = ∅
    · subst hSe
      refine ⟨[], by simp, ?_, by simp⟩
      have : ev (∅ : Finset (Sym2 V)) = {∅} := by
        ext T
        simp only [ev, Finset.powerset_empty, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun v => by simp [dg]⟩
      rw [this]; simp
    · obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.2 hSe
      induction e using Sym2.ind with
      | h u w =>
      have hadj : G.Adj u w := by simpa using hS _ heS
      have huw : u ≠ w := hadj.ne
      set S' := S.erase s(u, w) with hS'def
      have hsub : S' ⊆ S := Finset.erase_subset _ _
      have hcard : S'.card + 1 = S.card := Finset.card_erase_add_one heS
      have hdeg' : ∀ v, dg S' v + (if v ∈ s(u, w) then 1 else 0) = dg S v :=
        dg_erase S s(u, w) heS
      have hdegS' : ∀ v, dg S' v ≤ 2 := fun v => (dg_mono hsub v).trans (hdeg v)
      have hS'e : ∀ e ∈ S', e ∈ G.edgeSet := fun e he => hS e (hsub he)
      have hodd' : ∀ v, Odd (dg S' v) ↔ v = u ∨ v = w := by
        intro v
        have h1 := hdeg' v
        have h2 := heven v
        by_cases hv : v = u ∨ v = w
        · rw [if_pos (Sym2.mem_iff.2 hv)] at h1
          rw [← h1] at h2
          simp only [hv, iff_true]
          rcases Nat.even_or_odd (dg S' v) with h | h
          · exact absurd h2 (Nat.not_even_iff_odd.2 (Even.add_one h))
          · exact h
        · rw [if_neg (fun h => hv (Sym2.mem_iff.1 h)), add_zero] at h1
          rw [h1]; simp only [hv, iff_false]; exact Nat.not_odd_iff_even.2 h2
      obtain ⟨cs, p, hcs, hev', hp, hpe, hsum⟩ :=
        (ih S'.card (by omega) S' rfl hS'e hdegS').1 u w huw hodd'
      set P := p.edges.toFinset with hPdef
      have hPS' : P ⊆ S' := fun f hf => hpe f (List.mem_toFinset.1 hf)
      have hPpar := path_parity p hp huw
      have hnotp : s(u, w) ∉ p.edges := fun h => by
        have := hpe _ h
        simp [hS'def] at this
      -- the cycle
      have hcyc : (Walk.cons hadj.symm p).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hp, ?_⟩
        rw [Sym2.eq_swap]; exact hnotp
      refine ⟨(p.length + 1) :: cs, ?_, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨w, Walk.cons hadj.symm p, hcyc, by simp⟩
        · exact hcs d hd
      · -- count even subsets
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := ev S) (fun T => s(u, w) ∈ T)
        have hneg : (ev S).filter (fun T => ¬ s(u, w) ∈ T) = ev S' := by
          ext T
          simp only [ev, Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hT, hTe⟩, hn⟩
            exact ⟨fun f hf => Finset.mem_erase.2 ⟨fun h => hn (h ▸ hf), hT hf⟩, hTe⟩
          · rintro ⟨hT, hTe⟩
            exact ⟨⟨hT.trans hsub, hTe⟩, fun h => by
              have := hT h; simp [hS'def] at this⟩
        have hpos : ((ev S).filter (fun T => s(u, w) ∈ T)).card = (ev S').card := by
          apply Finset.card_nbij' (fun T => symmDiff (T.erase s(u, w)) P)
            (fun T => insert s(u, w) (symmDiff T P))
          · intro T hT
            simp only [Finset.coe_filter, ev, Finset.mem_filter, Finset.mem_powerset,
              Set.mem_setOf_eq] at hT
            obtain ⟨⟨hTS, hTe⟩, heT⟩ := hT
            simp only [ev, Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
            refine ⟨?_, fun v => ?_⟩
            · intro f hf
              rw [Finset.mem_symmDiff] at hf
              rcases hf with ⟨hf, _⟩ | ⟨hf, _⟩
              · exact Finset.erase_subset_erase _ hTS hf
              · exact hPS' hf
            · rw [dg_symmDiff, hPpar v]
              have h1 := dg_erase T s(u, w) heT v
              have h2 := hTe v
              by_cases hv : v = u ∨ v = w
              · rw [if_pos (Sym2.mem_iff.2 hv)] at h1
                simp only [hv, not_true_eq_false, iff_false]
                intro hE
                rw [← h1] at h2
                exact Nat.not_even_iff_odd.2 (Even.add_one hE) h2
              · rw [if_neg (fun h => hv (Sym2.mem_iff.1 h)), add_zero] at h1
                simp only [hv, not_false_eq_true, iff_true]
                rw [h1]; exact h2
          · intro T hT
            simp only [ev, Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hT
            obtain ⟨hTS, hTe⟩ := hT
            have hnot : s(u, w) ∉ symmDiff T P := by
              intro h
              rw [Finset.mem_symmDiff] at h
              rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · have := hTS h; simp [hS'def] at this
              · have := hPS' h; simp [hS'def] at this
            simp only [ev, Finset.coe_filter, Finset.mem_filter, Finset.mem_powerset,
              Set.mem_setOf_eq]
            refine ⟨⟨?_, fun v => ?_⟩, Finset.mem_insert_self _ _⟩
            · intro f hf
              rw [Finset.mem_insert] at hf
              rcases hf with rfl | hf
              · exact heS
              · rw [Finset.mem_symmDiff] at hf
                rcases hf with ⟨hf, _⟩ | ⟨hf, _⟩
                · exact hsub (hTS hf)
                · exact hsub (hPS' hf)
            · rw [dg_insert _ _ hnot]
              have h3 := (dg_symmDiff T P v)
              rw [hPpar v] at h3
              have h2 := hTe v
              by_cases hv : v = u ∨ v = w
              · rw [if_pos (Sym2.mem_iff.2 hv)]
                simp only [hv, not_true_eq_false, iff_false, h2, true_iff] at h3
                rcases Nat.even_or_odd (dg (symmDiff T P) v) with h | h
                · exact absurd h h3
                · exact Odd.add_one h
              · rw [if_neg (fun h => hv (Sym2.mem_iff.1 h)), add_zero]
                simp only [hv, not_false_eq_true, iff_true, h2] at h3
                exact h3
          · intro T hT
            simp only [Finset.coe_filter, ev, Finset.mem_filter, Finset.mem_powerset,
              Set.mem_setOf_eq] at hT
            obtain ⟨_, heT⟩ := hT
            simp only
            rw [symmDiff_symmDiff_cancel_right, Finset.insert_erase heT]
          · intro T hT
            simp only [ev, Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hT
            obtain ⟨hTS, _⟩ := hT
            have hnot : s(u, w) ∉ symmDiff T P := by
              intro h
              rw [Finset.mem_symmDiff] at h
              rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · have := hTS h; simp [hS'def] at this
              · have := hPS' h; simp [hS'def] at this
            simp only
            rw [Finset.erase_insert hnot, symmDiff_symmDiff_cancel_right]
        rw [← hsplit, hneg, hpos, hev', List.length_cons, pow_succ]
        ring
      · simp only [List.sum_cons]; omega

theorem cycle_leaf : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro V G _ _ x y hxy hx hy hrest b S hS hodd
  have hS' : ∀ e ∈ S, e ∈ G.edgeSet := fun e he => by
    have := hS he; simpa using this
  have hle : ∀ v, dg S v ≤ G.degree v := by
    intro v
    unfold dg
    rw [← card_incidenceFinset_eq_degree]
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he
    rw [mem_incidenceFinset]
    exact ⟨hS' e he.1, he.2⟩
  have hdeg : ∀ v, dg S v ≤ 2 := by
    intro v
    by_cases hv : v = x ∨ v = y
    · rcases hv with rfl | rfl
      · exact (hle v).trans hx.le
      · exact (hle v).trans hy.le
    · push Not at hv
      have h3 := (hle v).trans (hrest v hv.1 hv.2).le
      have hev : ¬ Odd (dg S v) := fun h => by
        have := (hodd v).1 h
        rcases this.2 with h' | h'
        · exact hv.1 h'
        · exact hv.2 h'
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨k, hk⟩ := hev
      omega
  have hcl := claim S.card S rfl hS' hdeg
  cases b with
  | true =>
    obtain ⟨cs, p, hcs, hev, hp, _, hsum⟩ := hcl.1 x y hxy (fun v => by
      rw [show dg S v = (S.filter fun e => v ∈ e).card from rfl, hodd v]; simp)
    refine ⟨cs, hcs, ?_, ⟨p, hp, hsum⟩⟩
    unfold ev dg at hev
    convert hev
  | false =>
    obtain ⟨cs, hcs, hev, hsum⟩ := hcl.2 (fun v => by
      rw [← Nat.not_odd_iff_even]
      intro h
      have := (hodd v).1 h
      simp at this)
    refine ⟨cs, hcs, ?_, hsum⟩
    unfold ev dg at hev
    convert hev

end CycleLeaf

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1.H2 :=
  CycleLeaf.cycle_leaf
