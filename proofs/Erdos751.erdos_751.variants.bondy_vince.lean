import FormalConjectures.ErdosProblems.«751»

namespace OMA.E751
open SimpleGraph
open scoped Classical

variable {W : Type*} {G : SimpleGraph W}

lemma nbg {u v : W} (w : G.Walk u v) (h : G.Adj v u) (hw : s(v, u) ∉ w.edges) :
    ∃ c : G.Walk v v, c.IsCycle ∧ ∀ a ∈ c.support, a = v ∨ a ∈ w.support :=
  ⟨Walk.cons h w.bypass, (Walk.cons_isCycle_iff _ h).mpr ⟨w.bypass_isPath, fun he => hw (w.edges_bypass_subset_edges he)⟩,
    fun a ha => (List.mem_cons.mp (Walk.support_cons h w.bypass ▸ ha)).imp id fun h' => w.support_bypass_subset_support h'⟩

lemma cyc1 {t e : W} (q : G.Walk t e) (hq : q.IsPath) {w w' : W} (hne : w ≠ w')
    (hw : G.Adj e w) (hw' : G.Adj e w') (hws : w ∈ q.support) (hws' : w' ∈ q.support) :
    ∃ (v : W) (c : G.Walk v v), c.IsCycle ∧ ∀ a ∈ c.support, a ∈ q.support := by
  have aux : ∀ x, G.Adj e x → ∀ hxs : x ∈ q.support, s(e, x) ∉ q.edges →
      ∃ (v : W) (c : G.Walk v v), c.IsCycle ∧ ∀ a ∈ c.support, a ∈ q.support := fun x hx hxs hxe =>
    let ⟨c, hc, hcs⟩ := nbg (q.dropUntil x hxs) hx fun he => hxe (q.edges_dropUntil_subset_edges hxs he)
    ⟨e, c, hc, fun a ha => (hcs a ha).elim (fun h => h ▸ q.end_mem_support) fun h' => q.support_dropUntil_subset_support hxs h'⟩
  by_cases h1 : s(e, w) ∈ q.edges
  · by_cases h2 : s(e, w') ∈ q.edges
    · exfalso; apply hne
      have fe : ∀ {u} (r : G.Walk e u), r.IsPath → s(e, w) ∈ r.edges → s(e, w') ∈ r.edges → w = w' := by
        intro u r hr h1 h2; cases r with
        | nil => simp at h1
        | cons h r' =>
          rename_i x; rw [Walk.cons_isPath_iff] at hr
          have key : ∀ y, s(e, y) ∈ (Walk.cons h r').edges → y = x := fun y hy => by
            rcases List.mem_cons.mp (Walk.edges_cons h r' ▸ hy) with hy | hy
            · rcases Sym2.eq_iff.mp hy with ⟨_, h'⟩ | ⟨h', _⟩
              · exact h'
              · exact (h.ne h').elim
            · exact absurd (r'.fst_mem_support_of_mem_edges hy) hr.2
          rw [key w h1, key w' h2]
      exact fe q.reverse hq.reverse (Walk.edges_reverse q ▸ List.mem_reverse.mpr h1)
        (Walk.edges_reverse q ▸ List.mem_reverse.mpr h2)
    · exact aux w' hw' hws' h2
  · exact aux w hw hws h1

lemma lpx [Fintype W] (P : W → Prop) {t : W} :
    ∀ (n : ℕ) {e : W} (q : G.Walk t e), q.IsPath → (∀ a ∈ q.support, P a) → Fintype.card W - q.length ≤ n →
      ∃ (e' : W) (q' : G.Walk t e'), q'.IsPath ∧ (∀ a ∈ q'.support, P a) ∧ ∀ w, G.Adj e' w → P w → w ∈ q'.support
  | 0, _, q, hq, _, hn => by have := hq.length_lt; omega
  | n + 1, e, q, hq, hX, hn => by
    by_cases hmax : ∀ w, G.Adj e w → P w → w ∈ q.support
    · exact ⟨e, q, hq, hX, hmax⟩
    · push_neg at hmax; obtain ⟨w, hw, hwX, hws⟩ := hmax
      refine lpx P n (q.concat hw) (hq.concat hws hw) (fun a ha => ?_) (by rw [Walk.length_concat]; have := hq.length_lt; omega)
      rcases List.mem_append.mp (Walk.support_concat q hw ▸ ha) with h | h
      · exact hX a h
      · exact (List.mem_singleton.mp h) ▸ hwX

lemma n3 [Finite W] {v : W} (hdeg : 3 ≤ Nat.card (G.neighborSet v)) (F : Finset W) (hF : F.card ≤ 2) :
    ∃ w, G.Adj v w ∧ w ∉ F := by
  by_contra hcon; push_neg at hcon
  have h1 := Set.ncard_le_ncard (fun w hw => hcon w hw : G.neighborSet v ⊆ (F : Set W)) F.finite_toSet
  rw [Set.ncard_coe_finset] at h1; rw [Nat.card_coe_set_eq] at hdeg; omega

def RA (G : SimpleGraph W) (P : W → Prop) (x y : W) : Prop := ∃ w : G.Walk x y, ∀ a ∈ w.support, P a

lemma RA.symm {P : W → Prop} {x y : W} (h : RA G P x y) : RA G P y x :=
  let ⟨w, hw⟩ := h; ⟨w.reverse, fun a ha => hw a (List.mem_reverse.mp (Walk.support_reverse w ▸ ha))⟩

lemma RA.trans {P : W → Prop} {x y z : W} (h : RA G P x y) (h' : RA G P y z) : RA G P x z :=
  let ⟨w, hw⟩ := h; let ⟨w', hw'⟩ := h'
  ⟨w.append w', fun a ha => ((Walk.mem_support_append_iff _ _).mp ha).elim (hw a) (hw' a)⟩

lemma conn_insert {B : Finset W} (hB : ∀ u ∈ B, ∀ v ∈ B, RA G (· ∈ B) u v) {s b : W} (hb : b ∈ B) (hsb : G.Adj s b) :
    ∀ u ∈ insert s B, ∀ v ∈ insert s B, RA G (· ∈ insert s B) u v := by
  have key : ∀ v ∈ insert s B, RA G (· ∈ insert s B) s v := fun v hv => by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨Walk.nil, by simp⟩
    · obtain ⟨w, hw⟩ := hB b hb v hv
      exact ⟨Walk.cons hsb w, fun a ha => (List.mem_cons.mp (Walk.support_cons hsb w ▸ ha)).elim
        (fun h => by rw [h]; exact Finset.mem_insert_self _ _) (fun h => Finset.mem_insert_of_mem (hw a h))⟩
  exact fun u hu v hv => (key u hu).symm.trans (key v hv)

lemma cyc2 {u x' y : W} (R : G.Walk x' y) (hR : R.IsPath) (A : G.Walk y u) (hA : A.IsPath)
    (hdis : ∀ a ∈ R.support, a ∈ A.support → a = y) (hadj : G.Adj u x')
    (hx' : x' ∉ A.support) (hu : u ∉ R.support) : (Walk.cons hadj (R.append A)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, fun he => ((List.mem_append.mp (Walk.edges_append R A ▸ he))).elim
    (fun h => hu (R.fst_mem_support_of_mem_edges h)) (fun h => hx' (A.snd_mem_support_of_mem_edges h))⟩
  rw [Walk.isPath_def, Walk.support_append]
  refine List.Nodup.append hR.support_nodup (hA.support_nodup.sublist (List.tail_sublist _)) fun a ha ha' => ?_
  have := hdis a ha (List.mem_of_mem_tail ha'); subst this
  have hn := hA.support_nodup; rw [Walk.support_eq_cons] at hn; exact (List.nodup_cons.mp hn).1 ha'

lemma heart [Fintype W] (hdeg : ∀ x : W, 3 ≤ Nat.card (G.neighborSet x)) (B : Finset W)
    {u : W} (p : G.Walk u u) (hp : p.IsCycle) (hpB : ∀ a ∈ p.support, a ∉ B) {z : W} (hz : z ∈ p.support)
    (hS : ∀ s, s ∉ B → s ∉ p.support → ∀ b ∈ B, ¬ G.Adj s b) {s : W} (hsB : s ∉ B) (hsp : s ∉ p.support) :
    ∃ (v : W) (c : G.Walk v v), c.IsCycle ∧ ∀ a ∈ c.support, a ∉ B ∧ a ≠ z := by
  by_contra hT
  have close_s : ∀ {t1 t2 : W} (w : G.Walk t1 t2), (∀ a ∈ w.support, a ∉ B ∧ a ≠ z ∧ a ≠ s) →
      G.Adj t2 s → G.Adj s t1 → t2 ≠ t1 → False := fun {t1 t2} w hw h2s hs1 hne => by
    obtain ⟨c, hc, hcs⟩ := nbg (w.concat h2s) hs1 fun he => by
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact (hw s (w.fst_mem_support_of_mem_edges he)).2.2 rfl
      · rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h2s.ne h1.symm
        · exact hne h2.symm
    refine hT ⟨s, c, hc, fun a ha => (hcs a ha).elim (fun h => h ▸ ⟨hsB, fun e => hsp (e ▸ hz)⟩) fun h' => ?_⟩
    rcases List.mem_append.mp (Walk.support_concat w h2s ▸ h') with h'' | h''
    · exact ⟨(hw a h'').1, (hw a h'').2.1⟩
    · exact (List.mem_singleton.mp h'') ▸ ⟨hsB, fun e => hsp (e ▸ hz)⟩
  have hnbr : ∀ t, G.Adj s t → t ∉ B → t ≠ z →
      ∃ c ∈ p.support, c ≠ z ∧ RA G (fun a => a ∉ B ∧ a ≠ z ∧ a ≠ s) t c := fun t hst htB htz => by
    obtain ⟨e, q, hq, hqP, hmax⟩ := lpx (G := G) (fun a => a ∉ B ∧ a ≠ z ∧ a ≠ s) (Fintype.card W)
      (Walk.nil : G.Walk t t) (by simp) (fun a ha => (List.mem_singleton.mp (Walk.support_nil ▸ ha)) ▸ ⟨htB, htz, hst.ne.symm⟩) (by simp)
    have heP := hqP e q.end_mem_support
    by_cases hep : e ∈ p.support
    · exact ⟨e, hep, heP.2.1, q, hqP⟩
    · exfalso
      have hnb : ∀ w, G.Adj e w → w ∉ B := fun w hw hwB => hS e heP.1 hep w hwB hw
      obtain ⟨w, hw, hwF⟩ := n3 (hdeg e) {z, s} Finset.card_le_two
      have hwq : w ∈ q.support := hmax w hw ⟨hnb w hw, fun h => hwF (by simp [h]), fun h => hwF (by simp [h])⟩
      obtain ⟨w2, hw2, hw2F⟩ := n3 (hdeg e) {z, w} Finset.card_le_two
      by_cases hw2s : w2 = s
      · rw [hw2s] at hw2
        by_cases het : e = t
        · subst het; rw [Walk.isPath_iff_eq_nil.mp hq, Walk.support_nil, List.mem_singleton] at hwq; exact hw.ne hwq.symm
        · exact close_s q hqP hw2 hst het
      · have hw2q : w2 ∈ q.support := hmax w2 hw2 ⟨hnb w2 hw2, fun h => hw2F (by simp [h]), hw2s⟩
        obtain ⟨v, c, hc, hcs⟩ := cyc1 q hq (Ne.symm fun h => hw2F (by simp [h])) hw hw2 hwq hw2q
        exact hT ⟨v, c, hc, fun a ha => ⟨(hqP a (hcs a ha)).1, (hqP a (hcs a ha)).2.1⟩⟩
  have hsnb : ∀ t, G.Adj s t → t ∉ B := fun t ht htB => hS s hsB hsp t htB ht
  obtain ⟨t1, ht1, ht1F⟩ := n3 (hdeg s) {z} (by simp)
  obtain ⟨t2, ht2, ht2F⟩ := n3 (hdeg s) {z, t1} Finset.card_le_two
  obtain ⟨c1, hc1, hc1z, r1⟩ := hnbr t1 ht1 (hsnb t1 ht1) (fun h => ht1F (by simp [h]))
  obtain ⟨c2, hc2, hc2z, r2⟩ := hnbr t2 ht2 (hsnb t2 ht2) (fun h => ht2F (by simp [h]))
  have harc : ∃ b, ∀ c ∈ p.support, c ≠ z → RA G (fun a => a ∉ B ∧ a ≠ z ∧ a ≠ s) b c := by
    have hp' := hp.rotate hz
    cases hrot : p.rotate z hz with
    | nil => exact absurd (hrot ▸ hp') (by simp)
    | cons h q =>
      have hq := ((Walk.cons_isCycle_iff q h).mp (hrot ▸ hp')).1
      obtain ⟨b, hb, r, hr⟩ := Walk.exists_eq_cons_of_ne h.ne q.reverse
      have hqr : q.reverse.IsPath := hq.reverse; rw [hr, Walk.cons_isPath_iff] at hqr
      refine ⟨b, fun c hc hcz => ?_⟩
      have hcq : c ∈ q.support := (List.mem_cons.mp (Walk.support_cons h q ▸ (hrot ▸ (p.mem_support_rotate_iff z hz).mpr hc))).resolve_left hcz
      have hcr : c ∈ r.support := (List.mem_cons.mp (Walk.support_cons hb r ▸ (hr ▸ (Walk.support_reverse q ▸ List.mem_reverse.mpr hcq)))).resolve_left hcz
      refine ⟨r.takeUntil c hcr, fun a ha => ?_⟩
      have har := r.support_takeUntil_subset_support hcr ha
      have haq : a ∈ q.support := List.mem_reverse.mp (Walk.support_reverse q ▸ (hr ▸ (Walk.support_cons hb r ▸ List.mem_cons_of_mem _ har)))
      have hap : a ∈ p.support := (p.mem_support_rotate_iff z hz).mp (hrot ▸ (Walk.support_cons h q ▸ List.mem_cons_of_mem _ haq))
      exact ⟨hpB a hap, fun haz => hqr.2 (haz ▸ har), fun has => hsp (has ▸ hap)⟩
  obtain ⟨b, hb⟩ := harc
  obtain ⟨w, hw⟩ := (r1.trans (hb c1 hc1 hc1z).symm).trans ((hb c2 hc2 hc2z).trans r2.symm)
  exact close_s w hw ht2.symm ht1 (fun h => ht2F (by simp [h]))

lemma final [Finite W] (hdeg : ∀ x : W, 3 ≤ Nat.card (G.neighborSet x)) (B : Finset W)
    (hB : ∀ u ∈ B, ∀ v ∈ B, RA G (· ∈ B) u v) {u : W} (p : G.Walk u u) (hp : p.IsCycle)
    (hpB : ∀ a ∈ p.support, a ∉ B) (hind : ∀ v ∈ p.support, ∀ w ∈ p.support, G.Adj v w → s(v, w) ∈ p.edges)
    (hall : ∀ a, a ∈ B ∨ a ∈ p.support) :
    ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2 := by
  have split : ∀ {a u : W} (q : G.Walk a u) (j : ℕ), j ≤ q.length →
      ∃ (y : W) (q1 : G.Walk a y) (q2 : G.Walk y u), q = q1.append q2 ∧ q1.length = j := by
    intro a u q; induction q with
    | nil => intro j hj; exact ⟨_, Walk.nil, Walk.nil, rfl, (Nat.le_zero.mp hj).symm⟩
    | cons h q ih => intro j hj; cases j with
      | zero => exact ⟨_, Walk.nil, Walk.cons h q, rfl, rfl⟩
      | succ j => obtain ⟨y, q1, q2, hq, hl⟩ := ih j (by simpa using hj); exact ⟨y, Walk.cons h q1, q2, by rw [hq]; rfl, by simp [hl]⟩
  have out : ∀ {v : W}, v ∈ p.support → ∃ w, G.Adj v w ∧ w ∉ p.support := fun {v} hv => by
    by_contra hcon; push_neg at hcon
    have hsub : G.neighborSet v ⊆ p.toSubgraph.neighborSet v :=
      fun w hw => Walk.adj_toSubgraph_iff_mem_edges.mpr (hind v hv w (hcon w hw) hw)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at h1
    have := hdeg v; rw [Nat.card_coe_set_eq] at this; omega
  cases p with
  | nil => exact absurd hp (by simp)
  | cons h q =>
    have hq := (Walk.cons_isCycle_iff q h).mp hp
    have h3 := hp.three_le_length; rw [Walk.length_cons] at h3
    obtain ⟨y, q1, q2, hq12, hl⟩ := split q ((q.length - 2) / 2) (by omega)
    subst hq12
    have hq1 : q1.IsPath := hq.1.of_append_left
    have hq2 : q2.IsPath := hq.1.of_append_right
    have hl2 : (q1.append q2).length = q1.length + q2.length := Walk.length_append _ _
    have hu1 : u ∉ q1.support := fun hu => by
      have hn := hq.1.support_nodup; rw [Walk.support_append] at hn
      exact (List.nodup_append.mp hn).2.2 u hu u (q2.end_mem_tail_support fun hnil => by have := Walk.nil_iff_length_eq.mp hnil; omega) rfl
    have hsub1 : ∀ a ∈ q1.support, a ∈ (Walk.cons h (q1.append q2)).support := fun a ha =>
      Walk.support_cons h _ ▸ List.mem_cons_of_mem _ ((Walk.mem_support_append_iff _ _).mpr (Or.inl ha))
    have hsub2 : ∀ a ∈ q2.support, a ∈ (Walk.cons h (q1.append q2)).support := fun a ha =>
      Walk.support_cons h _ ▸ List.mem_cons_of_mem _ ((Walk.mem_support_append_iff _ _).mpr (Or.inr ha))
    have hyp := hsub1 y q1.end_mem_support
    have hup := Walk.start_mem_support (Walk.cons h (q1.append q2))
    obtain ⟨x', hx', hx'p⟩ := out hup
    obtain ⟨y', hy', hy'p⟩ := out hyp
    have hx'B := (hall x').resolve_right hx'p
    obtain ⟨wB, hwB⟩ := hB x' hx'B y' ((hall y').resolve_right hy'p)
    have hbyB : ∀ a ∈ wB.bypass.support, a ∈ B := fun a ha => hwB a (wB.support_bypass_subset_support ha)
    have hR : (wB.bypass.concat hy'.symm).IsPath := wB.bypass_isPath.concat (fun hy => hpB y hyp (hbyB y hy)) hy'.symm
    have hRs : ∀ a ∈ (wB.bypass.concat hy'.symm).support, a ∈ B ∨ a = y := fun a ha =>
      (List.mem_append.mp (Walk.support_concat _ _ ▸ ha)).imp (hbyB a) List.mem_singleton.mp
    have huR : u ∉ (wB.bypass.concat hy'.symm).support := fun hu =>
      (hRs u hu).elim (hpB u hup) fun e => hu1 (e ▸ q1.end_mem_support)
    have hA1 : (Walk.cons h q1).reverse.IsPath := ((Walk.cons_isPath_iff h q1).mpr ⟨hq1, hu1⟩).reverse
    have hA1s : ∀ a ∈ (Walk.cons h q1).reverse.support, a ∈ (Walk.cons h (q1.append q2)).support := fun a ha =>
      (List.mem_cons.mp (Walk.support_cons h q1 ▸ List.mem_reverse.mp (Walk.support_reverse _ ▸ ha))).elim (fun e => by rw [e]; exact hup) (hsub1 a)
    have hc1 := cyc2 (wB.bypass.concat hy'.symm) hR (Walk.cons h q1).reverse hA1
      (fun a ha ha' => (hRs a ha).elim (fun h' => absurd h' (hpB a (hA1s a ha'))) id) hx' (fun hh => hpB x' (hA1s x' hh) hx'B) huR
    have hc2 := cyc2 (wB.bypass.concat hy'.symm) hR q2 hq2
      (fun a ha ha' => (hRs a ha).elim (fun h' => absurd h' (hpB a (hsub2 a ha'))) id) hx' (fun hh => hpB x' (hsub2 x' hh) hx'B) huR
    refine ⟨_, ⟨u, _, hc1, rfl⟩, _, ⟨u, _, hc2, rfl⟩, ?_, ?_⟩ <;>
      · simp only [Walk.length_cons, Walk.length_append, Walk.length_reverse, Walk.length_concat]; omega

theorem connected_bv (W : Type*) [Finite W] (G : SimpleGraph W) (hcon : G.Connected)
    (hdeg : ∀ x : W, 3 ≤ Nat.card (G.neighborSet x)) :
    ∃ m ∈ G.cycleLengths, ∃ m' ∈ G.cycleLengths, m < m' ∧ m' ≤ m + 2 := by
  haveI : Fintype W := Fintype.ofFinite W
  haveI : Nonempty W := hcon.nonempty
  let Good (B : Finset W) : Prop :=
    (∀ u ∈ B, ∀ v ∈ B, RA G (· ∈ B) u v) ∧ ∃ (u : W) (p : G.Walk u u), p.IsCycle ∧ ∀ a ∈ p.support, a ∉ B
  have hG0 : Good ∅ := by
    obtain ⟨t⟩ := ‹Nonempty W›
    obtain ⟨e, q, hq, -, hmax⟩ := lpx (G := G) (fun _ => True) (Fintype.card W) (Walk.nil : G.Walk t t) (by simp) (by simp) (by simp)
    obtain ⟨w, hw, -⟩ := n3 (hdeg e) ∅ (by simp)
    obtain ⟨w', hw', hF⟩ := n3 (hdeg e) {w} (by simp)
    obtain ⟨v, c, hc, -⟩ := cyc1 q hq (fun h => hF (by simp [h])) hw hw' (hmax w hw trivial) (hmax w' hw' trivial)
    exact ⟨by simp, v, c, hc, by simp⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card ⟨∅, by simp [hG0]⟩
  obtain ⟨hBconn, u0, p0, hp0, hp0B⟩ := (Finset.mem_filter.mp hB).2
  have hBmax : ∀ B', Good B' → B'.card ≤ B.card := fun B' hB' => hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
  have hex : ∃ n, ∃ (u : W) (p : G.Walk u u), p.IsCycle ∧ (∀ a ∈ p.support, a ∉ B) ∧ p.length = n := ⟨_, u0, p0, hp0, hp0B, rfl⟩
  obtain ⟨u, p, hp, hpB, hlen⟩ := Nat.find_spec hex
  have hind : ∀ v ∈ p.support, ∀ w ∈ p.support, G.Adj v w → s(v, w) ∈ p.edges := fun v hv w hw hvw => by
    by_contra hE
    have hE' : s(v, w) ∉ (p.rotate v hv).edges := fun he => hE ((p.rotate_edges v hv).mem_iff.mp he)
    have hrot_cyc := hp.rotate hv
    cases hrot : p.rotate v hv with
    | nil => exact absurd (hrot ▸ hrot_cyc) (by simp)
    | cons h q =>
      rename_i a
      have hq := ((Walk.cons_isCycle_iff q h).mp (hrot ▸ hrot_cyc)).1
      have hwq : w ∈ q.support := (List.mem_cons.mp (Walk.support_cons h q ▸ (hrot ▸ (p.mem_support_rotate_iff v hv).mpr hw))).resolve_left hvw.ne.symm
      have hE'' : s(v, w) ∉ q.edges := fun he => hE' (hrot ▸ (Walk.edges_cons h q ▸ List.mem_cons_of_mem _ he))
      let c := Walk.cons hvw (q.dropUntil w hwq)
      have hc : c.IsCycle := (Walk.cons_isCycle_iff _ hvw).mpr ⟨hq.dropUntil hwq, fun he => hE'' (q.edges_dropUntil_subset_edges hwq he)⟩
      have hcs : ∀ x ∈ c.support, x ∈ p.support := fun x hx =>
        (p.mem_support_rotate_iff v hv).mp (hrot ▸ (Walk.support_cons h q ▸
          List.mem_cons.mpr ((List.mem_cons.mp (Walk.support_cons hvw _ ▸ hx)).imp id fun h' => q.support_dropUntil_subset_support hwq h')))
      have hle : p.length ≤ c.length := hlen ▸ Nat.find_min' hex ⟨v, c, hc, fun x hx => hpB x (hcs x hx), rfl⟩
      have hspec := congrArg Walk.length (q.take_spec hwq); rw [Walk.length_append] at hspec
      have hpos : 0 < (q.takeUntil w hwq).length := Nat.pos_of_ne_zero fun h0 => by
        have haw : a = w := Walk.eq_of_length_eq_zero h0; subst haw
        exact hE' (hrot ▸ (Walk.edges_cons h q ▸ List.mem_cons_self))
      have hlen_rot : (Walk.cons h q).length = p.length := hrot ▸ Walk.length_rotate p v hv
      simp only [c, Walk.length_cons] at hle hlen_rot; omega
  have hS : ∀ s, s ∉ B → s ∉ p.support → ∀ b ∈ B, ¬ G.Adj s b := fun s hsB hsp b hb hsb => by
    have := hBmax (insert s B) ⟨conn_insert hBconn hb hsb, u, p, hp, fun a ha => by rw [Finset.mem_insert]; rintro (rfl | h'); exact hsp ha; exact hpB a ha h'⟩
    rw [Finset.card_insert_of_notMem hsB] at this; omega
  have hall : ∀ a, a ∈ B ∨ a ∈ p.support := fun s => by
    by_contra hcon'; push_neg at hcon'; obtain ⟨hsB, hsp⟩ := hcon'
    have hBne : B.Nonempty := by_contra fun hne => by
      have hgood : Good {s} := ⟨fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact ⟨Walk.nil, by simp⟩,
        u, p, hp, fun a ha => by rw [Finset.mem_singleton]; rintro rfl; exact hsp ha⟩
      have := hBmax {s} hgood; simp [Finset.not_nonempty_iff_eq_empty.mp hne] at this
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨w0⟩ := hcon.preconnected b0 u
    obtain ⟨d, -, hd1, hd2⟩ := w0.exists_boundary_dart (B : Set W) (Finset.mem_coe.mpr hb0)
      (fun hh => hpB u p.start_mem_support (Finset.mem_coe.mp hh))
    have hd1' : d.fst ∈ B := Finset.mem_coe.mp hd1
    have hd2' : d.snd ∉ B := fun hh => hd2 (Finset.mem_coe.mpr hh)
    have hzp : d.snd ∈ p.support := by_contra fun hh => hS d.snd hd2' hh d.fst hd1' d.adj.symm
    obtain ⟨v, c, hc, hcs⟩ := heart hdeg B p hp hpB hzp hS hsB hsp
    have := hBmax (insert d.snd B) ⟨conn_insert hBconn hd1' d.adj.symm, v, c, hc, fun a ha => by
      rw [Finset.mem_insert]; rintro (rfl | h'); exact (hcs _ ha).2 rfl; exact (hcs a ha).1 h'⟩
    rw [Finset.card_insert_of_notMem hd2'] at this; omega
  exact final hdeg B hBconn p hp hpB hind hall

end OMA.E751

theorem OMA.solution : type_of% @Erdos751.erdos_751.variants.bondy_vince := by
  intro V _ G _ hG
  classical
  have hV : Nonempty V := by_contra fun h => by haveI : IsEmpty V := not_nonempty_iff.mp h; simpa using hG
  let C := G.connectedComponentMk (Classical.choice hV)
  have hdeg : ∀ v : C, 3 ≤ Nat.card (C.toSimpleGraph.neighborSet v) := fun v => by
    have hOrig : 3 ≤ Nat.card (G.neighborSet v.val) := by
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]; exact hG.trans (G.minDegree_le_degree v.val)
    exact hOrig.trans (Nat.card_le_card_of_injective
      (fun w : G.neighborSet v.val => (⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩ : C.toSimpleGraph.neighborSet v))
      fun _ _ h => Subtype.ext (congrArg (fun w => w.val.val) h))
  have liftCycles : C.toSimpleGraph.cycleLengths ⊆ G.cycleLengths := by
    rintro _ ⟨v, w, hw, rfl⟩
    exact ⟨v.val, w.map C.toSimpleGraph_hom, (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hw, SimpleGraph.Walk.length_map _ _⟩
  obtain ⟨m, hm, m', hm', hlt, hgap⟩ := OMA.E751.connected_bv C C.toSimpleGraph C.connected_toSimpleGraph hdeg
  exact ⟨m, liftCycles hm, m', liftCycles hm', hlt, hgap⟩
