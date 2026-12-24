import OMAReductions.R_arxiv_1905_06031_R1

open scoped BigOperators Classical
open OMA.S_arxiv_1905_06031 OMA.R_arxiv_1905_06031_R1

namespace OMA.P_arxiv_1905_06031_R1_H1

section GraphHelpers

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma adjG_adj_iff (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0) (a b : Fin n) :
    (adjG m).Adj a b ↔ 0 < m a b := by
  simp only [adjG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [sym]
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hab
    subst hab
    rw [loop] at h
    exact Nat.lt_irrefl 0 h

def induce_hom {S T : Set (Fin n)} (hST : S ⊆ T) :
    (adjG m).induce S →g (adjG m).induce T :=
  ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩

lemma reachable_mono {S T : Set (Fin n)} (hST : S ⊆ T) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S)
    (hr : ((adjG m).induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ((adjG m).induce T).Reachable ⟨a, hST ha⟩ ⟨b, hST hb⟩ :=
  hr.map (induce_hom hST)

lemma connected_of_mem_reach {S : Set (Fin n)} (r : Fin n) (hr : r ∈ S)
    (hreach : ∀ (v : Fin n) (hv : v ∈ S), ((adjG m).induce S).Reachable ⟨r, hr⟩ ⟨v, hv⟩) :
    ((adjG m).induce S).Connected := by
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  refine ⟨fun x y => (hreach x.1 x.2).symm.trans (hreach y.1 y.2)⟩

lemma connected_singleton (v : Fin n) : ((adjG m).induce ({v} : Set (Fin n))).Connected := by
  apply connected_of_mem_reach v (Set.mem_singleton v)
  intro x hx
  have hxv : x = v := hx
  subst hxv
  exact SimpleGraph.Reachable.refl _

lemma connected_pair (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    {u v : Fin n} (h : 0 < m u v) : ((adjG m).induce ({u, v} : Set (Fin n))).Connected := by
  apply connected_of_mem_reach u (Set.mem_insert u {v})
  intro x hx
  rcases hx with rfl | hx'
  · exact SimpleGraph.Reachable.refl _
  · have hxv : x = v := hx'
    subst hxv
    exact SimpleGraph.Adj.reachable ((adjG_adj_iff sym loop u x).mpr h)

lemma connected_depth2 (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    {S : Set (Fin n)} (r : Fin n) (hr : r ∈ S)
    (h : ∀ v ∈ S, v = r ∨ 0 < m r v ∨ ∃ w ∈ S, 0 < m r w ∧ 0 < m w v) :
    ((adjG m).induce S).Connected := by
  apply connected_of_mem_reach r hr
  intro v hv
  rcases h v hv with rfl | hrv | ⟨w, hw, hrw, hwv⟩
  · exact SimpleGraph.Reachable.refl _
  · have hadj : ((adjG m).induce S).Adj ⟨r, hr⟩ ⟨v, hv⟩ := (adjG_adj_iff sym loop r v).mpr hrv
    exact hadj.reachable
  · have h1 : ((adjG m).induce S).Adj ⟨r, hr⟩ ⟨w, hw⟩ := (adjG_adj_iff sym loop r w).mpr hrw
    have h2 : ((adjG m).induce S).Adj ⟨w, hw⟩ ⟨v, hv⟩ := (adjG_adj_iff sym loop w v).mpr hwv
    exact h1.reachable.trans h2.reachable

lemma connected_insert (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    {S : Set (Fin n)} (hS : ((adjG m).induce S).Connected)
    {x y : Fin n} (hx : x ∈ S) (hxy : 0 < m x y) :
    ((adjG m).induce (insert y S)).Connected := by
  apply connected_of_mem_reach x (Set.mem_insert_of_mem y hx)
  intro v hv
  rcases hv with rfl | hvS
  · have hadj : ((adjG m).induce (insert v S)).Adj ⟨x, Set.mem_insert_of_mem v hx⟩ ⟨v, Set.mem_insert v S⟩ :=
      (adjG_adj_iff sym loop x v).mpr hxy
    exact hadj.reachable
  · exact reachable_mono (Set.subset_insert y S) hx hvS (hS.preconnected ⟨x, hx⟩ ⟨v, hvS⟩)

lemma connected_union_of_edge (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    {S T : Set (Fin n)} (hS : ((adjG m).induce S).Connected) (hT : ((adjG m).induce T).Connected)
    {x y : Fin n} (hx : x ∈ S) (hy : y ∈ T) (hxy : 0 < m x y) :
    ((adjG m).induce (S ∪ T)).Connected := by
  apply connected_of_mem_reach x (Or.inl hx)
  intro v hv
  rcases hv with hvS | hvT
  · exact reachable_mono Set.subset_union_left hx hvS (hS.preconnected ⟨x, hx⟩ ⟨v, hvS⟩)
  · have h1 : ((adjG m).induce (S ∪ T)).Adj ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ :=
      (adjG_adj_iff sym loop x y).mpr hxy
    have h2 : ((adjG m).induce (S ∪ T)).Reachable ⟨y, Or.inr hy⟩ ⟨v, Or.inr hvT⟩ :=
      reachable_mono Set.subset_union_right hy hvT (hT.preconnected ⟨y, hy⟩ ⟨v, hvT⟩)
    exact h1.reachable.trans h2

end GraphHelpers

section KonigBipartite

variable {n : ℕ}

lemma konig_bipartite (R : Fin n → Fin n → Prop) :
    ∃ (CL CR : Finset (Fin n)) (M : Finset (Fin n × Fin n)),
      (∀ u v, R u v → u ∈ CL ∨ v ∈ CR) ∧
      (∀ p ∈ M, R p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      CL.card + CR.card = M.card := by
  classical
  let covers : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun p => ∀ u v, R u v → u ∈ p.1 ∨ v ∈ p.2)
  have hne : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u _ _ => Or.inl (Finset.mem_univ u)⟩⟩
  obtain ⟨⟨CL, CR⟩, hmem, hmin⟩ := Finset.exists_min_image covers (fun p => p.1.card + p.2.card) hne
  have hcov : ∀ u v, R u v → u ∈ CL ∨ v ∈ CR := (Finset.mem_filter.mp hmem).2
  -- Hall matching from CL into univ \ CR
  let tL : {u // u ∈ CL} → Finset (Fin n) := fun u => Finset.univ.filter (fun v => v ∉ CR ∧ R u.1 v)
  have hallL : ∀ s : Finset {u // u ∈ CL}, s.card ≤ (s.biUnion tL).card := by
    intro s
    let A : Finset (Fin n) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hAsub : A ⊆ CL := fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
    let NB : Finset (Fin n) := s.biUnion tL
    have hdisj : Disjoint CR NB := by
      rw [Finset.disjoint_left]
      intro v hvCR hvNB
      rcases Finset.mem_biUnion.mp hvNB with ⟨u, _, hu⟩
      exact (Finset.mem_filter.mp hu).2.1 hvCR
    have hcov' : (CL \ A, CR ∪ NB) ∈ covers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
      by_cases hvCR : v ∈ CR
      · exact Or.inr (Finset.mem_union_left NB hvCR)
      · have huCL : u ∈ CL := (hcov u v huv).resolve_right hvCR
        by_cases huA : u ∈ A
        · rcases Finset.mem_map.mp huA with ⟨u', hu's, hu'eq⟩
          change u'.1 = u at hu'eq
          refine Or.inr (Finset.mem_union_right CR ?_)
          exact Finset.mem_biUnion.mpr ⟨u', hu's, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvCR, hu'eq.symm ▸ huv⟩⟩
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨huCL, huA⟩)
    have hle := hmin (CL \ A, CR ∪ NB) hcov'
    dsimp only at hle
    rw [Finset.card_sdiff_of_subset hAsub, Finset.card_union_of_disjoint hdisj] at hle
    have hAcard : A.card = s.card := Finset.card_map _
    have hAle : A.card ≤ CL.card := Finset.card_le_card hAsub
    change s.card ≤ NB.card
    omega
  obtain ⟨fL, hfL_inj, hfL_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tL).mp hallL
  -- Hall matching from CR into univ \ CL
  let tR : {v // v ∈ CR} → Finset (Fin n) := fun v => Finset.univ.filter (fun u => u ∉ CL ∧ R u v.1)
  have hallR : ∀ s : Finset {v // v ∈ CR}, s.card ≤ (s.biUnion tR).card := by
    intro s
    let B : Finset (Fin n) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    have hBsub : B ⊆ CR := fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩; exact v.2
    let NA : Finset (Fin n) := s.biUnion tR
    have hdisj : Disjoint CL NA := by
      rw [Finset.disjoint_left]
      intro u huCL huNA
      rcases Finset.mem_biUnion.mp huNA with ⟨v, _, hv⟩
      exact (Finset.mem_filter.mp hv).2.1 huCL
    have hcov' : (CL ∪ NA, CR \ B) ∈ covers := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
      by_cases huCL : u ∈ CL
      · exact Or.inl (Finset.mem_union_left NA huCL)
      · have hvCR : v ∈ CR := (hcov u v huv).resolve_left huCL
        by_cases hvB : v ∈ B
        · rcases Finset.mem_map.mp hvB with ⟨v', hv's, hv'eq⟩
          change v'.1 = v at hv'eq
          refine Or.inl (Finset.mem_union_right CL ?_)
          exact Finset.mem_biUnion.mpr ⟨v', hv's, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huCL, hv'eq.symm ▸ huv⟩⟩
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hvCR, hvB⟩)
    have hle := hmin (CL ∪ NA, CR \ B) hcov'
    dsimp only at hle
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_union_of_disjoint hdisj] at hle
    have hBcard : B.card = s.card := Finset.card_map _
    have hBle : B.card ≤ CR.card := Finset.card_le_card hBsub
    change s.card ≤ NA.card
    omega
  obtain ⟨fR, hfR_inj, hfR_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tR).mp hallR
  let ML : Finset (Fin n × Fin n) := Finset.univ.image (fun u : {u // u ∈ CL} => (u.1, fL u))
  let MR : Finset (Fin n × Fin n) := Finset.univ.image (fun v : {v // v ∈ CR} => (fR v, v.1))
  have hML_card : ML.card = CL.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.fst h))]
    simp
  have hMR_card : MR.card = CR.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Prod.snd h))]
    simp
  have hMdisj : Disjoint ML MR := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    rcases Finset.mem_image.mp hpL with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hpR with ⟨v, _, hv⟩
    have h1 : fR v = u.1 := congrArg Prod.fst hv
    exact (Finset.mem_filter.mp (hfR_mem v)).2.1 (h1 ▸ u.2)
  refine ⟨CL, CR, ML ∪ MR, hcov, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · rcases Finset.mem_image.mp hpL with ⟨u, _, rfl⟩
      exact (Finset.mem_filter.mp (hfL_mem u)).2.2
    · rcases Finset.mem_image.mp hpR with ⟨v, _, rfl⟩
      exact (Finset.mem_filter.mp (hfR_mem v)).2.2
  · intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hpL | hpR <;> rcases Finset.mem_union.mp hq with hqL | hqR
    · rcases Finset.mem_image.mp hpL with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hqL with ⟨u2, _, rfl⟩
      have hne12 : u1 ≠ u2 := fun h => hpq (by subst h; rfl)
      exact ⟨fun h => hne12 (Subtype.ext h), fun h => hne12 (hfL_inj h)⟩
    · rcases Finset.mem_image.mp hpL with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hqR with ⟨v, _, rfl⟩
      exact ⟨fun (h : u.1 = fR v) => (Finset.mem_filter.mp (hfR_mem v)).2.1 (h ▸ u.2),
             fun (h : fL u = v.1) => (Finset.mem_filter.mp (hfL_mem u)).2.1 (h.symm ▸ v.2)⟩
    · rcases Finset.mem_image.mp hpR with ⟨v, _, rfl⟩
      rcases Finset.mem_image.mp hqL with ⟨u, _, rfl⟩
      exact ⟨fun (h : fR v = u.1) => (Finset.mem_filter.mp (hfR_mem v)).2.1 (h.symm ▸ u.2),
             fun (h : v.1 = fL u) => (Finset.mem_filter.mp (hfL_mem u)).2.1 (h ▸ v.2)⟩
    · rcases Finset.mem_image.mp hpR with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp hqR with ⟨v2, _, rfl⟩
      have hne12 : v1 ≠ v2 := fun h => hpq (by subst h; rfl)
      exact ⟨fun h => hne12 (hfR_inj h), fun h => hne12 (Subtype.ext h)⟩
  · rw [Finset.card_union_of_disjoint hMdisj, hML_card, hMR_card]

lemma double_cover_bound {m : Fin n → Fin n → ℕ}
    (sym : ∀ a b, m a b = m b a) (Δ : ℕ) (hdeg : ∀ v, ∑ w, m v w ≤ Δ)
    (S : Finset (MEdge m)) (CL CR : Finset (Fin n))
    (hcov : ∀ e ∈ S, (e.1.1.1 ∈ CL ∨ e.1.1.2 ∈ CR) ∧ (e.1.1.2 ∈ CL ∨ e.1.1.1 ∈ CR)) :
    2 * S.card ≤ (CL.card + CR.card) * Δ := by
  classical
  let w : Fin n → ℕ := fun v => (if v ∈ CL then 1 else 0) + (if v ∈ CR then 1 else 0)
  have h2 : ∀ e ∈ S, 2 ≤ w e.1.1.1 + w e.1.1.2 := by
    intro e he
    have hc := hcov e he
    dsimp only [w]
    by_cases h1L : e.1.1.1 ∈ CL <;> by_cases h1R : e.1.1.1 ∈ CR <;>
    by_cases h2L : e.1.1.2 ∈ CL <;> by_cases h2R : e.1.1.2 ∈ CR <;> simp_all
  have hsum1 : 2 * S.card ≤ ∑ e ∈ S, (w e.1.1.1 + w e.1.1.2) := by
    calc 2 * S.card = ∑ _e ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ S, (w e.1.1.1 + w e.1.1.2) := Finset.sum_le_sum h2
  have hsum2 : ∑ e ∈ S, (w e.1.1.1 + w e.1.1.2) =
      ∑ v : Fin n, w v * (S.filter (fun e => e.1.1.1 = v ∨ e.1.1.2 = v)).card := by
    have hrew : ∀ e ∈ S, w e.1.1.1 + w e.1.1.2 =
        ∑ v : Fin n, if e.1.1.1 = v ∨ e.1.1.2 = v then w v else 0 := by
      intro e _
      have hne : e.1.1.1 ≠ e.1.1.2 := ne_of_lt e.2.1
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun v : Fin n => e.1.1.1 = v ∨ e.1.1.2 = v)) =
          {e.1.1.1, e.1.1.2} := by
        ext v; simp [eq_comm]
      rw [hfilt, Finset.sum_pair hne]
    calc ∑ e ∈ S, (w e.1.1.1 + w e.1.1.2)
        = ∑ e ∈ S, ∑ v : Fin n, if e.1.1.1 = v ∨ e.1.1.2 = v then w v else 0 :=
            Finset.sum_congr rfl hrew
      _ = ∑ v : Fin n, ∑ e ∈ S, if e.1.1.1 = v ∨ e.1.1.2 = v then w v else 0 :=
            Finset.sum_comm
      _ = ∑ v : Fin n, w v * (S.filter (fun e => e.1.1.1 = v ∨ e.1.1.2 = v)).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdegS : ∀ v : Fin n, (S.filter (fun e => e.1.1.1 = v ∨ e.1.1.2 = v)).card ≤ Δ := by
    intro v
    let inc := S.filter (fun e => e.1.1.1 = v ∨ e.1.1.2 = v)
    let target : Finset (Σ u : Fin n, Fin (m v u)) := Finset.univ
    have hcard_t : target.card = ∑ u : Fin n, m v u := by
      simp [target, Fintype.card_sigma]
    let emb : {e // e ∈ inc} → (Σ u : Fin n, Fin (m v u)) := fun e =>
      if h : e.1.1.1.1 = v then
        ⟨e.1.1.1.2, ⟨e.1.1.2, h ▸ e.1.2.2⟩⟩
      else
        ⟨e.1.1.1.1, ⟨e.1.1.2, by
          have h2 : e.1.1.1.2 = v := (Finset.mem_filter.mp e.2).2.resolve_left h
          rw [sym v e.1.1.1.1, ← h2]
          exact e.1.2.2⟩⟩
    have hinj : Function.Injective emb := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      have hemb2 : ∀ x : {e // e ∈ inc}, (emb x).2.1 = x.1.1.2 := fun x => by
        dsimp only [emb]
        by_cases hx : x.1.1.1.1 = v
        · rw [dif_pos hx]
        · rw [dif_neg hx]
      have hidx' : a.1.1.2 = b.1.1.2 := by
        rw [← hemb2 a, ← hemb2 b, hab]
      dsimp only [emb] at hab
      by_cases ha : a.1.1.1.1 = v <;> by_cases hb : b.1.1.1.1 = v
      · simp only [dif_pos ha, dif_pos hb, Sigma.mk.inj_iff] at hab
        exact Prod.ext (Prod.ext (ha.trans hb.symm) hab.1) hidx'
      · simp only [dif_pos ha, dif_neg hb, Sigma.mk.inj_iff] at hab
        rcases hab with ⟨h12, _⟩
        have hb2 : b.1.1.1.2 = v := (Finset.mem_filter.mp b.2).2.resolve_left hb
        have hlt1 : v < a.1.1.1.2 := ha ▸ a.1.2.1
        have hlt2 : b.1.1.1.1 < v := hb2 ▸ b.1.2.1
        rw [h12] at hlt1
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · simp only [dif_neg ha, dif_pos hb, Sigma.mk.inj_iff] at hab
        rcases hab with ⟨h12, _⟩
        have ha2 : a.1.1.1.2 = v := (Finset.mem_filter.mp a.2).2.resolve_left ha
        have hlt1 : a.1.1.1.1 < v := ha2 ▸ a.1.2.1
        have hlt2 : v < b.1.1.1.2 := hb ▸ b.1.2.1
        rw [h12] at hlt1
        exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
      · simp only [dif_neg ha, dif_neg hb, Sigma.mk.inj_iff] at hab
        have ha2 : a.1.1.1.2 = v := (Finset.mem_filter.mp a.2).2.resolve_left ha
        have hb2 : b.1.1.1.2 = v := (Finset.mem_filter.mp b.2).2.resolve_left hb
        exact Prod.ext (Prod.ext hab.1 (ha2.trans hb2.symm)) hidx'
    have hle1 : inc.card ≤ target.card := by
      have h1 : Fintype.card {e // e ∈ inc} ≤ Fintype.card (Σ u : Fin n, Fin (m v u)) :=
        Fintype.card_le_of_injective emb hinj
      simpa [target] using h1
    rw [hcard_t] at hle1
    exact hle1.trans (hdeg v)
  have hsumw : ∑ v : Fin n, w v = CL.card + CR.card := by
    simp [w, Finset.sum_add_distrib]
  calc 2 * S.card
      ≤ ∑ v : Fin n, w v * (S.filter (fun e => e.1.1.1 = v ∨ e.1.1.2 = v)).card := hsum2 ▸ hsum1
    _ ≤ ∑ v : Fin n, w v * Δ := Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left (w v) (hdegS v)
    _ = (∑ v : Fin n, w v) * Δ := (Finset.sum_mul _ _ _).symm
    _ = (CL.card + CR.card) * Δ := by rw [hsumw]

end KonigBipartite

section TwoMatchingDecomp

variable {n : ℕ}

def IsOddCycle (R : Fin n → Fin n → Prop) (c : List (Fin n)) : Prop :=
  3 ≤ c.length ∧ Odd c.length ∧ c.Nodup ∧
  ∀ (i : ℕ) (hi : i < c.length), R (c.get ⟨i, hi⟩) (c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩)

def IsTwoMatching (R : Fin n → Fin n → Prop) (E : List (Fin n × Fin n))
    (C : List (List (Fin n))) : Prop :=
  (∀ e ∈ E, R e.1 e.2) ∧
  (∀ c ∈ C, IsOddCycle R c) ∧
  ((E.flatMap (fun e => [e.1, e.2])) ++ C.flatten).Nodup

lemma flatMap_pair_length (L : List (Fin n × Fin n)) :
    (L.flatMap (fun e => [e.1, e.2])).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons _ xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, ih]; omega

lemma even_cycle_to_edges {R : Fin n → Fin n → Prop} (c : List (Fin n))
    (hnd : c.Nodup) (heven : Even c.length)
    (hadj : ∀ (i : ℕ) (hi : i < c.length), R (c.get ⟨i, hi⟩) (c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) :
    ∃ E : List (Fin n × Fin n),
      (∀ e ∈ E, R e.1 e.2) ∧
      (E.flatMap (fun e => [e.1, e.2])).Nodup ∧
      (∀ v ∈ E.flatMap (fun e => [e.1, e.2]), v ∈ c) ∧
      2 * E.length = c.length := by
  obtain ⟨r, hr⟩ := heven
  let E : List (Fin n × Fin n) :=
    (List.finRange r).map (fun i =>
      (c.get ⟨2 * i.1, by omega⟩, c.get ⟨2 * i.1 + 1, by omega⟩))
  have hElen : E.length = r := by simp [E]
  have hflat : E.flatMap (fun e => [e.1, e.2]) = c := by
    apply List.ext_getElem
    · rw [flatMap_pair_length, hElen]; omega
    · intro k hk1 hk2
      have hk_r : k / 2 < r := by omega
      have hEget : E[k / 2]'(by rw [hElen]; exact hk_r) =
          (c.get ⟨2 * (k / 2), by omega⟩, c.get ⟨2 * (k / 2) + 1, by omega⟩) := by
        simp [E]
      have hflat_get : ∀ (L : List (Fin n × Fin n)) (j : ℕ) (hj : j < (L.flatMap (fun e => [e.1, e.2])).length),
          (L.flatMap (fun e => [e.1, e.2]))[j] =
            if j % 2 = 0 then (L[j / 2]'(by have := flatMap_pair_length L; omega)).1
            else (L[j / 2]'(by have := flatMap_pair_length L; omega)).2 := by
        intro L
        induction L with
        | nil => intro j hj; simp at hj
        | cons x xs ih =>
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            cases j' with
            | zero => simp
            | succ j'' =>
              simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                List.getElem_cons_succ]
              have hj'' : j'' < (xs.flatMap (fun e => [e.1, e.2])).length := by
                have h1 := flatMap_pair_length (x :: xs)
                have h2 := flatMap_pair_length xs
                simp only [List.length_cons] at h1
                omega
              rw [ih j'' hj'']
              have hm : (j'' + 1 + 1) % 2 = j'' % 2 := by omega
              have hd : (j'' + 1 + 1) / 2 = j'' / 2 + 1 := by omega
              simp [hm, hd]
      rw [hflat_get E k hk1, hEget]
      by_cases hmod : k % 2 = 0
      · simp only [if_pos hmod, List.get_eq_getElem]
        congr 1; omega
      · simp only [if_neg hmod, List.get_eq_getElem]
        congr 1; omega
  refine ⟨E, ?_, hflat ▸ hnd, fun v hv => hflat ▸ hv, by rw [hElen]; omega⟩
  intro e he
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  have h2i : 2 * i.1 + 1 < c.length := by omega
  have hmod : (2 * i.1 + 1) % c.length = 2 * i.1 + 1 := Nat.mod_eq_of_lt h2i
  simpa [hmod] using hadj (2 * i.1) (by omega)

lemma perm_cycle_extract {R : Fin n → Fin n → Prop} (hirr : ∀ u, ¬ R u u)
    (M : Finset (Fin n × Fin n)) (hne : M.Nonempty)
    (hR : ∀ p ∈ M, R p.1 p.2)
    (hmatch : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    (hbal : ∀ u, (∃ v, (u, v) ∈ M) → ∃ w, (w, u) ∈ M) :
    ∃ c : List (Fin n),
      2 ≤ c.length ∧ c.Nodup ∧
      (∀ (i : ℕ) (hi : i < c.length), (c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ M) ∧
      (∀ v ∈ c, ∀ p ∈ M, p.1 = v ∨ p.2 = v →
        ∃ (i : ℕ), ∃ (hi : i < c.length), p = (c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  have hdom_eq : M.image Prod.fst = M.image Prod.snd := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
      obtain ⟨w, hwu⟩ := hbal a ⟨b, hab⟩
      exact Finset.mem_image.mpr ⟨(w, a), hwu, rfl⟩
    · have h1 : (M.image Prod.fst).card = M.card :=
        Finset.card_image_of_injOn (fun p hp q hq h => by
          by_contra hne; exact (hmatch p hp q hq hne).1 h)
      have h2 : (M.image Prod.snd).card = M.card :=
        Finset.card_image_of_injOn (fun p hp q hq h => by
          by_contra hne; exact (hmatch p hp q hq hne).2 h)
      omega
  let D := M.image Prod.fst
  have hnext : ∀ u ∈ D, ∃ v ∈ D, (u, v) ∈ M := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨a, b⟩, hab, rfl⟩
    have hb : b ∈ D := by
      dsimp only [D]; rw [hdom_eq]
      exact Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
    exact ⟨b, hb, hab⟩
  -- Define step function on Fin n
  let step : Fin n → Fin n := fun u =>
    if h : u ∈ D then Classical.choose (hnext u h) else u
  have hstep_mem : ∀ u ∈ D, step u ∈ D ∧ (u, step u) ∈ M := fun u hu => by
    simp only [step, dif_pos hu]
    exact Classical.choose_spec (hnext u hu)
  have hstep_inj : ∀ u ∈ D, ∀ v ∈ D, step u = step v → u = v := by
    intro u hu v hv h
    have h1 := (hstep_mem u hu).2
    have h2 := (hstep_mem v hv).2
    by_contra huv
    have hne : (u, step u) ≠ (v, step v) := fun heq => huv (congrArg Prod.fst heq)
    exact (hmatch _ h1 _ h2 hne).2 h
  obtain ⟨⟨u0, v0⟩, h0⟩ := hne
  have hu0 : u0 ∈ D := Finset.mem_image.mpr ⟨(u0, v0), h0, rfl⟩
  have hit_mem : ∀ k, step^[k] u0 ∈ D := by
    intro k; induction k with
    | zero => exact hu0
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hstep_mem _ ih).1
  -- Find smallest L > 0 with step^[L] u0 = u0
  have hex : ∃ k > 0, step^[k] u0 = u0 := by
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => step^[k.1] u0) hcard
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    refine ⟨j.1 - i.1, by omega, ?_⟩
    have hcancel : ∀ d a b, step^[d] a = step^[d] b → a ∈ D → b ∈ D → a = b := by
      intro d; induction d with
      | zero => intro a b h _ _; exact h
      | succ d ih =>
        intro a b h ha hb
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        have ha' : step^[d] a ∈ D := by
          clear h hb ih; induction d with
          | zero => exact ha
          | succ d ih' => rw [Function.iterate_succ_apply']; exact (hstep_mem _ ih').1
        have hb' : step^[d] b ∈ D := by
          clear h ha ih ha'; induction d with
          | zero => exact hb
          | succ d ih' => rw [Function.iterate_succ_apply']; exact (hstep_mem _ ih').1
        exact ih a b (hstep_inj _ ha' _ hb' h) ha hb
    have hrew : step^[i.1] (step^[j.1 - i.1] u0) = step^[i.1] u0 := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    exact hcancel i.1 _ u0 hrew (hit_mem _) hu0
  let L := Nat.find hex
  have hL_pos : 0 < L := (Nat.find_spec hex).1
  have hL_eq : step^[L] u0 = u0 := (Nat.find_spec hex).2
  have hL_min : ∀ k, 0 < k → k < L → step^[k] u0 ≠ u0 := fun k hk1 hk2 =>
    fun h => Nat.find_min hex hk2 ⟨hk1, h⟩
  let c : List (Fin n) := (List.range L).map (fun i => step^[i] u0)
  have hclen : c.length = L := by simp [c]
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have h1 : step u0 = u0 := by simpa [hL1] using hL_eq
    have h2 : R u0 (step u0) := hR _ (hstep_mem u0 hu0).2
    rw [h1] at h2
    exact hirr u0 h2
  have hnd : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    have hne_val : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
    have hcancel : ∀ d a b, step^[d] a = step^[d] b → a ∈ D → b ∈ D → a = b := by
      intro d; induction d with
      | zero => intro a b h _ _; exact h
      | succ d ih =>
        intro a b h ha hb
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        have ha' : step^[d] a ∈ D := by
          clear h hb ih; induction d with
          | zero => exact ha
          | succ d ih' => rw [Function.iterate_succ_apply']; exact (hstep_mem _ ih').1
        have hb' : step^[d] b ∈ D := by
          clear h ha ih ha'; induction d with
          | zero => exact hb
          | succ d ih' => rw [Function.iterate_succ_apply']; exact (hstep_mem _ ih').1
        exact ih a b (hstep_inj _ ha' _ hb' h) ha hb
    have hi : i.1 < L := by rw [← hclen]; exact i.2
    have hj : j.1 < L := by rw [← hclen]; exact j.2
    simp only [c, List.getElem_map, List.getElem_range] at hij
    rcases lt_or_gt_of_ne hne_val with hlt | hlt
    · have hrew : step^[i.1] (step^[j.1 - i.1] u0) = step^[i.1] u0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij.symm
      exact hL_min (j.1 - i.1) (by omega) (by omega) (hcancel i.1 _ u0 hrew (hit_mem _) hu0)
    · have hrew : step^[j.1] (step^[i.1 - j.1] u0) = step^[j.1] u0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij
      exact hL_min (i.1 - j.1) (by omega) (by omega) (hcancel j.1 _ u0 hrew (hit_mem _) hu0)
  have hcadj : ∀ (i : ℕ) (hi : i < c.length),
      (c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ M := by
    intro i hi
    have hiL : i < L := hclen ▸ hi
    simp only [List.get_eq_getElem, c, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    by_cases hlast : i + 1 = L
    · have hmod : (i + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod, Function.iterate_zero_apply]
      have heq : step (step^[i] u0) = u0 := by
        rw [← Function.iterate_succ_apply' step i u0, Nat.succ_eq_add_one, hlast, hL_eq]
      have hmem := (hstep_mem _ (hit_mem i)).2
      rwa [heq] at hmem
    · have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, Function.iterate_succ_apply']
      exact (hstep_mem _ (hit_mem i)).2
  refine ⟨c, hclen ▸ hL2, hnd, hcadj, ?_⟩
  intro v hv p hp hpv
  rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
  rcases hpv with hp1 | hp2
  · refine ⟨i, hi, ?_⟩
    have h1 := hcadj i hi
    by_contra hne_p
    exact (hmatch p hp _ h1 hne_p).1 (by simpa [List.get_eq_getElem] using hp1)
  · let j := (i + c.length - 1) % c.length
    have hj : j < c.length := Nat.mod_lt _ (by omega)
    have hj1 : (j + 1) % c.length = i := by
      dsimp only [j]
      rw [Nat.mod_add_mod]
      have : i + c.length - 1 + 1 = i + c.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    refine ⟨j, hj, ?_⟩
    have h1 := hcadj j hj
    by_contra hne_p
    have h2 : p.2 = c.get ⟨(j + 1) % c.length, Nat.mod_lt _ (by omega)⟩ := by
      simpa [List.get_eq_getElem, hj1] using hp2
    exact (hmatch p hp _ h1 hne_p).2 h2

lemma matching_to_two_matching {R : Fin n → Fin n → Prop} (hirr : ∀ u, ¬ R u u)
    (M : Finset (Fin n × Fin n))
    (hR : ∀ p ∈ M, R p.1 p.2)
    (hmatch : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∃ (E : List (Fin n × Fin n)) (C : List (List (Fin n))),
      IsTwoMatching R E C ∧
      M.card ≤ 2 * E.length + (C.map List.length).sum := by
  classical
  -- Strong induction on M.card
  suffices h : ∀ k (M : Finset (Fin n × Fin n)), M.card ≤ k →
      (∀ p ∈ M, R p.1 p.2) →
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
      ∃ (E : List (Fin n × Fin n)) (C : List (List (Fin n))),
        IsTwoMatching R E C ∧
        (∀ v ∈ (E.flatMap (fun e => [e.1, e.2])) ++ C.flatten, ∃ p ∈ M, p.1 = v ∨ p.2 = v) ∧
        M.card ≤ 2 * E.length + (C.map List.length).sum by
    obtain ⟨E, C, htm, _, hcard⟩ := h M.card M le_rfl hR hmatch
    exact ⟨E, C, htm, hcard⟩
  intro k
  induction k with
  | zero =>
    intro M hMk _ _
    have hM0 : M = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hMk)
    subst hM0
    exact ⟨[], [], ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
  | succ k ih =>
    intro M hMk hR hmatch
    by_cases hMempty : M = ∅
    · subst hMempty
      exact ⟨[], [], ⟨by simp, by simp, by simp⟩, by simp, by simp⟩
    have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hMempty
    by_cases hsrc : ∃ u, (∃ v, (u, v) ∈ M) ∧ ¬ (∃ w, (w, u) ∈ M)
    · -- Case 1: source vertex u with out-neighbor v
      rcases hsrc with ⟨u, ⟨v, huv⟩, hnoin⟩
      let M' := M.filter (fun p => p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ v ∧ p.2 ≠ v)
      have hM'sub : M' ⊆ M := Finset.filter_subset _ _
      have hremoved : (M \ M').card ≤ 2 := by
        let S1 := M.filter (fun p => p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v)
        have heq : M \ M' = S1 := by
          ext p; simp only [M', S1, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [heq]
        -- Every p in S1 has p = (u, v) or p.1 = v
        have hsub : S1 ⊆ {(u, v)} ∪ M.filter (fun p => p.1 = v) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpM, h1 | h2 | h3 | h4⟩
          · have : p = (u, v) := by
              by_contra hne; exact (hmatch p hpM (u, v) huv hne).1 h1
            exact Finset.mem_union_left _ (Finset.mem_singleton.mpr this)
          · exact absurd ⟨p.1, h2 ▸ hpM⟩ hnoin
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpM, h3⟩)
          · have : p = (u, v) := by
              by_contra hne; exact (hmatch p hpM (u, v) huv hne).2 h4
            exact Finset.mem_union_left _ (Finset.mem_singleton.mpr this)
        have hfv : (M.filter (fun p => p.1 = v)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro p hp q hq
          rcases Finset.mem_filter.mp hp with ⟨hpM, hp1⟩
          rcases Finset.mem_filter.mp hq with ⟨hqM, hq1⟩
          by_contra hne
          exact (hmatch p hpM q hqM hne).1 (hp1.trans hq1.symm)
        calc S1.card ≤ ({(u, v)} ∪ M.filter (fun p => p.1 = v)).card := Finset.card_le_card hsub
          _ ≤ ({(u, v)} : Finset _).card + (M.filter (fun p => p.1 = v)).card := Finset.card_union_le _ _
          _ ≤ 1 + 1 := by simp only [Finset.card_singleton]; omega
      have huv_not : (u, v) ∉ M' := by simp [M']
      have hM'lt : M'.card < M.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun h => huv_not (h ▸ huv)⟩)
      obtain ⟨E', C', htm', hsupp', hcard'⟩ := ih M' (by omega) (fun p hp => hR p (hM'sub hp))
        (fun p hp q hq => hmatch p (hM'sub hp) q (hM'sub hq))
      have huv_ne : u ≠ v := fun h => hirr u (h ▸ hR _ huv)
      have hu_not : u ∉ (E'.flatMap (fun e => [e.1, e.2])) ++ C'.flatten := by
        intro hu
        obtain ⟨p, hpM', hp⟩ := hsupp' u hu
        have hf := (Finset.mem_filter.mp hpM').2
        rcases hp with h1 | h2
        · exact hf.1 h1
        · exact hf.2.1 h2
      have hv_not : v ∉ (E'.flatMap (fun e => [e.1, e.2])) ++ C'.flatten := by
        intro hv
        obtain ⟨p, hpM', hp⟩ := hsupp' v hv
        have hf := (Finset.mem_filter.mp hpM').2
        rcases hp with h1 | h2
        · exact hf.2.2.1 h1
        · exact hf.2.2.2 h2
      refine ⟨(u, v) :: E', C', ?_, ?_, ?_⟩
      · refine ⟨?_, htm'.2.1, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hR _ huv
          · exact htm'.1 e he'
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          exact ⟨fun h => (List.mem_cons.mp h).elim huv_ne hu_not, hv_not, htm'.2.2⟩
      · intro x hx
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at hx
        rcases hx with hxu | hxv | hx'
        · exact ⟨(u, v), huv, Or.inl hxu.symm⟩
        · exact ⟨(u, v), huv, Or.inr hxv.symm⟩
        · obtain ⟨p, hpM', hp⟩ := hsupp' x hx'
          exact ⟨p, hM'sub hpM', hp⟩
      · have hsplit : M.card = M'.card + (M \ M').card := by
          rw [Finset.card_sdiff_of_subset hM'sub]; omega
        simp only [List.length_cons]
        omega
    · -- Case 2: balanced (permutation) -> extract a cycle
      push Not at hsrc
      obtain ⟨c, hc2, hcnd, hcadj, hcinc⟩ := perm_cycle_extract hirr M hMne hR hmatch hsrc
      let M' := M.filter (fun p => p.1 ∉ c ∧ p.2 ∉ c)
      have hM'sub : M' ⊆ M := Finset.filter_subset _ _
      have hremoved : (M \ M').card ≤ c.length := by
        let cycEdges : Finset (Fin n × Fin n) :=
          (Finset.univ : Finset (Fin c.length)).image
            (fun i => (c.get i, c.get ⟨(i.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩))
        have hsub : M \ M' ⊆ cycEdges := by
          intro p hp
          rcases Finset.mem_sdiff.mp hp with ⟨hpM, hpnot⟩
          have hp_in : p.1 ∈ c ∨ p.2 ∈ c := by
            by_contra h
            push Not at h
            exact hpnot (Finset.mem_filter.mpr ⟨hpM, h.1, h.2⟩)
          have hex_i : ∃ (i : ℕ), ∃ (hi : i < c.length), p = (c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩) := by
            rcases hp_in with h1 | h2
            · exact hcinc p.1 h1 p hpM (Or.inl rfl)
            · exact hcinc p.2 h2 p hpM (Or.inr rfl)
          rcases hex_i with ⟨i, hi, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        calc (M \ M').card ≤ cycEdges.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin c.length)).card := Finset.card_image_le
          _ = c.length := by simp
      have h0M : (c.get ⟨0, by omega⟩, c.get ⟨(0 + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∈ M :=
        hcadj 0 (by omega)
      have h0not : (c.get ⟨0, by omega⟩, c.get ⟨(0 + 1) % c.length, Nat.mod_lt _ (by omega)⟩) ∉ M' := by
        intro h
        exact (Finset.mem_filter.mp h).2.1 (List.get_mem _ _)
      have hM'lt : M'.card < M.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun h => h0not (h ▸ h0M)⟩)
      obtain ⟨E', C', htm', hsupp', hcard'⟩ := ih M' (by omega) (fun p hp => hR p (hM'sub hp))
        (fun p hp q hq => hmatch p (hM'sub hp) q (hM'sub hq))
      have hcdisj : ∀ v ∈ c, v ∉ (E'.flatMap (fun e => [e.1, e.2])) ++ C'.flatten := by
        intro v hvc hv'
        obtain ⟨p, hpM', hp⟩ := hsupp' v hv'
        have hf := (Finset.mem_filter.mp hpM').2
        rcases hp with rfl | rfl
        · exact hf.1 hvc
        · exact hf.2 hvc
      have hsplit : M.card = M'.card + (M \ M').card := by
        rw [Finset.card_sdiff_of_subset hM'sub]; omega
      rcases Nat.even_or_odd c.length with heven | hodd
      · obtain ⟨Ec, hEcR, hEcnd, hEcsub, hEclen⟩ :=
          even_cycle_to_edges c hcnd heven (fun i hi => hR _ (hcadj i hi))
        refine ⟨Ec ++ E', C', ?_, ?_, ?_⟩
        · refine ⟨?_, htm'.2.1, ?_⟩
          · intro e he
            rcases List.mem_append.mp he with he1 | he2
            · exact hEcR e he1
            · exact htm'.1 e he2
          · rw [List.flatMap_append, List.append_assoc, List.nodup_append]
            exact ⟨hEcnd, htm'.2.2, fun v hv1 w hv2 hvw => hcdisj v (hEcsub v hv1) (hvw ▸ hv2)⟩
        · intro x hx
          rw [List.flatMap_append, List.append_assoc, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have hxc : x ∈ c := hEcsub x hx1
            rcases List.mem_iff_getElem.mp hxc with ⟨i, hi, rfl⟩
            exact ⟨(c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩),
              hcadj i hi, Or.inl (by simp [List.get_eq_getElem])⟩
          · obtain ⟨p, hpM', hp⟩ := hsupp' x hx2
            exact ⟨p, hM'sub hpM', hp⟩
        · simp only [List.length_append]
          omega
      · have hc3 : 3 ≤ c.length := by
          rcases hodd with ⟨r, hr⟩; omega
        refine ⟨E', c :: C', ?_, ?_, ?_⟩
        · refine ⟨htm'.1, ?_, ?_⟩
          · intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc''
            · exact ⟨hc3, hodd, hcnd, fun i hi => hR _ (hcadj i hi)⟩
            · exact htm'.2.1 c' hc''
          · rw [List.flatten_cons, List.nodup_append] at *
            have hE'nd : (E'.flatMap (fun e => [e.1, e.2])).Nodup := (List.nodup_append.mp htm'.2.2).1
            have hC'nd : C'.flatten.Nodup := (List.nodup_append.mp htm'.2.2).2.1
            have hEC' : ∀ a ∈ E'.flatMap (fun e => [e.1, e.2]), ∀ b ∈ C'.flatten, a ≠ b :=
              (List.nodup_append.mp htm'.2.2).2.2
            refine ⟨hE'nd, List.nodup_append.mpr ⟨hcnd, hC'nd, fun a hac b hbC' hab =>
              hcdisj a hac (List.mem_append_right _ (hab ▸ hbC'))⟩, ?_⟩
            intro a haE b hb2 hab
            rcases List.mem_append.mp hb2 with hbc | hbC'
            · exact hcdisj b hbc (List.mem_append_left _ (hab ▸ haE))
            · exact hEC' a haE b hbC' hab
        · intro x hx
          rw [List.flatten_cons, List.mem_append] at hx
          rcases hx with hxE | hx2
          · obtain ⟨p, hpM', hp⟩ := hsupp' x (List.mem_append_left _ hxE)
            exact ⟨p, hM'sub hpM', hp⟩
          · rcases List.mem_append.mp hx2 with hxc | hxC'
            · rcases List.mem_iff_getElem.mp hxc with ⟨i, hi, rfl⟩
              exact ⟨(c.get ⟨i, hi⟩, c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩),
                hcadj i hi, Or.inl (by simp [List.get_eq_getElem])⟩
            · obtain ⟨p, hpM', hp⟩ := hsupp' x (List.mem_append_right _ hxC')
              exact ⟨p, hM'sub hpM', hp⟩
        · simp only [List.map_cons, List.sum_cons]
          omega

end TwoMatchingDecomp

section ConnectedTransversal

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma finset_exists_inj_of_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (h : s.card ≤ t.card) :
    Nonempty ({x // x ∈ s} ↪ {y // y ∈ t}) := by
  have h1 : Fintype.card {x // x ∈ s} ≤ Fintype.card {y // y ∈ t} := by
    simpa using h
  exact Function.Embedding.nonempty_of_card_le h1

lemma depth2_transversal_custom
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    {k : ℕ} (e' : Fin k → Fin n × Fin n)
    (hconf : ∀ i j, i ≠ j → ∃ x ∈ ({(e' i).1, (e' i).2} : Set (Fin n)),
      ∃ y ∈ ({(e' j).1, (e' j).2} : Set (Fin n)), 0 < m x y)
    (r : Fin n)
    (A : Finset (Fin k)) (hA : ∀ i ∈ A, 0 < m r (e' i).1 ∧ 0 < m r (e' i).2)
    (B : Finset (Fin k)) (hB : ∀ i : Fin k, i ∉ B → 0 < m r (e' i).1 ∨ 0 < m r (e' i).2)
    (hAB : Disjoint A B)
    (free : Finset (Fin k)) (hfree_sub : free ⊆ A)
    (hfree_card : B.card + free.card ≤ A.card)
    (pref : Fin k → Fin n) (hpref : ∀ i ∈ free, pref i = (e' i).1 ∨ pref i = (e' i).2) :
    ∃ u : Fin k → Fin n,
      (∀ i, u i = (e' i).1 ∨ u i = (e' i).2) ∧
      (∀ i ∈ free, u i = pref i) ∧
      ((adjG m).induce (insert r (Set.range u))).Connected := by
  classical
  have hle : B.card ≤ (A \ free).card := by
    rw [Finset.card_sdiff_of_subset hfree_sub]; omega
  obtain ⟨φ⟩ := finset_exists_inj_of_card_le hle
  -- For each j ∈ B, φ j ∈ A \ free, and j ≠ (φ j).1 since A and B are disjoint
  have hne_φ : ∀ j : {x // x ∈ B}, j.1 ≠ (φ j).1 := by
    intro j heq
    have h1 : (φ j).1 ∈ A := (Finset.mem_sdiff.mp (φ j).2).1
    exact Finset.disjoint_left.mp hAB h1 (heq ▸ j.2)
  -- For each j ∈ B, choose an edge (x_j, y_j) between e' j and e' (φ j)
  have hedge : ∀ j : {x // x ∈ B}, ∃ p : Fin n × Fin n,
      (p.1 = (e' j.1).1 ∨ p.1 = (e' j.1).2) ∧
      (p.2 = (e' (φ j).1).1 ∨ p.2 = (e' (φ j).1).2) ∧
      0 < m p.1 p.2 := by
    intro j
    obtain ⟨x, hx, y, hy, hxy⟩ := hconf j.1 (φ j).1 (hne_φ j)
    exact ⟨(x, y), by simpa using hx, by simpa using hy, hxy⟩
  let pick : {x // x ∈ B} → Fin n × Fin n := fun j => Classical.choose (hedge j)
  have hpick : ∀ j, ((pick j).1 = (e' j.1).1 ∨ (pick j).1 = (e' j.1).2) ∧
      ((pick j).2 = (e' (φ j).1).1 ∨ (pick j).2 = (e' (φ j).1).2) ∧
      0 < m (pick j).1 (pick j).2 := fun j => Classical.choose_spec (hedge j)
  -- Define u : Fin k → Fin n
  let u : Fin k → Fin n := fun i =>
    if h1 : i ∈ free then pref i
    else if h2 : i ∈ B then (pick ⟨i, h2⟩).1
    else if h3 : ∃ j : {x // x ∈ B}, (φ j).1 = i then (pick (Classical.choose h3)).2
    else if 0 < m r (e' i).1 then (e' i).1 else (e' i).2
  have hu_mem : ∀ i, u i = (e' i).1 ∨ u i = (e' i).2 := by
    intro i
    dsimp only [u]
    split_ifs with h1 h2 h3 h4
    · exact hpref i h1
    · exact (hpick ⟨i, h2⟩).1
    · have hj := Classical.choose_spec h3
      have h2' := (hpick (Classical.choose h3)).2.1
      rwa [hj] at h2'
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hu_free : ∀ i ∈ free, u i = pref i := fun i hi => by
    dsimp only [u]; rw [dif_pos hi]
  have hu_B : ∀ j : {x // x ∈ B}, u j.1 = (pick j).1 := by
    intro j
    have hnf : j.1 ∉ free := fun hf => Finset.disjoint_left.mp hAB (hfree_sub hf) j.2
    dsimp only [u]; rw [dif_neg hnf, dif_pos j.2]
  have hu_im : ∀ j : {x // x ∈ B}, u (φ j).1 = (pick j).2 := by
    intro j
    have hA' := Finset.mem_sdiff.mp (φ j).2
    have hnf : (φ j).1 ∉ free := hA'.2
    have hnB : (φ j).1 ∉ B := fun hb => Finset.disjoint_left.mp hAB hA'.1 hb
    have hex : ∃ j' : {x // x ∈ B}, (φ j').1 = (φ j).1 := ⟨j, rfl⟩
    dsimp only [u]
    rw [dif_neg hnf, dif_neg hnB, dif_pos hex]
    have hch : Classical.choose hex = j := φ.injective (Subtype.ext (Classical.choose_spec hex))
    rw [hch]
  refine ⟨u, hu_mem, hu_free, ?_⟩
  apply connected_depth2 sym loop r (Set.mem_insert r _)
  intro v hv
  rcases hv with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · by_cases hiB : i ∈ B
    · right; right
      let j : {x // x ∈ B} := ⟨i, hiB⟩
      refine ⟨u (φ j).1, Set.mem_insert_of_mem r ⟨(φ j).1, rfl⟩, ?_, ?_⟩
      · have hA1 := hA (φ j).1 (Finset.mem_sdiff.mp (φ j).2).1
        rcases hu_mem (φ j).1 with h | h <;> rw [h]
        · exact hA1.1
        · exact hA1.2
      · rw [hu_im j, hu_B j, sym]
        exact (hpick j).2.2
    · right; left
      by_cases hiA : i ∈ A
      · rcases hu_mem i with h | h <;> rw [h]
        · exact (hA i hiA).1
        · exact (hA i hiA).2
      · have hnf : i ∉ free := fun hf => hiA (hfree_sub hf)
        have hnim : ¬ ∃ j : {x // x ∈ B}, (φ j).1 = i := by
          rintro ⟨j, hj⟩
          exact hiA (hj ▸ (Finset.mem_sdiff.mp (φ j).2).1)
        dsimp only [u]
        rw [dif_neg hnf, dif_neg hiB, dif_neg hnim]
        split_ifs with h4
        · exact h4
        · exact (hB i hiB).resolve_left h4

/-- Helper: given three vertices of a triangle and a set P hitting every edge of the triangle,
at least two of the three vertices satisfy P, and in particular if Q also hits every edge,
there is a vertex satisfying both P and Q. -/
lemma tri_exists_both {a b c : Fin n} {P Q : Fin n → Prop}
    (hP : (P a ∨ P b) ∧ (P b ∨ P c) ∧ (P c ∨ P a))
    (hQ : (Q a ∨ Q b) ∧ (Q b ∨ Q c) ∧ (Q c ∨ Q a)) :
    (P a ∧ Q a) ∨ (P b ∧ Q b) ∨ (P c ∧ Q c) := by
  tauto

/-- A triangle is represented as a triple of vertices (a, b, c). -/
def TriMem (t : Fin n × Fin n × Fin n) (v : Fin n) : Prop :=
  v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

/-- The remaining edge of a triangle after removing one of its vertices. -/
def triRest (t : Fin n × Fin n × Fin n) (v : Fin n) : Fin n × Fin n :=
  if v = t.1 then (t.2.1, t.2.2)
  else if v = t.2.1 then (t.1, t.2.2)
  else (t.1, t.2.1)

lemma triRest_spec {t : Fin n × Fin n × Fin n} {v : Fin n}
    (hnd : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hv : TriMem t v) :
    let e := triRest t v
    e.1 ≠ v ∧ e.2 ≠ v ∧ e.1 ≠ e.2 ∧
    TriMem t e.1 ∧ TriMem t e.2 ∧
    ({v, e.1, e.2} : Set (Fin n)) = {t.1, t.2.1, t.2.2} := by
  rcases hv with rfl | rfl | rfl
  · simp [triRest, TriMem, hnd.1.symm, hnd.2.1.symm, hnd.2.2]
  · simp [triRest, TriMem, hnd.1, hnd.1.symm, hnd.2.1, hnd.2.2.symm]
    ext x; simp [or_left_comm]
  · simp [triRest, TriMem, hnd.1, hnd.2.1, hnd.2.1.symm, hnd.2.2, hnd.2.2.symm]
    ext x; simp [or_comm, or_left_comm]

lemma triangle_connected_transversal
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRsym : ∀ u v, R u v → R v u)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {k : ℕ} (hk : 1 ≤ k) (T : Fin k → Fin n × Fin n × Fin n)
    (hTtri : ∀ i, R (T i).1 (T i).2.1 ∧ R (T i).2.1 (T i).2.2 ∧ R (T i).2.2 (T i).1)
    (hTnd : ∀ i, (T i).1 ≠ (T i).2.1 ∧ (T i).1 ≠ (T i).2.2 ∧ (T i).2.1 ≠ (T i).2.2)
    (hTdisj : ∀ i j, i ≠ j → ∀ x y, TriMem (T i) x → TriMem (T j) y → x ≠ y)
    (P Q : Fin n → Prop)
    (hP : ∀ i, (P (T i).1 ∨ P (T i).2.1) ∧ (P (T i).2.1 ∨ P (T i).2.2) ∧ (P (T i).2.2 ∨ P (T i).1))
    (hQ : ∀ i, (Q (T i).1 ∨ Q (T i).2.1) ∧ (Q (T i).2.1 ∨ Q (T i).2.2) ∧ (Q (T i).2.2 ∨ Q (T i).1)) :
    ∃ v : Fin k → Fin n,
      (∀ i, TriMem (T i) (v i)) ∧
      ((adjG m).induce (Set.range v)).Connected ∧
      (∃ i, P (v i)) ∧ (∃ i, Q (v i)) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hboth := tri_exists_both (hP 0) (hQ 0)
      rcases hboth with ⟨hPa, hQa⟩ | ⟨hPb, hQb⟩ | ⟨hPc, hQc⟩
      · refine ⟨fun _ => (T 0).1, fun i => by fin_cases i; exact Or.inl rfl, ?_, ⟨0, hPa⟩, ⟨0, hQa⟩⟩
        have hrg : Set.range (fun _ : Fin 1 => (T 0).1) = {(T 0).1} := by ext x; simp
        rw [hrg]; exact connected_singleton _
      · refine ⟨fun _ => (T 0).2.1, fun i => by fin_cases i; exact Or.inr (Or.inl rfl), ?_, ⟨0, hPb⟩, ⟨0, hQb⟩⟩
        have hrg : Set.range (fun _ : Fin 1 => (T 0).2.1) = {(T 0).2.1} := by ext x; simp
        rw [hrg]; exact connected_singleton _
      · refine ⟨fun _ => (T 0).2.2, fun i => by fin_cases i; exact Or.inr (Or.inr rfl), ?_, ⟨0, hPc⟩, ⟨0, hQc⟩⟩
        have hrg : Set.range (fun _ : Fin 1 => (T 0).2.2) = {(T 0).2.2} := by ext x; simp
        rw [hrg]; exact connected_singleton _
    · -- Inductive step: k ≥ 1, apply IH to T ∘ Fin.castSucc
      let T' : Fin k → Fin n × Fin n × Fin n := fun i => T i.castSucc
      obtain ⟨v', hv'mem, hv'conn, ⟨iP, hiP⟩, ⟨iQ, hiQ⟩⟩ := ih (by omega) T'
        (fun i => hTtri i.castSucc) (fun i => hTnd i.castSucc)
        (fun i j hij => hTdisj i.castSucc j.castSucc (Fin.castSucc_injective k |>.ne hij))
        (fun i => hP i.castSucc) (fun i => hQ i.castSucc)
      let tLast := T (Fin.last k)
      -- Case A: some v' i has an edge to some vertex of tLast
      by_cases hA : ∃ (i : Fin k) (w : Fin n), TriMem tLast w ∧ 0 < m (v' i) w
      · rcases hA with ⟨i0, w, hwmem, hvw⟩
        let v : Fin (k + 1) → Fin n := Fin.snoc v' w
        have hrg : Set.range v = insert w (Set.range v') := by
          ext x; simp only [Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro ⟨j, rfl⟩
            refine Fin.lastCases (Or.inl (by simp [v])) (fun i => Or.inr ⟨i, by simp [v]⟩) j
          · rintro (rfl | ⟨i, rfl⟩)
            · exact ⟨Fin.last k, by simp [v]⟩
            · exact ⟨i.castSucc, by simp [v]⟩
        refine ⟨v, ?_, ?_, ⟨iP.castSucc, by simp [v, hiP]⟩, ⟨iQ.castSucc, by simp [v, hiQ]⟩⟩
        · intro j
          refine Fin.lastCases (by simpa [v] using hwmem) (fun i => by simpa [v] using hv'mem i) j
        · rw [hrg]
          exact connected_insert sym loop hv'conn ⟨i0, rfl⟩ hvw
      · -- Case B: NO v' i has an edge to any vertex of tLast
        push Not at hA
        have hnoedge : ∀ (i : Fin k) (w : Fin n), TriMem tLast w → m (v' i) w = 0 := fun i w hw =>
          Nat.eq_zero_of_le_zero (hA i w hw)
        let e' : Fin k → Fin n × Fin n := fun i => triRest (T' i) (v' i)
        have hR_e' : ∀ i : Fin k, R (e' i).1 (e' i).2 := by
          intro i
          have htri := hTtri i.castSucc
          have hmem := hv'mem i
          dsimp only [e', T', triRest]
          rcases hmem with h1 | h2 | h3
          · rw [if_pos h1]; exact htri.2.1
          · rw [if_neg (by rw [h2]; exact (hTnd i.castSucc).1.symm), if_pos h2]
            exact hRsym _ _ htri.2.2
          · rw [if_neg (by rw [h3]; exact (hTnd i.castSucc).2.1.symm),
                if_neg (by rw [h3]; exact (hTnd i.castSucc).2.2.symm)]
            exact htri.1
        have hR_ve' : ∀ i : Fin k, R (v' i) (e' i).1 ∧ R (v' i) (e' i).2 := by
          intro i
          have htri := hTtri i.castSucc
          have hmem := hv'mem i
          dsimp only [e', T', triRest]
          rcases hmem with h1 | h2 | h3
          · rw [if_pos h1, h1]; exact ⟨htri.1, hRsym _ _ htri.2.2⟩
          · rw [if_neg (by rw [h2]; exact (hTnd i.castSucc).1.symm), if_pos h2, h2]
            exact ⟨hRsym _ _ htri.1, htri.2.1⟩
          · rw [if_neg (by rw [h3]; exact (hTnd i.castSucc).2.1.symm),
                if_neg (by rw [h3]; exact (hTnd i.castSucc).2.2.symm), h3]
            exact ⟨htri.2.2, hRsym _ _ htri.2.1⟩
        have he'_mem : ∀ i : Fin k, TriMem (T' i) (e' i).1 ∧ TriMem (T' i) (e' i).2 := fun i => by
          have hs := triRest_spec (hTnd i.castSucc) (hv'mem i)
          exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
        have he'_conf : ∀ i j : Fin k, i ≠ j →
            ∃ x ∈ ({(e' i).1, (e' i).2} : Set (Fin n)),
            ∃ y ∈ ({(e' j).1, (e' j).2} : Set (Fin n)), 0 < m x y := by
          intro i j hij
          obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ (hR_e' i) (hR_e' j)
          refine ⟨x, hx, y, hy, hxy.resolve_left ?_⟩
          have hxT : TriMem (T' i) x := by
            rcases hx with rfl | rfl
            · exact (he'_mem i).1
            · exact (he'_mem i).2
          have hyT : TriMem (T' j) y := by
            rcases hy with rfl | rfl
            · exact (he'_mem j).1
            · exact (he'_mem j).2
          exact hTdisj i.castSucc j.castSucc (Fin.castSucc_injective k |>.ne hij) x y hxT hyT
        -- Pick w ∈ tLast with P w ∧ Q w, and let (a, b) := triRest tLast w
        have hboth := tri_exists_both (hP (Fin.last k)) (hQ (Fin.last k))
        have hw_ex : ∃ w, TriMem tLast w ∧ P w ∧ Q w := by
          rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨tLast.1, Or.inl rfl, h1, h2⟩
          · exact ⟨tLast.2.1, Or.inr (Or.inl rfl), h1, h2⟩
          · exact ⟨tLast.2.2, Or.inr (Or.inr rfl), h1, h2⟩
        obtain ⟨w, hwT, hPw, hQw⟩ := hw_ex
        let ab := triRest tLast w
        let a := ab.1
        let b := ab.2
        have hab_spec := triRest_spec (hTnd (Fin.last k)) hwT
        have haT : TriMem tLast a := hab_spec.2.2.2.1
        have hbT : TriMem tLast b := hab_spec.2.2.2.2.1
        have hR_last : R w a ∧ R w b ∧ R a b := by
          have htri := hTtri (Fin.last k)
          dsimp only [a, b, ab, triRest]
          rcases hwT with h1 | h2 | h3
          · rw [if_pos h1, h1]; exact ⟨htri.1, hRsym _ _ htri.2.2, htri.2.1⟩
          · rw [if_neg (by rw [h2]; exact (hTnd (Fin.last k)).1.symm), if_pos h2, h2]
            exact ⟨hRsym _ _ htri.1, htri.2.1, hRsym _ _ htri.2.2⟩
          · rw [if_neg (by rw [h3]; exact (hTnd (Fin.last k)).2.1.symm),
                if_neg (by rw [h3]; exact (hTnd (Fin.last k)).2.2.symm), h3]
            exact ⟨htri.2.2, hRsym _ _ htri.2.1, htri.1⟩
        -- Define B_t = {i | t misses e' i} for t ∈ {w, a, b}
        let B : Fin n → Finset (Fin k) := fun t =>
          Finset.univ.filter (fun i => ¬ (0 < m t (e' i).1 ∨ 0 < m t (e' i).2))
        have hB_disj : ∀ t1 t2, TriMem tLast t1 → TriMem tLast t2 → R t1 t2 →
            Disjoint (B t1) (B t2) := by
          intro t1 t2 ht1 ht2 hRt12
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          obtain ⟨x, hx, y, hy, hxy⟩ := hRconf t1 t2 (e' i).1 (e' i).2 hRt12 (hR_e' i)
          have hne : x ≠ y := by
            have hxT : TriMem tLast x := by rcases hx with rfl | rfl <;> assumption
            have hyT : TriMem (T' i) y := by
              rcases hy with rfl | rfl
              · exact (he'_mem i).1
              · exact (he'_mem i).2
            exact hTdisj (Fin.last k) i.castSucc (Fin.castSucc_lt_last i).ne' x y hxT hyT
          have hmxy : 0 < m x y := hxy.resolve_left hne
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact h1 (Or.inl hmxy)
          · exact h1 (Or.inr hmxy)
          · exact h2 (Or.inl hmxy)
          · exact h2 (Or.inr hmxy)
        -- Key property: if i ∈ B t1 and R t1 t2, then t2 hits BOTH vertices of e' i!
        have hB_hits_both : ∀ t1 t2, TriMem tLast t1 → TriMem tLast t2 → R t1 t2 →
            ∀ i ∈ B t1, 0 < m t2 (e' i).1 ∧ 0 < m t2 (e' i).2 := by
          intro t1 t2 ht1 ht2 hRt12 i hi
          have hmiss := (Finset.mem_filter.mp hi).2
          push Not at hmiss
          have hstep : ∀ z, (z = (e' i).1 ∨ z = (e' i).2) → R (v' i) z → 0 < m t2 z := by
            intro z hz hRvz
            obtain ⟨x, hx, y, hy, hxy⟩ := hRconf t1 t2 (v' i) z hRt12 hRvz
            have hne : x ≠ y := by
              have hxT : TriMem tLast x := by rcases hx with rfl | rfl <;> assumption
              have hyT : TriMem (T' i) y := by
                rcases hy with rfl | rfl
                · exact hv'mem i
                · rcases hz with rfl | rfl
                  · exact (he'_mem i).1
                  · exact (he'_mem i).2
              exact hTdisj (Fin.last k) i.castSucc (Fin.castSucc_lt_last i).ne' x y hxT hyT
            have hmxy : 0 < m x y := hxy.resolve_left hne
            rcases hx with hxt1 | hxt2 <;> rcases hy with hyv | hyz
            · rw [hxt1, hyv, sym, hnoedge i t1 ht1] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
            · rw [hxt1, hyz] at hmxy
              rcases hz with rfl | rfl
              · exact absurd hmxy (not_lt.mpr hmiss.1)
              · exact absurd hmxy (not_lt.mpr hmiss.2)
            · rw [hxt2, hyv, sym, hnoedge i t2 ht2] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
            · rw [hxt2, hyz] at hmxy; exact hmxy
          exact ⟨hstep (e' i).1 (Or.inl rfl) (hR_ve' i).1, hstep (e' i).2 (Or.inr rfl) (hR_ve' i).2⟩
        -- Helper to finish from a root r ∈ tLast and u : Fin k → Fin n
        have hfinish : ∀ r, TriMem tLast r → ∀ u : Fin k → Fin n,
            (∀ i, u i = (e' i).1 ∨ u i = (e' i).2) →
            ((adjG m).induce (insert r (Set.range u))).Connected →
            (P r ∨ ∃ i, P (u i)) → (Q r ∨ ∃ i, Q (u i)) →
            ∃ v : Fin (k + 1) → Fin n,
              (∀ i, TriMem (T i) (v i)) ∧
              ((adjG m).induce (Set.range v)).Connected ∧
              (∃ i, P (v i)) ∧ (∃ i, Q (v i)) := by
          intro r hrT u hu hconn hPu hQu
          let v : Fin (k + 1) → Fin n := Fin.snoc u r
          have hrg : Set.range v = insert r (Set.range u) := by
            ext x; simp only [Set.mem_range, Set.mem_insert_iff]
            constructor
            · rintro ⟨j, rfl⟩
              refine Fin.lastCases (Or.inl (by simp [v])) (fun i => Or.inr ⟨i, by simp [v]⟩) j
            · rintro (rfl | ⟨i, rfl⟩)
              · exact ⟨Fin.last k, by simp [v]⟩
              · exact ⟨i.castSucc, by simp [v]⟩
          refine ⟨v, ?_, hrg ▸ hconn, ?_, ?_⟩
          · intro j
            refine Fin.lastCases (by simpa [v] using hrT) (fun i => by
              simp only [v, Fin.snoc_castSucc]
              rcases hu i with h | h <;> rw [h]
              · exact (he'_mem i).1
              · exact (he'_mem i).2) j
          · rcases hPu with h | ⟨i, h⟩
            · exact ⟨Fin.last k, by simpa [v] using h⟩
            · exact ⟨i.castSucc, by simpa [v] using h⟩
          · rcases hQu with h | ⟨i, h⟩
            · exact ⟨Fin.last k, by simpa [v] using h⟩
            · exact ⟨i.castSucc, by simpa [v] using h⟩
        -- Every e' i meets P and Q
        have he'_P : ∀ i : Fin k, P (e' i).1 ∨ P (e' i).2 := by
          intro i
          have hp := hP i.castSucc
          have hmem := hv'mem i
          dsimp only [e', T', triRest]
          rcases hmem with h1 | h2 | h3
          · rw [if_pos h1]; exact hp.2.1
          · rw [if_neg (by rw [h2]; exact (hTnd i.castSucc).1.symm), if_pos h2]; tauto
          · rw [if_neg (by rw [h3]; exact (hTnd i.castSucc).2.1.symm),
                if_neg (by rw [h3]; exact (hTnd i.castSucc).2.2.symm)]; exact hp.1
        have he'_Q : ∀ i : Fin k, Q (e' i).1 ∨ Q (e' i).2 := by
          intro i
          have hq := hQ i.castSucc
          have hmem := hv'mem i
          dsimp only [e', T', triRest]
          rcases hmem with h1 | h2 | h3
          · rw [if_pos h1]; exact hq.2.1
          · rw [if_neg (by rw [h2]; exact (hTnd i.castSucc).1.symm), if_pos h2]; tauto
          · rw [if_neg (by rw [h3]; exact (hTnd i.castSucc).2.1.symm),
                if_neg (by rw [h3]; exact (hTnd i.castSucc).2.2.symm)]; exact hq.1
        have hd_wa := hB_disj w a hwT haT hR_last.1
        have hd_wb := hB_disj w b hwT hbT hR_last.2.1
        have hd_ab := hB_disj a b haT hbT hR_last.2.2
        -- Case split on (B w).card ≤ (B a).card + (B b).card
        by_cases hBw : (B w).card ≤ (B a).card + (B b).card
        · -- Root at w (already satisfies P w ∧ Q w!)
          have hcard : (B w).card + (∅ : Finset (Fin k)).card ≤ (B a ∪ B b).card := by
            rw [Finset.card_union_of_disjoint hd_ab]; simp; exact hBw
          obtain ⟨u, hu, _, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf w
            (B a ∪ B b)
            (fun i hi => by
              rcases Finset.mem_union.mp hi with h | h
              · exact hB_hits_both a w haT hwT (hRsym _ _ hR_last.1) i h
              · exact hB_hits_both b w hbT hwT (hRsym _ _ hR_last.2.1) i h)
            (B w) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            (Finset.disjoint_union_left.mpr ⟨hd_wa.symm, hd_wb.symm⟩)
            ∅ (Finset.empty_subset _) hcard (fun _ => w) (by simp)
          exact hfinish w hwT u hu hconn (Or.inl hPw) (Or.inl hQw)
        · -- (B w).card > (B a).card + (B b).card
          by_cases hzero : (B a).card + (B b).card = 0
          · -- Both B a and B b are empty, and B w is nonempty!
            have hBw_ne : (B w).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨i0, hi0⟩ := hBw_ne
            -- One of a, b satisfies P (since a-b is an edge of tLast!)
            have hPab : P a ∨ P b := by
              have hp := hP (Fin.last k)
              dsimp only [a, b, ab, triRest]
              rcases hwT with h1 | h2 | h3
              · rw [if_pos h1]; exact hp.2.1
              · rw [if_neg (by rw [h2]; exact (hTnd (Fin.last k)).1.symm), if_pos h2]; tauto
              · rw [if_neg (by rw [h3]; exact (hTnd (Fin.last k)).2.1.symm),
                    if_neg (by rw [h3]; exact (hTnd (Fin.last k)).2.2.symm)]; exact hp.1
            have hpickQ : ∃ y, (y = (e' i0).1 ∨ y = (e' i0).2) ∧ Q y := by
              rcases he'_Q i0 with h | h
              · exact ⟨(e' i0).1, Or.inl rfl, h⟩
              · exact ⟨(e' i0).2, Or.inr rfl, h⟩
            obtain ⟨yQ, hyQ_mem, hyQ⟩ := hpickQ
            rcases hPab with hPa | hPb
            · have hBa0 : (B a).card = 0 := by omega
              obtain ⟨u, hu, hufree, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf a
                (B w) (fun i hi => hB_hits_both w a hwT haT hR_last.1 i hi)
                (B a) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
                hd_wa {i0} (Finset.singleton_subset_iff.mpr hi0)
                (by rw [hBa0, Finset.card_singleton]; omega)
                (fun _ => yQ) (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hyQ_mem)
              exact hfinish a haT u hu hconn (Or.inl hPa)
                (Or.inr ⟨i0, by rw [hufree i0 (Finset.mem_singleton_self i0)]; exact hyQ⟩)
            · have hBb0 : (B b).card = 0 := by omega
              obtain ⟨u, hu, hufree, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf b
                (B w) (fun i hi => hB_hits_both w b hwT hbT hR_last.2.1 i hi)
                (B b) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
                hd_wb {i0} (Finset.singleton_subset_iff.mpr hi0)
                (by rw [hBb0, Finset.card_singleton]; omega)
                (fun _ => yQ) (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hyQ_mem)
              exact hfinish b hbT u hu hconn (Or.inl hPb)
                (Or.inr ⟨i0, by rw [hufree i0 (Finset.mem_singleton_self i0)]; exact hyQ⟩)
          · -- (B a).card + (B b).card ≥ 1: pick the smaller of a, b!
            -- Then its A-set has size ≥ its B-set + 2, so we have 2 free indices!
            have htwo_free : ∀ t t', TriMem tLast t → TriMem tLast t' →
                R w t → R t' t → Disjoint (B w) (B t) → Disjoint (B t') (B t) → Disjoint (B w) (B t') →
                (B t).card + 2 ≤ (B w ∪ B t').card →
                ∃ v : Fin (k + 1) → Fin n,
                  (∀ i, TriMem (T i) (v i)) ∧
                  ((adjG m).induce (Set.range v)).Connected ∧
                  (∃ i, P (v i)) ∧ (∃ i, Q (v i)) := by
              intro t t' htT ht'T hRwt hRt't hdw hdt' hdwt' hcard2
              have hA2 : 2 ≤ (B w ∪ B t').card := by omega
              obtain ⟨i1, hi1, i2, hi2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B w ∪ B t').card)
              have hp1 : ∃ y, (y = (e' i1).1 ∨ y = (e' i1).2) ∧ P y := by
                rcases he'_P i1 with h | h
                · exact ⟨(e' i1).1, Or.inl rfl, h⟩
                · exact ⟨(e' i1).2, Or.inr rfl, h⟩
              have hq2 : ∃ y, (y = (e' i2).1 ∨ y = (e' i2).2) ∧ Q y := by
                rcases he'_Q i2 with h | h
                · exact ⟨(e' i2).1, Or.inl rfl, h⟩
                · exact ⟨(e' i2).2, Or.inr rfl, h⟩
              obtain ⟨yP, hyP_mem, hyP⟩ := hp1
              obtain ⟨yQ, hyQ_mem, hyQ⟩ := hq2
              let free : Finset (Fin k) := {i1, i2}
              have hfree_card : free.card = 2 := Finset.card_pair hne12
              have hfree_sub : free ⊆ B w ∪ B t' := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hi1
                · rw [Finset.mem_singleton.mp hx']; exact hi2
              let pref : Fin k → Fin n := fun i => if i = i1 then yP else yQ
              obtain ⟨u, hu, hufree, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf t
                (B w ∪ B t')
                (fun i hi => by
                  rcases Finset.mem_union.mp hi with h | h
                  · exact hB_hits_both w t hwT htT hRwt i h
                  · exact hB_hits_both t' t ht'T htT hRt't i h)
                (B t) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
                (Finset.disjoint_union_left.mpr ⟨hdw, hdt'⟩)
                free hfree_sub (by omega) pref
                (fun i hi => by
                  rcases Finset.mem_insert.mp hi with rfl | hi'
                  · simp [pref, hyP_mem]
                  · rw [Finset.mem_singleton.mp hi']; simp [pref, hne12.symm, hyQ_mem])
              refine hfinish t htT u hu hconn
                (Or.inr ⟨i1, by rw [hufree i1 (Finset.mem_insert_self i1 {i2})]; simp [pref, hyP]⟩)
                (Or.inr ⟨i2, by rw [hufree i2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self i2))]; simp [pref, hne12.symm, hyQ]⟩)
            by_cases hab : (B a).card ≤ (B b).card
            · exact htwo_free a b haT hbT hR_last.1 (hRsym _ _ hR_last.2.2) hd_wa hd_ab.symm hd_wb
                (by rw [Finset.card_union_of_disjoint hd_wb]; omega)
            · exact htwo_free b a hbT haT hR_last.2.1 hR_last.2.2 hd_wb hd_ab hd_wa
                (by rw [Finset.card_union_of_disjoint hd_wa]; omega)

end ConnectedTransversal

section MinorBuilders

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma hasKMinor_of_disjoint_edges
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {s : ℕ} (L : Fin s → Fin n × Fin n)
    (hLR : ∀ i, R (L i).1 (L i).2)
    (hLdisj : ∀ i j, i ≠ j → Disjoint ({(L i).1, (L i).2} : Set (Fin n)) {(L j).1, (L j).2}) :
    HasKMinor m s := by
  refine ⟨fun i => {(L i).1, (L i).2}, ?_, hLdisj, ?_, ?_⟩
  · intro i; exact ⟨(L i).1, Set.mem_insert _ _⟩
  · intro i; exact connected_pair sym loop (hRm _ _ (hLR i))
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ (hLR i) (hLR j)
    refine ⟨x, hx, y, hy, hxy.resolve_left ?_⟩
    intro heq
    exact Set.disjoint_left.mp (hLdisj i j hij) hx (heq ▸ hy)

lemma fin_eq_last_or_castSucc {s : ℕ} (i : Fin (s + 1)) :
    i = Fin.last s ∨ ∃ j : Fin s, i = j.castSucc := by
  by_cases h : i.1 < s
  · exact Or.inr ⟨⟨i.1, h⟩, rfl⟩
  · exact Or.inl (Fin.ext (by simp [Fin.last]; omega))

lemma hasKMinor_of_set_and_edges
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {s : ℕ} (X : Set (Fin n)) (hXne : X.Nonempty) (hXconn : ((adjG m).induce X).Connected)
    (L : Fin s → Fin n × Fin n)
    (hLR : ∀ i, R (L i).1 (L i).2)
    (hLdisj : ∀ i j, i ≠ j → Disjoint ({(L i).1, (L i).2} : Set (Fin n)) {(L j).1, (L j).2})
    (hXdisj : ∀ i, Disjoint X {(L i).1, (L i).2})
    (hXhit : ∀ i, ∃ x ∈ X, 0 < m x (L i).1 ∨ 0 < m x (L i).2) :
    HasKMinor m (s + 1) := by
  let B : Fin (s + 1) → Set (Fin n) := Fin.snoc (fun i => {(L i).1, (L i).2}) X
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases fin_eq_last_or_castSucc i with rfl | ⟨j, rfl⟩
    · simpa [B] using hXne
    · simp [B]
  · intro i j hij
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩ <;>
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · simpa [B] using hXdisj j'
    · simpa [B] using (hXdisj i').symm
    · have hne : i' ≠ j' := fun heq => hij (by subst heq; rfl)
      simpa [B] using hLdisj i' j' hne
  · intro i
    rcases fin_eq_last_or_castSucc i with rfl | ⟨j, rfl⟩
    · have hB : B (Fin.last s) = X := Fin.snoc_last _ _
      rw [hB]; exact hXconn
    · have hB : B j.castSucc = {(L j).1, (L j).2} := Fin.snoc_castSucc _ _ _
      rw [hB]; exact connected_pair sym loop (hRm _ _ (hLR j))
  · intro i j hij
    rcases fin_eq_last_or_castSucc i with rfl | ⟨i', rfl⟩ <;>
    rcases fin_eq_last_or_castSucc j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij
    · obtain ⟨x, hx, hhit⟩ := hXhit j'
      rcases hhit with h1 | h2
      · exact ⟨x, by simpa [B] using hx, (L j').1, by simp [B], h1⟩
      · exact ⟨x, by simpa [B] using hx, (L j').2, by simp [B], h2⟩
    · obtain ⟨x, hx, hhit⟩ := hXhit i'
      rcases hhit with h1 | h2
      · exact ⟨(L i').1, by simp [B], x, by simpa [B] using hx, sym _ _ ▸ h1⟩
      · exact ⟨(L i').2, by simp [B], x, by simpa [B] using hx, sym _ _ ▸ h2⟩
    · have hne : i' ≠ j' := fun heq => hij (by subst heq; rfl)
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ (hLR i') (hLR j')
      have hne_xy : x ≠ y := fun heq => Set.disjoint_left.mp (hLdisj i' j' hne) hx (heq ▸ hy)
      exact ⟨x, by simpa [B] using hx, y, by simpa [B] using hy, hxy.resolve_left hne_xy⟩

lemma c5_transversal
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRsym : ∀ u v, R u v → R v u)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    (c : Fin 5 → Fin n)
    (hcR : ∀ i : Fin 5, R (c i) (c (i + 1)))
    {k : ℕ} (T : Fin k → Fin n × Fin n × Fin n)
    (hTtri : ∀ i, R (T i).1 (T i).2.1 ∧ R (T i).2.1 (T i).2.2 ∧ R (T i).2.2 (T i).1)
    (hTnd : ∀ i, (T i).1 ≠ (T i).2.1 ∧ (T i).1 ≠ (T i).2.2 ∧ (T i).2.1 ≠ (T i).2.2)
    (hTdisj : ∀ i j, i ≠ j → ∀ x y, TriMem (T i) x → TriMem (T j) y → x ≠ y)
    (hcTdisj : ∀ (j : Fin 5) (i : Fin k) (x : Fin n), TriMem (T i) x → c j ≠ x)
    (P : Fin n → Prop)
    (hPc : ∀ j : Fin 5, P (c j) ∨ P (c (j + 1)))
    (hPT : ∀ i : Fin k, (P (T i).1 ∨ P (T i).2.1) ∧ (P (T i).2.1 ∨ P (T i).2.2) ∧ (P (T i).2.2 ∨ P (T i).1)) :
    ∃ (j0 : Fin 5) (u : Fin k → Fin n),
      (∀ i, TriMem (T i) (u i)) ∧
      ((adjG m).induce (insert (c j0) (Set.range u))).Connected ∧
      (P (c j0) ∨ ∃ i, P (u i)) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    rcases hPc 0 with h0 | h1
    · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, Or.inl h0⟩
      have hrg : insert (c 0) (Set.range (Fin.elim0 : Fin 0 → Fin n)) = {c 0} := by ext x; simp
      rw [hrg]; exact connected_singleton _
    · refine ⟨1, Fin.elim0, fun i => i.elim0, ?_, Or.inl h1⟩
      have hrg : insert (c 1) (Set.range (Fin.elim0 : Fin 0 → Fin n)) = {c 1} := by ext x; simp
      rw [hrg]; exact connected_singleton _
  · -- k ≥ 1: get connected transversal v of T hitting P
    obtain ⟨v, hvmem, hvconn, ⟨iP, hiP⟩, _⟩ := triangle_connected_transversal sym loop R hRsym hRconf
      (by omega : 1 ≤ k) T hTtri hTnd hTdisj P (fun _ => True) hPT (fun _ => ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩)
    -- Case A: some v i hits some c j
    by_cases hA : ∃ (i : Fin k) (j : Fin 5), 0 < m (v i) (c j)
    · rcases hA with ⟨i0, j0, hvc⟩
      exact ⟨j0, v, hvmem, connected_insert sym loop hvconn ⟨i0, rfl⟩ hvc, Or.inr ⟨iP, hiP⟩⟩
    · -- Case B: NO v i hits ANY c j
      push Not at hA
      have hnoedge : ∀ (i : Fin k) (j : Fin 5), m (v i) (c j) = 0 := fun i j =>
        Nat.eq_zero_of_le_zero (hA i j)
      let e' : Fin k → Fin n × Fin n := fun i => triRest (T i) (v i)
      have hR_e' : ∀ i : Fin k, R (e' i).1 (e' i).2 := by
        intro i; have htri := hTtri i; have hmem := hvmem i; dsimp only [e', triRest]
        rcases hmem with h1 | h2 | h3
        · rw [if_pos h1]; exact htri.2.1
        · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2]; exact hRsym _ _ htri.2.2
        · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm)]
          exact htri.1
      have hR_ve' : ∀ i : Fin k, R (v i) (e' i).1 ∧ R (v i) (e' i).2 := by
        intro i; have htri := hTtri i; have hmem := hvmem i; dsimp only [e', triRest]
        rcases hmem with h1 | h2 | h3
        · rw [if_pos h1, h1]; exact ⟨htri.1, hRsym _ _ htri.2.2⟩
        · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2, h2]; exact ⟨hRsym _ _ htri.1, htri.2.1⟩
        · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm), h3]
          exact ⟨htri.2.2, hRsym _ _ htri.2.1⟩
      have he'_mem : ∀ i : Fin k, TriMem (T i) (e' i).1 ∧ TriMem (T i) (e' i).2 := fun i => by
        have hs := triRest_spec (hTnd i) (hvmem i); exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
      have he'_conf : ∀ i j : Fin k, i ≠ j →
          ∃ x ∈ ({(e' i).1, (e' i).2} : Set (Fin n)),
          ∃ y ∈ ({(e' j).1, (e' j).2} : Set (Fin n)), 0 < m x y := by
        intro i j hij
        obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ (hR_e' i) (hR_e' j)
        refine ⟨x, hx, y, hy, hxy.resolve_left ?_⟩
        have hxT : TriMem (T i) x := by rcases hx with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
        have hyT : TriMem (T j) y := by rcases hy with rfl | rfl; exact (he'_mem j).1; exact (he'_mem j).2
        exact hTdisj i j hij x y hxT hyT
      have he'_P : ∀ i : Fin k, P (e' i).1 ∨ P (e' i).2 := by
        intro i; have hp := hPT i; have hmem := hvmem i; dsimp only [e', triRest]
        rcases hmem with h1 | h2 | h3
        · rw [if_pos h1]; exact hp.2.1
        · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2]; tauto
        · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm)]; exact hp.1
      let B : Fin 5 → Finset (Fin k) := fun j =>
        Finset.univ.filter (fun i => ¬ (0 < m (c j) (e' i).1 ∨ 0 < m (c j) (e' i).2))
      have hB_adj_disj : ∀ j1 j2 : Fin 5, R (c j1) (c j2) → Disjoint (B j1) (B j2) := by
        intro j1 j2 hR12
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (c j1) (c j2) (e' i).1 (e' i).2 hR12 (hR_e' i)
        have hne : x ≠ y := by
          have hyT : TriMem (T i) y := by rcases hy with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
          rcases hx with rfl | rfl
          · exact hcTdisj j1 i y hyT
          · exact hcTdisj j2 i y hyT
        have hmxy := hxy.resolve_left hne
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact h1 (Or.inl hmxy)
        · exact h1 (Or.inr hmxy)
        · exact h2 (Or.inl hmxy)
        · exact h2 (Or.inr hmxy)
      have hB_hits_both : ∀ j1 j2 : Fin 5, R (c j1) (c j2) →
          ∀ i ∈ B j1, 0 < m (c j2) (e' i).1 ∧ 0 < m (c j2) (e' i).2 := by
        intro j1 j2 hR12 i hi
        have hmiss := (Finset.mem_filter.mp hi).2
        push Not at hmiss
        have hstep : ∀ z, (z = (e' i).1 ∨ z = (e' i).2) → R (v i) z → 0 < m (c j2) z := by
          intro z hz hRvz
          obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (c j1) (c j2) (v i) z hR12 hRvz
          have hne : x ≠ y := by
            have hyT : TriMem (T i) y := by
              rcases hy with rfl | rfl
              · exact hvmem i
              · rcases hz with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
            rcases hx with rfl | rfl
            · exact hcTdisj j1 i y hyT
            · exact hcTdisj j2 i y hyT
          have hmxy := hxy.resolve_left hne
          rcases hx with h1 | h2 <;> rcases hy with hyv | hyz
          · rw [h1, hyv, sym, hnoedge i j1] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
          · rw [h1, hyz] at hmxy
            rcases hz with rfl | rfl
            · exact absurd hmxy (not_lt.mpr hmiss.1)
            · exact absurd hmxy (not_lt.mpr hmiss.2)
          · rw [h2, hyv, sym, hnoedge i j2] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
          · rw [h2, hyz] at hmxy; exact hmxy
        exact ⟨hstep (e' i).1 (Or.inl rfl) (hR_ve' i).1, hstep (e' i).2 (Or.inr rfl) (hR_ve' i).2⟩
      -- Pick j0 ∈ Fin 5 minimizing (B j).card
      obtain ⟨j0, _, hj0min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) (fun j => (B j).card) Finset.univ_nonempty
      have hR_prev : ∀ j : Fin 5, R (c (j - 1)) (c j) := fun j => by
        have h := hcR (j - 1); simpa using h
      have hR_next : ∀ j : Fin 5, R (c (j + 1)) (c j) := fun j => hRsym _ _ (hcR j)
      -- Helper: build tree at j when P (c j) and (B j).card ≤ (B (j + 1)).card (or B (j - 1))
      by_cases hPj0 : P (c j0)
      · have hle : (B j0).card + (∅ : Finset (Fin k)).card ≤ (B (j0 + 1)).card := by
          simp; exact hj0min (j0 + 1) (Finset.mem_univ _)
        obtain ⟨u, hu, _, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf (c j0)
          (B (j0 + 1)) (fun i hi => hB_hits_both (j0 + 1) j0 (hR_next j0) i hi)
          (B j0) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
          (hB_adj_disj (j0 + 1) j0 (hR_next j0)) ∅ (Finset.empty_subset _) hle (fun _ => c j0) (by simp)
        refine ⟨j0, u, fun i => by rcases hu i with h | h <;> rw [h]; exact (he'_mem i).1; exact (he'_mem i).2,
          hconn, Or.inl hPj0⟩
      · -- ¬ P (c j0) -> P (c (j0 + 1))!
        have hPnext : P (c (j0 + 1)) := (hPc j0).resolve_left hPj0
        by_cases hle1 : (B (j0 + 1)).card ≤ (B j0 ∪ B (j0 + 2)).card
        · -- Root at j0 + 1 (which satisfies P!)
          have hd1 : Disjoint (B j0) (B (j0 + 1)) := hB_adj_disj j0 (j0 + 1) (hcR j0)
          have hd2 : Disjoint (B (j0 + 2)) (B (j0 + 1)) := hB_adj_disj (j0 + 2) (j0 + 1) (by
            have h := hR_next (j0 + 1); simpa [add_assoc] using h)
          obtain ⟨u, hu, _, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf (c (j0 + 1))
            (B j0 ∪ B (j0 + 2))
            (fun i hi => by
              rcases Finset.mem_union.mp hi with h | h
              · exact hB_hits_both j0 (j0 + 1) (hcR j0) i h
              · exact hB_hits_both (j0 + 2) (j0 + 1) (by have h' := hR_next (j0 + 1); simpa [add_assoc] using h') i h)
            (B (j0 + 1)) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            (Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩) ∅ (Finset.empty_subset _) (by simp; exact hle1)
            (fun _ => c (j0 + 1)) (by simp)
          refine ⟨j0 + 1, u, fun i => by rcases hu i with h | h <;> rw [h]; exact (he'_mem i).1; exact (he'_mem i).2,
            hconn, Or.inl hPnext⟩
        · -- (B (j0 + 1)).card > (B j0 ∪ B (j0 + 2)).card ≥ (B j0).card!
          -- So (B (j0 + 1)).card ≥ (B j0).card + 1 -> root at j0 with 1 free index in B (j0 + 1)!
          have hsub : (B j0).card ≤ (B j0 ∪ B (j0 + 2)).card := Finset.card_le_card Finset.subset_union_left
          have hgt : (B j0).card + 1 ≤ (B (j0 + 1)).card := by omega
          obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < (B (j0 + 1)).card)
          have hpickP : ∃ y, (y = (e' i0).1 ∨ y = (e' i0).2) ∧ P y := by
            rcases he'_P i0 with h | h
            · exact ⟨(e' i0).1, Or.inl rfl, h⟩
            · exact ⟨(e' i0).2, Or.inr rfl, h⟩
          obtain ⟨yP, hyP_mem, hyP⟩ := hpickP
          obtain ⟨u, hu, hufree, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf (c j0)
            (B (j0 + 1)) (fun i hi => hB_hits_both (j0 + 1) j0 (hR_next j0) i hi)
            (B j0) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
            (hB_adj_disj (j0 + 1) j0 (hR_next j0)) {i0} (Finset.singleton_subset_iff.mpr hi0)
            (by rw [Finset.card_singleton]; exact hgt)
            (fun _ => yP) (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hyP_mem)
          refine ⟨j0, u, fun i => by rcases hu i with h | h <;> rw [h]; exact (he'_mem i).1; exact (he'_mem i).2,
            hconn, Or.inr ⟨i0, by rw [hufree i0 (Finset.mem_singleton_self i0)]; exact hyP⟩⟩

end MinorBuilders

section C7Minor

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma c7_minor_k4
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    (c : Fin 7 → Fin n) (hcinj : Function.Injective c)
    (hcR : ∀ i : Fin 7, R (c i) (c (i + 1))) :
    HasKMinor m 4 := by
  classical
  by_cases hspan3 : ∃ i : Fin 7, 0 < m (c i) (c (i + 3))
  · rcases hspan3 with ⟨i0, hchord⟩
    let L : Fin 3 → Fin n × Fin n := ![
      (c (i0 + 1), c (i0 + 2)),
      (c (i0 + 3), c (i0 + 4)),
      (c (i0 + 5), c (i0 + 6))]
    refine hasKMinor_of_set_and_edges sym loop R hRm hRconf {c i0}
      (Set.singleton_nonempty _) (connected_singleton _) L ?_ ?_ ?_ ?_
    · intro j; fin_cases j <;> dsimp [L]
      · simpa [add_assoc] using hcR (i0 + 1)
      · simpa [add_assoc] using hcR (i0 + 3)
      · simpa [add_assoc] using hcR (i0 + 5)
    · intro j1 j2 hne
      have hne_add : ∀ (a b : Fin 7), a ≠ b → c (i0 + a) ≠ c (i0 + b) := fun a b hab h =>
        hab (add_left_cancel (hcinj h))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      fin_cases j1 <;> fin_cases j2
      all_goals try exact absurd rfl hne
      all_goals
        dsimp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact hne_add _ _ (by decide) h
    · intro j
      have hne_add : ∀ (a : Fin 7), a ≠ 0 → c i0 ≠ c (i0 + a) := fun a ha h =>
        ha (by have := hcinj h; simpa using this.symm)
      rw [Set.disjoint_singleton_left]
      intro hx
      fin_cases j <;> dsimp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx <;>
        rcases hx with h | h <;> exact hne_add _ (by decide) h
    · intro j
      refine ⟨c i0, Set.mem_singleton _, ?_⟩
      fin_cases j <;> dsimp [L]
      · exact Or.inl (hRm _ _ (hcR i0))
      · exact Or.inl hchord
      · refine Or.inr ?_
        rw [sym]
        have h := hRm _ _ (hcR (i0 + 6))
        have h7 : i0 + 6 + 1 = i0 := by fin_cases i0 <;> decide
        simpa [h7] using h
  · push Not at hspan3
    have hno3 : ∀ i : Fin 7, m (c i) (c (i + 3)) = 0 := fun i => Nat.eq_zero_of_le_zero (hspan3 i)
    have hno4 : ∀ i : Fin 7, m (c i) (c (i + 4)) = 0 := fun i => by
      rw [sym]
      have h7 : i + 4 + 3 = i := by fin_cases i <;> decide
      simpa [h7] using hno3 (i + 4)
    have hspan2 : ∀ i : Fin 7, 0 < m (c i) (c (i + 2)) := by
      intro i
      let j := i - 1
      have hj1 : j + 1 = i := by dsimp [j]; fin_cases i <;> decide
      have hj3 : j + 3 = i + 2 := by dsimp [j]; fin_cases i <;> decide
      have hR1 : R (c j) (c (j + 1)) := hcR j
      have hR2 : R (c (j + 3)) (c (j + 4)) := by simpa [add_assoc] using hcR (j + 3)
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ hR1 hR2
      have hne_add : ∀ (a b : Fin 7), a ≠ b → c (j + a) ≠ c (j + b) := fun a b hab h =>
        hab (add_left_cancel (hcinj h))
      have hne : x ≠ y := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact fun h => (by decide : (0 : Fin 7) ≠ 3) (by have h' := hcinj h; simp at h')
        · exact fun h => (by decide : (0 : Fin 7) ≠ 4) (by have h' := hcinj h; simp at h')
        · exact hne_add 1 3 (by decide)
        · exact hne_add 1 4 (by decide)
      have hmxy := hxy.resolve_left hne
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [hno3 j] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
      · rw [hno4 j] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
      · rwa [hj1, hj3] at hmxy
      · have h3 : j + 4 = (j + 1) + 3 := by dsimp [j]; fin_cases i <;> decide
        rw [h3, hno3 (j + 1)] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
    let B : Fin 4 → Set (Fin n) := ![{c 0}, {c 1}, {c 2}, {c 3, c 4, c 5, c 6}]
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [B]
    · intro j1 j2 hne
      have hmem : ∀ (j : Fin 4) (x : Fin n), x ∈ B j →
          ∃ a : Fin 7, x = c a ∧
            ((j = 0 ∧ a = 0) ∨ (j = 1 ∧ a = 1) ∨ (j = 2 ∧ a = 2) ∨
             (j = 3 ∧ (a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6))) := by
        intro j x hx
        fin_cases j
        · simp only [B] at hx
          exact ⟨0, hx, Or.inl ⟨rfl, rfl⟩⟩
        · simp only [B] at hx
          exact ⟨1, hx, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · simp only [B] at hx
          exact ⟨2, hx, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · simp only [B] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨3, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))⟩
          · exact ⟨4, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩
          · exact ⟨5, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))⟩
          · exact ⟨6, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩))⟩
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a1, rfl, ha1⟩ := hmem j1 x hx1
      obtain ⟨a2, heq, ha2⟩ := hmem j2 (c a1) hx2
      have ha12 : a1 = a2 := hcinj heq
      subst ha12
      rcases ha1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h3456⟩ <;>
      rcases ha2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      all_goals try exact hne rfl
      all_goals try exact absurd h (by decide)
      all_goals rcases h3456 with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
    · intro j
      fin_cases j <;> dsimp [B]
      · exact connected_singleton _
      · exact connected_singleton _
      · exact connected_singleton _
      · apply connected_depth2 sym loop (c 4) (by simp)
        intro v hv
        rcases hv with rfl | rfl | rfl | rfl
        · right; left; rw [sym]; exact hRm _ _ (hcR 3)
        · exact Or.inl rfl
        · right; left; exact hRm _ _ (hcR 4)
        · right; right; exact ⟨c 5, by simp, hRm _ _ (hcR 4), hRm _ _ (hcR 5)⟩
    · intro j1 j2 hne
      fin_cases j1 <;> fin_cases j2
      all_goals try exact absurd rfl hne
      all_goals dsimp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact ⟨c 0, by simp, c 1, by simp, hRm _ _ (hcR 0)⟩
      · exact ⟨c 0, by simp, c 2, by simp, hspan2 0⟩
      · exact ⟨c 0, by simp, c 6, by simp, by rw [sym]; exact hRm _ _ (hcR 6)⟩
      · exact ⟨c 1, by simp, c 0, by simp, by rw [sym]; exact hRm _ _ (hcR 0)⟩
      · exact ⟨c 1, by simp, c 2, by simp, hRm _ _ (hcR 1)⟩
      · exact ⟨c 1, by simp, c 3, by simp, hspan2 1⟩
      · exact ⟨c 2, by simp, c 0, by simp, by rw [sym]; exact hspan2 0⟩
      · exact ⟨c 2, by simp, c 1, by simp, by rw [sym]; exact hRm _ _ (hcR 1)⟩
      · exact ⟨c 2, by simp, c 3, by simp, hRm _ _ (hcR 2)⟩
      · exact ⟨c 6, by simp, c 0, by simp, hRm _ _ (hcR 6)⟩
      · exact ⟨c 3, by simp, c 1, by simp, by rw [sym]; exact hspan2 1⟩
      · exact ⟨c 3, by simp, c 2, by simp, by rw [sym]; exact hRm _ _ (hcR 2)⟩

/-- Helper for C_7 + m triangles (m ≥ 1): find a root c j0 and transversal u of T
such that X = insert (c j0) (Set.range u) is connected and hits the opposite edge
(c (j0 + 3), c (j0 + 4)) of c j0 in C_7! -/
lemma c7_triangles_transversal
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRsym : ∀ u v, R u v → R v u)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    (c : Fin 7 → Fin n)
    (hcR : ∀ i : Fin 7, R (c i) (c (i + 1)))
    {k : ℕ} (hk : 1 ≤ k) (T : Fin k → Fin n × Fin n × Fin n)
    (hTtri : ∀ i, R (T i).1 (T i).2.1 ∧ R (T i).2.1 (T i).2.2 ∧ R (T i).2.2 (T i).1)
    (hTnd : ∀ i, (T i).1 ≠ (T i).2.1 ∧ (T i).1 ≠ (T i).2.2 ∧ (T i).2.1 ≠ (T i).2.2)
    (hTdisj : ∀ i j, i ≠ j → ∀ x y, TriMem (T i) x → TriMem (T j) y → x ≠ y)
    (hcTdisj : ∀ (j : Fin 7) (i : Fin k) (x : Fin n), TriMem (T i) x → c j ≠ x) :
    ∃ (j0 : Fin 7) (u : Fin k → Fin n),
      (∀ i, TriMem (T i) (u i)) ∧
      ((adjG m).induce (insert (c j0) (Set.range u))).Connected ∧
      (∃ x ∈ insert (c j0) (Set.range u), 0 < m x (c (j0 + 3)) ∨ 0 < m x (c (j0 + 4))) := by
  classical
  -- Step 1: Apply triangle_connected_transversal with P = N(c 0, c 1) and Q = N(c 3, c 4)
  let hitEdge : Fin 7 → Fin n → Prop := fun j x => 0 < m x (c j) ∨ 0 < m x (c (j + 1))
  have hT_hitEdge : ∀ (j : Fin 7) (i : Fin k),
      (hitEdge j (T i).1 ∨ hitEdge j (T i).2.1) ∧
      (hitEdge j (T i).2.1 ∨ hitEdge j (T i).2.2) ∧
      (hitEdge j (T i).2.2 ∨ hitEdge j (T i).1) := by
    intro j i
    have hpair : ∀ a b, TriMem (T i) a → TriMem (T i) b → R a b → hitEdge j a ∨ hitEdge j b := by
      intro a b ha hb hRab
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf a b (c j) (c (j + 1)) hRab (hcR j)
      have hne : x ≠ y := by
        have hxT : TriMem (T i) x := by rcases hx with rfl | rfl <;> assumption
        rcases hy with rfl | rfl
        · exact (hcTdisj j i x hxT).symm
        · exact (hcTdisj (j + 1) i x hxT).symm
      have hmxy := hxy.resolve_left hne
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (Or.inl hmxy)
      · exact Or.inl (Or.inr hmxy)
      · exact Or.inr (Or.inl hmxy)
      · exact Or.inr (Or.inr hmxy)
    exact ⟨hpair _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (hTtri i).1,
           hpair _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (hTtri i).2.1,
           hpair _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (hTtri i).2.2⟩
  obtain ⟨v, hvmem, hvconn, ⟨iP, hiP⟩, ⟨iQ, hiQ⟩⟩ :=
    triangle_connected_transversal sym loop R hRsym hRconf hk T hTtri hTnd hTdisj
      (hitEdge 0) (hitEdge 3) (hT_hitEdge 0) (hT_hitEdge 3)
  -- Step 2: Check quick wins where v hits c 0, c 4, c 5, or c 6!
  by_cases h0 : ∃ i, 0 < m (v i) (c 0)
  · rcases h0 with ⟨i0, hvc0⟩
    refine ⟨0, v, hvmem, connected_insert sym loop hvconn ⟨i0, rfl⟩ hvc0,
      ⟨v iQ, Set.mem_insert_of_mem _ ⟨iQ, rfl⟩, by simpa [hitEdge] using hiQ⟩⟩
  by_cases h4 : ∃ i, 0 < m (v i) (c 4)
  · rcases h4 with ⟨i4, hvc4⟩
    refine ⟨4, v, hvmem, connected_insert sym loop hvconn ⟨i4, rfl⟩ hvc4,
      ⟨v iP, Set.mem_insert_of_mem _ ⟨iP, rfl⟩, by simpa [hitEdge] using hiP⟩⟩
  have hvc1 : 0 < m (v iP) (c 1) := hiP.resolve_left (fun h => h0 ⟨iP, h⟩)
  have hvc3 : 0 < m (v iQ) (c 3) := hiQ.resolve_right (fun h => h4 ⟨iQ, h⟩)
  by_cases h5 : ∃ i, 0 < m (v i) (c 5)
  · rcases h5 with ⟨i5, hvc5⟩
    refine ⟨1, v, hvmem, connected_insert sym loop hvconn ⟨iP, rfl⟩ hvc1,
      ⟨v i5, Set.mem_insert_of_mem _ ⟨i5, rfl⟩, Or.inr hvc5⟩⟩
  by_cases h6 : ∃ i, 0 < m (v i) (c 6)
  · rcases h6 with ⟨i6, hvc6⟩
    refine ⟨3, v, hvmem, connected_insert sym loop hvconn ⟨iQ, rfl⟩ hvc3,
      ⟨v i6, Set.mem_insert_of_mem _ ⟨i6, rfl⟩, Or.inl hvc6⟩⟩
  -- Step 3: v misses ALL FOUR of c 4, c 5, c 6, c 0!
  push Not at h0 h4 h5 h6
  have hmiss4 : ∀ i, m (v i) (c 4) = 0 := fun i => Nat.eq_zero_of_le_zero (h4 i)
  have hmiss5 : ∀ i, m (v i) (c 5) = 0 := fun i => Nat.eq_zero_of_le_zero (h5 i)
  have hmiss6 : ∀ i, m (v i) (c 6) = 0 := fun i => Nat.eq_zero_of_le_zero (h6 i)
  have hmiss0 : ∀ i, m (v i) (c 0) = 0 := fun i => Nat.eq_zero_of_le_zero (h0 i)
  let e' : Fin k → Fin n × Fin n := fun i => triRest (T i) (v i)
  have hR_e' : ∀ i : Fin k, R (e' i).1 (e' i).2 := by
    intro i; have htri := hTtri i; have hmem := hvmem i; dsimp only [e', triRest]
    rcases hmem with h1 | h2 | h3
    · rw [if_pos h1]; exact htri.2.1
    · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2]; exact hRsym _ _ htri.2.2
    · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm)]
      exact htri.1
  have hR_ve' : ∀ i : Fin k, R (v i) (e' i).1 ∧ R (v i) (e' i).2 := by
    intro i; have htri := hTtri i; have hmem := hvmem i; dsimp only [e', triRest]
    rcases hmem with h1 | h2 | h3
    · rw [if_pos h1, h1]; exact ⟨htri.1, hRsym _ _ htri.2.2⟩
    · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2, h2]; exact ⟨hRsym _ _ htri.1, htri.2.1⟩
    · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm), h3]
      exact ⟨htri.2.2, hRsym _ _ htri.2.1⟩
  have he'_mem : ∀ i : Fin k, TriMem (T i) (e' i).1 ∧ TriMem (T i) (e' i).2 := fun i => by
    have hs := triRest_spec (hTnd i) (hvmem i); exact ⟨hs.2.2.2.1, hs.2.2.2.2.1⟩
  have he'_conf : ∀ i j : Fin k, i ≠ j →
      ∃ x ∈ ({(e' i).1, (e' i).2} : Set (Fin n)),
      ∃ y ∈ ({(e' j).1, (e' j).2} : Set (Fin n)), 0 < m x y := by
    intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hRconf _ _ _ _ (hR_e' i) (hR_e' j)
    refine ⟨x, hx, y, hy, hxy.resolve_left ?_⟩
    have hxT : TriMem (T i) x := by rcases hx with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
    have hyT : TriMem (T j) y := by rcases hy with rfl | rfl; exact (he'_mem j).1; exact (he'_mem j).2
    exact hTdisj i j hij x y hxT hyT
  have he'_hit : ∀ (j : Fin 7) (i : Fin k), hitEdge j (e' i).1 ∨ hitEdge j (e' i).2 := by
    intro j i
    have hp := hT_hitEdge j i
    have hmem := hvmem i; dsimp only [e', triRest]
    rcases hmem with h1 | h2 | h3
    · rw [if_pos h1]; exact hp.2.1
    · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2]; exact hp.2.2.symm
    · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm)]; exact hp.1
  let B : Fin 7 → Finset (Fin k) := fun j =>
    Finset.univ.filter (fun i => ¬ (0 < m (c j) (e' i).1 ∨ 0 < m (c j) (e' i).2))
  have hB_adj_disj : ∀ j1 j2 : Fin 7, R (c j1) (c j2) → Disjoint (B j1) (B j2) := by
    intro j1 j2 hR12
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (c j1) (c j2) (e' i).1 (e' i).2 hR12 (hR_e' i)
    have hne : x ≠ y := by
      have hyT : TriMem (T i) y := by rcases hy with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
      rcases hx with rfl | rfl; exact hcTdisj j1 i y hyT; exact hcTdisj j2 i y hyT
    have hmxy := hxy.resolve_left hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h1 (Or.inl hmxy)
    · exact h1 (Or.inr hmxy)
    · exact h2 (Or.inl hmxy)
    · exact h2 (Or.inr hmxy)
  have hB_hits_both : ∀ j1 j2 : Fin 7, (∀ i, m (v i) (c j1) = 0) → (∀ i, m (v i) (c j2) = 0) →
      R (c j1) (c j2) → ∀ i ∈ B j1, 0 < m (c j2) (e' i).1 ∧ 0 < m (c j2) (e' i).2 := by
    intro j1 j2 hm1 hm2 hR12 i hi
    have hmiss := (Finset.mem_filter.mp hi).2
    push Not at hmiss
    have hstep : ∀ z, (z = (e' i).1 ∨ z = (e' i).2) → R (v i) z → 0 < m (c j2) z := by
      intro z hz hRvz
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (c j1) (c j2) (v i) z hR12 hRvz
      have hne : x ≠ y := by
        have hyT : TriMem (T i) y := by
          rcases hy with rfl | rfl
          · exact hvmem i
          · rcases hz with rfl | rfl; exact (he'_mem i).1; exact (he'_mem i).2
        rcases hx with rfl | rfl; exact hcTdisj j1 i y hyT; exact hcTdisj j2 i y hyT
      have hmxy := hxy.resolve_left hne
      rcases hx with h1 | h2 <;> rcases hy with hyv | hyz
      · rw [h1, hyv, sym, hm1 i] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
      · rw [h1, hyz] at hmxy
        rcases hz with rfl | rfl
        · exact absurd hmxy (not_lt.mpr hmiss.1)
        · exact absurd hmxy (not_lt.mpr hmiss.2)
      · rw [h2, hyv, sym, hm2 i] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
      · rw [h2, hyz] at hmxy; exact hmxy
    exact ⟨hstep (e' i).1 (Or.inl rfl) (hR_ve' i).1, hstep (e' i).2 (Or.inr rfl) (hR_ve' i).2⟩
  -- Helper: finish with a free index i0 ∈ A for root j0 when (B j0).card + 1 ≤ A.card
  have hfree_win : ∀ (j0 : Fin 7) (A : Finset (Fin k)),
      (∀ i ∈ A, 0 < m (c j0) (e' i).1 ∧ 0 < m (c j0) (e' i).2) →
      Disjoint A (B j0) → (B j0).card + 1 ≤ A.card →
      ∃ (j : Fin 7) (u : Fin k → Fin n),
        (∀ i, TriMem (T i) (u i)) ∧
        ((adjG m).induce (insert (c j) (Set.range u))).Connected ∧
        (∃ x ∈ insert (c j) (Set.range u), 0 < m x (c (j + 3)) ∨ 0 < m x (c (j + 4))) := by
    intro j0 A hA hAB hcard
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hpick : ∃ y, (y = (e' i0).1 ∨ y = (e' i0).2) ∧ hitEdge (j0 + 3) y := by
      rcases he'_hit (j0 + 3) i0 with h | h
      · exact ⟨(e' i0).1, Or.inl rfl, h⟩
      · exact ⟨(e' i0).2, Or.inr rfl, h⟩
    obtain ⟨y, hy_mem, hy_hit⟩ := hpick
    obtain ⟨u, hu, hufree, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf (c j0)
      A hA (B j0) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      hAB {i0} (Finset.singleton_subset_iff.mpr hi0) (by rw [Finset.card_singleton]; exact hcard)
      (fun _ => y) (fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hy_mem)
    refine ⟨j0, u, fun i => by rcases hu i with h | h <;> rw [h]; exact (he'_mem i).1; exact (he'_mem i).2,
      hconn, ⟨u i0, Set.mem_insert_of_mem _ ⟨i0, rfl⟩, ?_⟩⟩
    rw [hufree i0 (Finset.mem_singleton_self i0)]
    simpa [hitEdge, add_assoc] using hy_hit
  -- Symmetry-free direct case split on (B 5).card vs (B 6).card
  have hR45 : R (c 4) (c 5) := hcR 4
  have hR56 : R (c 5) (c 6) := hcR 5
  have hR60 : R (c 6) (c 0) := hcR 6
  have hd45 := hB_adj_disj 4 5 hR45
  have hd56 := hB_adj_disj 5 6 hR56
  have hd60 := hB_adj_disj 6 0 hR60
  have hA5 : ∀ i ∈ B 4 ∪ B 6, 0 < m (c 5) (e' i).1 ∧ 0 < m (c 5) (e' i).2 := fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · exact hB_hits_both 4 5 hmiss4 hmiss5 hR45 i h
    · exact hB_hits_both 6 5 hmiss6 hmiss5 (hRsym _ _ hR56) i h
  have hA6 : ∀ i ∈ B 5 ∪ B 0, 0 < m (c 6) (e' i).1 ∧ 0 < m (c 6) (e' i).2 := fun i hi => by
    rcases Finset.mem_union.mp hi with h | h
    · exact hB_hits_both 5 6 hmiss5 hmiss6 hR56 i h
    · exact hB_hits_both 0 6 hmiss0 hmiss6 (hRsym _ _ hR60) i h
  by_cases h5win : (B 5).card + 1 ≤ (B 4 ∪ B 6).card
  · exact hfree_win 5 (B 4 ∪ B 6) hA5 (Finset.disjoint_union_left.mpr ⟨hd45, hd56.symm⟩) h5win
  by_cases h6win : (B 6).card + 1 ≤ (B 5 ∪ B 0).card
  · exact hfree_win 6 (B 5 ∪ B 0) hA6 (Finset.disjoint_union_left.mpr ⟨hd56, hd60.symm⟩) h6win
  -- Now (B 4 ∪ B 6).card ≤ (B 5).card and (B 5 ∪ B 0).card ≤ (B 6).card!
  -- Since B 6 ⊆ B 4 ∪ B 6 and B 5 ⊆ B 5 ∪ B 0, we get (B 5).card = (B 6).card, B 4 ⊆ B 6, and B 0 ⊆ B 5!
  have hle65 : (B 6).card ≤ (B 5).card :=
    (Finset.card_le_card (Finset.subset_union_right (s₁ := B 4) (s₂ := B 6))).trans (by omega)
  have hle56 : (B 5).card ≤ (B 6).card :=
    (Finset.card_le_card (Finset.subset_union_left (s₁ := B 5) (s₂ := B 0))).trans (by omega)
  have heq56 : (B 5).card = (B 6).card := le_antisymm hle56 hle65
  have hB0_sub : B 0 ⊆ B 5 := by
    have h1 : B 5 = B 5 ∪ B 0 :=
      Finset.eq_of_subset_of_card_le (Finset.subset_union_left (s₁ := B 5) (s₂ := B 0)) (by omega)
    intro x hx; rw [h1]; exact Finset.mem_union_right _ hx
  have hB4_sub : B 4 ⊆ B 6 := by
    have h1 : B 6 = B 4 ∪ B 6 :=
      Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := B 4) (s₂ := B 6)) (by omega)
    intro x hx; rw [h1]; exact Finset.mem_union_left _ hx
  by_cases h5zero : (B 5).card = 0
  · -- Subcase B1: B 4 = B 5 = B 6 = ∅!
    have hB4_0 : B 4 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((Finset.card_le_card hB4_sub).trans (by omega)))
    have hB5_0 : B 5 = ∅ := Finset.card_eq_zero.mp h5zero
    have hB6_0 : B 6 = ∅ := Finset.card_eq_zero.mp (by omega)
    let i0 : Fin k := ⟨0, by omega⟩
    have hpick12 : ∃ y, (y = (e' i0).1 ∨ y = (e' i0).2) ∧ (0 < m y (c 1) ∨ 0 < m y (c 2)) := by
      rcases he'_hit 1 i0 with h | h
      · exact ⟨(e' i0).1, Or.inl rfl, h⟩
      · exact ⟨(e' i0).2, Or.inr rfl, h⟩
    obtain ⟨y1, hy1_mem, hy1_12⟩ := hpick12
    -- Helper: star at root j0 ∈ {4, 5, 6} using y1 at i0
    have hstar : ∀ j0 : Fin 7, B j0 = ∅ → 0 < m (c j0) y1 →
        (0 < m y1 (c (j0 + 3)) ∨ 0 < m y1 (c (j0 + 4))) →
        ∃ (j : Fin 7) (u : Fin k → Fin n),
          (∀ i, TriMem (T i) (u i)) ∧
          ((adjG m).induce (insert (c j) (Set.range u))).Connected ∧
          (∃ x ∈ insert (c j) (Set.range u), 0 < m x (c (j + 3)) ∨ 0 < m x (c (j + 4))) := by
      intro j0 hBj0 hc_y1 hy1_opp
      have hhit_all : ∀ i : Fin k, 0 < m (c j0) (e' i).1 ∨ 0 < m (c j0) (e' i).2 := by
        intro i; by_contra h
        have hi : i ∈ B j0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hBj0] at hi; exact Finset.notMem_empty i hi
      let u : Fin k → Fin n := fun i =>
        if i = i0 then y1
        else if 0 < m (c j0) (e' i).1 then (e' i).1 else (e' i).2
      refine ⟨j0, u, ?_, ?_, ⟨y1, Set.mem_insert_of_mem _ ⟨i0, by simp [u]⟩, hy1_opp⟩⟩
      · intro i; dsimp only [u]; split_ifs with hi0'
        · rw [hi0']; rcases hy1_mem with rfl | rfl; exact (he'_mem i0).1; exact (he'_mem i0).2
        · exact (he'_mem i).1
        · exact (he'_mem i).2
      · apply connected_depth2 sym loop (c j0) (Set.mem_insert _ _)
        intro x hx
        rcases hx with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · right; left; dsimp only [u]
          split_ifs with h1 h2
          · exact hc_y1
          · exact h2
          · exact (hhit_all i).resolve_left h2
    by_cases h5y1 : 0 < m (c 5) y1
    · exact hstar 5 hB5_0 h5y1 (by simpa using hy1_12)
    · -- y1 misses c 5 -> y1 hits BOTH c 4 and c 6 (since v i0 misses c 4, c 5, c 6)!
      have hRvy1 : R (v i0) y1 := by rcases hy1_mem with rfl | rfl; exact (hR_ve' i0).1; exact (hR_ve' i0).2
      have hy1_memT : TriMem (T i0) y1 := by rcases hy1_mem with rfl | rfl; exact (he'_mem i0).1; exact (he'_mem i0).2
      have hhit_adj : ∀ j1 : Fin 7, (∀ i, m (v i) (c j1) = 0) → R (c 5) (c j1) → 0 < m (c j1) y1 := by
        intro j1 hmj1 hR5j1
        obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (c 5) (c j1) (v i0) y1 hR5j1 hRvy1
        have hne : x ≠ y := by
          have hyT : TriMem (T i0) y := by rcases hy with rfl | rfl; exact hvmem i0; exact hy1_memT
          rcases hx with rfl | rfl; exact hcTdisj 5 i0 y hyT; exact hcTdisj j1 i0 y hyT
        have hmxy := hxy.resolve_left hne
        rcases hx with h1 | h2 <;> rcases hy with hyv | hyy
        · rw [h1, hyv, sym, hmiss5 i0] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
        · rw [h1, hyy] at hmxy; exact absurd hmxy h5y1
        · rw [h2, hyv, sym, hmj1 i0] at hmxy; exact absurd hmxy (Nat.lt_irrefl 0)
        · rw [h2, hyy] at hmxy; exact hmxy
      rcases hy1_12 with hy1_1 | hy1_2
      · exact hstar 4 hB4_0 (hhit_adj 4 hmiss4 (hRsym _ _ hR45)) (Or.inr hy1_1)
      · exact hstar 6 hB6_0 (hhit_adj 6 hmiss6 hR56) (Or.inl hy1_2)
  · -- Subcase B2: (B 5).card = (B 6).card ≥ 1, and B 0 ⊆ B 5!
    by_cases hB0_empty : B 0 = ∅
    · -- B 0 = ∅, and (B 6).card ≥ 1 -> c 0 has a free index in B 6!
      exact hfree_win 0 (B 6) (fun i hi => hB_hits_both 6 0 hmiss6 hmiss0 hR60 i hi)
        hd60 (by rw [hB0_empty, Finset.card_empty]; omega)
    · -- B 0 is nonempty and B 0 ⊆ B 5, with (B 0).card ≤ (B 6).card!
      obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hB0_empty
      have hi0_5 : i0 ∈ B 5 := hB0_sub hi0
      have hcard06 : (B 0).card + (∅ : Finset (Fin k)).card ≤ (B 6).card := by
        simp; exact (Finset.card_le_card hB0_sub).trans (by omega)
      obtain ⟨u, hu, _, hconn⟩ := depth2_transversal_custom sym loop e' he'_conf (c 0)
        (B 6) (fun i hi => hB_hits_both 6 0 hmiss6 hmiss0 hR60 i hi)
        (B 0) (fun i hi => by by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        hd60 ∅ (Finset.empty_subset _) hcard06 (fun _ => c 0) (by simp)
      -- u i0 ∈ e' i0, and since i0 ∈ B 5, c 4 hits BOTH vertices of e' i0!
      have hc4_both := hB_hits_both 5 4 hmiss5 hmiss4 (hRsym _ _ hR45) i0 hi0_5
      have hu_c4 : 0 < m (u i0) (c 4) := by
        rw [sym]; rcases hu i0 with h | h <;> rw [h]; exact hc4_both.1; exact hc4_both.2
      refine ⟨0, u, fun i => by rcases hu i with h | h <;> rw [h]; exact (he'_mem i).1; exact (he'_mem i).2,
        hconn, ⟨u i0, Set.mem_insert_of_mem _ ⟨i0, rfl⟩, Or.inr hu_c4⟩⟩

end C7Minor

section FinalAssembly

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma flatMap_pair_disjoint {L : List (Fin n × Fin n)}
    (hnd : (L.flatMap (fun e => [e.1, e.2])).Nodup)
    {i j : Fin L.length} (hij : i ≠ j) :
    Disjoint ({(L.get i).1, (L.get i).2} : Set (Fin n)) {(L.get j).1, (L.get j).2} := by
  have hget : ∀ (L : List (Fin n × Fin n)) (hnd : (L.flatMap (fun e => [e.1, e.2])).Nodup)
      (i j : Fin L.length), i ≠ j →
      (L.get i).1 ≠ (L.get j).1 ∧ (L.get i).1 ≠ (L.get j).2 ∧
      (L.get i).2 ≠ (L.get j).1 ∧ (L.get i).2 ≠ (L.get j).2 := by
    intro L
    induction L with
    | nil => intro _ i; exact i.elim0
    | cons x xs ih =>
      intro hnd i j hij
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      rcases hnd with ⟨hx1, hx2, hxs⟩
      have hx1_xs : ∀ p ∈ xs, x.1 ≠ p.1 ∧ x.1 ≠ p.2 := fun p hp => by
        have hnot : x.1 ∉ xs.flatMap (fun e => [e.1, e.2]) := fun h => hx1 (List.mem_cons_of_mem _ h)
        exact ⟨fun h => hnot (List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩),
               fun h => hnot (List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩)⟩
      have hx2_xs : ∀ p ∈ xs, x.2 ≠ p.1 ∧ x.2 ≠ p.2 := fun p hp =>
        ⟨fun h => hx2 (List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩),
         fun h => hx2 (List.mem_flatMap.mpr ⟨p, hp, by simp [h]⟩)⟩
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' =>
          have h1 := hx1_xs (xs.get j') (List.get_mem _ _)
          have h2 := hx2_xs (xs.get j') (List.get_mem _ _)
          exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have h1 := hx1_xs (xs.get i') (List.get_mem _ _)
          have h2 := hx2_xs (xs.get i') (List.get_mem _ _)
          exact ⟨h1.1.symm, h2.1.symm, h1.2.symm, h2.2.symm⟩
        | succ j' =>
          exact ih hxs i' j' (fun h => hij (by subst h; rfl))
  have h4 := hget L hnd i j hij
  rw [Set.disjoint_left]
  intro v hv1 hv2
  rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
  · exact h4.1 h
  · exact h4.2.1 h
  · exact h4.2.2.1 h
  · exact h4.2.2.2 h

lemma hasKMinor_of_list_edges
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {k : ℕ} (L : List (Fin n × Fin n)) (hk : k ≤ L.length)
    (hLR : ∀ e ∈ L, R e.1 e.2)
    (hnd : (L.flatMap (fun e => [e.1, e.2])).Nodup) :
    HasKMinor m k := by
  let f : Fin k → Fin n × Fin n := fun i => L.get ⟨i.1, by omega⟩
  refine hasKMinor_of_disjoint_edges sym loop R hRm hRconf f
    (fun i => hLR _ (List.get_mem _ _)) ?_
  intro i j hij
  exact flatMap_pair_disjoint hnd (show (⟨i.1, by omega⟩ : Fin L.length) ≠ ⟨j.1, by omega⟩ by
    intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h)))

lemma hasKMinor_of_set_and_list_edges
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {k : ℕ} (X : Set (Fin n)) (hXne : X.Nonempty) (hXconn : ((adjG m).induce X).Connected)
    (L : List (Fin n × Fin n)) (hk : k = L.length + 1)
    (hLR : ∀ e ∈ L, R e.1 e.2)
    (hnd : (L.flatMap (fun e => [e.1, e.2])).Nodup)
    (hXdisj : ∀ e ∈ L, e.1 ∉ X ∧ e.2 ∉ X)
    (hXhit : ∀ e ∈ L, ∃ x ∈ X, 0 < m x e.1 ∨ 0 < m x e.2) :
    HasKMinor m k := by
  subst hk
  refine hasKMinor_of_set_and_edges sym loop R hRm hRconf X hXne hXconn L.get
    (fun i => hLR _ (List.get_mem _ _))
    (fun i j hij => flatMap_pair_disjoint hnd hij)
    (fun i => by
      rw [Set.disjoint_right]
      intro v hv hvX
      have hd := hXdisj _ (List.get_mem _ i)
      rcases hv with rfl | rfl
      · exact hd.1 hvX
      · exact hd.2 hvX)
    (fun i => hXhit _ (List.get_mem _ _))

/-- Extract r = c.length / 2 disjoint R-edges from an odd cycle c. -/
lemma odd_cycle_to_edges {R : Fin n → Fin n → Prop} {c : List (Fin n)} (hc : IsOddCycle R c) :
    ∃ E : List (Fin n × Fin n),
      (∀ e ∈ E, R e.1 e.2) ∧
      (E.flatMap (fun e => [e.1, e.2])).Nodup ∧
      (∀ v ∈ E.flatMap (fun e => [e.1, e.2]), v ∈ c) ∧
      E.length = c.length / 2 := by
  rcases hc with ⟨hc3, ⟨r, hr⟩, hnd, hadj⟩
  have hdiv : c.length / 2 = r := by omega
  let E : List (Fin n × Fin n) :=
    (List.finRange r).map (fun i =>
      (c.get ⟨2 * i.1, by omega⟩, c.get ⟨2 * i.1 + 1, by omega⟩))
  have hElen : E.length = r := by simp [E]
  -- E.flatMap pairs is a sublist (prefix) of c, hence Nodup and subset of c!
  have hpref : E.flatMap (fun e => [e.1, e.2]) = c.take (2 * r) := by
    apply List.ext_getElem
    · rw [flatMap_pair_length, hElen, List.length_take]; omega
    · intro k hk1 hk2
      have hk_r : k / 2 < r := by rw [flatMap_pair_length, hElen] at hk1; omega
      have hEget : E[k / 2]'(by rw [hElen]; exact hk_r) =
          (c.get ⟨2 * (k / 2), by omega⟩, c.get ⟨2 * (k / 2) + 1, by omega⟩) := by simp [E]
      have hflat_get : ∀ (L : List (Fin n × Fin n)) (j : ℕ) (hj : j < (L.flatMap (fun e => [e.1, e.2])).length),
          (L.flatMap (fun e => [e.1, e.2]))[j] =
            if j % 2 = 0 then (L[j / 2]'(by have := flatMap_pair_length L; omega)).1
            else (L[j / 2]'(by have := flatMap_pair_length L; omega)).2 := by
        intro L; induction L with
        | nil => intro j hj; simp at hj
        | cons x xs ih =>
          intro j hj
          cases j with
          | zero => simp
          | succ j' =>
            cases j' with
            | zero => simp
            | succ j'' =>
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
              have hj'' : j'' < (xs.flatMap (fun e => [e.1, e.2])).length := by
                have h1 := flatMap_pair_length (x :: xs); have h2 := flatMap_pair_length xs
                simp only [List.length_cons] at h1; omega
              rw [ih j'' hj'']
              have hm : (j'' + 1 + 1) % 2 = j'' % 2 := by omega
              have hd : (j'' + 1 + 1) / 2 = j'' / 2 + 1 := by omega
              simp [hm, hd]
      rw [hflat_get E k hk1, hEget, List.getElem_take]
      by_cases hmod : k % 2 = 0
      · simp only [if_pos hmod, List.get_eq_getElem]; congr 1; omega
      · simp only [if_neg hmod, List.get_eq_getElem]; congr 1; omega
  refine ⟨E, ?_, hpref ▸ hnd.sublist (List.take_sublist _ _),
    fun v hv => List.mem_of_mem_take (hpref ▸ hv), by rw [hElen, hdiv]⟩
  intro e he
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  have hmod : (2 * i.1 + 1) % c.length = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
  simpa [hmod] using hadj (2 * i.1) (by omega)

lemma odd_cycles_to_edges {R : Fin n → Fin n → Prop} (C : List (List (Fin n)))
    (hC : ∀ c ∈ C, IsOddCycle R c) (hnd : C.flatten.Nodup) :
    ∃ E : List (Fin n × Fin n),
      (∀ e ∈ E, R e.1 e.2) ∧
      (E.flatMap (fun e => [e.1, e.2])).Nodup ∧
      (∀ v ∈ E.flatMap (fun e => [e.1, e.2]), v ∈ C.flatten) ∧
      E.length = (C.map (fun c => c.length / 2)).sum := by
  induction C with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    obtain ⟨Ec, hEcR, hEcnd, hEcsub, hEclen⟩ := odd_cycle_to_edges (hC c (List.mem_cons_self ..))
    obtain ⟨Ecs, hEcsR, hEcsnd, hEcssub, hEcslen⟩ := ih (fun x hx => hC x (List.mem_cons_of_mem _ hx)) hnd.2.1
    refine ⟨Ec ++ Ecs, ?_, ?_, ?_, ?_⟩
    · intro e he; rcases List.mem_append.mp he with h | h; exact hEcR e h; exact hEcsR e h
    · rw [List.flatMap_append, List.nodup_append]
      exact ⟨hEcnd, hEcsnd, fun a ha b hb => hnd.2.2 a (hEcsub a ha) b (hEcssub b hb)⟩
    · intro v hv; rw [List.flatMap_append, List.mem_append] at hv
      rw [List.flatten_cons, List.mem_append]
      rcases hv with h | h; exact Or.inl (hEcsub v h); exact Or.inr (hEcssub v h)
    · simp only [List.length_append, List.map_cons, List.sum_cons, hEclen, hEcslen]

end FinalAssembly

section TwoMatchingBound

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma list_nodup_get_ne {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : Fin L.length} (hij : i ≠ j) : L.get i ≠ L.get j := by
  intro h
  have h1 := (List.nodup_iff_injective_get.mp hnd) h
  exact hij h1

lemma flatten_nodup_disjoint {α : Type*} {L : List (List α)} (hnd : L.flatten.Nodup)
    {i j : Fin L.length} (hij : i ≠ j) {x : α} (hx1 : x ∈ L.get i) (hx2 : x ∈ L.get j) : False := by
  induction L with
  | nil => exact i.elim0
  | cons a as ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' => exact hnd.2.2 x hx1 x (List.mem_flatten.mpr ⟨as.get j', List.get_mem _ _, hx2⟩) rfl
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact hnd.2.2 x hx2 x (List.mem_flatten.mpr ⟨as.get i', List.get_mem _ _, hx1⟩) rfl
      | succ j' => exact ih hnd.2.1 (fun h => hij (congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val h)))) hx1 hx2

/-- Convert a list of 3-cycles into an indexed family of triangles. -/
lemma triList_extract {R : Fin n → Fin n → Prop}
    (Tlist : List (List (Fin n)))
    (hTcyc : ∀ c ∈ Tlist, IsOddCycle R c ∧ c.length = 3)
    (hTflat : Tlist.flatten.Nodup) :
    ∃ T : Fin Tlist.length → Fin n × Fin n × Fin n,
      (∀ i, R (T i).1 (T i).2.1 ∧ R (T i).2.1 (T i).2.2 ∧ R (T i).2.2 (T i).1) ∧
      (∀ i, (T i).1 ≠ (T i).2.1 ∧ (T i).1 ≠ (T i).2.2 ∧ (T i).2.1 ≠ (T i).2.2) ∧
      (∀ i j, i ≠ j → ∀ x y, TriMem (T i) x → TriMem (T j) y → x ≠ y) ∧
      (∀ i x, TriMem (T i) x ↔ x ∈ Tlist.get i) := by
  let T : Fin Tlist.length → Fin n × Fin n × Fin n := fun i =>
    let c := Tlist.get i
    have hc : c.length = 3 := (hTcyc c (List.get_mem _ _)).2
    (c.get ⟨0, by omega⟩, c.get ⟨1, by omega⟩, c.get ⟨2, by omega⟩)
  have hmem : ∀ i x, TriMem (T i) x ↔ x ∈ Tlist.get i := by
    intro i x
    have hc : (Tlist.get i).length = 3 := (hTcyc _ (List.get_mem _ _)).2
    constructor
    · rintro (rfl | rfl | rfl) <;> exact List.get_mem _ _
    · intro hx
      rcases List.mem_iff_get.mp hx with ⟨⟨idx, hidx⟩, rfl⟩
      have hidx3 : idx < 3 := hc ▸ hidx
      interval_cases idx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  refine ⟨T, ?_, ?_, ?_, hmem⟩
  · intro i
    have hcyc := (hTcyc (Tlist.get i) (List.get_mem _ _)).1
    have hc := (hTcyc (Tlist.get i) (List.get_mem _ _)).2
    have h0 := hcyc.2.2.2 0 (by omega)
    have h1 := hcyc.2.2.2 1 (by omega)
    have h2 := hcyc.2.2.2 2 (by omega)
    have hc' : Tlist[i.1].length = 3 := by simpa [List.get_eq_getElem] using hc
    refine ⟨?_, ?_, ?_⟩
    · simpa [T, List.get_eq_getElem, hc'] using h0
    · simpa [T, List.get_eq_getElem, hc'] using h1
    · simpa [T, List.get_eq_getElem, hc'] using h2
  · intro i
    have hnd := (hTcyc (Tlist.get i) (List.get_mem _ _)).1.2.2.1
    have hc := (hTcyc (Tlist.get i) (List.get_mem _ _)).2
    refine ⟨list_nodup_get_ne hnd (by intro h; simp at h),
            list_nodup_get_ne hnd (by intro h; simp at h),
            list_nodup_get_ne hnd (by intro h; simp at h)⟩
  · intro i j hij x y hx hy hxy
    exact flatten_nodup_disjoint hTflat hij ((hmem i x).mp hx) (hxy ▸ (hmem j y).mp hy)

/-- Given triangles T and a transversal u, produce the list of remaining edges triRest (T i) (u i). -/
lemma triRest_list_spec {R : Fin n → Fin n → Prop}
    (hRm : ∀ u v, R u v → 0 < m u v) (hRsym : ∀ u v, R u v → R v u)
    {k : ℕ} (T : Fin k → Fin n × Fin n × Fin n)
    (hTtri : ∀ i, R (T i).1 (T i).2.1 ∧ R (T i).2.1 (T i).2.2 ∧ R (T i).2.2 (T i).1)
    (hTnd : ∀ i, (T i).1 ≠ (T i).2.1 ∧ (T i).1 ≠ (T i).2.2 ∧ (T i).2.1 ≠ (T i).2.2)
    (hTdisj : ∀ i j, i ≠ j → ∀ x y, TriMem (T i) x → TriMem (T j) y → x ≠ y)
    (u : Fin k → Fin n) (hu : ∀ i, TriMem (T i) (u i)) :
    let L : List (Fin n × Fin n) := (List.finRange k).map (fun i => triRest (T i) (u i))
    L.length = k ∧
    (∀ e ∈ L, R e.1 e.2) ∧
    (L.flatMap (fun e => [e.1, e.2])).Nodup ∧
    (∀ v ∈ L.flatMap (fun e => [e.1, e.2]), ∃ i, TriMem (T i) v) ∧
    (∀ e ∈ L, e.1 ∉ Set.range u ∧ e.2 ∉ Set.range u) ∧
    (∀ e ∈ L, ∃ x ∈ Set.range u, 0 < m x e.1 ∨ 0 < m x e.2) := by
  intro L
  have hlen : L.length = k := by simp [L]
  have hLR : ∀ i : Fin k, R (triRest (T i) (u i)).1 (triRest (T i) (u i)).2 := by
    intro i; have htri := hTtri i; have hmem := hu i; dsimp only [triRest]
    rcases hmem with h1 | h2 | h3
    · rw [if_pos h1]; exact htri.2.1
    · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2]; exact hRsym _ _ htri.2.2
    · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm)]
      exact htri.1
  have hR_ue : ∀ i : Fin k, R (u i) (triRest (T i) (u i)).1 := by
    intro i; have htri := hTtri i; have hmem := hu i; dsimp only [triRest]
    rcases hmem with h1 | h2 | h3
    · rw [if_pos h1, h1]; exact htri.1
    · rw [if_neg (by rw [h2]; exact (hTnd i).1.symm), if_pos h2, h2]; exact hRsym _ _ htri.1
    · rw [if_neg (by rw [h3]; exact (hTnd i).2.1.symm), if_neg (by rw [h3]; exact (hTnd i).2.2.symm), h3]
      exact htri.2.2
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact hLR i
  · rw [List.nodup_iff_injective_getElem]
    intro p q hpq
    have hfl : (L.flatMap (fun e => [e.1, e.2])).length = 2 * k := by
      rw [flatMap_pair_length, hlen]
    have hflat_get : ∀ (M : List (Fin n × Fin n)) (j : ℕ) (hj : j < (M.flatMap (fun e => [e.1, e.2])).length),
        (M.flatMap (fun e => [e.1, e.2]))[j] =
          if j % 2 = 0 then (M[j / 2]'(by have := flatMap_pair_length M; omega)).1
          else (M[j / 2]'(by have := flatMap_pair_length M; omega)).2 := by
      intro M; induction M with
      | nil => intro j hj; simp at hj
      | cons x xs ih =>
        intro j hj; cases j with
        | zero => simp
        | succ j' => cases j' with
          | zero => simp
          | succ j'' =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
            have hj'' : j'' < (xs.flatMap (fun e => [e.1, e.2])).length := by
              have h1 := flatMap_pair_length (x :: xs); have h2 := flatMap_pair_length xs
              simp only [List.length_cons] at h1; omega
            rw [ih j'' hj'']
            have hm : (j'' + 1 + 1) % 2 = j'' % 2 := by omega
            have hd : (j'' + 1 + 1) / 2 = j'' / 2 + 1 := by omega
            simp [hm, hd]
    dsimp only at hpq
    rw [hflat_get L p.1 p.2, hflat_get L q.1 q.2] at hpq
    let ip : Fin k := ⟨p.1 / 2, by omega⟩
    let iq : Fin k := ⟨q.1 / 2, by omega⟩
    have hLp : L[p.1 / 2]'(by rw [hlen]; omega) = triRest (T ip) (u ip) := by simp [L, ip]
    have hLq : L[q.1 / 2]'(by rw [hlen]; omega) = triRest (T iq) (u iq) := by simp [L, iq]
    rw [hLp, hLq] at hpq
    have hsp := triRest_spec (hTnd ip) (hu ip)
    have hsq := triRest_spec (hTnd iq) (hu iq)
    have hmem_p : TriMem (T ip) (if p.1 % 2 = 0 then (triRest (T ip) (u ip)).1 else (triRest (T ip) (u ip)).2) := by
      split_ifs; exact hsp.2.2.2.1; exact hsp.2.2.2.2.1
    have hmem_q : TriMem (T iq) (if q.1 % 2 = 0 then (triRest (T iq) (u iq)).1 else (triRest (T iq) (u iq)).2) := by
      split_ifs; exact hsq.2.2.2.1; exact hsq.2.2.2.2.1
    have hipq : ip = iq := by
      by_contra hne
      exact hTdisj ip iq hne _ _ hmem_p hmem_q hpq
    have hdiv : p.1 / 2 = q.1 / 2 := congrArg Fin.val hipq
    rw [hipq] at hpq
    by_cases hp2 : p.1 % 2 = 0 <;> by_cases hq2 : q.1 % 2 = 0
    · exact Fin.ext (by omega)
    · simp only [if_pos hp2, if_neg hq2] at hpq; exact absurd hpq hsq.2.2.1
    · simp only [if_neg hp2, if_pos hq2] at hpq; exact absurd hpq.symm hsq.2.2.1
    · exact Fin.ext (by omega)
  · intro v hv
    rcases List.mem_flatMap.mp hv with ⟨e, heL, hve⟩
    rcases List.mem_map.mp heL with ⟨i, _, rfl⟩
    have hs := triRest_spec (hTnd i) (hu i)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
    rcases hve with rfl | rfl
    · exact ⟨i, hs.2.2.2.1⟩
    · exact ⟨i, hs.2.2.2.2.1⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    have hs := triRest_spec (hTnd i) (hu i)
    constructor <;> rintro ⟨j, hj⟩
    · by_cases hij : i = j
      · subst hij; exact hs.1 hj.symm
      · exact hTdisj i j hij _ _ hs.2.2.2.1 (hu j) hj.symm
    · by_cases hij : i = j
      · subst hij; exact hs.2.1 hj.symm
      · exact hTdisj i j hij _ _ hs.2.2.2.2.1 (hu j) hj.symm
  · intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact ⟨u i, ⟨i, rfl⟩, Or.inl (hRm _ _ (hR_ue i))⟩

/-- Extract an injective Fin d → Fin n from an odd cycle of length d. -/
lemma odd_cycle_fin {R : Fin n → Fin n → Prop} {c : List (Fin n)} {d : ℕ} [NeZero d]
    (hc : IsOddCycle R c) (hd : c.length = d) :
    ∃ f : Fin d → Fin n,
      Function.Injective f ∧
      (∀ i : Fin d, R (f i) (f (i + 1))) ∧
      (∀ i : Fin d, f i ∈ c) ∧
      (∀ v ∈ c, ∃ i : Fin d, f i = v) := by
  let f : Fin d → Fin n := fun i => c.get ⟨i.1, hd ▸ i.2⟩
  refine ⟨f, ?_, ?_, fun i => List.get_mem _ _, ?_⟩
  · intro i j hij
    have h1 : (⟨i.1, hd ▸ i.2⟩ : Fin c.length) = ⟨j.1, hd ▸ j.2⟩ :=
      (List.nodup_iff_injective_get.mp hc.2.2.1) hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  · intro i
    have h := hc.2.2.2 i.1 (hd ▸ i.2)
    have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have hval : (i + 1).1 = (i.1 + 1) % d := by
      cases d with
      | zero => omega
      | succ d' => simp [Fin.val_add]
    simpa [f, List.get_eq_getElem, hd, hval] using h
  · intro v hv
    rcases List.mem_iff_get.mp hv with ⟨⟨idx, hidx⟩, rfl⟩
    exact ⟨⟨idx, hd ▸ hidx⟩, rfl⟩

end TwoMatchingBound

section MainTheorem

variable {n : ℕ} {m : Fin n → Fin n → ℕ}

lemma filter_flatten_nodup {α : Type*} (C : List (List α)) (p : List α → Bool)
    (hnd : C.flatten.Nodup) :
    ((C.filter p).flatten ++ (C.filter (fun x => !p x)).flatten).Nodup := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hih := ih hnd.2.1
    rw [List.nodup_append] at hih
    have hsub1 : ∀ x ∈ (cs.filter p).flatten, x ∈ cs.flatten := fun x hx => by
      rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
      exact List.mem_flatten.mpr ⟨l, (List.mem_filter.mp hl).1, hxl⟩
    have hsub2 : ∀ x ∈ (cs.filter (fun x => !p x)).flatten, x ∈ cs.flatten := fun x hx => by
      rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
      exact List.mem_flatten.mpr ⟨l, (List.mem_filter.mp hl).1, hxl⟩
    cases hp : p c
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        List.flatten_cons]
      rw [List.nodup_append]
      refine ⟨hih.1, List.nodup_append.mpr ⟨hnd.1, hih.2.1, fun a ha b hb => hnd.2.2 a ha b (hsub2 b hb)⟩, ?_⟩
      intro a ha b hb
      rcases List.mem_append.mp hb with hbc | hb2
      · exact (hnd.2.2 b hbc a (hsub1 a ha)).symm
      · exact hih.2.2 a ha b hb2
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.flatten_cons]
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨hnd.1, hih.1, fun a ha b hb => hnd.2.2 a ha b (hsub1 b hb)⟩,
        hih.2.1, ?_⟩
      intro a ha b hb
      rcases List.mem_append.mp ha with hac | ha1
      · exact hnd.2.2 a hac b (hsub2 b hb)
      · exact hih.2.2 a ha1 b hb

lemma filter_map_sum_add {α : Type*} (C : List α) (p : α → Bool) (f : α → ℕ) :
    ((C.filter p).map f).sum + ((C.filter (fun x => !p x)).map f).sum = (C.map f).sum := by
  induction C with
  | nil => simp
  | cons c cs ih =>
    cases hp : p c <;> simp [hp] <;> omega

lemma two_matching_bound
    (sym : ∀ a b, m a b = m b a) (loop : ∀ a, m a a = 0)
    (R : Fin n → Fin n → Prop)
    (hRm : ∀ u v, R u v → 0 < m u v)
    (hRsym : ∀ u v, R u v → R v u)
    (hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y)
    {k : ℕ} (hk : 4 ≤ k) (hminor : ¬ HasKMinor m k)
    (E : List (Fin n × Fin n)) (C : List (List (Fin n)))
    (htm : IsTwoMatching R E C) :
    2 * E.length + (C.map List.length).sum ≤ 3 * (k - 2) := by
  classical
  rcases htm with ⟨hER, hCcyc, hECnd⟩
  have hEnd : (E.flatMap (fun e => [e.1, e.2])).Nodup := (List.nodup_append.mp hECnd).1
  have hCnd : C.flatten.Nodup := (List.nodup_append.mp hECnd).2.1
  have hECdisj : ∀ a ∈ E.flatMap (fun e => [e.1, e.2]), ∀ b ∈ C.flatten, a ≠ b :=
    (List.nodup_append.mp hECnd).2.2
  -- Step 1: Extract s = E.length + ∑ (c.length / 2) disjoint edges -> s ≤ k - 1!
  obtain ⟨EC, hECR, hEC_nd, hEC_sub, hEC_len⟩ := odd_cycles_to_edges C hCcyc hCnd
  let s := E.length + (C.map (fun c => c.length / 2)).sum
  have hs_le : s ≤ k - 1 := by
    by_contra hgt
    have hks : k ≤ (E ++ EC).length := by simp [hEC_len]; omega
    apply hminor
    refine hasKMinor_of_list_edges sym loop R hRm hRconf (E ++ EC) hks ?_ ?_
    · intro e he; rcases List.mem_append.mp he with h | h; exact hER e h; exact hECR e h
    · rw [List.flatMap_append, List.nodup_append]
      exact ⟨hEnd, hEC_nd, fun a ha b hb => hECdisj a ha b (hEC_sub b hb)⟩
  -- Express (C.map List.length).sum = 2 * (C.map (· / 2)).sum + C.length
  have hCsum : (C.map List.length).sum = 2 * (C.map (fun c => c.length / 2)).sum + C.length := by
    clear hs_le hEC_len hEC_sub hEC_nd hECR EC hECdisj hCnd hEnd hECnd hminor hk
    induction C with
    | nil => simp
    | cons c cs ih =>
      have hc := hCcyc c (List.mem_cons_self ..)
      rcases hc.2.1 with ⟨r, hr⟩
      have hih := ih (fun x hx => hCcyc x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hClen_le : C.length ≤ (C.map (fun c => c.length / 2)).sum := by
    clear hs_le hEC_len hEC_sub hEC_nd hECR EC hECdisj hCnd hEnd hECnd hminor hk hCsum
    induction C with
    | nil => simp
    | cons c cs ih =>
      have hc := hCcyc c (List.mem_cons_self ..)
      have hc3 := hc.1
      have hih := ih (fun x hx => hCcyc x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  by_contra hgoal
  -- So s = k - 1 and 2 * s + C.length > 3 * (k - 2), hence C.length ≥ k - 3!
  have hs_eq : s = k - 1 := by omega
  -- Split C into triangles (length = 3) and bigger odd cycles (length ≥ 5)
  let p3 : List (Fin n) → Bool := fun c => decide (c.length = 3)
  let Tlist := C.filter p3
  let Blist := C.filter (fun c => !p3 c)
  have hTB_nd := filter_flatten_nodup C p3 hCnd
  have hTflat : Tlist.flatten.Nodup := (List.nodup_append.mp hTB_nd).1
  have hBflat : Blist.flatten.Nodup := (List.nodup_append.mp hTB_nd).2.1
  have hTBdisj : ∀ a ∈ Tlist.flatten, ∀ b ∈ Blist.flatten, a ≠ b := (List.nodup_append.mp hTB_nd).2.2
  have hTcyc : ∀ c ∈ Tlist, IsOddCycle R c ∧ c.length = 3 := fun c hc => by
    have hf := List.mem_filter.mp hc
    exact ⟨hCcyc c hf.1, of_decide_eq_true hf.2⟩
  have hBcyc : ∀ c ∈ Blist, IsOddCycle R c ∧ 5 ≤ c.length := fun c hc => by
    have hf := List.mem_filter.mp hc
    have hcyc := hCcyc c hf.1
    have hne3 : c.length ≠ 3 := by simpa [p3] using hf.2
    rcases hcyc.2.1 with ⟨r, hr⟩
    have hc3 := hcyc.1
    exact ⟨hcyc, by omega⟩
  have hTsub : ∀ v ∈ Tlist.flatten, v ∈ C.flatten := fun v hv => by
    rcases List.mem_flatten.mp hv with ⟨l, hl, hvl⟩
    exact List.mem_flatten.mpr ⟨l, (List.mem_filter.mp hl).1, hvl⟩
  have hBsub : ∀ v ∈ Blist.flatten, v ∈ C.flatten := fun v hv => by
    rcases List.mem_flatten.mp hv with ⟨l, hl, hvl⟩
    exact List.mem_flatten.mpr ⟨l, (List.mem_filter.mp hl).1, hvl⟩
  -- Arithmetic: E.length + (Blist.map (fun c => c.length / 2 - 1)).sum ≤ 2!
  have hsum_len : Tlist.length + Blist.length = C.length := by
    have h := filter_map_sum_add C p3 (fun _ => 1)
    simpa [Tlist, Blist] using h
  have hsum_div : (Tlist.map (fun c => c.length / 2)).sum + (Blist.map (fun c => c.length / 2)).sum =
      (C.map (fun c => c.length / 2)).sum := filter_map_sum_add C p3 (fun c => c.length / 2)
  have hTdiv : (Tlist.map (fun c => c.length / 2)).sum = Tlist.length := by
    have : ∀ L : List (List (Fin n)), (∀ c ∈ L, c.length = 3) → (L.map (fun c => c.length / 2)).sum = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons c cs ih =>
        have hc3 := hL c (List.mem_cons_self ..)
        simp [hc3, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]; omega
    exact this Tlist (fun c hc => (hTcyc c hc).2)
  have hBexcess : E.length + (Blist.map (fun c => c.length / 2)).sum ≤ Blist.length + 2 := by omega
  have hBsum_ge : ∀ L : List (List (Fin n)), (∀ c ∈ L, 5 ≤ c.length) →
      2 * L.length ≤ (L.map (fun c => c.length / 2)).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons c cs ih =>
      have hc5 := hL c (List.mem_cons_self ..)
      have hih := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  -- Extract triangle family T from Tlist
  obtain ⟨T, hTtri, hTnd, hTdisj, hTmem⟩ := triList_extract Tlist hTcyc hTflat
  -- Helper: any R-edge e disjoint from Tlist.flatten hits every edge of every T i
  have hEdge_hits_T : ∀ e : Fin n × Fin n, R e.1 e.2 →
      (∀ v ∈ Tlist.flatten, e.1 ≠ v ∧ e.2 ≠ v) →
      ∀ i : Fin Tlist.length,
        ((0 < m (T i).1 e.1 ∨ 0 < m (T i).1 e.2) ∨ (0 < m (T i).2.1 e.1 ∨ 0 < m (T i).2.1 e.2)) ∧
        ((0 < m (T i).2.1 e.1 ∨ 0 < m (T i).2.1 e.2) ∨ (0 < m (T i).2.2 e.1 ∨ 0 < m (T i).2.2 e.2)) ∧
        ((0 < m (T i).2.2 e.1 ∨ 0 < m (T i).2.2 e.2) ∨ (0 < m (T i).1 e.1 ∨ 0 < m (T i).1 e.2)) := by
    intro e hRe hdisj i
    have hpair : ∀ a b, TriMem (T i) a → TriMem (T i) b → R a b →
        (0 < m a e.1 ∨ 0 < m a e.2) ∨ (0 < m b e.1 ∨ 0 < m b e.2) := by
      intro a b ha hb hRab
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf a b e.1 e.2 hRab hRe
      have hne : x ≠ y := by
        have hxT : x ∈ Tlist.flatten := List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i x).mp (by rcases hx with rfl | rfl <;> assumption)⟩
        rcases hy with rfl | rfl; exact (hdisj x hxT).1.symm; exact (hdisj x hxT).2.symm
      have hmxy := hxy.resolve_left hne
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (Or.inl hmxy)
      · exact Or.inl (Or.inr hmxy)
      · exact Or.inr (Or.inl hmxy)
      · exact Or.inr (Or.inr hmxy)
    exact ⟨hpair _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (hTtri i).1,
           hpair _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (hTtri i).2.1,
           hpair _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (hTtri i).2.2⟩
  -- Case split on Blist!
  match hB : Blist with
  | [] =>
    -- Case 1: Only triangles and E.length ≤ 2 edges!
    rw [hB] at hBexcess hsum_div hsum_len
    simp only [List.length_nil, List.map_nil, List.sum_nil] at hBexcess hsum_div hsum_len
    have hTpos : 1 ≤ Tlist.length := by omega
    have hE2 : E.length ≤ 2 := by omega
    let P : Fin n → Prop := fun x =>
      if h : 0 < E.length then 0 < m x (E.get ⟨0, h⟩).1 ∨ 0 < m x (E.get ⟨0, h⟩).2 else True
    let Q : Fin n → Prop := fun x =>
      if h : 1 < E.length then 0 < m x (E.get ⟨1, h⟩).1 ∨ 0 < m x (E.get ⟨1, h⟩).2 else True
    have hPT : ∀ i, (P (T i).1 ∨ P (T i).2.1) ∧ (P (T i).2.1 ∨ P (T i).2.2) ∧ (P (T i).2.2 ∨ P (T i).1) := by
      intro i; dsimp only [P]; split_ifs with h0
      · exact hEdge_hits_T (E.get ⟨0, h0⟩) (hER _ (List.get_mem _ _)) (fun v hv =>
          ⟨hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨0, h0⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv),
           hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨0, h0⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv)⟩) i
      · exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩
    have hQT : ∀ i, (Q (T i).1 ∨ Q (T i).2.1) ∧ (Q (T i).2.1 ∨ Q (T i).2.2) ∧ (Q (T i).2.2 ∨ Q (T i).1) := by
      intro i; dsimp only [Q]; split_ifs with h1
      · exact hEdge_hits_T (E.get ⟨1, h1⟩) (hER _ (List.get_mem _ _)) (fun v hv =>
          ⟨hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨1, h1⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv),
           hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨1, h1⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv)⟩) i
      · exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩
    obtain ⟨u, hu, huconn, ⟨iP, hiP⟩, ⟨iQ, hiQ⟩⟩ :=
      triangle_connected_transversal sym loop R hRsym hRconf hTpos T hTtri hTnd hTdisj P Q hPT hQT
    have hLT := triRest_list_spec (m := m) hRm hRsym T hTtri hTnd hTdisj u hu
    set LT := (List.finRange Tlist.length).map (fun i => triRest (T i) (u i))
    apply hminor
    refine hasKMinor_of_set_and_list_edges sym loop R hRm hRconf (Set.range u)
      ⟨u ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩ huconn (E ++ LT) (by simp [hLT.1]; omega) ?_ ?_ ?_ ?_
    · intro e he; rcases List.mem_append.mp he with h | h; exact hER e h; exact hLT.2.1 e h
    · rw [List.flatMap_append, List.nodup_append]
      refine ⟨hEnd, hLT.2.2.1, fun a ha b hb => ?_⟩
      obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hb
      exact hECdisj a ha b (hTsub b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩))
    · intro e he
      rcases List.mem_append.mp he with heE | heT
      · constructor <;> rintro ⟨i, hi⟩
        · exact hECdisj e.1 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (u i)
            (hTsub _ (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i _).mp (hu i)⟩)) hi.symm
        · exact hECdisj e.2 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (u i)
            (hTsub _ (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i _).mp (hu i)⟩)) hi.symm
      · exact hLT.2.2.2.2.1 e heT
    · intro e he
      rcases List.mem_append.mp he with heE | heT
      · rcases List.mem_iff_get.mp heE with ⟨⟨idx, hidx⟩, rfl⟩
        have hidx2 : idx < 2 := by omega
        interval_cases idx
        · exact ⟨u iP, ⟨iP, rfl⟩, by simpa [P, hidx] using hiP⟩
        · exact ⟨u iQ, ⟨iQ, rfl⟩, by simpa [Q, hidx] using hiQ⟩
      · exact hLT.2.2.2.2.2 e heT
  | [c] =>
    -- Case 2 / 3 / 5: One big odd cycle c (length 5 or 7)!
    have hc_info := hBcyc c (by rw [hB]; exact List.mem_cons_self ..)
    rw [hB] at hBexcess hsum_div hsum_len hTBdisj hBsub
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil] at hBexcess hsum_div hsum_len hTBdisj hBsub
    rcases hc_info.1.2.1 with ⟨rc, hrc⟩
    have hc57 : c.length = 5 ∨ c.length = 7 := by omega
    rcases hc57 with hc5 | hc7
    · -- C_5 + Tlist triangles + E.length ≤ 1 edges!
      have hE1 : E.length ≤ 1 := by omega
      obtain ⟨f, hfinj, hfR, hfmem, _⟩ := odd_cycle_fin hc_info.1 hc5
      have hfcT : ∀ (j : Fin 5) (i : Fin Tlist.length) (x : Fin n), TriMem (T i) x → f j ≠ x := by
        intro j i x hx hEq
        exact hTBdisj x (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i x).mp hx⟩) (f j) (hfmem j) hEq.symm
      let P : Fin n → Prop := fun x =>
        if h : 0 < E.length then 0 < m x (E.get ⟨0, h⟩).1 ∨ 0 < m x (E.get ⟨0, h⟩).2 else True
      have hPc : ∀ j : Fin 5, P (f j) ∨ P (f (j + 1)) := by
        intro j; dsimp only [P]; split_ifs with h0
        · let e0 := E.get ⟨0, h0⟩
          obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (f j) (f (j + 1)) e0.1 e0.2 (hfR j) (hER _ (List.get_mem _ _))
          have hne : x ≠ y := by
            have hxC : x ∈ C.flatten := hBsub x (by rcases hx with rfl | rfl; exact hfmem j; exact hfmem (j + 1))
            rcases hy with rfl | rfl
            · exact (hECdisj _ (List.mem_flatMap.mpr ⟨e0, List.get_mem _ _, by simp⟩) x hxC).symm
            · exact (hECdisj _ (List.mem_flatMap.mpr ⟨e0, List.get_mem _ _, by simp⟩) x hxC).symm
          have hmxy := hxy.resolve_left hne
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact Or.inl (Or.inl hmxy)
          · exact Or.inl (Or.inr hmxy)
          · exact Or.inr (Or.inl hmxy)
          · exact Or.inr (Or.inr hmxy)
        · exact Or.inl trivial
      have hPT : ∀ i, (P (T i).1 ∨ P (T i).2.1) ∧ (P (T i).2.1 ∨ P (T i).2.2) ∧ (P (T i).2.2 ∨ P (T i).1) := by
        intro i; dsimp only [P]; split_ifs with h0
        · exact hEdge_hits_T (E.get ⟨0, h0⟩) (hER _ (List.get_mem _ _)) (fun v hv =>
            ⟨hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨0, h0⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv),
             hECdisj _ (List.mem_flatMap.mpr ⟨E.get ⟨0, h0⟩, List.get_mem _ _, by simp⟩) v (hTsub v hv)⟩) i
        · exact ⟨Or.inl trivial, Or.inl trivial, Or.inl trivial⟩
      obtain ⟨j0, u, hu, huconn, hPu⟩ :=
        c5_transversal sym loop R hRsym hRconf f hfR T hTtri hTnd hTdisj hfcT P hPc hPT
      have hLT := triRest_list_spec (m := m) hRm hRsym T hTtri hTnd hTdisj u hu
      set LT := (List.finRange Tlist.length).map (fun i => triRest (T i) (u i))
      let Lc : List (Fin n × Fin n) := [(f (j0 + 1), f (j0 + 2)), (f (j0 + 3), f (j0 + 4))]
      have hLcnd : (Lc.flatMap (fun e => [e.1, e.2])).Nodup := by
        have hne_add : ∀ a b : Fin 5, a ≠ b → f (j0 + a) ≠ f (j0 + b) := fun a b hab h =>
          hab (add_left_cancel (hfinj h))
        simp only [Lc, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
          List.nodup_nil, and_true]
        exact ⟨⟨hne_add 1 2 (by decide), hne_add 1 3 (by decide), hne_add 1 4 (by decide)⟩,
               ⟨hne_add 2 3 (by decide), hne_add 2 4 (by decide)⟩, hne_add 3 4 (by decide)⟩
      have hLc_in_c : ∀ v ∈ Lc.flatMap (fun e => [e.1, e.2]), v ∈ c := by
        intro v hv
        simp only [Lc, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> exact hfmem _
      apply hminor
      refine hasKMinor_of_set_and_list_edges sym loop R hRm hRconf (insert (f j0) (Set.range u))
        ⟨f j0, Set.mem_insert _ _⟩ huconn (E ++ (Lc ++ LT)) (by simp [Lc, hLT.1]; omega) ?_ ?_ ?_ ?_
      · intro e he
        rcases List.mem_append.mp he with heE | he2
        · exact hER e heE
        · rcases List.mem_append.mp he2 with hec | heT
          · simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl
            · simpa [add_assoc] using hfR (j0 + 1)
            · simpa [add_assoc] using hfR (j0 + 3)
          · exact hLT.2.1 e heT
      · rw [List.flatMap_append, List.flatMap_append, List.nodup_append]
        refine ⟨hEnd, List.nodup_append.mpr ⟨hLcnd, hLT.2.2.1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
        · obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hb
          exact (hTBdisj b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩) a (hLc_in_c a ha)).symm
        · rcases List.mem_append.mp hb with hbc | hbT
          · exact hECdisj a ha b (hBsub b (hLc_in_c b hbc))
          · obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hbT
            exact hECdisj a ha b (hTsub b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩))
      · intro e he
        rcases List.mem_append.mp he with heE | he2
        · constructor <;> rintro (hEq | ⟨i, hi⟩)
          · exact hECdisj e.1 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (f j0) (hBsub _ (hfmem j0)) hEq
          · exact hECdisj e.1 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (u i)
              (hTsub _ (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i _).mp (hu i)⟩)) hi.symm
          · exact hECdisj e.2 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (f j0) (hBsub _ (hfmem j0)) hEq
          · exact hECdisj e.2 (List.mem_flatMap.mpr ⟨e, heE, by simp⟩) (u i)
              (hTsub _ (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i _).mp (hu i)⟩)) hi.symm
        · rcases List.mem_append.mp he2 with hec | heT
          · have hne_add : ∀ a : Fin 5, a ≠ 0 → f (j0 + a) ≠ f j0 := fun a ha h =>
              ha (by have := hfinj h; simpa using this)
            simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl
            · exact ⟨fun h => h.elim (hne_add 1 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 1) i (u i) (hu i) hi.symm),
                     fun h => h.elim (hne_add 2 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 2) i (u i) (hu i) hi.symm)⟩
            · exact ⟨fun h => h.elim (hne_add 3 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 3) i (u i) (hu i) hi.symm),
                     fun h => h.elim (hne_add 4 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 4) i (u i) (hu i) hi.symm)⟩
          · have hdisj_u := hLT.2.2.2.2.1 e heT
            have h1T : ∃ i, TriMem (T i) e.1 := hLT.2.2.2.1 e.1 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
            have h2T : ∃ i, TriMem (T i) e.2 := hLT.2.2.2.1 e.2 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
            exact ⟨fun h => h.elim (fun hEq => by rcases h1T with ⟨i, hi⟩; exact hfcT j0 i e.1 hi hEq.symm) hdisj_u.1,
                   fun h => h.elim (fun hEq => by rcases h2T with ⟨i, hi⟩; exact hfcT j0 i e.2 hi hEq.symm) hdisj_u.2⟩
      · intro e he
        rcases List.mem_append.mp he with heE | he2
        · rcases List.mem_iff_get.mp heE with ⟨⟨idx, hidx⟩, rfl⟩
          have hidx0 : idx = 0 := by omega
          subst hidx0
          rcases hPu with h | ⟨i, h⟩
          · exact ⟨f j0, Set.mem_insert _ _, by simpa [P, hidx] using h⟩
          · exact ⟨u i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, by simpa [P, hidx] using h⟩
        · rcases List.mem_append.mp he2 with hec | heT
          · simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl
            · exact ⟨f j0, Set.mem_insert _ _, Or.inl (hRm _ _ (hfR j0))⟩
            · refine ⟨f j0, Set.mem_insert _ _, Or.inr ?_⟩
              rw [sym]
              have h5 : j0 + 4 + 1 = j0 := by fin_cases j0 <;> decide
              simpa [h5] using hRm _ _ (hfR (j0 + 4))
          · obtain ⟨x, hx, hhit⟩ := hLT.2.2.2.2.2 e heT
            exact ⟨x, Set.mem_insert_of_mem _ hx, hhit⟩
    · -- C_7 + Tlist triangles (E.length = 0)!
      have hE0 : E.length = 0 := by omega
      obtain ⟨f, hfinj, hfR, hfmem, _⟩ := odd_cycle_fin hc_info.1 hc7
      by_cases hT0 : Tlist.length = 0
      · have hk4 : k = 4 := by omega
        subst hk4
        exact hminor (c7_minor_k4 sym loop R hRm hRconf f hfinj hfR)
      · have hfcT : ∀ (j : Fin 7) (i : Fin Tlist.length) (x : Fin n), TriMem (T i) x → f j ≠ x := by
          intro j i x hx hEq
          exact hTBdisj x (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i x).mp hx⟩) (f j) (hfmem j) hEq.symm
        obtain ⟨j0, u, hu, huconn, ⟨xopp, hxopp_mem, hxopp⟩⟩ :=
          c7_triangles_transversal sym loop R hRsym hRconf f hfR (by omega) T hTtri hTnd hTdisj hfcT
        have hLT := triRest_list_spec (m := m) hRm hRsym T hTtri hTnd hTdisj u hu
        set LT := (List.finRange Tlist.length).map (fun i => triRest (T i) (u i))
        let Lc : List (Fin n × Fin n) :=
          [(f (j0 + 1), f (j0 + 2)), (f (j0 + 3), f (j0 + 4)), (f (j0 + 5), f (j0 + 6))]
        have hLcnd : (Lc.flatMap (fun e => [e.1, e.2])).Nodup := by
          have hne_add : ∀ a b : Fin 7, a ≠ b → f (j0 + a) ≠ f (j0 + b) := fun a b hab h =>
            hab (add_left_cancel (hfinj h))
          simp only [Lc, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨hne_add 1 2 (by decide), hne_add 1 3 (by decide), hne_add 1 4 (by decide),
                  hne_add 1 5 (by decide), hne_add 1 6 (by decide)⟩,
                 ⟨hne_add 2 3 (by decide), hne_add 2 4 (by decide), hne_add 2 5 (by decide),
                  hne_add 2 6 (by decide)⟩,
                 ⟨hne_add 3 4 (by decide), hne_add 3 5 (by decide), hne_add 3 6 (by decide)⟩,
                 ⟨hne_add 4 5 (by decide), hne_add 4 6 (by decide)⟩,
                 hne_add 5 6 (by decide)⟩
        have hLc_in_c : ∀ v ∈ Lc.flatMap (fun e => [e.1, e.2]), v ∈ c := by
          intro v hv
          simp only [Lc, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hfmem _
        apply hminor
        refine hasKMinor_of_set_and_list_edges sym loop R hRm hRconf (insert (f j0) (Set.range u))
          ⟨f j0, Set.mem_insert _ _⟩ huconn (Lc ++ LT) (by simp [Lc, hLT.1]; omega) ?_ ?_ ?_ ?_
        · intro e he
          rcases List.mem_append.mp he with hec | heT
          · simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl | rfl
            · simpa [add_assoc] using hfR (j0 + 1)
            · simpa [add_assoc] using hfR (j0 + 3)
            · simpa [add_assoc] using hfR (j0 + 5)
          · exact hLT.2.1 e heT
        · rw [List.flatMap_append, List.nodup_append]
          refine ⟨hLcnd, hLT.2.2.1, fun a ha b hb => ?_⟩
          obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hb
          exact (hTBdisj b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩) a (hLc_in_c a ha)).symm
        · intro e he
          rcases List.mem_append.mp he with hec | heT
          · have hne_add : ∀ a : Fin 7, a ≠ 0 → f (j0 + a) ≠ f j0 := fun a ha h =>
              ha (by have := hfinj h; simpa using this)
            simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl | rfl
            · exact ⟨fun h => h.elim (hne_add 1 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 1) i (u i) (hu i) hi.symm),
                     fun h => h.elim (hne_add 2 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 2) i (u i) (hu i) hi.symm)⟩
            · exact ⟨fun h => h.elim (hne_add 3 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 3) i (u i) (hu i) hi.symm),
                     fun h => h.elim (hne_add 4 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 4) i (u i) (hu i) hi.symm)⟩
            · exact ⟨fun h => h.elim (hne_add 5 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 5) i (u i) (hu i) hi.symm),
                     fun h => h.elim (hne_add 6 (by decide)) (fun ⟨i, hi⟩ => hfcT (j0 + 6) i (u i) (hu i) hi.symm)⟩
          · have hdisj_u := hLT.2.2.2.2.1 e heT
            have h1T : ∃ i, TriMem (T i) e.1 := hLT.2.2.2.1 e.1 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
            have h2T : ∃ i, TriMem (T i) e.2 := hLT.2.2.2.1 e.2 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
            exact ⟨fun h => h.elim (fun hEq => by rcases h1T with ⟨i, hi⟩; exact hfcT j0 i e.1 hi hEq.symm) hdisj_u.1,
                   fun h => h.elim (fun hEq => by rcases h2T with ⟨i, hi⟩; exact hfcT j0 i e.2 hi hEq.symm) hdisj_u.2⟩
        · intro e he
          rcases List.mem_append.mp he with hec | heT
          · simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at hec
            rcases hec with rfl | rfl | rfl
            · exact ⟨f j0, Set.mem_insert _ _, Or.inl (hRm _ _ (hfR j0))⟩
            · exact ⟨xopp, hxopp_mem, hxopp⟩
            · refine ⟨f j0, Set.mem_insert _ _, Or.inr ?_⟩
              rw [sym]
              have h7 : j0 + 6 + 1 = j0 := by fin_cases j0 <;> decide
              simpa [h7] using hRm _ _ (hfR (j0 + 6))
          · obtain ⟨x, hx, hhit⟩ := hLT.2.2.2.2.2 e heT
            exact ⟨x, Set.mem_insert_of_mem _ hx, hhit⟩
  | [c1, c2] =>
    -- Case 4: Two C_5's + Tlist triangles (E.length = 0)!
    have hc1_info := hBcyc c1 (by rw [hB]; exact List.mem_cons_self ..)
    have hc2_info := hBcyc c2 (by rw [hB]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [hB] at hBexcess hsum_div hsum_len hTBdisj hBflat
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.flatten_cons, List.flatten_nil, List.append_nil] at hBexcess hsum_div hsum_len hTBdisj hBflat
    rcases hc1_info.1.2.1 with ⟨r1, hr1⟩
    rcases hc2_info.1.2.1 with ⟨r2, hr2⟩
    have hc1_5 : c1.length = 5 := by omega
    have hc2_5 : c2.length = 5 := by omega
    have hE0 : E.length = 0 := by omega
    obtain ⟨f1, hf1inj, hf1R, hf1mem, _⟩ := odd_cycle_fin hc1_info.1 hc1_5
    obtain ⟨f2, hf2inj, hf2R, hf2mem, _⟩ := odd_cycle_fin hc2_info.1 hc2_5
    have hc12_disj : ∀ a ∈ c1, ∀ b ∈ c2, a ≠ b := (List.nodup_append.mp hBflat).2.2
    have hf1T : ∀ (j : Fin 5) (i : Fin Tlist.length) (x : Fin n), TriMem (T i) x → f1 j ≠ x := by
      intro j i x hx hEq
      exact hTBdisj x (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i x).mp hx⟩)
        (f1 j) (List.mem_append_left _ (hf1mem j)) hEq.symm
    have hf2T : ∀ (j : Fin 5) (i : Fin Tlist.length) (x : Fin n), TriMem (T i) x → f2 j ≠ x := by
      intro j i x hx hEq
      exact hTBdisj x (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i x).mp hx⟩)
        (f2 j) (List.mem_append_right _ (hf2mem j)) hEq.symm
    let P : Fin n → Prop := fun x => ∃ l : Fin 5, 0 < m x (f1 l)
    have hPc2 : ∀ j : Fin 5, P (f2 j) ∨ P (f2 (j + 1)) := by
      intro j
      obtain ⟨x, hx, y, hy, hxy⟩ := hRconf (f2 j) (f2 (j + 1)) (f1 0) (f1 1) (hf2R j) (hf1R 0)
      have hne : x ≠ y := by
        have hx2 : x ∈ c2 := by rcases hx with rfl | rfl; exact hf2mem j; exact hf2mem (j + 1)
        have hy1 : y ∈ c1 := by rcases hy with rfl | rfl; exact hf1mem 0; exact hf1mem 1
        exact (hc12_disj y hy1 x hx2).symm
      have hmxy := hxy.resolve_left hne
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl ⟨0, hmxy⟩
      · exact Or.inl ⟨1, hmxy⟩
      · exact Or.inr ⟨0, hmxy⟩
      · exact Or.inr ⟨1, hmxy⟩
    have hPT : ∀ i, (P (T i).1 ∨ P (T i).2.1) ∧ (P (T i).2.1 ∨ P (T i).2.2) ∧ (P (T i).2.2 ∨ P (T i).1) := by
      intro i
      have h1 := hEdge_hits_T (f1 0, f1 1) (hf1R 0) (fun v hv =>
        ⟨fun h => hTBdisj v hv (f1 0) (List.mem_append_left _ (hf1mem 0)) h.symm,
         fun h => hTBdisj v hv (f1 1) (List.mem_append_left _ (hf1mem 1)) h.symm⟩) i
      have hconv : ∀ v, (0 < m v (f1 0) ∨ 0 < m v (f1 1)) → P v := fun v hv =>
        hv.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
      exact ⟨h1.1.imp (hconv _) (hconv _), h1.2.1.imp (hconv _) (hconv _), h1.2.2.imp (hconv _) (hconv _)⟩
    obtain ⟨j2, u, hu, huconn, hPu⟩ :=
      c5_transversal sym loop R hRsym hRconf f2 hf2R T hTtri hTnd hTdisj hf2T P hPc2 hPT
    have hex_hit : ∃ x ∈ insert (f2 j2) (Set.range u), ∃ j1 : Fin 5, 0 < m x (f1 j1) := by
      rcases hPu with ⟨j1, h⟩ | ⟨i, j1, h⟩
      · exact ⟨f2 j2, Set.mem_insert _ _, j1, h⟩
      · exact ⟨u i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, j1, h⟩
    obtain ⟨xhit, hxhit_mem, j1, hxhit⟩ := hex_hit
    let X : Set (Fin n) := insert (f1 j1) (insert (f2 j2) (Set.range u))
    have hXconn : ((adjG m).induce X).Connected := connected_insert sym loop huconn hxhit_mem hxhit
    have hLT := triRest_list_spec (m := m) hRm hRsym T hTtri hTnd hTdisj u hu
    set LT := (List.finRange Tlist.length).map (fun i => triRest (T i) (u i))
    let L1 : List (Fin n × Fin n) := [(f1 (j1 + 1), f1 (j1 + 2)), (f1 (j1 + 3), f1 (j1 + 4))]
    let L2 : List (Fin n × Fin n) := [(f2 (j2 + 1), f2 (j2 + 2)), (f2 (j2 + 3), f2 (j2 + 4))]
    have hL1nd : (L1.flatMap (fun e => [e.1, e.2])).Nodup := by
      have hne_add : ∀ a b : Fin 5, a ≠ b → f1 (j1 + a) ≠ f1 (j1 + b) := fun a b hab h =>
        hab (add_left_cancel (hf1inj h))
      simp only [L1, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨hne_add 1 2 (by decide), hne_add 1 3 (by decide), hne_add 1 4 (by decide)⟩,
             ⟨hne_add 2 3 (by decide), hne_add 2 4 (by decide)⟩, hne_add 3 4 (by decide)⟩
    have hL2nd : (L2.flatMap (fun e => [e.1, e.2])).Nodup := by
      have hne_add : ∀ a b : Fin 5, a ≠ b → f2 (j2 + a) ≠ f2 (j2 + b) := fun a b hab h =>
        hab (add_left_cancel (hf2inj h))
      simp only [L2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨hne_add 1 2 (by decide), hne_add 1 3 (by decide), hne_add 1 4 (by decide)⟩,
             ⟨hne_add 2 3 (by decide), hne_add 2 4 (by decide)⟩, hne_add 3 4 (by decide)⟩
    have hL1_in : ∀ v ∈ L1.flatMap (fun e => [e.1, e.2]), v ∈ c1 := fun v hv => by
      simp only [L1, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact hf1mem _
    have hL2_in : ∀ v ∈ L2.flatMap (fun e => [e.1, e.2]), v ∈ c2 := fun v hv => by
      simp only [L2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact hf2mem _
    have hk_eq4 : k = (L1 ++ (L2 ++ LT)).length + 1 := by
      have h1 : (L1 ++ (L2 ++ LT)).length = 2 + (2 + Tlist.length) := by simp [L1, L2, hLT.1]; ring
      have h2 : c1.length / 2 = 2 := by rw [hc1_5]
      have h3 : c2.length / 2 = 2 := by rw [hc2_5]
      have h4 : (C.map (fun c => c.length / 2)).sum = Tlist.length + (2 + 2) := by
        rw [← hsum_div, hTdiv, h2, h3]
      have h5 : k - 1 = Tlist.length + 4 := by
        have hs' : E.length + (C.map (fun c => c.length / 2)).sum = k - 1 := hs_eq
        rw [hE0, h4] at hs'
        linarith
      rw [h1]
      exact (Nat.sub_eq_iff_eq_add (by omega : 1 ≤ k)).mp h5 |>.trans (by ring)
    apply hminor
    refine hasKMinor_of_set_and_list_edges sym loop R hRm hRconf X
      ⟨f1 j1, Set.mem_insert _ _⟩ hXconn (L1 ++ (L2 ++ LT)) hk_eq4 ?_ ?_ ?_ ?_
    · intro e he
      rcases List.mem_append.mp he with he1 | he23
      · simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl; simpa [add_assoc] using hf1R (j1 + 1); simpa [add_assoc] using hf1R (j1 + 3)
      · rcases List.mem_append.mp he23 with he2 | heT
        · simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl; simpa [add_assoc] using hf2R (j2 + 1); simpa [add_assoc] using hf2R (j2 + 3)
        · exact hLT.2.1 e heT
    · rw [List.flatMap_append, List.flatMap_append, List.nodup_append]
      refine ⟨hL1nd, List.nodup_append.mpr ⟨hL2nd, hLT.2.2.1, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
      · obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hb
        exact (hTBdisj b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩) a (List.mem_append_right _ (hL2_in a ha))).symm
      · rcases List.mem_append.mp hb with hb2 | hbT
        · exact hc12_disj a (hL1_in a ha) b (hL2_in b hb2)
        · obtain ⟨i, hi⟩ := hLT.2.2.2.1 b hbT
          exact (hTBdisj b (List.mem_flatten.mpr ⟨Tlist.get i, List.get_mem _ _, (hTmem i b).mp hi⟩) a (List.mem_append_left _ (hL1_in a ha))).symm
    · intro e he
      rcases List.mem_append.mp he with he1 | he23
      · have hne_add : ∀ a : Fin 5, a ≠ 0 → f1 (j1 + a) ≠ f1 j1 := fun a ha h =>
          ha (by have := hf1inj h; simpa using this)
        simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl
        · exact ⟨fun h => h.elim (hne_add 1 (by decide)) (fun h' => h'.elim (hc12_disj _ (hf1mem _) _ (hf2mem _))
                   (fun ⟨i, hi⟩ => hf1T (j1 + 1) i (u i) (hu i) hi.symm)),
                 fun h => h.elim (hne_add 2 (by decide)) (fun h' => h'.elim (hc12_disj _ (hf1mem _) _ (hf2mem _))
                   (fun ⟨i, hi⟩ => hf1T (j1 + 2) i (u i) (hu i) hi.symm))⟩
        · exact ⟨fun h => h.elim (hne_add 3 (by decide)) (fun h' => h'.elim (hc12_disj _ (hf1mem _) _ (hf2mem _))
                   (fun ⟨i, hi⟩ => hf1T (j1 + 3) i (u i) (hu i) hi.symm)),
                 fun h => h.elim (hne_add 4 (by decide)) (fun h' => h'.elim (hc12_disj _ (hf1mem _) _ (hf2mem _))
                   (fun ⟨i, hi⟩ => hf1T (j1 + 4) i (u i) (hu i) hi.symm))⟩
      · rcases List.mem_append.mp he23 with he2 | heT
        · have hne_add : ∀ a : Fin 5, a ≠ 0 → f2 (j2 + a) ≠ f2 j2 := fun a ha h =>
            ha (by have := hf2inj h; simpa using this)
          simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl
          · exact ⟨fun h => h.elim (fun hEq => hc12_disj _ (hf1mem _) _ (hf2mem _) hEq.symm)
                     (fun h' => h'.elim (hne_add 1 (by decide)) (fun ⟨i, hi⟩ => hf2T (j2 + 1) i (u i) (hu i) hi.symm)),
                   fun h => h.elim (fun hEq => hc12_disj _ (hf1mem _) _ (hf2mem _) hEq.symm)
                     (fun h' => h'.elim (hne_add 2 (by decide)) (fun ⟨i, hi⟩ => hf2T (j2 + 2) i (u i) (hu i) hi.symm))⟩
          · exact ⟨fun h => h.elim (fun hEq => hc12_disj _ (hf1mem _) _ (hf2mem _) hEq.symm)
                     (fun h' => h'.elim (hne_add 3 (by decide)) (fun ⟨i, hi⟩ => hf2T (j2 + 3) i (u i) (hu i) hi.symm)),
                   fun h => h.elim (fun hEq => hc12_disj _ (hf1mem _) _ (hf2mem _) hEq.symm)
                     (fun h' => h'.elim (hne_add 4 (by decide)) (fun ⟨i, hi⟩ => hf2T (j2 + 4) i (u i) (hu i) hi.symm))⟩
        · have hdisj_u := hLT.2.2.2.2.1 e heT
          have h1T : ∃ i, TriMem (T i) e.1 := hLT.2.2.2.1 e.1 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
          have h2T : ∃ i, TriMem (T i) e.2 := hLT.2.2.2.1 e.2 (List.mem_flatMap.mpr ⟨e, heT, by simp⟩)
          exact ⟨fun h => h.elim (fun hEq => by rcases h1T with ⟨i, hi⟩; exact hf1T j1 i e.1 hi hEq.symm)
                   (fun h' => h'.elim (fun hEq => by rcases h1T with ⟨i, hi⟩; exact hf2T j2 i e.1 hi hEq.symm) hdisj_u.1),
                 fun h => h.elim (fun hEq => by rcases h2T with ⟨i, hi⟩; exact hf1T j1 i e.2 hi hEq.symm)
                   (fun h' => h'.elim (fun hEq => by rcases h2T with ⟨i, hi⟩; exact hf2T j2 i e.2 hi hEq.symm) hdisj_u.2)⟩
    · intro e he
      rcases List.mem_append.mp he with he1 | he23
      · simp only [L1, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl
        · exact ⟨f1 j1, Set.mem_insert _ _, Or.inl (hRm _ _ (hf1R j1))⟩
        · refine ⟨f1 j1, Set.mem_insert _ _, Or.inr ?_⟩
          rw [sym]; have h5 : j1 + 4 + 1 = j1 := by fin_cases j1 <;> decide
          simpa [h5] using hRm _ _ (hf1R (j1 + 4))
      · rcases List.mem_append.mp he23 with he2 | heT
        · simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl
          · exact ⟨f2 j2, Set.mem_insert_of_mem _ (Set.mem_insert _ _), Or.inl (hRm _ _ (hf2R j2))⟩
          · refine ⟨f2 j2, Set.mem_insert_of_mem _ (Set.mem_insert _ _), Or.inr ?_⟩
            rw [sym]; have h5 : j2 + 4 + 1 = j2 := by fin_cases j2 <;> decide
            simpa [h5] using hRm _ _ (hf2R (j2 + 4))
        · obtain ⟨x, hx, hhit⟩ := hLT.2.2.2.2.2 e heT
          exact ⟨x, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx), hhit⟩
  | c1 :: c2 :: c3 :: cs =>
    -- Impossible: Blist.length ≥ 3 gives 2 * Blist.length ≤ sum ≤ Blist.length + 2
    have hge := hBsum_ge Blist (fun c hc => (hBcyc c hc).2)
    rw [hB] at hge hBexcess
    simp only [List.length_cons] at hge hBexcess
    omega

end MainTheorem

end OMA.P_arxiv_1905_06031_R1_H1

theorem OMA.solution : OMA.R_arxiv_1905_06031_R1.H1 := by
  classical
  intro k hk n m sym loop hminor Δ hdeg S hclique
  let R : Fin n → Fin n → Prop := fun u v =>
    ∃ e ∈ S, (e.1.1.1 = u ∧ e.1.1.2 = v) ∨ (e.1.1.1 = v ∧ e.1.1.2 = u)
  have hRsym : ∀ u v, R u v → R v u := by
    rintro u v ⟨e, heS, h | h⟩
    · exact ⟨e, heS, Or.inr h⟩
    · exact ⟨e, heS, Or.inl h⟩
  have hRm : ∀ u v, R u v → 0 < m u v := by
    rintro u v ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.2
    · rw [sym]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.2
  have hRirr : ∀ u, ¬ R u u := fun u h => by
    have hm := hRm u u h
    rw [loop] at hm
    exact Nat.lt_irrefl 0 hm
  have hRconf : ∀ u1 v1 u2 v2, R u1 v1 → R u2 v2 →
      ∃ x ∈ ({u1, v1} : Set (Fin n)), ∃ y ∈ ({u2, v2} : Set (Fin n)), x = y ∨ 0 < m x y := by
    rintro u1 v1 u2 v2 ⟨e1, he1, h1⟩ ⟨e2, he2, h2⟩
    have hset1 : ({e1.1.1.1, e1.1.1.2} : Set (Fin n)) = {u1, v1} := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
    have hset2 : ({e2.1.1.1, e2.1.1.2} : Set (Fin n)) = {u2, v2} := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
    by_cases heq : e1 = e2
    · subst heq
      have h12 : ({u1, v1} : Set (Fin n)) = {u2, v2} := hset1.symm.trans hset2
      exact ⟨u1, Set.mem_insert _ _, u1, h12 ▸ Set.mem_insert _ _, Or.inl rfl⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hclique e1 he1 e2 he2 heq
      exact ⟨x, hset1 ▸ hx, y, hset2 ▸ hy, hxy⟩
  obtain ⟨CL, CR, M, hcov, hMR, hMmatch, hMcard⟩ :=
    OMA.P_arxiv_1905_06031_R1_H1.konig_bipartite R
  have hbound1 : 2 * S.card ≤ (CL.card + CR.card) * Δ := by
    refine OMA.P_arxiv_1905_06031_R1_H1.double_cover_bound sym Δ hdeg S CL CR ?_
    intro e heS
    exact ⟨hcov e.1.1.1 e.1.1.2 ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩,
           hcov e.1.1.2 e.1.1.1 ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩⟩
  obtain ⟨E, C, htm, hMle⟩ :=
    OMA.P_arxiv_1905_06031_R1_H1.matching_to_two_matching hRirr M hMR hMmatch
  have hbound2 : 2 * E.length + (C.map List.length).sum ≤ 3 * (k - 2) :=
    OMA.P_arxiv_1905_06031_R1_H1.two_matching_bound sym loop R hRm hRsym hRconf hk hminor E C htm
  calc 2 * S.card
      ≤ (CL.card + CR.card) * Δ := hbound1
    _ = M.card * Δ := by rw [hMcard]
    _ ≤ (2 * E.length + (C.map List.length).sum) * Δ := Nat.mul_le_mul_right Δ hMle
    _ ≤ (3 * (k - 2)) * Δ := Nat.mul_le_mul_right Δ hbound2
