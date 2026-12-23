import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1

open Finset
open scoped BigOperators Classical

namespace BKCross
noncomputable section

variable {V : Type*} [DecidableEq V]

private def nbr (r : V → V → Prop) (S : Finset V) (v : V) : Finset V :=
  S.filter (r v)

omit [DecidableEq V] in
private lemma mem_nbr {r : V → V → Prop} {S : Finset V} {v w : V} :
    w ∈ nbr r S v ↔ w ∈ S ∧ r v w := mem_filter

/-- KY 2014, Lemma 10. All arcs within the second part come in opposite pairs. -/
private theorem exists_kernel (D : V → V → Prop) (A : Finset V)
    (loopless : ∀ v, ¬ D v v)
    (indep : ∀ a ∈ A, ∀ b ∈ A, ¬ D a b)
    (symm : ∀ a ∉ A, ∀ b ∉ A, D a b → D b a)
    (S : Finset V) :
    ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, ¬ D a b) ∧
      ∀ v ∈ S, v ∉ K → ∃ w ∈ K, D v w := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∀ b ∈ S, b ∉ A → ∃ a ∈ S ∩ A, D b a
    · refine ⟨S ∩ A, inter_subset_left, ?_, ?_⟩
      · exact fun a ha b hb => indep a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
      · exact fun b hb hK => h b hb (fun hA => hK (mem_inter.mpr ⟨hb, hA⟩))
    push Not at h
    obtain ⟨b, hb, hbA, hba⟩ := h
    let T := S.filter (fun x => x ≠ b ∧ ¬ D x b)
    have hTS : T ⊆ S := filter_subset _ _
    have hT : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hTS, fun e => by
      have : b ∈ T := e.symm ▸ hb
      simp [T] at this⟩
    obtain ⟨K, hKT, hKi, hKa⟩ := ih T hT
    refine ⟨insert b K, ?_, ?_, ?_⟩
    · exact insert_subset hb (hKT.trans hTS)
    · have hk (x) (hx : x ∈ K) := (mem_filter.mp (hKT hx)).2
      intro x hx y hy
      rcases mem_insert.mp hx with ex | hx
      · rw [ex]
        rcases mem_insert.mp hy with ey | hy
        · rw [ey]
          exact loopless b
        · intro e
          by_cases hyA : y ∈ A
          · exact hba y (mem_inter.mpr ⟨hTS (hKT hy), hyA⟩) e
          · exact (hk y hy).2 (symm b hbA y hyA e)
      · rcases mem_insert.mp hy with ey | hy
        · rw [ey]
          exact (hk x hx).2
        · exact hKi x hx y hy
    · intro x hx hxK
      have hxb : x ≠ b := fun e => hxK (mem_insert.mpr (Or.inl e))
      by_cases e : D x b
      · exact ⟨b, mem_insert_self _ _, e⟩
      · obtain ⟨y, hy, hxy⟩ := hKa x (mem_filter.mpr ⟨hx, hxb, e⟩)
          (fun hx' => hxK (mem_insert_of_mem hx'))
        exact ⟨y, mem_insert_of_mem hy, hxy⟩

/-- KY 2014, Lemma 9. A color is assigned to a kernel of its eligible vertices. -/
private theorem list_color {C : Type*} [DecidableEq C] (D : V → V → Prop)
    (kernel : ∀ S : Finset V, ∃ K ⊆ S, (∀ a ∈ K, ∀ b ∈ K, ¬ D a b) ∧
      ∀ v ∈ S, v ∉ K → ∃ w ∈ K, D v w)
    (defaultColor : C) (S : Finset V) (L : V → Finset C)
    (hL : ∀ v ∈ S, (nbr D S v).card < (L v).card) :
    ∃ f : V → C, (∀ v ∈ S, f v ∈ L v) ∧
      ∀ a ∈ S, ∀ b ∈ S, D a b → f a ≠ f b := by
  induction S using Finset.strongInduction generalizing L with
  | H S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv⟩ := hS
      obtain ⟨c, hc⟩ := card_pos.mp (Nat.zero_lt_of_lt (hL v hv))
      let U := S.filter (fun x => c ∈ L x)
      obtain ⟨K, hKU, hKi, hKa⟩ := kernel U
      have hKS : K ⊆ S := hKU.trans (filter_subset _ _)
      have hK : K.Nonempty := by
        by_cases hvK : v ∈ K
        · exact ⟨v, hvK⟩
        · obtain ⟨w, hw, _⟩ := hKa v (mem_filter.mpr ⟨hv, hc⟩) hvK
          exact ⟨w, hw⟩
      let T := S \ K
      have hT : T ⊂ S := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨w, hw⟩ := hK
        intro e
        have : w ∈ T := e.symm ▸ hKS hw
        exact (mem_sdiff.mp this).2 hw
      have hL' (x) (hx : x ∈ T) : (nbr D T x).card < ((L x).erase c).card := by
        have hxS := (mem_sdiff.mp hx).1
        have hm : nbr D T x ⊆ nbr D S x := fun y hy =>
          mem_nbr.mpr ⟨(mem_sdiff.mp (mem_nbr.mp hy).1).1, (mem_nbr.mp hy).2⟩
        by_cases hxc : c ∈ L x
        · obtain ⟨w, hw, hxw⟩ := hKa x (mem_filter.mpr ⟨hxS, hxc⟩) (mem_sdiff.mp hx).2
          have hn : nbr D T x ⊂ nbr D S x :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hm, fun e => by
              have hw' : w ∈ nbr D T x := e.symm ▸ mem_nbr.mpr ⟨hKS hw, hxw⟩
              exact (mem_sdiff.mp (mem_nbr.mp hw').1).2 hw⟩
          have hlt := card_lt_card hn
          have hh := hL x hxS
          rw [card_erase_of_mem hxc]
          omega
        · rw [erase_eq_of_notMem hxc]
          exact (card_le_card hm).trans_lt (hL x hxS)
      obtain ⟨f, hfL, hfd⟩ := ih T hT (fun x => (L x).erase c) hL'
      refine ⟨fun x => if x ∈ K then c else f x, ?_, ?_⟩
      · intro x hx
        by_cases hxK : x ∈ K
        · simpa [hxK] using (mem_filter.mp (hKU hxK)).2
        · simpa [hxK] using mem_of_mem_erase (hfL x (mem_sdiff.mpr ⟨hx, hxK⟩))
      · intro a ha b hb hab
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · exact (hKi a haK b hbK hab).elim
        · simpa [haK, hbK, eq_comm] using
            (mem_erase.mp (hfL b (mem_sdiff.mpr ⟨hb, hbK⟩))).1
        · simpa [haK, hbK] using
            (mem_erase.mp (hfL a (mem_sdiff.mpr ⟨ha, haK⟩))).1
        · simpa [haK, hbK] using
            hfd a (mem_sdiff.mpr ⟨ha, haK⟩) b (mem_sdiff.mpr ⟨hb, hbK⟩) hab
    · refine ⟨fun _ => defaultColor, ?_, ?_⟩
      · exact fun v hv => (hS ⟨v, hv⟩).elim
      · exact fun a ha => (hS ⟨a, ha⟩).elim

omit [DecidableEq V] in
private theorem sum_nbr_comm (r : V → V → Prop) (A B : Finset V) :
    ∑ a ∈ A, (nbr r B a).card = ∑ b ∈ B, (nbr (fun b a => r a b) A b).card := by
  simp only [nbr, card_filter]
  exact sum_comm


/-- Hall's theorem with one slot for each permitted use of a vertex of B. -/
private theorem choose_slots (G : SimpleGraph V) (A B : Finset V)
    (hA : ∀ a ∈ A, 2 ≤ (nbr G.Adj B a).card)
    (hB : ∀ b ∈ B, 4 ≤ (nbr G.Adj A b).card) :
    ∃ f : V → (Σ _ : V, ℕ), Set.InjOn f (↑A : Set V) ∧
      ∀ a ∈ A, (f a).1 ∈ B ∧ G.Adj a (f a).1 ∧
        (f a).2 < (nbr G.Adj A (f a).1).card - 2 := by
  let cap (b : V) := (nbr G.Adj A b).card - 2
  let slots (T : Finset V) := T.sigma (fun b => range (cap b))
  let choices (a : ↥A) := (slots B).filter (fun p => G.Adj a.val p.1)
  have hall (s : Finset ↥A) : s.card ≤ (s.biUnion choices).card := by
    let X := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let N := B.filter (fun b => ∃ a ∈ X, G.Adj a b)
    have hX : X.card = s.card := card_map _
    have hXA : X ⊆ A := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := mem_map.mp ha
      exact x.property
    have hXN (a) (ha : a ∈ X) : nbr G.Adj B a = nbr G.Adj N a := by
      ext b
      simp only [mem_nbr, N, mem_filter]
      exact ⟨fun h => ⟨⟨h.1, a, ha, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    have hchoices : slots N = s.biUnion choices := by
      ext p
      simp only [slots, choices, N, X, mem_sigma, mem_filter, mem_biUnion, mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hb, a, ⟨x, hx, rfl⟩, hab⟩, hi⟩
        exact ⟨x, hx, ⟨⟨hb, hi⟩, hab⟩⟩
      · rintro ⟨x, hx, ⟨hb, hi⟩, hab⟩
        exact ⟨⟨hb, x.val, ⟨x, hx, rfl⟩, hab⟩, hi⟩
    rw [← hchoices, ← hX, show (slots N).card = ∑ b ∈ N, cap b by simp [slots, card_sigma]]
    suffices 2 * X.card ≤ 2 * (∑ b ∈ N, cap b) by omega
    calc
      2 * X.card = ∑ _a ∈ X, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ a ∈ X, (nbr G.Adj N a).card :=
        sum_le_sum fun a ha => hXN a ha ▸ hA a (hXA ha)
      _ = ∑ b ∈ N, (nbr G.Adj X b).card := by
        rw [sum_nbr_comm]
        exact sum_congr rfl fun b _ => by
          congr 1
          ext a
          simp only [mem_nbr]
          exact and_congr_right fun _ => G.adj_comm a b
      _ ≤ ∑ b ∈ N, 2 * cap b := by
        apply sum_le_sum
        intro b hb
        have h := hB b (mem_filter.mp hb).1
        have hle : (nbr G.Adj X b).card ≤ (nbr G.Adj A b).card :=
          card_le_card fun a ha => mem_nbr.mpr ⟨hXA (mem_nbr.mp ha).1, (mem_nbr.mp ha).2⟩
        dsimp [cap]
        omega
      _ = 2 * (∑ b ∈ N, cap b) := (mul_sum ..).symm
  obtain ⟨g, hg, hgm⟩ := (all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  let f (a : V) : Σ _ : V, ℕ := if ha : a ∈ A then g ⟨a, ha⟩ else ⟨a, 0⟩
  refine ⟨f, ?_, ?_⟩
  · intro a ha b hb e
    change a ∈ A at ha
    change b ∈ A at hb
    simp only [f, dif_pos ha, dif_pos hb] at e
    exact congrArg Subtype.val (hg e)
  · intro a ha
    have h := hgm ⟨a, ha⟩
    simp only [choices, slots, mem_filter, mem_sigma, mem_range] at h
    simpa only [f, dif_pos ha] using And.intro h.1.1 (And.intro h.2 h.1.2)

private theorem orient (G : SimpleGraph V) (A B : Finset V)
    (disj : Disjoint A B) (indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hA : ∀ a ∈ A, 2 ≤ (nbr G.Adj B a).card)
    (hB : ∀ b ∈ B, 4 ≤ (nbr G.Adj A b).card) :
    ∃ D : V → V → Prop,
      (∀ a b, D a b → G.Adj a b) ∧
      (∀ a b, G.Adj a b → D a b ∨ D b a) ∧
      (∀ a ∉ A, ∀ b ∉ A, D a b → D b a) ∧
      (∀ a ∈ A, (nbr D (A ∪ B) a).card + 1 ≤ (nbr G.Adj (A ∪ B) a).card) ∧
      (∀ b ∈ B, (nbr D (A ∪ B) b).card + 2 ≤ (nbr G.Adj (A ∪ B) b).card) := by
  obtain ⟨f, hf, hfm⟩ := choose_slots G A B hA hB
  let D (a b : V) := G.Adj a b ∧
    (if a ∈ A then (f a).1 ≠ b else if b ∈ A then (f b).1 = a else True)
  refine ⟨D, fun a b h => h.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exact (indep a ha b hb hab).elim
    · by_cases e : (f a).1 = b
      · exact Or.inr ⟨hab.symm, by simp [hb, ha, e]⟩
      · exact Or.inl ⟨hab, by simp [ha, e]⟩
    · by_cases e : (f b).1 = a
      · exact Or.inl ⟨hab, by simp [ha, hb, e]⟩
      · exact Or.inr ⟨hab.symm, by simp [hb, e]⟩
    · exact Or.inl ⟨hab, by simp [ha, hb]⟩
  · exact fun a ha b hb e => ⟨e.1.symm, by simp [ha, hb]⟩
  · intro a ha
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun b hb => mem_nbr.mpr ⟨(mem_nbr.mp hb).1, (mem_nbr.mp hb).2.1⟩, ?_⟩
    obtain ⟨hb, hab, _⟩ := hfm a ha
    intro eq
    have hm : (f a).1 ∈ nbr D (A ∪ B) a :=
      eq.symm ▸ mem_nbr.mpr ⟨mem_union_right _ hb, hab⟩
    simpa [D, ha] using (mem_nbr.mp hm).2
  · intro b hb
    have hbA : b ∉ A := fun ha => Finset.disjoint_left.mp disj ha hb
    let P := (nbr G.Adj A b).filter (fun a => (f a).1 = b)
    have hP : P.card ≤ (nbr G.Adj A b).card - 2 := by
      rw [← card_range ((nbr G.Adj A b).card - 2)]
      apply card_le_card_of_injOn (fun a : V => (f a).2)
      · intro a ha
        obtain ⟨ha, e⟩ := mem_filter.mp ha
        exact mem_range.mpr (e ▸ (hfm a (mem_nbr.mp ha).1).2.2)
      · intro a ha a' ha' he
        obtain ⟨ha, ea⟩ := mem_filter.mp ha
        obtain ⟨ha', ea'⟩ := mem_filter.mp ha'
        apply hf (mem_nbr.mp ha).1 (mem_nbr.mp ha').1
        exact Sigma.ext (ea.trans ea'.symm) (heq_of_eq he)
    let M := nbr G.Adj A b \ P
    have hMP : P ⊆ nbr G.Adj A b := filter_subset _ _
    have hM : 2 ≤ M.card := by
      change 2 ≤ (nbr G.Adj A b \ P).card
      have h := card_sdiff_add_card_eq_card hMP
      have hh := hB b hb
      omega
    have hbsub : M ⊆ nbr G.Adj (A ∪ B) b := fun a ha => by
      obtain ⟨ha, e⟩ := mem_nbr.mp (mem_sdiff.mp ha).1
      exact mem_nbr.mpr ⟨mem_union_left _ ha, e⟩
    have hD : nbr D (A ∪ B) b ⊆ nbr G.Adj (A ∪ B) b \ M := by
      intro a ha
      obtain ⟨hs, hadj, horient⟩ := mem_nbr.mp ha
      refine mem_sdiff.mpr ⟨mem_nbr.mpr ⟨hs, hadj⟩, ?_⟩
      intro hm
      obtain ⟨hm, hnp⟩ := mem_sdiff.mp hm
      have haA := (mem_nbr.mp hm).1
      exact hnp (mem_filter.mpr ⟨hm, by simpa [hbA, haA] using horient⟩)
    have hle := card_le_card hD
    have h := card_sdiff_add_card_eq_card hbsub
    omega

private theorem sparse_vertex [Fintype V] (G : SimpleGraph V)
    (hn : ¬ G.Colorable 4)
    (crit : ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (A B : Finset V) (disj : Disjoint A B)
    (indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (degA : ∀ a ∈ A, (nbr G.Adj univ a).card = 4)
    (degB : ∀ b ∈ B, (nbr G.Adj univ b).card = 5)
    (nonempty : (A ∪ B).Nonempty) :
    (∃ a ∈ A, (nbr G.Adj B a).card ≤ 1) ∨
      (∃ b ∈ B, (nbr G.Adj A b).card ≤ 3) := by
  by_contra! hh
  obtain ⟨D, hD, cover, both, doutA, doutB⟩ :=
    orient G A B disj indep (fun a ha => hh.1 a ha) (fun b hb => hh.2 b hb)
  let S := A ∪ B
  let T : G.Subgraph := (⊤ : G.Subgraph).induce {v | v ∉ S}
  have hT : T ≠ ⊤ := by
    obtain ⟨x, hx⟩ := nonempty
    intro he
    have hm : x ∈ T.verts := he.symm ▸ (show x ∈ (⊤ : G.Subgraph).verts by simp)
    exact hm hx
  obtain ⟨g⟩ := crit T hT
  let outside (v : V) : Fin 4 := if hv : v ∉ S then g ⟨v, hv⟩ else 0
  have outside_proper (a b : V) (ha : a ∉ S) (hb : b ∉ S) (e : G.Adj a b) :
      outside a ≠ outside b := by
    have hg : T.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := ⟨ha, hb, e⟩
    simpa only [outside, dif_pos ha, dif_pos hb] using g.valid hg
  let used (v : V) := (nbr G.Adj ((univ : Finset V) \ S) v).image outside
  let L (v : V) := (univ : Finset (Fin 4)) \ used v
  have hlower (v : V) : 4 + (nbr G.Adj S v).card ≤
      (L v).card + (nbr G.Adj univ v).card := by
    have hSsub : nbr G.Adj S v ⊆ nbr G.Adj univ v := fun a ha =>
      mem_nbr.mpr ⟨mem_univ a, (mem_nbr.mp ha).2⟩
    have hdiff : nbr G.Adj univ v \ nbr G.Adj S v =
        nbr G.Adj (univ \ S) v := by
      ext a
      simp only [mem_sdiff, mem_nbr, mem_univ, true_and]
      tauto
    have he := card_sdiff_add_card_eq_card hSsub
    rw [hdiff] at he
    have hused : (used v).card ≤ (nbr G.Adj (univ \ S) v).card := card_image_le
    have hL := card_sdiff_add_card_eq_card (subset_univ (used v))
    change (L v).card + (used v).card = _ at hL
    rw [card_univ, Fintype.card_fin] at hL
    omega
  have hL (v) (hv : v ∈ S) : (nbr D S v).card < (L v).card := by
    have h := hlower v
    rcases mem_union.mp hv with ha | hb
    · have hd := doutA v ha
      change (nbr D S v).card + 1 ≤ (nbr G.Adj S v).card at hd
      rw [degA v ha] at h
      omega
    · have hd := doutB v hb
      change (nbr D S v).card + 2 ≤ (nbr G.Adj S v).card at hd
      rw [degB v hb] at h
      omega
  obtain ⟨f, hfL, hf⟩ := list_color D
    (exists_kernel D A (fun v h => G.irrefl (hD v v h))
      (fun a ha b hb h => indep a ha b hb (hD a b h)) both) 0 S L hL
  have differs (a b : V) (ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) :
      f a ≠ outside b := by
    intro he
    apply (mem_sdiff.mp (hfL a ha)).2
    rw [he]
    exact mem_image.mpr ⟨b, mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_univ b, hb⟩, hab⟩, rfl⟩
  apply hn
  refine ⟨SimpleGraph.Coloring.mk (fun a => if a ∈ S then f a else outside a) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rcases cover a b hab with h | h
    · simpa [ha, hb] using hf a ha b hb h
    · simpa [ha, hb] using (hf b hb a ha h).symm
  · simpa [ha, hb] using differs a b ha hb hab
  · simpa [ha, hb] using (differs b a hb ha hab.symm).symm
  · simpa [ha, hb] using outside_proper a b ha hb hab

private theorem cut_bound [Fintype V] (G : SimpleGraph V)
    (hn : ¬ G.Colorable 4)
    (crit : ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (n : ℕ) (A B : Finset V) (size : A.card + B.card = n)
    (disj : Disjoint A B) (indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (degA : ∀ a ∈ A, (nbr G.Adj univ a).card = 4)
    (degB : ∀ b ∈ B, (nbr G.Adj univ b).card = 5) :
    ∑ a ∈ A, (nbr G.Adj B a).card ≤ A.card + 3 * B.card := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hempty : A ∪ B = ∅
    · have hA : A = ∅ := union_eq_empty.mp hempty |>.1
      simp [hA]
    have hne : (A ∪ B).Nonempty := nonempty_iff_ne_empty.mpr hempty
    rcases sparse_vertex G hn crit A B disj indep degA degB hne with
      ⟨a, ha, hsmall⟩ | ⟨b, hb, hsmall⟩
    · have hcard := card_erase_add_one ha
      have hlt : (A.erase a).card + B.card < n := by omega
      have hs : A.erase a ⊆ A := erase_subset _ _
      have hb := ih _ hlt (A.erase a) B rfl (disjoint_of_subset_left hs disj)
        (fun x hx y hy => indep x (hs hx) y (hs hy)) (fun x hx => degA x (hs hx)) degB
      have he := sum_erase_add A (fun a => (nbr G.Adj B a).card) ha
      omega
    · have hcard := card_erase_add_one hb
      have hlt : A.card + (B.erase b).card < n := by omega
      have hs : B.erase b ⊆ B := erase_subset _ _
      have hbound := ih _ hlt A (B.erase b) rfl (disjoint_of_subset_right hs disj)
        indep degA (fun x hx => degB x (hs hx))
      rw [sum_nbr_comm] at hbound ⊢
      have he := sum_erase_add B (fun b => (nbr (fun b a => G.Adj a b) A b).card) hb
      have eq : nbr (fun b a => G.Adj a b) A b = nbr G.Adj A b := by
        ext a
        simp only [mem_nbr, G.adj_comm a b]
      rw [eq] at he
      omega

omit [DecidableEq V] in
private theorem count_pairs [Fintype V] (G : SimpleGraph V) (A B : Set V) :
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard =
      ∑ a ∈ A.toFinset, (nbr G.Adj B.toFinset a).card := by
  rw [Set.ncard_eq_toFinset_card']
  have eq_filter :
      {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.toFinset =
        (A.toFinset ×ˢ B.toFinset).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp [and_assoc]
  rw [eq_filter, card_filter, sum_product]
  exact sum_congr rfl fun a _ => by rw [nbr, card_filter]

private theorem main [Fintype V] (G : SimpleGraph V)
    (hn : ¬ G.Colorable 4)
    (crit : ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (A B : Set V) (disj : Disjoint A B) (indep : G.IsIndepSet A)
    (degA : ∀ a ∈ A, (G.neighborSet a).ncard = 4)
    (degB : ∀ b ∈ B, (G.neighborSet b).ncard = 5) :
    {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard ≤ A.ncard + 3 * B.ncard := by
  have eq (a : V) : nbr G.Adj univ a = (G.neighborSet a).toFinset := by
    ext b
    simp [mem_nbr, SimpleGraph.mem_neighborSet]
  rw [count_pairs, Set.ncard_eq_toFinset_card' A, Set.ncard_eq_toFinset_card' B]
  apply cut_bound G hn crit _ _ _ rfl
  · exact Finset.disjoint_left.mpr fun a ha hb =>
      Set.disjoint_left.mp disj (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)
  · intro a ha b hb e
    exact indep (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) e.ne e
  · intro a ha
    rw [eq, ← Set.ncard_eq_toFinset_card']
    exact degA a (Set.mem_toFinset.mp ha)
  · intro b hb
    rw [eq, ← Set.ncard_eq_toFinset_card']
    exact degB b (Set.mem_toFinset.mp hb)

end
end BKCross

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  classical
  intro V _ G hn crit A B disj indep degA degB
  exact BKCross.main G hn crit A B disj indep degA degB
