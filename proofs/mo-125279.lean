import OMAStatements.S_mo_125279

namespace OMA.S_mo_125279

private noncomputable def finitePartition {n : ℕ} (p : Setoid (Point n)) :
    Finpartition (Finset.univ : Finset (Point n)) := by
  classical
  exact Finpartition.ofSetoid p

private theorem finitePartition_parts {n : ℕ} (p : Setoid (Point n)) :
    (finitePartition p).parts = blocks p := rfl

private theorem mem_finitePartition_part {n : ℕ} {p : Setoid (Point n)} {x y : Point n} :
    y ∈ (finitePartition p).part x ↔ p.r x y := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

private theorem finitePartition_mono {n : ℕ} {p q : Setoid (Point n)} (h : p ≤ q) :
    finitePartition p ≤ finitePartition q := by
  intro b hb
  obtain ⟨x, hx⟩ := (finitePartition p).nonempty_of_mem_parts hb
  obtain rfl : (finitePartition p).part x = b := (finitePartition p).part_eq_of_mem hb hx
  refine ⟨(finitePartition q).part x, (finitePartition q).part_mem.mpr (Finset.mem_univ _), ?_⟩
  intro y hy
  exact mem_finitePartition_part.mpr (h (mem_finitePartition_part.mp hy))

private def children {α : Type*} [DecidableEq α] {s : Finset α}
    (p : Finpartition s) (b : Finset α) : Finset (Finset α) :=
  p.parts.filter (· ⊆ b)

private theorem mem_children {α : Type*} [DecidableEq α] {s b c : Finset α}
    {p : Finpartition s} : c ∈ children p b ↔ c ∈ p.parts ∧ c ⊆ b :=
  Finset.mem_filter

private theorem children_nonempty {α : Type*} [DecidableEq α] {s b : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hb : b ∈ q.parts) :
    (children p b).Nonempty := by
  obtain ⟨c, hc, hcb⟩ := Finpartition.exists_le_of_le h hb
  exact ⟨c, mem_children.mpr ⟨hc, hcb⟩⟩

private theorem children_cover_parts {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : Finpartition s} (h : p ≤ q) :
    q.parts.biUnion (children p) = p.parts := by
  ext c
  simp only [Finset.mem_biUnion, mem_children]
  exact ⟨fun ⟨_, _, hc, _⟩ => hc, fun hc => by
    obtain ⟨b, hb, hcb⟩ := h hc
    exact ⟨b, hb, hc, hcb⟩⟩

private theorem children_disjoint {α : Type*} [DecidableEq α] {s : Finset α}
    (p q : Finpartition s) : (↑q.parts : Set (Finset α)).PairwiseDisjoint (children p) := by
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro a hab hac
  obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts (mem_children.mp hab).1
  exact hbc (q.eq_of_mem_parts hb hc ((mem_children.mp hab).2 hx) ((mem_children.mp hac).2 hx))

private theorem sum_children_card {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : Finpartition s} (h : p ≤ q) :
    ∑ b ∈ q.parts, (children p b).card = p.parts.card := by
  rw [← Finset.card_biUnion (children_disjoint p q), children_cover_parts h]

private theorem children_cover_block {α : Type*} [DecidableEq α] {s b : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hb : b ∈ q.parts) :
    (children p b).biUnion id = b := by
  ext x
  simp only [Finset.mem_biUnion, mem_children, id_eq]
  constructor
  · rintro ⟨c, ⟨_, hcb⟩, hxc⟩
    exact hcb hxc
  · intro hx
    obtain ⟨c, hc, hxc⟩ := p.exists_mem (q.le hb hx)
    obtain ⟨b', hb', hcb'⟩ := h hc
    have e : b' = b := q.eq_of_mem_parts hb' hb (hcb' hxc) hx
    exact ⟨c, ⟨hc, e ▸ hcb'⟩, hxc⟩

private theorem sum_children_excess {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hc : p.parts.card = q.parts.card + 1) :
    ∑ b ∈ q.parts, ((children p b).card - 1) = 1 := by
  have he :
      ∑ b ∈ q.parts, ((children p b).card - 1 + 1) =
        ∑ b ∈ q.parts, (children p b).card := by
    apply Finset.sum_congr rfl
    intro b hb
    have := Finset.card_pos.mpr (children_nonempty h hb)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_one,
    sum_children_card h, hc, Nat.add_comm q.parts.card 1] at he
  exact Nat.add_right_cancel he

private theorem existsUnique_two_children {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hc : p.parts.card = q.parts.card + 1) :
    ∃ b ∈ q.parts, (children p b).card = 2 ∧
      ∀ c ∈ q.parts, c ≠ b → (children p c).card = 1 := by
  let excess := fun b : Finset α => (children p b).card - 1
  have hsum : ∑ b ∈ q.parts, excess b = 1 := sum_children_excess h hc
  have hne : (∑ b ∈ q.parts, excess b) ≠ 0 := by omega
  obtain ⟨b, hb, hex⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hsplit :
      (∑ c ∈ q.parts.erase b, excess c) + excess b = 1 := by
    rw [Finset.sum_erase_add _ _ hb, hsum]
  have hcard : (children p b).card = 2 := by
    dsimp [excess] at hsplit hex
    omega
  refine ⟨b, hb, hcard, ?_⟩
  intro c hc' hcb
  have hle : excess c ≤ ∑ a ∈ q.parts.erase b, excess a :=
    Finset.single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hcb, hc'⟩)
  have hpos : 0 < (children p c).card := Finset.card_pos.mpr (children_nonempty h hc')
  dsimp [excess] at hle hsplit
  omega

private theorem exists_merge {α : Type*} [DecidableEq α] {s : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hc : p.parts.card = q.parts.card + 1) :
    ∃ a ∈ p.parts, ∃ b ∈ p.parts, a ≠ b ∧ a ∪ b ∈ q.parts ∧
      ∀ c ∈ p.parts, ∀ d ∈ p.parts, c ≠ d → c ∪ d ∈ q.parts →
        (c = a ∧ d = b) ∨ (c = b ∧ d = a) := by
  obtain ⟨block, hblock, htwo, hones⟩ := existsUnique_two_children h hc
  obtain ⟨a, b, hab, hchildren⟩ := Finset.card_eq_two.mp htwo
  have ha : a ∈ children p block := by simp [hchildren]
  have hb : b ∈ children p block := by simp [hchildren]
  have heq : block = a ∪ b := by
    rw [← children_cover_block h hblock, hchildren]
    ext x
    simp
  refine ⟨a, (mem_children.mp ha).1, b, (mem_children.mp hb).1, hab,
    heq ▸ hblock, ?_⟩
  intro c hc' d hd' hcd hcd_mem
  have hcchild : c ∈ children p (c ∪ d) :=
    mem_children.mpr ⟨hc', Finset.subset_union_left⟩
  have hdchild : d ∈ children p (c ∪ d) :=
    mem_children.mpr ⟨hd', Finset.subset_union_right⟩
  have hle : ({c, d} : Finset (Finset α)).card ≤ (children p (c ∪ d)).card :=
    Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨hcchild, Finset.singleton_subset_iff.mpr hdchild⟩)
  have hpair : ({c, d} : Finset (Finset α)).card = 2 := by simp [hcd]
  have he : c ∪ d = block := by
    by_contra hn
    have := hones _ hcd_mem hn
    omega
  rw [he, hchildren] at hcchild hdchild
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcchild hdchild
  rcases hcchild with e | e <;> rcases hdchild with f | f
  · exact (hcd (e.trans f.symm)).elim
  · exact Or.inl ⟨e, f⟩
  · exact Or.inr ⟨e, f⟩
  · exact (hcd (e.trans f.symm)).elim

private theorem only_child_eq_parent {α : Type*} [DecidableEq α] {s b c : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hb : b ∈ q.parts)
    (hone : (children p b).card = 1) (hc : c ∈ children p b) : b = c := by
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hone
  have he : c = d := Finset.mem_singleton.mp (hd ▸ hc)
  rw [← children_cover_block h hb, hd, ← he]
  simp

private theorem parts_after_merge {α : Type*} [DecidableEq α] {s a b : Finset α}
    {p q : Finpartition s} (h : p ≤ q) (hc : p.parts.card = q.parts.card + 1)
    (ha : a ∈ p.parts) (hb : b ∈ p.parts) (hab : a ≠ b) (hu : a ∪ b ∈ q.parts) :
    q.parts = insert (a ∪ b) ((p.parts.erase a).erase b) := by
  obtain ⟨block, _, hcard, hones⟩ := existsUnique_two_children h hc
  have hpairs : ({a, b} : Finset (Finset α)) ⊆ children p (a ∪ b) :=
    Finset.insert_subset_iff.mpr ⟨mem_children.mpr ⟨ha, Finset.subset_union_left⟩,
      Finset.singleton_subset_iff.mpr (mem_children.mpr ⟨hb, Finset.subset_union_right⟩)⟩
  have habcard : ({a, b} : Finset (Finset α)).card = 2 := by simp [hab]
  have hle := Finset.card_le_card hpairs
  have he : a ∪ b = block := by
    by_contra hn
    have := hones _ hu hn
    omega
  have hpairs' : children p (a ∪ b) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le hpairs
    rw [he, hcard, habcard]
  ext c
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hm
    by_cases hcb : c = a ∪ b
    · exact Or.inl hcb
    · have hsingle : (children p c).card = 1 := hones c hm (he ▸ hcb)
      obtain ⟨d, hd⟩ := children_nonempty h hm
      have hcd : c = d := only_child_eq_parent h hm hsingle hd
      subst d
      have hne (e : Finset α) (hec : e ⊆ a ∪ b) (hce : c = e) : False := by
        obtain ⟨x, hx⟩ := p.nonempty_of_mem_parts (mem_children.mp hd).1
        exact hcb (q.eq_of_mem_parts hm hu hx (hec (hce ▸ hx)))
      exact Or.inr ⟨fun hb' => hne b Finset.subset_union_right hb',
        fun ha' => hne a Finset.subset_union_left ha', (mem_children.mp hd).1⟩
  · rintro (rfl | ⟨hcb, hca, hc'⟩)
    · exact hu
    · obtain ⟨d, hd, hcd⟩ := h hc'
      have hchild := mem_children.mpr ⟨hc', hcd⟩
      have hdu : d ≠ a ∪ b := by
        intro hd'
        rw [hd', hpairs', Finset.mem_insert, Finset.mem_singleton] at hchild
        exact hchild.elim hca hcb
      have hone : (children p d).card = 1 := hones d hd (he ▸ hdu)
      have := only_child_eq_parent h hd hone hchild
      rwa [← this]

private theorem evenChain_step {n : ℕ} (p : EvenChain n) (i : Fin n) :
    (blocks (p.val i.castSucc)).card = (blocks (p.val i.succ)).card + 1 := by
  rw [(p.property.1 i.castSucc).2.2, (p.property.1 i.succ).2.2]
  have h : i.val < n := i.isLt
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private theorem existsUnique_mergeLabel {n : ℕ} {p q : Setoid (Point n)}
    (h : p ≤ q) (hc : (blocks p).card = (blocks q).card + 1) :
    ∃! k, HasMergeLabel p q k := by
  classical
  obtain ⟨a, ha, b, hb, hab, hu, huniq⟩ := exists_merge (finitePartition_mono h)
    (by simpa only [finitePartition_parts] using hc)
  let af := a.min' ((finitePartition p).nonempty_of_mem_parts ha)
  let bf := b.min' ((finitePartition p).nonempty_of_mem_parts hb)
  have hamin : IsLeast (↑a : Set (Point n)) af := Finset.isLeast_min' _ _
  have hbmin : IsLeast (↑b : Set (Point n)) bf := Finset.isLeast_min' _ _
  have hneq : af ≠ bf := by
    intro e
    exact hab ((finitePartition p).eq_of_mem_parts ha hb hamin.1 (e.symm ▸ hbmin.1))
  have one (a b : Finset (Point n)) (af bf : Point n)
      (ha : a ∈ (finitePartition p).parts) (hb : b ∈ (finitePartition p).parts)
      (hab : a ≠ b) (hu : a ∪ b ∈ (finitePartition q).parts)
      (huniq : ∀ c ∈ (finitePartition p).parts, ∀ d ∈ (finitePartition p).parts, c ≠ d →
        c ∪ d ∈ (finitePartition q).parts → (c = a ∧ d = b) ∨ (c = b ∧ d = a))
      (hamin : IsLeast (↑a : Set (Point n)) af) (hbmin : IsLeast (↑b : Set (Point n)) bf)
      (hlt : af < bf) : ∃! k, HasMergeLabel p q k := by
    let pred := a.filter (· < bf)
    have hpred : pred.Nonempty := ⟨af, Finset.mem_filter.mpr ⟨hamin.1, hlt⟩⟩
    let x := pred.max' hpred
    have hmax : IsGreatest {z : Point n | z ∈ a ∧ z < bf} x := by
      simpa only [pred, Finset.coe_filter] using Finset.isGreatest_max' pred hpred
    refine ⟨x.val + 1, ⟨a, b, x, bf, ha, hb, hab, hu, hbmin, hmax, rfl⟩, ?_⟩
    rintro k ⟨c, d, z, y, hc', hd', hcd, hcd', hy, hz, rfl⟩
    rcases huniq c hc' d hd' hcd hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e := hy.unique hbmin
      subst y
      rw [hz.unique hmax]
    · have e := hy.unique hamin
      subst y
      exact ((not_lt_of_ge ((le_of_lt hlt).trans (hbmin.2 hz.1.1))) hz.1.2).elim
  rcases lt_or_gt_of_ne hneq with hlt | hlt
  · exact one a b af bf ha hb hab hu huniq hamin hbmin hlt
  · exact one b a bf af hb ha hab.symm (by simpa only [Finset.union_comm] using hu)
      (fun c hc' d hd' hn hd'' => (huniq c hc' d hd' hn hd'').symm) hbmin hamin hlt

private noncomputable def parkingLabels {n : ℕ} (p : EvenChain n) (i : Fin n) : ℕ :=
  (existsUnique_mergeLabel (p.property.2 i) (evenChain_step p i)).exists.choose

private theorem parkingLabels_spec {n : ℕ} (p : EvenChain n) (i : Fin n) :
    HasMergeLabel (p.val i.castSucc) (p.val i.succ) (parkingLabels p i) :=
  (existsUnique_mergeLabel (p.property.2 i) (evenChain_step p i)).exists.choose_spec

private theorem parkingLabels_pos {n : ℕ} (p : EvenChain n) (i : Fin n) :
    0 < parkingLabels p i := by
  obtain ⟨_, _, x, _, _, _, _, _, _, _, h⟩ := parkingLabels_spec p i
  omega

private theorem evenChain_first_matching {n : ℕ} (p : EvenChain n) :
    IsMatching (p.val 0) := by
  refine ⟨(p.property.1 0).1, ?_⟩
  let pp := finitePartition (p.val 0)
  have hmin (b : Finset (Point n)) (hb : b ∈ pp.parts) : 2 ≤ b.card := by
    have hpos := Finset.card_pos.mpr (pp.nonempty_of_mem_parts hb)
    obtain ⟨k, hk⟩ := (p.property.1 0).2.1 b hb
    omega
  have hsum : ∑ b ∈ pp.parts, b.card = 2 * (n + 1) := by
    simpa [Point] using pp.sum_card_parts
  have hcard : pp.parts.card = n + 1 := by
    change (blocks (p.val 0)).card = _
    simpa using (p.property.1 (0 : Fin (n + 1))).2.2
  have hex :
      ∑ b ∈ pp.parts, ((b.card - 2) + 2) = ∑ b ∈ pp.parts, b.card := by
    apply Finset.sum_congr rfl
    intro b hb
    have := hmin b hb
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum] at hex
  have hz : ∑ b ∈ pp.parts, (b.card - 2) = 0 := by
    change (∑ b ∈ pp.parts, (b.card - 2)) + (n + 1) * 2 = 2 * (n + 1) at hex
    rw [Nat.mul_comm (n + 1) 2] at hex
    exact Nat.add_right_cancel (hex.trans (Nat.zero_add _).symm)
  intro b hb
  have hle : b.card - 2 ≤ ∑ c ∈ pp.parts, (c.card - 2) :=
    Finset.single_le_sum (f := fun c => c.card - 2) (fun _ _ => Nat.zero_le _) hb
  have := hmin b hb
  omega

private theorem evenChain_last_top {n : ℕ} (p : EvenChain n) :
    p.val (Fin.last n) = ⊤ := by
  let pp := finitePartition (p.val (Fin.last n))
  have hone : pp.parts.card = 1 := by
    change (blocks (p.val (Fin.last n))).card = _
    have h := (p.property.1 (Fin.last n)).2.2
    simpa [Fin.val_last] using h
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hone
  apply Setoid.ext
  intro x y
  have hpart (z : Point n) : pp.part z = b := by
    have hz := pp.part_mem.mpr (Finset.mem_univ z)
    simpa only [hb, Finset.mem_singleton] using hz
  have hy : y ∈ pp.part y := pp.mem_part (Finset.mem_univ y)
  rw [hpart y, ← hpart x] at hy
  exact iff_of_true (mem_finitePartition_part.mp hy) trivial

private theorem existsUnique_mate {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (x : Point n) : ∃! y, y ≠ x ∧ p.r x y := by
  let b := (finitePartition p).part x
  have hb : b ∈ blocks p := (finitePartition p).part_mem.mpr (Finset.mem_univ _)
  have hx : x ∈ b := (finitePartition p).mem_part (Finset.mem_univ _)
  obtain ⟨a, c, hac, he⟩ := Finset.card_eq_two.mp (hp.2 b hb)
  have hmem (z : Point n) : p.r x z ↔ z = a ∨ z = c := by
    rw [← mem_finitePartition_part, show (finitePartition p).part x = {a, c} from he]
    simp
  rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with e | e
  · have hcx : c ≠ x := fun hc => hac (e.symm.trans hc.symm)
    refine ⟨c, ⟨hcx, (hmem c).mpr (Or.inr rfl)⟩, ?_⟩
    intro z hz
    exact ((hmem z).mp hz.2).resolve_left (fun h => hz.1 (h.trans e.symm))
  · have hax : a ≠ x := fun ha => hac (ha.trans e)
    refine ⟨a, ⟨hax, (hmem a).mpr (Or.inl rfl)⟩, ?_⟩
    intro z hz
    exact ((hmem z).mp hz.2).resolve_right (fun h => hz.1 (h.trans e.symm))

private noncomputable def mate {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (x : Point n) : Point n :=
  (existsUnique_mate hp x).exists.choose

private theorem mate_spec {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) (x : Point n) :
    mate hp x ≠ x ∧ p.r x (mate hp x) :=
  (existsUnique_mate hp x).exists.choose_spec

private theorem mate_eq {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    {x y : Point n} (h : y ≠ x) (hxy : p.r x y) : mate hp x = y :=
  (existsUnique_mate hp x).unique (mate_spec hp x) ⟨h, hxy⟩

private theorem mate_involutive {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    Function.Involutive (mate hp) := fun x =>
  mate_eq hp (mate_spec hp x).1.symm (p.symm (mate_spec hp x).2)

private theorem mate_mem_open_interval {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    {a b x : Point n} (hab : p.r a b) (hax : a < x) (hxb : x < b) :
    a < mate hp x ∧ mate hp x < b := by
  have hablt : a < b := hax.trans hxb
  have hma : mate hp a = b := mate_eq hp hablt.ne.symm hab
  have hmb : mate hp b = a := mate_eq hp hablt.ne (p.symm hab)
  have hne_a : mate hp x ≠ a := by
    intro h
    have hh := mate_involutive hp x
    rw [h, hma] at hh
    exact hxb.ne hh.symm
  have hne_b : mate hp x ≠ b := by
    intro h
    have hh := mate_involutive hp x
    rw [h, hmb] at hh
    exact hax.ne hh
  have hnot : ¬ p.r a x := by
    intro hx
    exact hxb.ne ((mate_eq hp hax.ne.symm hx).symm.trans hma)
  constructor
  · rcases lt_or_gt_of_ne hne_a with hlt | hlt
    · have h := hp.1 _ _ _ _ hlt hax hxb (p.symm (mate_spec hp x).2) hab
      exact (hnot (p.trans (p.symm h) (p.symm (mate_spec hp x).2))).elim
    · exact hlt
  · rcases lt_or_gt_of_ne hne_b with hlt | hlt
    · exact hlt
    · exact (hnot (hp.1 _ _ _ _ hax hxb hlt hab (mate_spec hp x).2)).elim

private theorem even_interval_between_mates {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    {a b : Point n} (hab : p.r a b) :
    Even (Finset.Ioo a b).card := by
  let region := Finset.Ioo a b
  let full := finitePartition p
  let inside := full.restrict (Finset.subset_univ region)
  have hcard (c : Finset (Point n)) (hc : c ∈ inside.parts) : c.card = 2 := by
    obtain ⟨x, hx⟩ := inside.nonempty_of_mem_parts hc
    change c ∈ (full.parts.image (· ⊓ region)).erase ⊥ at hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hc)
    have hxd : x ∈ d := (Finset.mem_inter.mp hx).1
    have hxr := Finset.mem_Ioo.mp (Finset.mem_inter.mp hx).2
    have hsub : d ⊆ region := by
      intro y hy
      by_cases he : y = x
      · exact he.symm ▸ (Finset.mem_inter.mp hx).2
      · have hpart : full.part x = d := full.part_eq_of_mem hd hxd
        have hxy : p.r x y := mem_finitePartition_part.mp (hpart.symm ▸ hy)
        rw [← mate_eq hp he hxy]
        exact Finset.mem_Ioo.mpr (mate_mem_open_interval hp hab hxr.1 hxr.2)
    rw [inf_eq_left.mpr hsub]
    exact hp.2 d hd
  refine ⟨inside.parts.card, ?_⟩
  have heq := inside.sum_card_parts
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, nsmul_eq_mul] at heq
  change inside.parts.card * 2 = (Finset.Ioo a b).card at heq
  exact heq.symm.trans (Nat.mul_two _)

private theorem matching_parity {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    {a b : Point n} (hab : p.r a b) (hlt : a < b) : a.val % 2 ≠ b.val % 2 := by
  obtain ⟨k, hk⟩ := even_interval_between_mates hp hab
  rw [Fin.card_Ioo] at hk
  have hval : a.val < b.val := hlt
  omega

private theorem exists_adjacent_pair {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    ∃ a b : Point n, p.r a b ∧ b.val = a.val + 1 := by
  let gap (k : ℕ) := ∃ a b : Point n, a < b ∧ p.r a b ∧ b.val - a.val = k
  classical
  have hex : ∃ k, gap k := by
    let x : Point n := 0
    have hm := mate_spec hp x
    have hlt : x < mate hp x := Fin.pos_iff_ne_zero.mpr hm.1
    exact ⟨_, x, mate hp x, hlt, hm.2, rfl⟩
  obtain ⟨a, b, hab, hr, hgap⟩ := Nat.find_spec hex
  refine ⟨a, b, hr, ?_⟩
  have hab' : a.val < b.val := hab
  by_contra hn
  let x : Point n := ⟨a.val + 1, by have := b.isLt; omega⟩
  have hax : a < x := by change a.val < a.val + 1; omega
  have hxb : x < b := by change a.val + 1 < b.val; omega
  let y := mate hp x
  have hpair := mate_spec hp x
  have hinside := mate_mem_open_interval hp hr hax hxb
  have hxlo : a.val < x.val := hax
  have hxhi : x.val < b.val := hxb
  have hylo : a.val < y.val := hinside.1
  have hyhi : y.val < b.val := hinside.2
  rcases lt_or_gt_of_ne hpair.1 with hlt | hlt
  · have hsmall : x.val - y.val < Nat.find hex := by omega
    exact Nat.find_min hex hsmall ⟨y, x, hlt, p.symm hpair.2, rfl⟩
  · have hsmall : y.val - x.val < Nat.find hex := by omega
    exact Nat.find_min hex hsmall ⟨x, y, hlt, hpair.2, rfl⟩


private theorem matching_sup_rotateBack_eq_top {n : ℕ} {p : Setoid (Point n)}
    (hp : IsMatching p) : p ⊔ rotateBack p = ⊤ := by
  classical
  let join := p ⊔ rotateBack p
  let pred (x : Point n) := x - 1
  let cut (x : Point n) := ¬ join.r (pred x) x
  have hplus (x : Point n) : pred x + 1 = x := sub_add_cancel x 1
  have hpjoin : p ≤ join := le_sup_left
  have hrotjoin : rotateBack p ≤ join := le_sup_right
  have hpred {a b : Point n} (h : p.r a b) : join.r (pred a) (pred b) := by
    apply hrotjoin
    change p.r (pred a + 1) (pred b + 1)
    simpa only [hplus] using h
  have hcut {a b : Point n} (h : p.r a b) : cut a ↔ cut b := by
    change (¬ join.r (pred a) a) ↔ (¬ join.r (pred b) b)
    apply not_congr
    exact ⟨fun ha => join.trans (join.symm (hpred h)) (join.trans ha (hpjoin h)),
      fun hb => join.trans (hpred h) (join.trans hb (join.symm (hpjoin h)))⟩
  have hpred_succ (i : ℕ) (hi : i + 1 < 2 * (n + 1)) :
      pred ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
    have hs : (⟨i, by omega⟩ : Point n) + 1 = ⟨i + 1, hi⟩ := by
      apply Fin.ext
      have hone : (1 : Point n).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, hone]
      exact Nat.mod_eq_of_lt hi
    exact add_right_cancel ((hplus _).trans hs.symm)
  have along (a : Point n) (k : ℕ) (hk : k < 2 * (n + 1)) (ha : a.val ≤ k)
      (hlink : ∀ t : Point n, a < t → t.val ≤ k → ¬ cut t) :
      join.r a ⟨k, hk⟩ := by
    induction k with
    | zero =>
      have he : a = ⟨0, hk⟩ := by
        apply Fin.ext
        change a.val = 0
        omega
      exact he ▸ join.refl a
    | succ k ih =>
      rcases eq_or_lt_of_le ha with he | hlt
      · have he' : a = ⟨k + 1, hk⟩ := Fin.ext he
        exact he' ▸ join.refl a
      · have hr := ih (by omega) (by omega) (fun t hat ht => hlink t hat (by omega))
        have hh := not_not.mp (hlink ⟨k + 1, hk⟩ hlt le_rfl)
        rw [hpred_succ] at hh
        exact join.trans hr hh
  have noCut (u : Point n) : ¬ cut u := by
    intro hu
    let gap (i : ℕ) := ∃ a b : Point n, a < b ∧ p.r a b ∧ cut a ∧ b.val - a.val = i
    have hm := mate_spec hp u
    have hex : ∃ i, gap i := by
      rcases lt_or_gt_of_ne hm.1 with hlt | hlt
      · exact ⟨_, mate hp u, u, hlt, p.symm hm.2, (hcut hm.2).mp hu, rfl⟩
      · exact ⟨_, u, mate hp u, hlt, hm.2, hu, rfl⟩
    obtain ⟨a, b, hab, hrel, hca, hgap⟩ := Nat.find_spec hex
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    have hlink (t : Point n) (hat : a < t) (ht : t.val ≤ b.val - 1) : ¬ cut t := by
      intro hct
      have htb : t < b := show t.val < b.val by omega
      have hinside := mate_mem_open_interval hp hrel hat htb
      have htlo : a.val < t.val := hat
      have hthi : t.val < b.val := htb
      have hmlo : a.val < (mate hp t).val := hinside.1
      have hmhi : (mate hp t).val < b.val := hinside.2
      have hm := mate_spec hp t
      rcases lt_or_gt_of_ne hm.1 with hlt | hlt
      · have hsmall : t.val - (mate hp t).val < Nat.find hex := by omega
        exact Nat.find_min hex hsmall ⟨mate hp t, t, hlt, p.symm hm.2, (hcut hm.2).mp hct, rfl⟩
      · have hsmall : (mate hp t).val - t.val < Nat.find hex := by omega
        exact Nat.find_min hex hsmall ⟨t, mate hp t, hlt, hm.2, hct, rfl⟩
    have hpath := along a (b.val - 1) (by omega) (by omega) hlink
    have hbp : pred b = ⟨b.val - 1, by omega⟩ := by
      have he : b = ⟨(b.val - 1) + 1, by omega⟩ := by
        apply Fin.ext
        change b.val = (b.val - 1) + 1
        omega
      conv_lhs => rw [he]
      exact hpred_succ (b.val - 1) (by omega)
    rw [← hbp] at hpath
    exact (hcut hrel).mp hca (join.trans (join.symm hpath) (hpjoin hrel))
  have fromZero (x : Point n) : join.r 0 x :=
    along 0 x.val x.isLt (Nat.zero_le _) (fun t _ _ => noCut t)
  exact le_antisymm le_top fun a b _ => join.trans (join.symm (fromZero a)) (fromZero b)

private theorem matching_flip_closed_cut {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) {a b c d : Point n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpab : p.r a b) (hqbc : q.r b c)
    (hunchanged : ∀ x : Point n, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      p.r x (mate hp x) → q.r x (mate hp x))
    (x : Point n) : (a ≤ x ∧ x < c) ↔ (a ≤ mate hp x ∧ mate hp x < c) := by
  have hclosed (x : Point n) (hx : a ≤ x ∧ x < c) :
      a ≤ mate hp x ∧ mate hp x < c := by
    rcases eq_or_lt_of_le hx.1 with hax | hax
    · subst x
      rw [mate_eq hp hab.ne.symm hpab]
      exact ⟨hab.le, hbc⟩
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · have h := mate_mem_open_interval hp hpab hax hxb
      exact ⟨h.1.le, h.2.trans hbc⟩
    · subst x
      rw [mate_eq hp hab.ne (p.symm hpab)]
      exact ⟨le_rfl, hab.trans hbc⟩
    · have hrel := hunchanged x hax.ne.symm hbx.ne.symm hx.2.ne (hx.2.trans hcd).ne
        (mate_spec hp x).2
      have h := mate_mem_open_interval hq hqbc hbx hx.2
      rw [mate_eq hq (mate_spec hp x).1 hrel] at h
      exact ⟨(hab.trans h.1).le, h.2⟩
  refine ⟨hclosed x, fun h => ?_⟩
  simpa only [mate_involutive hp x] using hclosed (mate hp x) h

private def circleCut {n : ℕ} (a c : Point n) : Setoid (Point n) :=
  Setoid.ker fun x => a ≤ x ∧ x < c

private theorem matching_le_circleCut {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) {a b c d : Point n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hpab : p.r a b) (hqbc : q.r b c)
    (hunchanged : ∀ x : Point n, x ≠ a → x ≠ b → x ≠ c → x ≠ d →
      p.r x (mate hp x) → q.r x (mate hp x)) :
    p ≤ circleCut a c := by
  intro x y hxy
  change (a ≤ x ∧ x < c) = (a ≤ y ∧ y < c)
  by_cases h : y = x
  · rw [h]
  · rw [← mate_eq hp h hxy]
    exact propext (matching_flip_closed_cut hp hq hab hbc hcd hpab hqbc hunchanged x)

private theorem noncrossing_inf_circleCut {n : ℕ} {p : Setoid (Point n)}
    (hp : Noncrossing p) (a c : Point n) : Noncrossing (p ⊓ circleCut a c) := by
  intro x y z w hxy hyz hzw hxz hyw
  change p.r x z ∧ ((a ≤ x ∧ x < c) = (a ≤ z ∧ z < c)) at hxz
  change p.r y w ∧ ((a ≤ y ∧ y < c) = (a ≤ w ∧ w < c)) at hyw
  change p.r x y ∧ ((a ≤ x ∧ x < c) = (a ≤ y ∧ y < c))
  refine ⟨hp x y z w hxy hyz hzw hxz.1 hyw.1, propext ⟨?_, ?_⟩⟩
  · intro hx
    have hz : a ≤ z ∧ z < c := hxz.2 ▸ hx
    exact ⟨hx.1.trans hxy.le, hyz.trans hz.2⟩
  · intro hy
    have hw : a ≤ w ∧ w < c := hyw.2 ▸ hy
    have hz : a ≤ z ∧ z < c := ⟨hy.1.trans hyz.le, hzw.trans hw.2⟩
    exact hxz.2.symm ▸ hz

private def hitsPrefix {n : ℕ} (cut : ℕ) (b : Finset (Point n)) : Prop :=
  ∃ x ∈ b, x.val ≤ cut

private noncomputable def prefixBlocks {n : ℕ} (cut : ℕ) (p : Setoid (Point n)) :
    Finset (Finset (Point n)) := by
  classical
  exact (blocks p).filter (hitsPrefix cut)

private theorem label_le_of_hitsPrefix {n cut k : ℕ} {p q : Setoid (Point n)}
    (h : HasMergeLabel p q k) :
    ∃ b c : Finset (Point n), b ∈ blocks p ∧ c ∈ blocks p ∧ b ≠ c ∧
      b ∪ c ∈ blocks q ∧ (hitsPrefix cut b ∧ hitsPrefix cut c → k ≤ cut) := by
  obtain ⟨b, c, x, y, hb, hc, hne, hbc, hy, hx, rfl⟩ := h
  refine ⟨b, c, hb, hc, hne, hbc, fun hh => ?_⟩
  obtain ⟨z, hz, hzcut⟩ := hh.2
  have hxy : x.val < y.val := hx.1.2
  have hyz : y.val ≤ z.val := hy.2 hz
  omega

private theorem prefixBlocks_step {n cut : ℕ} (p : EvenChain n) (i : Fin n) :
    (prefixBlocks cut (p.val i.castSucc)).card ≤
      (prefixBlocks cut (p.val i.succ)).card + if parkingLabels p i ≤ cut then 1 else 0 := by
  classical
  let prev := p.val i.castSucc
  let next := p.val i.succ
  obtain ⟨b, c, hb, hc, hne, hbc, hlabel⟩ :=
    label_le_of_hitsPrefix (cut := cut) (parkingLabels_spec p i)
  have he : blocks next = insert (b ∪ c) (((blocks prev).erase b).erase c) :=
    parts_after_merge (finitePartition_mono (p.property.2 i)) (evenChain_step p i)
      hb hc hne hbc
  have hnew : b ∪ c ∉ (((blocks prev).erase b).erase c) := by
    intro hm
    have hu := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    obtain ⟨x, hx⟩ := (finitePartition prev).nonempty_of_mem_parts hb
    have heq : b = b ∪ c :=
      (finitePartition prev).eq_of_mem_parts hb hu hx (Finset.mem_union_left _ hx)
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 heq.symm
  have hitsUnion : hitsPrefix cut (b ∪ c) ↔ hitsPrefix cut b ∨ hitsPrefix cut c := by
    unfold hitsPrefix
    simp only [Finset.mem_union, or_and_right, exists_or]
  have hcard (s : Finset (Finset (Point n))) (b : Finset (Point n)) :
      (s.filter (hitsPrefix cut)).card =
        ((s.erase b).filter (hitsPrefix cut)).card +
          (if b ∈ s ∧ hitsPrefix cut b then 1 else 0) := by
    rw [Finset.filter_erase]
    by_cases h : b ∈ s.filter (hitsPrefix cut)
    · rw [Finset.card_erase_of_mem h]
      have hpos := Finset.card_pos.mpr ⟨b, h⟩
      have hh := Finset.mem_filter.mp h
      simp only [if_pos hh]
      omega
    · have hh : ¬ (b ∈ s ∧ hitsPrefix cut b) := fun h' => h (Finset.mem_filter.mpr h')
      rw [Finset.erase_eq_of_notMem h, if_neg hh, Nat.add_zero]
  change b ∈ blocks prev at hb
  let rest := (((blocks prev).erase b).erase c).filter (hitsPrefix cut)
  have hprev : (prefixBlocks cut prev).card = rest.card +
      (if hitsPrefix cut c then 1 else 0) + (if hitsPrefix cut b then 1 else 0) := by
    have hc' : c ∈ (blocks prev).erase b := Finset.mem_erase.mpr ⟨hne.symm, hc⟩
    unfold prefixBlocks
    rw [hcard (blocks prev) b, hcard ((blocks prev).erase b) c]
    simp only [hb, hc', true_and]
    rfl
  have hnext : (prefixBlocks cut next).card =
      rest.card + (if hitsPrefix cut b ∨ hitsPrefix cut c then 1 else 0) := by
    unfold prefixBlocks
    rw [he, Finset.filter_insert]
    by_cases hu : hitsPrefix cut (b ∪ c)
    · rw [if_pos hu, if_pos (hitsUnion.mp hu), Finset.card_insert_of_notMem]
      exact fun hh => hnew (Finset.mem_filter.mp hh).1
    · simp only [if_neg hu, if_neg (fun h => hu (hitsUnion.mpr h)), Nat.add_zero, rest]
  change (prefixBlocks cut prev).card ≤ (prefixBlocks cut next).card +
    if parkingLabels p i ≤ cut then 1 else 0
  rw [hprev, hnext]
  by_cases hb' : hitsPrefix cut b <;> by_cases hc' : hitsPrefix cut c
  · simp [hb', hc', hlabel ⟨hb', hc'⟩, Nat.add_assoc]
  · simp [hb', hc']
  · simp [hb', hc']
  · simp [hb', hc']

private theorem prefixBlocks_first {n cut : ℕ} (p : EvenChain n)
    (hcut : cut < 2 * (n + 1)) : cut + 1 ≤ 2 * (prefixBlocks cut (p.val 0)).card := by
  classical
  let first := p.val 0
  let head : Finset (Point n) := Finset.univ.filter fun x => x.val ≤ cut
  let f (x : Point n) := (finitePartition first).part x
  have hcard : head.card = cut + 1 := by
    have he : head = Finset.univ.filter (fun x : Point n => x.val < cut + 1) := by
      ext x
      simp only [head, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
    rw [he, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.succ_le_of_lt hcut)]
  have hf : ∀ x ∈ head, f x ∈ prefixBlocks cut first := by
    intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨(finitePartition first).part_mem.mpr (Finset.mem_univ _),
      x, (finitePartition first).mem_part (Finset.mem_univ _), (Finset.mem_filter.mp hx).2⟩
  have hs : head ⊆ (prefixBlocks cut first).biUnion id := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨f x, hf x hx, (finitePartition first).mem_part (Finset.mem_univ _)⟩
  calc
    cut + 1 = head.card := hcard.symm
    _ ≤ ((prefixBlocks cut first).biUnion id).card := Finset.card_le_card hs
    _ ≤ ∑ b ∈ prefixBlocks cut first, b.card := Finset.card_biUnion_le
    _ = 2 * (prefixBlocks cut first).card := by
      have hsize (b : Finset (Point n)) (hb : b ∈ prefixBlocks cut first) : b.card = 2 := by
        exact (evenChain_first_matching p).2 b (Finset.mem_filter.mp hb).1
      rw [Finset.sum_congr rfl hsize]
      simp [Nat.mul_comm]

private theorem prefixBlocks_last {n cut : ℕ} (p : EvenChain n)
    (hcut : cut < 2 * (n + 1)) : (prefixBlocks cut (p.val (Fin.last n))).card = 1 := by
  classical
  have hcard := (p.property.1 (Fin.last n)).2.2
  simp only [Fin.val_last, Nat.add_sub_cancel_left] at hcard
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  let x : Point n := ⟨cut, hcut⟩
  have hx : (finitePartition (p.val (Fin.last n))).part x ∈ blocks (p.val (Fin.last n)) :=
    (finitePartition (p.val (Fin.last n))).part_mem.mpr (Finset.mem_univ _)
  rw [hb, Finset.mem_singleton] at hx
  have hh : hitsPrefix cut b :=
    ⟨x, hx ▸ (finitePartition (p.val (Fin.last n))).mem_part (Finset.mem_univ _), le_rfl⟩
  rw [prefixBlocks, hb, Finset.filter_singleton, if_pos hh, Finset.card_singleton]

private theorem parkingLabels_bound {n : ℕ} (p : EvenChain n) (j : Fin n) :
    j.val + 1 ≤ (Finset.univ.filter fun i => parkingLabels p i ≤ 2 * (j.val + 1)).card := by
  classical
  let cut := 2 * (j.val + 1)
  have hj := j.isLt
  have hcut : cut < 2 * (n + 1) := by dsimp [cut]; omega
  let count (i : Fin (n + 1)) := (prefixBlocks cut (p.val i)).card
  let cost (i : Fin n) : ℕ := if parkingLabels p i ≤ cut then 1 else 0
  have hsum : (∑ i : Fin n, count i.castSucc) ≤ (∑ i : Fin n, (count i.succ + cost i)) :=
    Finset.sum_le_sum (fun i _ => prefixBlocks_step (cut := cut) p i)
  rw [Finset.sum_add_distrib] at hsum
  have htel : (∑ i : Fin n, count i.castSucc) + count (Fin.last n) =
      count 0 + ∑ i : Fin n, count i.succ :=
    (Fin.sum_univ_castSucc count).symm.trans (Fin.sum_univ_succ count)
  have hcost : (∑ i : Fin n, cost i) =
      (Finset.univ.filter fun i => parkingLabels p i ≤ cut).card := by
    rw [Finset.card_filter]
  have hfirst : cut + 1 ≤ 2 * count 0 := prefixBlocks_first p hcut
  have hlast : count (Fin.last n) = 1 := prefixBlocks_last p hcut
  change j.val + 1 ≤ (Finset.univ.filter fun i => parkingLabels p i ≤ cut).card
  dsimp only [cut] at hfirst
  omega

private noncomputable def toTwoParking {n : ℕ} (p : EvenChain n) : TwoParking n :=
  ⟨parkingLabels p, parkingLabels_pos p, parkingLabels_bound p⟩

private theorem twoParking_label_le {n : ℕ} (a : TwoParking (n + 1)) (i : Fin (n + 1)) :
    a.val i ≤ 2 * (n + 1) := by
  let s := Finset.univ.filter fun i => a.val i ≤ 2 * (n + 1)
  have hc : n + 1 ≤ s.card := a.property.2 (Fin.last n)
  have he : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simpa only [Finset.card_univ, Fintype.card_fin] using hc)
  exact (Finset.mem_filter.mp (he.symm ▸ Finset.mem_univ i : i ∈ s)).2

private def twoParking_delete_max {n : ℕ} (a : TwoParking (n + 1)) (m : Fin (n + 1))
    (hm : ∀ i, a.val i ≤ a.val m) : TwoParking n := by
  refine ⟨fun i => a.val (m.succAbove i), fun i => a.property.1 (m.succAbove i), ?_⟩
  intro j
  let cut := 2 * (j.val + 1)
  change j.val + 1 ≤ (Finset.univ.filter fun i => a.val (m.succAbove i) ≤ cut).card
  by_cases h : a.val m ≤ cut
  · have hs : (Finset.univ.filter fun i => a.val (m.succAbove i) ≤ cut) = Finset.univ := by
      exact Finset.filter_true_of_mem fun i _ => (hm (m.succAbove i)).trans h
    simpa only [hs, Finset.card_univ, Fintype.card_fin] using Nat.succ_le_of_lt j.isLt
  have hc := a.property.2 j.castSucc
  change j.val + 1 ≤ (Finset.univ.filter fun i => a.val i ≤ cut).card at hc
  rw [Finset.card_filter, Fin.sum_univ_succAbove _ m, if_neg h, zero_add] at hc
  rwa [Finset.card_filter]

private theorem same_part_iff {n : ℕ} {p : Setoid (Point n)} {x y : Point n} :
    (finitePartition p).part x = (finitePartition p).part y ↔ p.r x y := by
  constructor
  · intro h
    apply mem_finitePartition_part.mp
    rw [h]
    exact (finitePartition p).mem_part (Finset.mem_univ y)
  · intro h
    exact (finitePartition p).eq_of_mem_parts
      ((finitePartition p).part_mem.mpr (Finset.mem_univ x))
      ((finitePartition p).part_mem.mpr (Finset.mem_univ y))
      (mem_finitePartition_part.mpr h) ((finitePartition p).mem_part (Finset.mem_univ y))

private theorem exists_block_rep {n : ℕ} {p : Setoid (Point n)} {b : Finset (Point n)}
    (hb : b ∈ blocks p) : ∃ x : Point n, (finitePartition p).part x = b := by
  obtain ⟨x, hx⟩ := (finitePartition p).nonempty_of_mem_parts hb
  exact ⟨x, (finitePartition p).part_eq_of_mem hb hx⟩

private theorem card_blocks_antitone {n : ℕ} {p q : Setoid (Point n)} (h : p ≤ q) :
    (blocks q).card ≤ (blocks p).card := by
  have hc := sum_children_card (finitePartition_mono h)
  rw [← finitePartition_parts p, ← hc]
  calc
    (blocks q).card = ∑ _ ∈ (finitePartition q).parts, 1 := by simp [finitePartition_parts]
    _ ≤ _ := Finset.sum_le_sum fun b hb => Finset.card_pos.mpr
      (children_nonempty (finitePartition_mono h) hb)

private theorem eq_of_le_of_card_blocks {n : ℕ} {p q : Setoid (Point n)} (h : p ≤ q)
    (hc : (blocks p).card = (blocks q).card) : p = q := by
  have hpq := finitePartition_mono h
  have hsum : ∑ b ∈ (finitePartition q).parts, (children (finitePartition p) b).card =
      ∑ _ ∈ (finitePartition q).parts, 1 := by
    rw [sum_children_card hpq]
    simp [finitePartition_parts, hc]
  have hones : ∀ b ∈ (finitePartition q).parts, 1 = (children (finitePartition p) b).card :=
    (Finset.sum_eq_sum_iff_of_le fun b hb => Finset.card_pos.mpr (children_nonempty hpq hb)).mp
      hsum.symm
  apply le_antisymm h
  intro x y hxy
  let b := (finitePartition q).part x
  have hb : b ∈ (finitePartition q).parts := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  have hxb : x ∈ b := (finitePartition q).mem_part (Finset.mem_univ _)
  have hyb : y ∈ b := mem_finitePartition_part.mpr hxy
  have same (z : Point n) (hz : z ∈ b) : (finitePartition p).part z = b := by
    let a := (finitePartition p).part z
    have ha : a ∈ (finitePartition p).parts := (finitePartition p).part_mem.mpr (Finset.mem_univ _)
    obtain ⟨d, hd, had⟩ := hpq ha
    have hzd : z ∈ d := had ((finitePartition p).mem_part (Finset.mem_univ _))
    have he := (finitePartition q).eq_of_mem_parts hd hb hzd hz
    exact (only_child_eq_parent hpq hb (hones b hb).symm
      (mem_children.mpr ⟨ha, he ▸ had⟩)).symm
  exact same_part_iff.mp ((same x hxb).trans (same y hyb).symm)

private theorem matching_card_blocks {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    (blocks p).card = n + 1 := by
  have hs := (finitePartition p).sum_card_parts
  change (∑ b ∈ blocks p, b.card) = (Finset.univ : Finset (Point n)).card at hs
  rw [Finset.sum_congr rfl hp.2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at hs
  change (blocks p).card * 2 = 2 * (n + 1) at hs
  omega

private theorem even_blocks_of_matching_le {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (h : p ≤ q) (b : Finset (Point n)) (hb : b ∈ blocks q) :
    Even b.card := by
  have hcov := children_cover_block (finitePartition_mono h) hb
  have hdis : (↑(children (finitePartition p) b) : Set (Finset (Point n))).PairwiseDisjoint id :=
    fun a ha c hc hac => (finitePartition p).disjoint
      (mem_children.mp ha).1 (mem_children.mp hc).1 hac
  refine ⟨(children (finitePartition p) b).card, ?_⟩
  have hsum : b.card = ∑ a ∈ children (finitePartition p) b, a.card :=
    (congrArg Finset.card hcov).symm.trans (Finset.card_biUnion hdis)
  have hsize (a : Finset (Point n)) (ha : a ∈ children (finitePartition p) b) :
      a.card = 2 := hp.2 a (mem_children.mp ha).1
  rw [Finset.sum_congr rfl hsize, Finset.sum_const, nsmul_eq_mul, Nat.mul_two] at hsum
  exact hsum

private noncomputable def collapsePart {n : ℕ} (a b c : Finset (Point n)) : Finset (Point n) :=
  if c = a then b else c

private noncomputable def glue {n : ℕ} (p : Setoid (Point n)) (a b : Point n) :
    Setoid (Point n) :=
  Setoid.ker (collapsePart ((finitePartition p).part a) ((finitePartition p).part b) ∘
    (finitePartition p).part)

private theorem le_glue {n : ℕ} (p : Setoid (Point n)) (a b : Point n) : p ≤ glue p a b :=
  fun _ _ h => congrArg (collapsePart ((finitePartition p).part a) ((finitePartition p).part b))
    (same_part_iff.mpr h)

private theorem glue_rel {n : ℕ} (p : Setoid (Point n)) (a b : Point n) : (glue p a b).r a b := by
  change collapsePart ((finitePartition p).part a) ((finitePartition p).part b)
    ((finitePartition p).part a) = collapsePart ((finitePartition p).part a)
      ((finitePartition p).part b) ((finitePartition p).part b)
  simp [collapsePart, ite_self]

private theorem glue_card {n : ℕ} (p : Setoid (Point n)) (a b : Point n) :
    (blocks p).card ≤ (blocks (glue p a b)).card + 1 := by
  classical
  let A := (finitePartition p).part a
  let B := (finitePartition p).part b
  let src := (blocks p).erase A
  let f (z : Point n) := (finitePartition (glue p a b)).part z
  have hrep : ∀ c ∈ src, ∃ z, (finitePartition p).part z = c :=
    fun c hc => exists_block_rep (Finset.mem_erase.mp hc).2
  let g (c : src) : Finset (Point n) := f (hrep c c.property).choose
  have hinj : Function.Injective g := by
    intro x y h
    have he := same_part_iff.mp h
    change collapsePart A B ((finitePartition p).part (hrep x x.property).choose) =
      collapsePart A B ((finitePartition p).part (hrep y y.property).choose) at he
    rw [(hrep x x.property).choose_spec, (hrep y y.property).choose_spec] at he
    have hx : x.val ≠ A := (Finset.mem_erase.mp x.property).1
    have hy : y.val ≠ A := (Finset.mem_erase.mp y.property).1
    exact Subtype.ext (by simpa only [collapsePart, if_neg hx, if_neg hy] using he)
  have hsub : src.attach.image g ⊆ blocks (glue p a b) := by
    intro c hc
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
    exact (finitePartition (glue p a b)).part_mem.mpr (Finset.mem_univ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach] at hcard
  have hA : A ∈ blocks p := (finitePartition p).part_mem.mpr (Finset.mem_univ _)
  change ((blocks p).erase A).card ≤ _ at hcard
  rw [Finset.card_erase_of_mem hA] at hcard
  omega

private theorem flip_new_le_glue {n : ℕ} {p q u : Setoid (Point n)} (hpu : p ≤ u)
    (hf : IsFlip p q) : ∃ a b : Point n, q ≤ glue u a b := by
  classical
  obtain ⟨A, B, _, hAB⟩ := Finset.card_eq_two.mp hf.1
  have ha : A ∈ blocks p \ blocks q := hAB.symm ▸ Finset.mem_insert_self _ _
  have hb : B ∈ blocks p \ blocks q := hAB.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨a, ha'⟩ := exists_block_rep (Finset.mem_sdiff.mp ha).1
  obtain ⟨b, hb'⟩ := exists_block_rep (Finset.mem_sdiff.mp hb).1
  let touch (x : Point n) := (finitePartition p).part x ∈ (blocks p \ blocks q)
  have hc (x : Point n) (hx : ¬ touch x) : (finitePartition p).part x ∈ blocks q := by
    by_contra hn
    exact hx (Finset.mem_sdiff.mpr ⟨(finitePartition p).part_mem.mpr (Finset.mem_univ _), hn⟩)
  have stable {x y : Point n} (h : q.r x y) (hx : ¬ touch x) : p.r x y := by
    have hsame : (finitePartition q).part x = (finitePartition p).part x :=
      (finitePartition q).part_eq_of_mem (hc x hx)
        ((finitePartition p).mem_part (Finset.mem_univ _))
    apply mem_finitePartition_part.mp
    rw [← hsame]
    exact mem_finitePartition_part.mpr h
  have hzone (x : Point n) (hx : touch x) :
      (glue u a b).r a x := by
    dsimp only [touch] at hx
    rw [hAB, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · exact le_glue u a b (hpu (same_part_iff.mp (ha'.trans hx.symm)))
    · exact (glue u a b).trans (glue_rel u a b)
        (le_glue u a b (hpu (same_part_iff.mp (hb'.trans hx.symm))))
  refine ⟨a, b, fun x y hxy => ?_⟩
  by_cases hx : touch x
  · by_cases hy : touch y
    · exact (glue u a b).trans ((glue u a b).symm (hzone x hx)) (hzone y hy)
    · exact le_glue u a b (hpu (p.symm (stable (q.symm hxy) hy)))
  · exact le_glue u a b (hpu (stable hxy hx))

private theorem flip_join_card_step {n : ℕ} {p q : Setoid (Point n)}
    (o : Setoid (Point n)) (hf : IsFlip p q) :
    (blocks (o ⊔ p)).card ≤ (blocks (o ⊔ q)).card + 1 := by
  obtain ⟨a, b, hq⟩ := flip_new_le_glue (u := o ⊔ p) le_sup_right hf
  have hsub : o ⊔ q ≤ glue (o ⊔ p) a b := sup_le
    (le_sup_left.trans (le_glue (o ⊔ p) a b)) hq
  have hc := card_blocks_antitone hsub
  have hg := glue_card (o ⊔ p) a b
  omega

private theorem flip_join_refines_of_card_step {n : ℕ} {p q : Setoid (Point n)}
    (o : Setoid (Point n)) (hf : IsFlip p q)
    (he : (blocks (o ⊔ p)).card = (blocks (o ⊔ q)).card + 1) :
    o ⊔ p ≤ o ⊔ q := by
  obtain ⟨a, b, hq⟩ := flip_new_le_glue (u := o ⊔ p) le_sup_right hf
  have hsub : o ⊔ q ≤ glue (o ⊔ p) a b := sup_le
    (le_sup_left.trans (le_glue (o ⊔ p) a b)) hq
  have hc := card_blocks_antitone hsub
  have hg := glue_card (o ⊔ p) a b
  have heq := eq_of_le_of_card_blocks hsub (by omega)
  exact heq.symm ▸ le_glue (o ⊔ p) a b

private theorem card_blocks_top {n : ℕ} : (blocks (⊤ : Setoid (Point n))).card = 1 := by
  classical
  have he : blocks (⊤ : Setoid (Point n)) = {Finset.univ} := by
    unfold blocks
    have hfun : (fun x : Point n => Finset.univ.filter fun y => (⊤ : Setoid (Point n)).r x y) =
        fun _ => Finset.univ := by
      funext x
      exact Finset.filter_true_of_mem fun _ _ => trivial
    rw [hfun]
    exact Finset.image_const (Finset.univ_nonempty : (Finset.univ : Finset (Point n)).Nonempty) _
  rw [he, Finset.card_singleton]

private noncomputable def necklaceJoin {n : ℕ} (m : Necklace n) (i : Fin (n + 1)) :
    Setoid (Point n) := m.val 0 ⊔ m.val i

private theorem necklaceJoin_card {n : ℕ} (m : Necklace n) (i : Fin (n + 1)) :
    (blocks (necklaceJoin m i)).card = n + 1 - i.val := by
  let count (i : Fin (n + 1)) := (blocks (necklaceJoin m i)).card
  have h0 : count 0 = n + 1 := by
    unfold count necklaceJoin
    rw [sup_idem]
    exact matching_card_blocks (m.property.1 0)
  have hn : count (Fin.last n) = 1 := by
    unfold count necklaceJoin
    rw [m.property.2.2, matching_sup_rotateBack_eq_top (m.property.1 0), card_blocks_top]
  have hstep (i : Fin n) : count i.castSucc ≤ count i.succ + 1 :=
    flip_join_card_step (m.val 0) (m.property.2.1 i)
  have hlo : ∀ i : Fin (n + 1), n + 1 ≤ count i + i.val := by
    refine Fin.induction (by simp only [Fin.val_zero, Nat.add_zero, h0, le_refl]) ?_
    intro j h
    have hle := hstep j
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega
  have hhi : ∀ i : Fin (n + 1), count i + i.val ≤ n + 1 := by
    refine Fin.reverseInduction (by simp only [Fin.val_last, hn, Nat.add_comm, le_refl]) ?_
    intro j h
    have hle := hstep j
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega
  have h := hlo i
  have h' := hhi i
  change count i = n + 1 - i.val
  omega

private theorem necklaceJoin_step {n : ℕ} (m : Necklace n) (i : Fin n) :
    necklaceJoin m i.castSucc ≤ necklaceJoin m i.succ := by
  apply flip_join_refines_of_card_step (m.val 0) (m.property.2.1 i)
  change (blocks (necklaceJoin m i.castSucc)).card = (blocks (necklaceJoin m i.succ)).card + 1
  rw [necklaceJoin_card, necklaceJoin_card]
  have h := i.isLt
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private theorem necklaceJoin_even {n : ℕ} (m : Necklace n) (i : Fin (n + 1))
    (b : Finset (Point n)) (hb : b ∈ blocks (necklaceJoin m i)) : Even b.card :=
  even_blocks_of_matching_le (m.property.1 0) le_sup_left b hb
private theorem matching_of_pair {n : ℕ} {p : Setoid (Point n)}
    (hnc : Noncrossing p) (hpair : ∀ x : Point n, ∃! y, y ≠ x ∧ p.r x y) :
    IsMatching p := by
  refine ⟨hnc, ?_⟩
  intro b hb
  obtain ⟨x, hx⟩ := exists_block_rep hb
  obtain ⟨y, ⟨hne, hry⟩, huniq⟩ := hpair x
  apply Finset.card_eq_two.mpr
  refine ⟨x, y, hne.symm, ?_⟩
  rw [← hx]
  ext z
  simp only [mem_finitePartition_part, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases hz : z = x
    · exact Or.inl hz
    · exact Or.inr (huniq z ⟨hz, h⟩)
  · rintro (rfl | rfl)
    · exact p.refl _
    · exact hry

private theorem noncrossing_rotateBack {n : ℕ} {p : Setoid (Point n)} (hp : Noncrossing p) :
    Noncrossing (rotateBack p) := by
  have hone : (1 : Point n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have stepVal (x : Point n) (hx : x.val + 1 < 2 * (n + 1)) : (x + 1).val = x.val + 1 := by
    rw [Fin.val_add, hone, Nat.mod_eq_of_lt hx]
  have ltShift {x y : Point n} (hlt : x < y) (hy : y.val + 1 < 2 * (n + 1)) :
      x + 1 < y + 1 := by
    change x.val < y.val at hlt
    change (x + 1).val < (y + 1).val
    rw [stepVal x (by omega), stepVal y hy]
    omega
  intro a b c d hab hbc hcd hac hbd
  change p.r (a + 1) (c + 1) at hac
  change p.r (b + 1) (d + 1) at hbd
  change p.r (a + 1) (b + 1)
  have hc : c.val + 1 < 2 * (n + 1) := by have : c.val < d.val := hcd; omega
  have hab' := ltShift hab (by have : b.val < c.val := hbc; omega)
  have hbc' := ltShift hbc hc
  by_cases hd : d.val + 1 < 2 * (n + 1)
  · exact hp _ _ _ _ hab' hbc' (ltShift hcd hd) hac hbd
  have hdz : (d + 1).val = 0 := by
    have hh : d.val + 1 = 2 * (n + 1) := by have := d.isLt; omega
    rw [Fin.val_add, hone, hh, Nat.mod_self]
  have hda : d + 1 < a + 1 := by
    have hav : a.val < c.val := hab.trans hbc
    change (d + 1).val < (a + 1).val
    rw [hdz, stepVal a (by omega)]
    omega
  have hr := hp _ _ _ _ hda hab' hbc' (p.symm hbd) hac
  exact p.trans (p.symm hr) (p.symm hbd)

private theorem isMatching_rotateBack {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    IsMatching (rotateBack p) := by
  apply matching_of_pair (noncrossing_rotateBack hp.1)
  intro x
  let y := mate hp (x + 1)
  have hy : (y - 1) + 1 = y := sub_add_cancel y 1
  refine ⟨y - 1, ⟨?_, ?_⟩, ?_⟩
  · intro he
    exact (mate_spec hp (x + 1)).1 (hy.symm.trans (congrArg (· + 1) he))
  · change p.r (x + 1) ((y - 1) + 1)
    rw [hy]
    exact (mate_spec hp (x + 1)).2
  · intro z hz
    have hz' : z + 1 ≠ x + 1 := fun he => hz.1 (add_right_cancel he)
    have hrel : p.r (x + 1) (z + 1) := hz.2
    exact add_right_cancel ((mate_eq hp hz' hrel).symm.trans hy.symm)

private theorem noncrossing_comap {n k : ℕ} {p : Setoid (Point n)} (hp : Noncrossing p)
    (e : Point k ↪o Point n) : Noncrossing (p.comap e) := by
  intro a b c d hab hbc hcd hac hbd
  exact hp _ _ _ _ (e.strictMono hab) (e.strictMono hbc) (e.strictMono hcd) hac hbd

private theorem matching_comap_of_closed {n k : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (e : Point k ↪o Point n) (hclosed : ∀ i, mate hp (e i) ∈ Set.range e) :
    IsMatching (p.comap e) := by
  apply matching_of_pair (noncrossing_comap hp.1 e)
  intro x
  obtain ⟨y, hy⟩ := hclosed x
  have hm := mate_spec hp (e x)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro h
    exact hm.1 (hy.symm.trans (congrArg e h))
  · change p.r (e x) (e y)
    exact hy.symm ▸ hm.2
  · intro z hz
    have hz' : e z ≠ e x := fun he => hz.1 (e.injective he)
    have hrel : p.r (e x) (e z) := hz.2
    exact e.injective ((mate_eq hp hz' hrel).symm.trans hy.symm)

private theorem local_matching {n k : ℕ} {p q : Setoid (Point n)} (hp : IsMatching p)
    (hle : p ≤ q) {b : Finset (Point n)} (hb : b ∈ blocks q) (hk : b.card = 2 * (k + 1)) :
    IsMatching (p.comap (b.orderEmbOfFin hk)) := by
  let e := b.orderEmbOfFin hk
  apply matching_comap_of_closed hp
  intro i
  rw [b.range_orderEmbOfFin hk]
  obtain ⟨x, hx⟩ := exists_block_rep hb
  have hi : e i ∈ b := b.orderEmbOfFin_mem hk i
  have hyr : q.r (e i) (mate hp (e i)) := hle (mate_spec hp (e i)).2
  rw [← hx] at hi
  change mate hp (e i) ∈ b
  exact hx ▸ mem_finitePartition_part.mpr (q.trans (mem_finitePartition_part.mp hi) hyr)

private theorem local_matching_and_rotation {n k : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) {b : Finset (Point n)} (hb : b ∈ blocks q)
    (hk : b.card = 2 * (k + 1)) :
    let localP := p.comap (b.orderEmbOfFin hk)
    IsMatching (rotateBack localP) ∧ localP ⊔ rotateBack localP = ⊤ := by
  let h := local_matching hp hle hb hk
  exact ⟨isMatching_rotateBack h, matching_sup_rotateBack_eq_top h⟩

private theorem block_mem_iff_rel {n : ℕ} {p : Setoid (Point n)} {b : Finset (Point n)}
    (hb : b ∈ blocks p) {x y : Point n} (hx : x ∈ b) : y ∈ b ↔ p.r x y := by
  have he := (finitePartition p).part_eq_of_mem hb hx
  rw [← he]
  exact mem_finitePartition_part

private theorem later_child_eq_interval {n : ℕ} {p : Setoid (Point n)} (hp : Noncrossing p)
    {b c : Finset (Point n)} (hb : b ∈ blocks p) (hc : c ∈ blocks p) (hbc : b ≠ c)
    {lo hi a : Point n} (hlo : IsLeast (↑c : Set (Point n)) lo)
    (hhi : IsGreatest (↑c : Set (Point n)) hi) (ha : a ∈ b) (hal : a < lo) :
    c = (b ∪ c).filter fun z => lo ≤ z ∧ z ≤ hi := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨fun hz => ⟨Or.inr hz, hlo.2 hz, hhi.2 hz⟩, ?_⟩
  rintro ⟨hz | hz, hzl, hzh⟩
  · have hnot : z ∉ c := fun hzc => hbc ((finitePartition p).eq_of_mem_parts hb hc hz hzc)
    have hlt : lo < z := lt_of_le_of_ne hzl (fun he => hnot (he ▸ hlo.1))
    have hgt : z < hi := lt_of_le_of_ne hzh (fun he => hnot (he.symm ▸ hhi.1))
    have hr := hp _ _ _ _ hal hlt hgt
      ((block_mem_iff_rel hb ha).mp hz) ((block_mem_iff_rel hc hlo.1).mp hhi.1)
    exact (hbc ((finitePartition p).eq_of_mem_parts hb hc
      ((block_mem_iff_rel hb ha).mpr hr) hlo.1)).elim
  · exact hz

private theorem evenChain_step_later_interval {n : ℕ} (p : EvenChain n) (i : Fin n) :
    ∃ b c : Finset (Point n), ∃ x y z : Point n,
      b ∈ blocks (p.val i.castSucc) ∧ c ∈ blocks (p.val i.castSucc) ∧ b ≠ c ∧
      b ∪ c ∈ blocks (p.val i.succ) ∧
      IsLeast (↑c : Set (Point n)) y ∧
      IsGreatest {u : Point n | u ∈ b ∧ u < y} x ∧
      c = (b ∪ c).filter (fun u => y ≤ u ∧ u ≤ z) := by
  obtain ⟨b, c, x, y, hb, hc, hne, hbc, hy, hx, _⟩ := parkingLabels_spec p i
  have hn := (finitePartition (p.val i.castSucc)).nonempty_of_mem_parts hc
  let z := c.max' hn
  refine ⟨b, c, x, y, z, hb, hc, hne, hbc, hy, hx, ?_⟩
  exact later_child_eq_interval (p.property.1 i.castSucc).1 hb hc hne hy
    (Finset.isGreatest_max' _ _) hx.1.1 hx.1.2

private def blockParam {n : ℕ} (b : Finset (Point n)) : ℕ := b.card / 2 - 1

private theorem card_blockParam {n : ℕ} {p q : Setoid (Point n)} (hp : IsMatching p)
    (hle : p ≤ q) {b : Finset (Point n)} (hb : b ∈ blocks q) :
    b.card = 2 * (blockParam b + 1) := by
  obtain ⟨k, hk⟩ := even_blocks_of_matching_le hp hle b hb
  have hpos := Finset.card_pos.mpr ((finitePartition q).nonempty_of_mem_parts hb)
  unfold blockParam
  omega

private def stitch {n : ℕ} (q : Setoid (Point n))
    (s : ∀ b : Finset (Point n), b ∈ blocks q → Setoid b) : Setoid (Point n) where
  r x y := ∃ b : Finset (Point n), ∃ hb : b ∈ blocks q, ∃ hx : x ∈ b, ∃ hy : y ∈ b,
    (s b hb).r ⟨x, hx⟩ ⟨y, hy⟩
  iseqv := by
    constructor
    · intro x
      have hb : (finitePartition q).part x ∈ blocks q :=
        (finitePartition q).part_mem.mpr (Finset.mem_univ _)
      have hx := (finitePartition q).mem_part (Finset.mem_univ x)
      exact ⟨_, hb, hx, hx, (s _ hb).refl ⟨x, hx⟩⟩
    · rintro x y ⟨b, hb, hx, hy, h⟩
      exact ⟨b, hb, hy, hx, (s b hb).symm h⟩
    · rintro x y z ⟨b, hb, hx, hy, h⟩ ⟨c, hc, hy', hz, h'⟩
      obtain rfl : b = c := (finitePartition q).eq_of_mem_parts hb hc hy hy'
      exact ⟨b, hb, hx, hz, (s b hb).trans h h'⟩

private theorem stitch_le {n : ℕ} (q : Setoid (Point n))
    (s : ∀ b : Finset (Point n), b ∈ blocks q → Setoid b) : stitch q s ≤ q := by
  rintro x y ⟨b, hb, hx, hy, _⟩
  exact (block_mem_iff_rel hb hx).mp hy

private theorem stitch_r_iff {n : ℕ} {q : Setoid (Point n)}
    (s : ∀ b : Finset (Point n), b ∈ blocks q → Setoid b)
    {b : Finset (Point n)} (hb : b ∈ blocks q) {x y : Point n} (hx : x ∈ b) (hy : y ∈ b) :
    (stitch q s).r x y ↔ (s b hb).r ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨c, hc, hx', hy', hr⟩
    obtain rfl : b = c := (finitePartition q).eq_of_mem_parts hb hc hx hx'
    exact hr
  · intro h
    exact ⟨b, hb, hx, hy, h⟩

private noncomputable def localRotation {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) (b : Finset (Point n)) (hb : b ∈ blocks q) : Setoid b :=
  let e := b.orderIsoOfFin (card_blockParam hp hle hb)
  (rotateBack (p.comap (b.orderEmbOfFin (card_blockParam hp hle hb)))).comap e.symm

private noncomputable def rotatedWithin {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) : Setoid (Point n) :=
  stitch q (localRotation hp hle)

private theorem localRotation_r_iff {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) {b : Finset (Point n)} (hb : b ∈ blocks q)
    (i j : Point (blockParam b)) :
    (rotatedWithin hp hle).r (b.orderIsoOfFin (card_blockParam hp hle hb) i).val
      (b.orderIsoOfFin (card_blockParam hp hle hb) j).val ↔
      (rotateBack (p.comap (b.orderEmbOfFin (card_blockParam hp hle hb)))).r i j := by
  let e := b.orderIsoOfFin (card_blockParam hp hle hb)
  let r := rotateBack (p.comap (b.orderEmbOfFin (card_blockParam hp hle hb)))
  change (rotatedWithin hp hle).r (e i).val (e j).val ↔ r.r i j
  rw [rotatedWithin, stitch_r_iff (localRotation hp hle) hb (e i).property (e j).property]
  change r.r (e.symm (e i)) (e.symm (e j)) ↔ r.r i j
  rw [e.symm_apply_apply, e.symm_apply_apply]

private theorem rotatedWithin_nonempty_matching {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) (hq : Noncrossing q) :
    IsMatching (rotatedWithin hp hle) := by
  let rot := rotatedWithin hp hle
  have hrot : rot ≤ q := stitch_le _ _
  apply matching_of_pair
  · intro a b c d hab hbc hcd hac hbd
    have habq := hq _ _ _ _ hab hbc hcd (hrot hac) (hrot hbd)
    let B := (finitePartition q).part a
    have hB : B ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
    let hcard := card_blockParam hp hle hB
    let e := B.orderIsoOfFin hcard
    let za := e.symm ⟨a, (finitePartition q).mem_part (Finset.mem_univ _)⟩
    let zb := e.symm ⟨b, mem_finitePartition_part.mpr habq⟩
    let zc := e.symm ⟨c, mem_finitePartition_part.mpr (hrot hac)⟩
    let zd := e.symm ⟨d, mem_finitePartition_part.mpr (q.trans habq (hrot hbd))⟩
    have eA : (e za).val = a := congrArg Subtype.val (e.apply_symm_apply _)
    have eB : (e zb).val = b := congrArg Subtype.val (e.apply_symm_apply _)
    have eC : (e zc).val = c := congrArg Subtype.val (e.apply_symm_apply _)
    have eD : (e zd).val = d := congrArg Subtype.val (e.apply_symm_apply _)
    have hab' : za < zb := e.lt_iff_lt.mp (by change (e za).val < (e zb).val; rwa [eA, eB])
    have hbc' : zb < zc := e.lt_iff_lt.mp (by change (e zb).val < (e zc).val; rwa [eB, eC])
    have hcd' : zc < zd := e.lt_iff_lt.mp (by change (e zc).val < (e zd).val; rwa [eC, eD])
    have hloc := (local_matching_and_rotation hp hle hB hcard).1.1
    have iffLocal := localRotation_r_iff hp hle hB
    rw [← eA, ← eC, iffLocal] at hac
    rw [← eB, ← eD, iffLocal] at hbd
    rw [← eA, ← eB, iffLocal]
    exact hloc _ _ _ _ hab' hbc' hcd' hac hbd
  · intro x
    let b := (finitePartition q).part x
    have hb : b ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
    let hcard := card_blockParam hp hle hb
    let e := b.orderIsoOfFin hcard
    let i := e.symm ⟨x, (finitePartition q).mem_part (Finset.mem_univ _)⟩
    have hx : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    have hloc := (local_matching_and_rotation hp hle hb hcard).1
    obtain ⟨j, ⟨hne, hr⟩, huniq⟩ := existsUnique_mate hloc i
    refine ⟨(e j).val, ⟨?_, ?_⟩, ?_⟩
    · intro he
      exact hne (e.injective (Subtype.ext (he.trans hx.symm)))
    · rw [← hx, localRotation_r_iff hp hle hb]
      exact hr
    · intro y hy
      let k := e.symm ⟨y, mem_finitePartition_part.mpr (hrot hy.2)⟩
      have hy' : (e k).val = y := congrArg Subtype.val (e.apply_symm_apply _)
      have hk : k ≠ i := fun he => hy.1 (hy'.symm.trans ((congrArg (fun z => (e z).val) he).trans hx))
      have hkr := hy.2
      rw [← hx, ← hy', localRotation_r_iff hp hle hb] at hkr
      exact hy'.symm.trans (congrArg (fun z => (e z).val) (huniq k ⟨hk, hkr⟩))

private theorem sup_rotatedWithin {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) : p ⊔ rotatedWithin hp hle = q := by
  have hsub : rotatedWithin hp hle ≤ q := stitch_le _ _
  apply le_antisymm (sup_le hle hsub)
  intro x y hxy
  let b := (finitePartition q).part x
  have hb : b ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  let hc := card_blockParam hp hle hb
  let e := b.orderIsoOfFin hc
  let i := e.symm ⟨x, (finitePartition q).mem_part (Finset.mem_univ _)⟩
  let j := e.symm ⟨y, mem_finitePartition_part.mpr hxy⟩
  have hx : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
  have hy : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply _)
  let r := p.comap (b.orderEmbOfFin hc)
  let t := (p ⊔ rotatedWithin hp hle).comap (b.orderEmbOfFin hc)
  have hleft : p ≤ p ⊔ rotatedWithin hp hle := le_sup_left
  have hright : rotatedWithin hp hle ≤ p ⊔ rotatedWithin hp hle := le_sup_right
  have hrt : r ≤ t := fun _ _ h => hleft h
  have hrot : rotateBack r ≤ t := fun a c h =>
    hright ((localRotation_r_iff hp hle hb a c).mpr h)
  have htop : (⊤ : Setoid (Point (blockParam b))) ≤ t :=
    (local_matching_and_rotation hp hle hb hc).2 ▸ sup_le hrt hrot
  have hr : t.r i j := htop trivial
  change (p ⊔ rotatedWithin hp hle).r (e i).val (e j).val at hr
  simpa only [hx, hy] using hr

private noncomputable def necklaceJoin_chain_if_noncrossing {n : ℕ} (m : Necklace n)
    (h : ∀ i, Noncrossing (necklaceJoin m i)) : EvenChain n :=
  ⟨necklaceJoin m, fun i => ⟨h i, necklaceJoin_even m i, necklaceJoin_card m i⟩,
    necklaceJoin_step m⟩

private theorem evenChain_refines {n : ℕ} (p : EvenChain n) (i j : Fin (n + 1)) (h : i ≤ j) :
    p.val i ≤ p.val j := by
  induction j using Fin.induction with
  | zero =>
    have he : i = 0 := Fin.le_zero_iff.mp h
    rw [he]
  | succ k ih =>
    by_cases he : i = k.succ
    · rw [he]
    · have hlt : i < k.succ := lt_of_le_of_ne h he
      have hle : i ≤ k.castSucc := Nat.le_of_lt_succ hlt
      exact (ih hle).trans (p.property.2 k)

private theorem evenChain_stage_lift {n : ℕ} (p : EvenChain n) (i : Fin (n + 1)) :
    ∃ q : Setoid (Point n), IsMatching q ∧ p.val 0 ⊔ q = p.val i := by
  have hp := evenChain_first_matching p
  have hle := evenChain_refines p 0 i (Fin.zero_le i)
  exact ⟨rotatedWithin hp hle, rotatedWithin_nonempty_matching hp hle (p.property.1 i).1,
    sup_rotatedWithin hp hle⟩

private theorem rotatedWithin_self {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    rotatedWithin hp le_rfl = p := by
  have hr := rotatedWithin_nonempty_matching hp (le_rfl : p ≤ p) hp.1
  have hsub : rotatedWithin hp le_rfl ≤ p := stitch_le _ _
  apply eq_of_le_of_card_blocks hsub
  rw [matching_card_blocks hr, matching_card_blocks hp]

private theorem rotatedWithin_top {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) :
    rotatedWithin hp (le_top : p ≤ ⊤) = rotateBack p := by
  let u : Finset (Point n) := Finset.univ
  have hu : u ∈ blocks (⊤ : Setoid (Point n)) := by
    have hpart : (finitePartition (⊤ : Setoid (Point n))).part 0 = u := by
      ext z
      simp only [mem_finitePartition_part, u, Finset.mem_univ, iff_true]
      trivial
    exact hpart ▸ (finitePartition (⊤ : Setoid (Point n))).part_mem.mpr (Finset.mem_univ 0)
  let hc := card_blockParam hp (le_top : p ≤ ⊤) hu
  let e := u.orderIsoOfFin hc
  have hn : 2 * (blockParam u + 1) = 2 * (n + 1) := by
    rw [← hc]
    simp only [u, Finset.card_univ, Fintype.card_fin]
  have eval (i : Point (blockParam u)) : (e i).val = Fin.cast hn i := by
    rw [show (e i).val = u.orderEmbOfFin hc i from rfl, Finset.orderEmbOfFin_apply]
    have hs : u.sort = List.finRange (2 * (n + 1)) := Fin.sort_univ _
    simp only [hs]
    have hi : i.val < (List.finRange (2 * (n + 1))).length := by
      rw [List.length_finRange, ← hn]
      exact i.isLt
    change (List.finRange (2 * (n + 1)))[i.val]'hi = Fin.cast hn i
    exact (List.getElem_finRange hi).trans (Fin.ext rfl)
  have eadd (i : Point (blockParam u)) : (e (i + 1)).val = (e i).val + 1 := by
    rw [eval, eval]
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_add, Fin.val_one', hn]
  ext x y
  let i := e.symm ⟨x, Finset.mem_univ x⟩
  let j := e.symm ⟨y, Finset.mem_univ y⟩
  have hx : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
  have hy : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply _)
  rw [← hx, ← hy, localRotation_r_iff hp (le_top : p ≤ ⊤) hu]
  change p.r (e (i + 1)).val (e (j + 1)).val ↔ p.r ((e i).val + 1) ((e j).val + 1)
  rw [eadd, eadd]

private theorem evenChain_stage_lift_endpoints {n : ℕ} (p : EvenChain n) :
    let m (i : Fin (n + 1)) :=
      rotatedWithin (evenChain_first_matching p) (evenChain_refines p 0 i (Fin.zero_le i))
    m 0 = p.val 0 ∧ m (Fin.last n) = rotateBack (m 0) := by
  dsimp only
  constructor
  · exact rotatedWithin_self (evenChain_first_matching p)
  · rw [rotatedWithin_self]
    have he := evenChain_last_top p
    have matchesTop (q : Setoid (Point n)) (h : p.val 0 ≤ q) (hq : q = ⊤) :
        rotatedWithin (evenChain_first_matching p) h = rotateBack (p.val 0) := by
      subst q
      exact rotatedWithin_top (evenChain_first_matching p)
    exact matchesTop _ _ he

private theorem block_eq_pair {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p) (x : Point n) :
    (finitePartition p).part x = {x, mate hp x} := by
  ext y
  simp only [mem_finitePartition_part, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr (mate_eq hp he h).symm
  · intro h
    rcases h with he | he
    · exact he.symm ▸ p.refl x
    · exact he.symm ▸ (mate_spec hp x).2

private theorem matching_part_mem_iff_same_mate {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (x : Point n) :
    (finitePartition p).part x ∈ blocks q ↔ mate hp x = mate hq x := by
  constructor
  · intro hb
    have he := (finitePartition q).part_eq_of_mem hb
      ((finitePartition p).mem_part (Finset.mem_univ x))
    have hr : q.r x (mate hp x) := mem_finitePartition_part.mp
      (he.symm ▸ mem_finitePartition_part.mpr (mate_spec hp x).2)
    exact (mate_eq hq (mate_spec hp x).1 hr).symm
  · intro he
    have hpart : (finitePartition p).part x = (finitePartition q).part x := by
      rw [block_eq_pair hp, block_eq_pair hq, he]
    exact hpart.symm ▸ (finitePartition q).part_mem.mpr (Finset.mem_univ _)

private theorem twice_changed_blocks_eq_changed_points {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) :
    2 * (blocks p \ blocks q).card =
      (Finset.univ.filter fun x => mate hp x ≠ mate hq x).card := by
  have he : (blocks p \ blocks q).biUnion id =
      Finset.univ.filter fun x => mate hp x ≠ mate hq x := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, hx⟩
      have ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
      have hpart := (finitePartition p).part_eq_of_mem hb1 hx
      exact fun he => hb2 (hpart ▸ (matching_part_mem_iff_same_mate hp hq x).mpr he)
    · intro hn
      refine ⟨(finitePartition p).part x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (finitePartition p).part_mem.mpr (Finset.mem_univ _)
      · exact fun h => hn ((matching_part_mem_iff_same_mate hp hq x).mp h)
      · exact (finitePartition p).mem_part (Finset.mem_univ _)
  have hdis : (↑(blocks p \ blocks q) : Set (Finset (Point n))).PairwiseDisjoint id :=
    fun a ha b hb hab => (finitePartition p).disjoint (Finset.mem_sdiff.mp ha).1
      (Finset.mem_sdiff.mp hb).1 hab
  rw [← he, Finset.card_biUnion hdis]
  change 2 * (blocks p \ blocks q).card = ∑ b ∈ blocks p \ blocks q, b.card
  have hsize (a : Finset (Point n)) (ha : a ∈ blocks p \ blocks q) :
      a.card = 2 := hp.2 a (Finset.mem_sdiff.mp ha).1
  rw [Finset.sum_congr rfl hsize, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  rfl

private theorem isFlip_iff_four_changed_points {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) :
    IsFlip p q ↔ (Finset.univ.filter fun x => mate hp x ≠ mate hq x).card = 4 := by
  have he : (Finset.univ.filter fun x => mate hq x ≠ mate hp x) =
      Finset.univ.filter fun x => mate hp x ≠ mate hq x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
  have hfor := twice_changed_blocks_eq_changed_points hp hq
  have hrev := twice_changed_blocks_eq_changed_points hq hp
  rw [he] at hrev
  unfold IsFlip
  omega

private def clockwiseBetween {n : ℕ} (a z b : Point n) : Prop :=
  if a < b then a < z ∧ z < b else a < z ∨ z < b

private def cycleEdge {n : ℕ} (s : Finset (Point n)) (a b : Point n) : Prop :=
  a ∈ s ∧ b ∈ s ∧ ∀ z ∈ s, ¬ clockwiseBetween a z b

private theorem clockwise_asymmetric {n : ℕ} {a b c : Point n} (h : b ≠ c) :
    clockwiseBetween a b c ∨ clockwiseBetween a c b := by
  have hval : b.val ≠ c.val := fun he => h (Fin.ext he)
  unfold clockwiseBetween
  split_ifs <;> simp only [Fin.lt_def] at * <;> omega

private theorem cycleEdge_unique {n : ℕ} {s : Finset (Point n)} {a b c : Point n}
    (hb : cycleEdge s a b) (hc : cycleEdge s a c) : b = c := by
  by_contra hn
  exact (clockwise_asymmetric hn).elim (hc.2.2 b hb.2.1) (hb.2.2 c hc.2.1)

private theorem cycleEdge_of_orderIso {n k : ℕ} {s : Finset (Point n)}
    (hk : s.card = 2 * (k + 1)) (i : Point k) :
    cycleEdge s (s.orderIsoOfFin hk i).val (s.orderIsoOfFin hk (i + 1)).val := by
  let e := s.orderIsoOfFin hk
  refine ⟨(e i).2, (e (i + 1)).2, ?_⟩
  intro z hz h
  let j := e.symm ⟨z, hz⟩
  have hj : (e j).val = z := congrArg Subtype.val (e.apply_symm_apply _)
  have ord (a b : Point k) : (e a).val < (e b).val ↔ a < b := e.lt_iff_lt
  rw [← hj] at h
  change clockwiseBetween (e i).val (e j).val (e (i + 1)).val at h
  unfold clockwiseBetween at h
  simp only [ord] at h
  have hone : (1 : Point k).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  by_cases hi : i.val + 1 < 2 * (k + 1)
  · have hs : (i + 1).val = i.val + 1 := by
      rw [Fin.val_add, hone, Nat.mod_eq_of_lt hi]
    have hlt : i < i + 1 := show i.val < (i + 1).val by omega
    rw [if_pos hlt] at h
    change i.val < j.val ∧ j.val < (i + 1).val at h
    omega
  · have hs : (i + 1).val = 0 := by
      have he : i.val + 1 = 2 * (k + 1) := by have := i.isLt; omega
      rw [Fin.val_add, hone, he, Nat.mod_self]
    have hlt : ¬ i < i + 1 := show ¬ i.val < (i + 1).val by omega
    rw [if_neg hlt] at h
    change i.val < j.val ∨ j.val < (i + 1).val at h
    have := j.isLt
    have := i.isLt
    omega

private noncomputable def partitionNext {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) (x : Point n) : Point n :=
  let b := (finitePartition q).part x
  let hb : b ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  let e := b.orderIsoOfFin (card_blockParam hp hle hb)
  (e (e.symm ⟨x, (finitePartition q).mem_part (Finset.mem_univ _)⟩ + 1)).val

private theorem partitionNext_edge {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) {b : Finset (Point n)} (hb : b ∈ blocks q)
    {x : Point n} (hx : x ∈ b) : cycleEdge b x (partitionNext hp hle x) := by
  obtain rfl : (finitePartition q).part x = b := (finitePartition q).part_eq_of_mem hb hx
  let b := (finitePartition q).part x
  let e := b.orderIsoOfFin (card_blockParam hp hle hb)
  let i := e.symm ⟨x, hx⟩
  have he : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
  have hr := cycleEdge_of_orderIso (card_blockParam hp hle hb) i
  change cycleEdge b (e i).val (partitionNext hp hle x) at hr
  rwa [he] at hr

private theorem partitionNext_rel {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) (x : Point n) : q.r x (partitionNext hp hle x) := by
  let b := (finitePartition q).part x
  have hb : b ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  have hx : x ∈ b := (finitePartition q).mem_part (Finset.mem_univ _)
  exact (block_mem_iff_rel hb hx).mp (partitionNext_edge hp hle hb hx).2.1

private theorem rotatedWithin_r_iff_partitionNext {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hle : p ≤ q) (x y : Point n) :
    (rotatedWithin hp hle).r x y ↔ p.r (partitionNext hp hle x) (partitionNext hp hle y) := by
  by_cases hxy : q.r x y
  · let b := (finitePartition q).part x
    have hb : b ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
    have hx : x ∈ b := (finitePartition q).mem_part (Finset.mem_univ _)
    have hy : y ∈ b := mem_finitePartition_part.mpr hxy
    let e := b.orderIsoOfFin (card_blockParam hp hle hb)
    let i := e.symm ⟨x, hx⟩
    let j := e.symm ⟨y, hy⟩
    have hxi : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    have hyj : (e j).val = y := congrArg Subtype.val (e.apply_symm_apply _)
    have hy' : partitionNext hp hle y = (e (j + 1)).val := by
      apply cycleEdge_unique (partitionNext_edge hp hle hb hy)
      have he := cycleEdge_of_orderIso (card_blockParam hp hle hb) j
      change cycleEdge b (e j).val (e (j + 1)).val at he
      simpa only [hyj] using he
    have hx' : partitionNext hp hle x = (e (i + 1)).val := rfl
    rw [hx', hy', ← hxi, ← hyj, localRotation_r_iff hp hle hb]
    rfl
  · have hrot : rotatedWithin hp hle ≤ q := stitch_le _ _
    have hpnot : ¬ p.r (partitionNext hp hle x) (partitionNext hp hle y) := by
      intro hr
      exact hxy (q.trans (partitionNext_rel hp hle x)
        (q.trans (hle hr) (q.symm (partitionNext_rel hp hle y))))
    exact iff_of_false (fun h => hxy (hrot h)) hpnot

private theorem left_child_before {n : ℕ} {b c : Finset (Point n)} {x lo hi : Point n}
    (hcx : c = (b ∪ c).filter (fun z => lo ≤ z ∧ z ≤ hi)) (hd : Disjoint b c)
    (hx : IsGreatest {z : Point n | z ∈ b ∧ z < lo} x)
    {z t : Point n} (hz : z ∈ b) (ht : t ∈ c) (hzt : z < t) : z ≤ x := by
  have ht' := (Finset.mem_filter.mp (hcx ▸ ht)).2
  have hzl : z < lo := by
    by_contra hn
    have hzc : z ∈ c := hcx.symm ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ hz, le_of_not_gt hn, hzt.le.trans ht'.2⟩
    exact Finset.disjoint_left.mp hd hz hzc
  exact hx.2 ⟨hz, hzl⟩

private theorem cycleEdge_left_unchanged {n : ℕ} {b c : Finset (Point n)} {x lo hi u v : Point n}
    (hcx : c = (b ∪ c).filter (fun z => lo ≤ z ∧ z ≤ hi)) (hd : Disjoint b c)
    (hx : IsGreatest {z : Point n | z ∈ b ∧ z < lo} x)
    (he : cycleEdge b u v) (hux : u ≠ x) : cycleEdge (b ∪ c) u v := by
  refine ⟨Finset.mem_union_left _ he.1, Finset.mem_union_left _ he.2.1, ?_⟩
  intro t ht hat
  rcases Finset.mem_union.mp ht with htb | htc
  · exact he.2.2 t htb hat
  have hxt : x < t := hx.1.2.trans_le ((Finset.mem_filter.mp (hcx ▸ htc)).2.1)
  have hnot := he.2.2 x hx.1.1
  have hbound (h : u < t) : u ≤ x := left_child_before hcx hd hx he.1 htc h
  unfold clockwiseBetween at hat hnot
  split_ifs at hat hnot with huv
  · have hle := hbound hat.1
    exact hux (le_antisymm hle (le_of_not_gt fun h => hnot ⟨h, hxt.trans hat.2⟩))
  · rcases hat with hut | htv
    · have hle := hbound hut
      exact hux (le_antisymm hle (le_of_not_gt (fun h => hnot (Or.inl h))))
    · exact hnot (Or.inr (hxt.trans htv))

private theorem cycleEdge_right_unchanged {n : ℕ} {b c : Finset (Point n)} {lo hi u v : Point n}
    (hcx : c = (b ∪ c).filter (fun z => lo ≤ z ∧ z ≤ hi))
    (hhi : IsGreatest (↑c : Set (Point n)) hi)
    (he : cycleEdge c u v) (huh : u ≠ hi) : cycleEdge (b ∪ c) u v := by
  have huv : u < v := by
    by_contra hn
    have hlu := lt_of_le_of_ne (hhi.2 he.1) huh
    exact he.2.2 hi hhi.1 (by simp [clockwiseBetween, hn, hlu])
  refine ⟨Finset.mem_union_right _ he.1, Finset.mem_union_right _ he.2.1, ?_⟩
  intro t ht hat
  have hh : ¬ t ∈ c := fun ht' => he.2.2 t ht' hat
  have hut : u < t ∧ t < v := by simpa only [clockwiseBetween, if_pos huv] using hat
  have hul := (Finset.mem_filter.mp (hcx ▸ he.1)).2.1
  have hvh := (Finset.mem_filter.mp (hcx ▸ he.2.1)).2.2
  exact hh (hcx.symm ▸ Finset.mem_filter.mpr ⟨ht, hul.trans hut.1.le, hut.2.le.trans hvh⟩)

private theorem cycleEdge_last_left {n : ℕ} {b c : Finset (Point n)} {x lo : Point n}
    (hlo : IsLeast (↑c : Set (Point n)) lo)
    (hx : IsGreatest {z : Point n | z ∈ b ∧ z < lo} x) :
    cycleEdge (b ∪ c) x lo := by
  refine ⟨Finset.mem_union_left _ hx.1.1, Finset.mem_union_right _ hlo.1, ?_⟩
  intro t ht hat
  have hxt : x < t ∧ t < lo := by simpa only [clockwiseBetween, if_pos hx.1.2] using hat
  rcases Finset.mem_union.mp ht with Hb | Hc
  · exact (not_lt_of_ge (hx.2 ⟨Hb, hxt.2⟩)) hxt.1
  · exact (not_lt_of_ge (hlo.2 Hc)) hxt.2

private theorem cycleEdge_last_right {n : ℕ} {b c : Finset (Point n)} {x lo hi v : Point n}
    (hcx : c = (b ∪ c).filter (fun z => lo ≤ z ∧ z ≤ hi)) (hd : Disjoint b c)
    (hhi : IsGreatest (↑c : Set (Point n)) hi)
    (hx : IsGreatest {z : Point n | z ∈ b ∧ z < lo} x)
    (hev : cycleEdge b x v) : cycleEdge (b ∪ c) hi v := by
  have hlohi : lo ≤ hi := (Finset.mem_filter.mp (hcx ▸ hhi.1)).2.1
  have hxhi := hx.1.2.trans_le hlohi
  have hside : hi < v ∨ v ≤ x := by
    rcases lt_or_ge hi v with h | h
    · exact Or.inl h
    · exact Or.inr (left_child_before hcx hd hx hev.2.1 hhi.1
        (lt_of_le_of_ne h (fun H => Finset.disjoint_left.mp hd (H ▸ hev.2.1) hhi.1)))
  refine ⟨Finset.mem_union_right _ hhi.1, Finset.mem_union_left _ hev.2.1, ?_⟩
  intro t ht hat
  have hb (htb : t ∈ b) : ¬ clockwiseBetween hi t v := by
    intro ht'
    apply hev.2.2 t htb
    rcases hside with hh | hh
    · have htv : hi < t ∧ t < v := by simpa only [clockwiseBetween, if_pos hh] using ht'
      simpa only [clockwiseBetween, if_pos (hxhi.trans hh)] using ⟨hxhi.trans htv.1, htv.2⟩
    · have htv : hi < t ∨ t < v := by
        simpa only [clockwiseBetween, if_neg (not_lt_of_ge (hh.trans hxhi.le))] using ht'
      simpa only [clockwiseBetween, if_neg (not_lt_of_ge hh)] using
        htv.imp (fun ht' => hxhi.trans ht') id
  rcases Finset.mem_union.mp ht with htb | htc
  · exact hb htb hat
  · have hth := hhi.2 htc
    have hlt := hx.1.2.trans_le ((Finset.mem_filter.mp (hcx ▸ htc)).2.1)
    rcases hside with hh | hh
    · have htv : hi < t ∧ t < v := by simpa only [clockwiseBetween, if_pos hh] using hat
      exact (not_lt_of_ge hth) htv.1
    · have htv : hi < t ∨ t < v := by
        simpa only [clockwiseBetween, if_neg (not_lt_of_ge (hh.trans hxhi.le))] using hat
      exact htv.elim (not_lt_of_ge hth) (not_lt_of_ge (hh.trans hlt.le))

private theorem cycleEdge_max_min {n : ℕ} {c : Finset (Point n)} {lo hi : Point n}
    (hlo : IsLeast (↑c : Set (Point n)) lo) (hhi : IsGreatest (↑c : Set (Point n)) hi) :
    cycleEdge c hi lo := by
  refine ⟨hhi.1, hlo.1, ?_⟩
  intro t ht
  simp only [clockwiseBetween, if_neg (not_lt_of_ge (hlo.2 hhi.1))]
  exact not_or.mpr ⟨not_lt_of_ge (hhi.2 ht), not_lt_of_ge (hlo.2 ht)⟩

private theorem partitionNext_after_merge {n : ℕ} {p q r : Setoid (Point n)}
    (hp : IsMatching p) (hpq : p ≤ q) (hpr : p ≤ r) (hqr : q ≤ r)
    (hcard : (blocks q).card = (blocks r).card + 1)
    {b c : Finset (Point n)} (hb : b ∈ blocks q) (hc : c ∈ blocks q) (hbc : b ≠ c)
    (hu : b ∪ c ∈ blocks r) {x lo hi : Point n}
    (hlo : IsLeast (↑c : Set (Point n)) lo) (hhi : IsGreatest (↑c : Set (Point n)) hi)
    (hx : IsGreatest {z : Point n | z ∈ b ∧ z < lo} x)
    (hcx : c = (b ∪ c).filter (fun z => lo ≤ z ∧ z ≤ hi))
    (t : Point n) :
    partitionNext hp hpr t = partitionNext hp hpq (Equiv.swap x hi t) := by
  have hd : Disjoint b c := (finitePartition q).disjoint hb hc hbc
  by_cases htx : t = x
  · subst t
    rw [Equiv.swap_apply_left]
    exact (cycleEdge_unique (partitionNext_edge hp hpr hu (Finset.mem_union_left _ hx.1.1))
      (cycleEdge_last_left hlo hx)).trans
      (cycleEdge_unique (partitionNext_edge hp hpq hc hhi.1) (cycleEdge_max_min hlo hhi)).symm
  by_cases hth : t = hi
  · subst t
    rw [Equiv.swap_apply_right]
    exact cycleEdge_unique (partitionNext_edge hp hpr hu (Finset.mem_union_right _ hhi.1))
      (cycleEdge_last_right hcx hd hhi hx (partitionNext_edge hp hpq hb hx.1.1))
  rw [Equiv.swap_apply_of_ne_of_ne htx hth]
  by_cases htb : t ∈ b
  · exact cycleEdge_unique (partitionNext_edge hp hpr hu (Finset.mem_union_left _ htb))
      (cycleEdge_left_unchanged hcx hd hx (partitionNext_edge hp hpq hb htb) htx)
  by_cases htc : t ∈ c
  · exact cycleEdge_unique (partitionNext_edge hp hpr hu (Finset.mem_union_right _ htc))
      (cycleEdge_right_unchanged hcx hhi (partitionNext_edge hp hpq hc htc) hth)
  let d := (finitePartition q).part t
  have hdq : d ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  have htd : t ∈ d := (finitePartition q).mem_part (Finset.mem_univ _)
  have hdb : d ≠ b := fun he => htb (he ▸ htd)
  have hdc : d ≠ c := fun he => htc (he ▸ htd)
  have hparts : blocks r = insert (b ∪ c) (((blocks q).erase b).erase c) :=
    parts_after_merge (finitePartition_mono hqr) hcard hb hc hbc hu
  have hdr : d ∈ blocks r := by
    rw [hparts]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdc, Finset.mem_erase.mpr ⟨hdb, hdq⟩⟩)
  exact cycleEdge_unique (partitionNext_edge hp hpr hdr htd) (partitionNext_edge hp hpq hdq htd)

private theorem comap_swap_isFlip {n : ℕ} {p q : Setoid (Point n)} (hp : IsMatching p)
    (hq : IsMatching q) {a b : Point n} (hab : ¬ p.r a b)
    (heq : q = p.comap (Equiv.swap a b)) : IsFlip p q := by
  let e := Equiv.swap a b
  let u := mate hp a
  let v := mate hp b
  have hne : a ≠ b := by
    intro he
    exact hab (he ▸ p.refl a)
  have hau : a ≠ u := (mate_spec hp a).1.symm
  have hbv : b ≠ v := (mate_spec hp b).1.symm
  have hub : u ≠ b := fun he => hab (he ▸ (mate_spec hp a).2)
  have hva : v ≠ a := fun he => hab (p.symm (he ▸ (mate_spec hp b).2))
  have huv : u ≠ v := fun he => hne ((mate_involutive hp).injective he)
  have hma (x : Point n) : mate hq x = e (mate hp (e x)) := by
    have hu := (mate_spec hp (e x)).1
    have hm := (mate_spec hp (e x)).2
    apply mate_eq hq
    · intro he
      exact hu ((Equiv.swap_apply_self a b (mate hp (e x))).symm.trans (congrArg e he))
    · rw [heq]
      change p.r (e x) (e (e (mate hp (e x))))
      simpa only [e, Equiv.swap_apply_self] using hm
  have hqa : mate hq a = v := by
    rw [hma, show e a = b from Equiv.swap_apply_left a b]
    exact Equiv.swap_apply_of_ne_of_ne hva hbv.symm
  have hqb : mate hq b = u := by
    rw [hma, show e b = a from Equiv.swap_apply_right a b]
    exact Equiv.swap_apply_of_ne_of_ne hau.symm hub
  have hqu : mate hq u = b := by
    have h := mate_involutive hq b
    rwa [hqb] at h
  have hqv : mate hq v = a := by
    have h := mate_involutive hq a
    rwa [hqa] at h
  have hunchanged (t : Point n) (hta : t ≠ a) (htb : t ≠ b) (htu : t ≠ u) (htv : t ≠ v) :
      mate hq t = mate hp t := by
    have hta' : mate hp t ≠ a := by
      intro he
      exact htu ((mate_involutive hp t).symm.trans (congrArg (mate hp) he))
    have htb' : mate hp t ≠ b := by
      intro he
      exact htv ((mate_involutive hp t).symm.trans (congrArg (mate hp) he))
    rw [hma, show e t = t from Equiv.swap_apply_of_ne_of_ne hta htb,
      show e (mate hp t) = mate hp t from Equiv.swap_apply_of_ne_of_ne hta' htb']
  apply (isFlip_iff_four_changed_points hp hq).mpr
  apply Finset.card_eq_four.mpr
  refine ⟨a, b, u, v, hne, hau, hva.symm, hub.symm, hbv, huv, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hm
    by_contra ht
    push Not at ht
    exact hm (hunchanged t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2).symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact hqa.symm ▸ huv
    · exact hqb.symm ▸ huv.symm
    · exact hqu.symm ▸ (mate_involutive hp a).symm ▸ hne
    · exact hqv.symm ▸ (mate_involutive hp b).symm ▸ hne.symm

private noncomputable def chainMatching {n : ℕ} (p : EvenChain n) (i : Fin (n + 1)) :
    Setoid (Point n) :=
  rotatedWithin (evenChain_first_matching p) (evenChain_refines p 0 i (Fin.zero_le i))

private theorem chainMatching_isMatching {n : ℕ} (p : EvenChain n) (i : Fin (n + 1)) :
    IsMatching (chainMatching p i) :=
  rotatedWithin_nonempty_matching (evenChain_first_matching p)
    (evenChain_refines p 0 i (Fin.zero_le i)) (p.property.1 i).1

private theorem chainMatching_flip {n : ℕ} (p : EvenChain n) (i : Fin n) :
    IsFlip (chainMatching p i.castSucc) (chainMatching p i.succ) := by
  obtain ⟨b, c, x, lo, hb, hc, hbc, hu, hlo, hx, _⟩ := parkingLabels_spec p i
  let hi := c.max' ((finitePartition (p.val i.castSucc)).nonempty_of_mem_parts hc)
  have hhi : IsGreatest (↑c : Set (Point n)) hi := Finset.isGreatest_max' _ _
  have hciv := later_child_eq_interval (p.property.1 i.castSucc).1 hb hc hbc
    hlo hhi hx.1.1 hx.1.2
  have hd : Disjoint b c := (finitePartition (p.val i.castSucc)).disjoint hb hc hbc
  have hmiss : ¬ (chainMatching p i.castSucc).r x hi := by
    intro hr
    have hle : chainMatching p i.castSucc ≤ p.val i.castSucc := stitch_le _ _
    exact Finset.disjoint_left.mp hd ((block_mem_iff_rel hb hx.1.1).mpr (hle hr)) hhi.1
  apply comap_swap_isFlip (chainMatching_isMatching p i.castSucc) (chainMatching_isMatching p i.succ) hmiss
  ext t u
  let m := evenChain_first_matching p
  let h0 := evenChain_refines p 0 i.castSucc (Fin.zero_le _)
  let h1 := evenChain_refines p 0 i.succ (Fin.zero_le _)
  change (rotatedWithin m h1).r t u ↔ (rotatedWithin m h0).r (Equiv.swap x hi t) (Equiv.swap x hi u)
  rw [rotatedWithin_r_iff_partitionNext, rotatedWithin_r_iff_partitionNext,
    partitionNext_after_merge m h0 h1 (p.property.2 i) (evenChain_step p i) hb hc hbc hu hlo hhi hx hciv,
    partitionNext_after_merge m h0 h1 (p.property.2 i) (evenChain_step p i) hb hc hbc hu hlo hhi hx hciv]

private noncomputable def chainToNecklace {n : ℕ} (p : EvenChain n) : Necklace n :=
  ⟨chainMatching p, chainMatching_isMatching p, chainMatching_flip p,
    (evenChain_stage_lift_endpoints p).2⟩

private theorem join_chainToNecklace {n : ℕ} (p : EvenChain n) (i : Fin (n + 1)) :
    necklaceJoin (chainToNecklace p) i = p.val i := by
  change chainMatching p 0 ⊔ chainMatching p i = p.val i
  have h : chainMatching p 0 = p.val 0 := (evenChain_stage_lift_endpoints p).1
  rw [h]
  exact sup_rotatedWithin (evenChain_first_matching p) (evenChain_refines p 0 i (Fin.zero_le _))

private theorem chainToNecklace_injective {n : ℕ} :
    Function.Injective (chainToNecklace (n := n)) := by
  intro p q h
  apply Subtype.ext
  funext i
  rw [← join_chainToNecklace p i, h, join_chainToNecklace q i]

private theorem changed_of_changed_mate {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) {x : Point n}
    (h : mate hp x ≠ mate hq x) : mate hp (mate hp x) ≠ mate hq (mate hp x) := by
  intro he
  rw [mate_involutive hp x] at he
  exact h ((mate_involutive hq (mate hp x)).symm.trans (congrArg (mate hq) he.symm))

private theorem ordered_pairings {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    {a b c d : Point n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hclosed : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d →
      mate hp x = a ∨ mate hp x = b ∨ mate hp x = c ∨ mate hp x = d) :
    (p.r a b ∧ p.r c d) ∨ (p.r a d ∧ p.r b c) := by
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  have hinv := mate_involutive hp
  have hmaa := (mate_spec hp a).1
  have hmbb := (mate_spec hp b).1
  have hmcc := (mate_spec hp c).1
  have ha := (hclosed a (Or.inl rfl)).resolve_left hmaa
  rcases ha with h | h | h
  · have hmb : mate hp b = a := by
      have hh := hinv a
      rwa [h] at hh
    have hc := hclosed c (Or.inr (Or.inr (Or.inl rfl)))
    have hnca : mate hp c ≠ a := by
      intro he
      exact hbc.ne (hinv.injective (he.trans hmb.symm)).symm
    have hncb : mate hp c ≠ b := by
      intro he
      exact hac.ne (hinv.injective (he.trans h.symm)).symm
    have hmc := (((hc.resolve_left hnca).resolve_left hncb).resolve_left hmcc)
    exact Or.inl ⟨h ▸ (mate_spec hp a).2, hmc ▸ (mate_spec hp c).2⟩
  · have hmc : mate hp c = a := by
      have hh := hinv a
      rwa [h] at hh
    have hb := hclosed b (Or.inr (Or.inl rfl))
    have hnba : mate hp b ≠ a := by
      intro he
      exact hbc.ne (hinv.injective (he.trans hmc.symm))
    have hnbc : mate hp b ≠ c := by
      intro he
      exact hab.ne (hinv.injective (he.trans h.symm)).symm
    have hmb := (((hb.resolve_left hnba).resolve_left hmbb).resolve_left hnbc)
    have hcross := hp.1 a b c d hab hbc hcd (h ▸ (mate_spec hp a).2) (hmb ▸ (mate_spec hp b).2)
    exact (hbc.ne ((mate_eq hp hab.ne.symm hcross).symm.trans h)).elim
  · have hmd : mate hp d = a := by
      have hh := hinv a
      rwa [h] at hh
    have hb := hclosed b (Or.inr (Or.inl rfl))
    have hnba : mate hp b ≠ a := by
      intro he
      exact hbd.ne (hinv.injective (he.trans hmd.symm))
    have hnbd : mate hp b ≠ d := by
      intro he
      exact hab.ne (hinv.injective (he.trans h.symm)).symm
    have hmb := (((hb.resolve_left hnba).resolve_left hmbb).resolve_right hnbd)
    exact Or.inr ⟨h ▸ (mate_spec hp a).2, hmb ▸ (mate_spec hp b).2⟩

private theorem flip_has_ordered_support {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hf : IsFlip p q) :
    ∃ a b c d : Point n, a < b ∧ b < c ∧ c < d ∧
      (∀ x, mate hp x ≠ mate hq x ↔ x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      ((p.r a b ∧ p.r c d ∧ q.r a d ∧ q.r b c) ∨
       (q.r a b ∧ q.r c d ∧ p.r a d ∧ p.r b c)) := by
  let s := Finset.univ.filter fun x => mate hp x ≠ mate hq x
  have hs : s.card = 4 := (isFlip_iff_four_changed_points hp hq).mp hf
  let e := s.orderEmbOfFin hs
  let a := e 0
  let b := e 1
  let c := e 2
  let d := e 3
  have hab : a < b := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hbc : b < c := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hcd : c < d := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hset (x : Point n) : x ∈ s ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    constructor
    · intro hx
      have hrange : x ∈ Set.range e := (s.range_orderEmbOfFin hs).symm ▸ hx
      obtain ⟨i, rfl⟩ := hrange
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> exact s.orderEmbOfFin_mem hs _
  have hne (x : Point n) : mate hp x ≠ mate hq x ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and] using hset x
  have hcp : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d →
      mate hp x = a ∨ mate hp x = b ∨ mate hp x = c ∨ mate hp x = d :=
    fun x hx => (hne _).mp (changed_of_changed_mate hp hq ((hne x).mpr hx))
  have hcq : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d →
      mate hq x = a ∨ mate hq x = b ∨ mate hq x = c ∨ mate hq x = d :=
    fun x hx => (hne _).mp (changed_of_changed_mate hq hp ((hne x).mpr hx).symm).symm
  have hma := (hne a).mpr (Or.inl rfl)
  have had := hab.trans (hbc.trans hcd)
  refine ⟨a, b, c, d, hab, hbc, hcd, hne, ?_⟩
  rcases ordered_pairings hp hab hbc hcd hcp with hp' | hp' <;>
    rcases ordered_pairings hq hab hbc hcd hcq with hq' | hq'
  · exact (hma ((mate_eq hp hab.ne.symm hp'.1).trans (mate_eq hq hab.ne.symm hq'.1).symm)).elim
  · exact Or.inl ⟨hp'.1, hp'.2, hq'.1, hq'.2⟩
  · exact Or.inr ⟨hq'.1, hq'.2, hp'.1, hp'.2⟩
  · exact (hma ((mate_eq hp had.ne.symm hp'.1).trans (mate_eq hq had.ne.symm hq'.1).symm)).elim

private theorem rel_iff_eq_or_mate {n : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (x y : Point n) : p.r x y ↔ y = x ∨ y = mate hp x := by
  constructor
  · intro h
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr (mate_eq hp he h).symm
  · rintro (he | he)
    · exact he.symm ▸ p.refl x
    · exact he.symm ▸ (mate_spec hp x).2

private theorem comap_swap_of_ordered_pairs {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) {a b c d : Point n}
    (hab : a ≠ b) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (hpab : p.r a b) (hpcd : p.r c d) (hqad : q.r a d) (hqbc : q.r b c)
    (hs : ∀ t : Point n, t ≠ a → t ≠ b → t ≠ c → t ≠ d → mate hp t = mate hq t) :
    q = p.comap (Equiv.swap a c) := by
  let e := Equiv.swap a c
  have ea : e a = c := Equiv.swap_apply_left a c
  have ec : e c = a := Equiv.swap_apply_right a c
  have eb : e b = b := Equiv.swap_apply_of_ne_of_ne hab.symm hbc
  have ed : e d = d := Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm
  have hpa : mate hp a = b := mate_eq hp hab.symm hpab
  have hpc : mate hp c = d := mate_eq hp hcd.symm hpcd
  have hpb : mate hp b = a := mate_eq hp hab (p.symm hpab)
  have hpd : mate hp d = c := mate_eq hp hcd (p.symm hpcd)
  have hqa : mate hq a = d := mate_eq hq had.symm hqad
  have hqd : mate hq d = a := mate_eq hq had (q.symm hqad)
  have hqb : mate hq b = c := mate_eq hq hbc.symm hqbc
  have hqc : mate hq c = b := mate_eq hq hbc (q.symm hqbc)
  have hconj (t : Point n) : mate hp (e t) = e (mate hq t) := by
    by_cases ha : t = a
    · subst t
      rw [ea, hpc, hqa, ed]
    by_cases hb : t = b
    · subst t
      rw [eb, hpb, hqb, ec]
    by_cases hc : t = c
    · subst t
      rw [ec, hpa, hqc, eb]
    by_cases hd : t = d
    · subst t
      rw [ed, hpd, hqd, ea]
    have hma : mate hp t ≠ a := fun h =>
      hb ((mate_involutive hp t).symm.trans ((congrArg (mate hp) h).trans hpa))
    have hmc : mate hp t ≠ c := fun h =>
      hd ((mate_involutive hp t).symm.trans ((congrArg (mate hp) h).trans hpc))
    rw [show e t = t from Equiv.swap_apply_of_ne_of_ne ha hc, ← hs t ha hb hc hd]
    exact (Equiv.swap_apply_of_ne_of_ne hma hmc).symm
  ext x y
  change q.r x y ↔ p.r (e x) (e y)
  rw [rel_iff_eq_or_mate hq, rel_iff_eq_or_mate hp, hconj, e.injective.eq_iff, e.injective.eq_iff]

private theorem matching_le_cut_of_four_pairs {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) {a b c d : Point n}
    (hab : a < b) (hbc : b < c) (hd : d < a ∨ c < d)
    (hpab : p.r a b) (hqbc : q.r b c)
    (hs : ∀ t : Point n, t ≠ a → t ≠ b → t ≠ c → t ≠ d → mate hp t = mate hq t) :
    p ≤ circleCut a c := by
  have hclosed (t : Point n) (ht : a ≤ t ∧ t < c) :
      a ≤ mate hp t ∧ mate hp t < c := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst t
      rw [mate_eq hp hab.ne.symm hpab]
      exact ⟨hab.le, hbc⟩
    rcases lt_trichotomy t b with htb | htb | hbt
    · have he := mate_mem_open_interval hp hpab h htb
      exact ⟨he.1.le, he.2.trans hbc⟩
    · subst t
      rw [mate_eq hp hab.ne (p.symm hpab)]
      exact ⟨le_rfl, hab.trans hbc⟩
    · have htd : t ≠ d := hd.elim (fun h' => (h'.trans h).ne.symm) (fun h' => (ht.2.trans h').ne)
      rw [hs t h.ne.symm hbt.ne.symm ht.2.ne htd]
      have he := mate_mem_open_interval hq hqbc hbt ht.2
      exact ⟨(hab.trans he.1).le, he.2⟩
  intro x y hxy
  change (a ≤ x ∧ x < c) = (a ≤ y ∧ y < c)
  by_cases h : y = x
  · rw [h]
  rw [← mate_eq hp h hxy]
  apply propext
  refine ⟨hclosed x, ?_⟩
  intro hx
  simpa only [mate_involutive hp x] using hclosed (mate hp x) hx

private theorem flip_swap_cuts_matching {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hf : IsFlip p q) :
    ∃ a c : Point n, a < c ∧ p ≤ circleCut a c ∧ q = p.comap (Equiv.swap a c) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, he, hpat⟩ := flip_has_ordered_support hp hq hf
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  have hsame (t : Point n) (hta : t ≠ a) (htb : t ≠ b) (htc : t ≠ c) (htd : t ≠ d) :
      mate hp t = mate hq t := by
    by_contra hn
    rcases (he t).mp hn with h | h | h | h
    · exact hta h
    · exact htb h
    · exact htc h
    · exact htd h
  rcases hpat with ⟨hpab, hpcd, hqad, hqbc⟩ | ⟨hqab, hqcd, hpad, hpbc⟩
  · exact ⟨a, c, hac, matching_le_cut_of_four_pairs hp hq hab hbc (Or.inr hcd) hpab hqbc hsame,
      comap_swap_of_ordered_pairs hp hq hab.ne had.ne hbc.ne hcd.ne
        hpab hpcd hqad hqbc hsame⟩
  · have hs' (t : Point n) (htb : t ≠ b) (htc : t ≠ c) (htd : t ≠ d) (hta : t ≠ a) :=
      hsame t hta htb htc htd
    exact ⟨b, d, hbd, matching_le_cut_of_four_pairs hp hq hbc hcd (Or.inl hab) hpbc hqcd hs',
      comap_swap_of_ordered_pairs hp hq hbc.ne hab.ne.symm hcd.ne had.ne.symm
        hpbc (p.symm hpad) (q.symm hqab) hqcd hs'⟩

private def downOne {n : ℕ} : Equiv.Perm (Point n) where
  toFun x := x - 1
  invFun x := x + 1
  left_inv x := sub_add_cancel x 1
  right_inv x := add_sub_cancel_right x 1

private theorem matching_comap_equiv {n k : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (e : Point k ≃ Point n) (hnc : Noncrossing (p.comap e)) :
    IsMatching (p.comap e) := by
  apply matching_of_pair hnc
  intro x
  let y := mate hp (e x)
  refine ⟨e.symm y, ⟨?_, ?_⟩, ?_⟩
  · intro he
    exact (mate_spec hp (e x)).1 ((e.apply_symm_apply y).symm.trans (congrArg e he))
  · change p.r (e x) (e (e.symm y))
    rw [e.apply_symm_apply]
    exact (mate_spec hp (e x)).2
  · intro z hz
    have hz' : e z ≠ e x := fun he => hz.1 (e.injective he)
    have hre : p.r (e x) (e z) := hz.2
    exact e.injective ((mate_eq hp hz' hre).symm.trans (e.apply_symm_apply y).symm)

private theorem comap_mate {n k : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (e : Point k ≃ Point n) (hpe : IsMatching (p.comap e)) (x : Point k) :
    e (mate hpe x) = mate hp (e x) := by
  apply Eq.symm
  exact mate_eq hp (fun h => (mate_spec hpe x).1 (e.injective h)) (mate_spec hpe x).2

private theorem flip_comap_equiv {n k : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (e : Point k ≃ Point n)
    (hpe : IsMatching (p.comap e)) (hqe : IsMatching (q.comap e)) (hf : IsFlip p q) :
    IsFlip (p.comap e) (q.comap e) := by
  apply (isFlip_iff_four_changed_points hpe hqe).mpr
  rw [← (isFlip_iff_four_changed_points hp hq).mp hf]
  have hs : (Finset.univ.filter fun x => mate hpe x ≠ mate hqe x).map e.toEmbedding =
      Finset.univ.filter fun x => mate hp x ≠ mate hq x := by
    ext x
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e.injective.ne_iff, comap_mate hp e hpe, comap_mate hq e hqe, e.apply_symm_apply]
  rw [← hs, Finset.card_map]

private theorem pred_val_of_pos {n : ℕ} {x : Point n} (hx : 0 < x.val) :
    (x - 1).val = x.val - 1 := by
  have hone : (1 : Point n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have he : 2 * (n + 1) - 1 + x.val = 2 * (n + 1) + (x.val - 1) := by omega
  rw [Fin.val_sub, hone, he, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem pred_val_of_zero {n : ℕ} {x : Point n} (hx : x.val = 0) :
    (x - 1).val = 2 * (n + 1) - 1 := by
  have hone : (1 : Point n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_sub, hone, hx, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private theorem noncrossing_comap_downOne {n : ℕ} {p : Setoid (Point n)}
    (hp : Noncrossing p) : Noncrossing (p.comap downOne) := by
  have mono {x y : Point n} (hx : 0 < x.val) (hxy : x < y) : x - 1 < y - 1 := by
    have hv : x.val < y.val := hxy
    change (x - 1).val < (y - 1).val
    rw [pred_val_of_pos hx, pred_val_of_pos (by omega)]
    omega
  intro a b c d hab hbc hcd hac hbd
  change p.r (a - 1) (c - 1) at hac
  change p.r (b - 1) (d - 1) at hbd
  change p.r (a - 1) (b - 1)
  have hab' : a.val < b.val := hab
  have hbc' : b.val < c.val := hbc
  have hcd' : c.val < d.val := hcd
  by_cases ha : 0 < a.val
  · exact hp _ _ _ _ (mono ha hab) (mono (by omega) hbc) (mono (by omega) hcd) hac hbd
  have hda : d - 1 < a - 1 := by
    change (d - 1).val < (a - 1).val
    rw [pred_val_of_pos (by omega), pred_val_of_zero (by omega)]
    have := d.isLt
    omega
  have h := hp _ _ _ _ (mono (by omega) hbc) (mono (by omega) hcd) hda hbd (p.symm hac)
  exact p.trans hac (p.symm h)

private theorem swap_succ_preserves_interval {n : ℕ} {a c : Point n} (hac : a < c)
    (x : Point n) : (a ≤ Equiv.swap a c (x + 1) ∧ Equiv.swap a c (x + 1) < c) ↔
      (a ≤ x ∧ x < c) := by
  have hval : a.val < c.val := hac
  have hone : (1 : Point n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hxlt := x.isLt
  have hy (y : Point n) (he : x + 1 = y) : y.val = (x.val + 1) % (2 * (n + 1)) := by
    rw [← he, Fin.val_add, hone]
  by_cases hxa : x + 1 = a
  · rw [hxa, Equiv.swap_apply_left]
    have ha := hy a hxa
    simp only [Fin.lt_def, Fin.le_def]
    by_cases h : x.val + 1 < 2 * (n + 1)
    · rw [Nat.mod_eq_of_lt h] at ha
      omega
    · have hlast : x.val + 1 = 2 * (n + 1) := by omega
      have := c.isLt
      rw [hlast, Nat.mod_self] at ha
      omega
  by_cases hxc : x + 1 = c
  · rw [hxc, Equiv.swap_apply_right]
    have hc := hy c hxc
    simp only [Fin.lt_def, Fin.le_def]
    by_cases h : x.val + 1 < 2 * (n + 1)
    · rw [Nat.mod_eq_of_lt h] at hc
      omega
    · have hlast : x.val + 1 = 2 * (n + 1) := by omega
      rw [hlast, Nat.mod_self] at hc
      omega
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxc]
  have hv := hy (x + 1) rfl
  have hva : (x + 1).val ≠ a.val := fun he => hxa (Fin.ext he)
  have hvc : (x + 1).val ≠ c.val := fun he => hxc (Fin.ext he)
  simp only [Fin.lt_def, Fin.le_def]
  by_cases h : x.val + 1 < 2 * (n + 1)
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have hlast : x.val + 1 = 2 * (n + 1) := by omega
    have := c.isLt
    rw [hlast, Nat.mod_self] at hv
    omega

private theorem rotateBack_comap_downOne {n : ℕ} (p : Setoid (Point n)) :
    rotateBack (p.comap downOne) = p := by
  ext x y
  change p.r ((x + 1) - 1) ((y + 1) - 1) ↔ p.r x y
  rw [add_sub_cancel_right, add_sub_cancel_right]

private theorem rotateBack_then_comap_downOne {n : ℕ} (p : Setoid (Point n)) :
    (rotateBack p).comap downOne = p := by
  ext x y
  change p.r ((x - 1) + 1) ((y - 1) + 1) ↔ p.r x y
  rw [sub_add_cancel, sub_add_cancel]

private theorem reverse_flip_cut {n : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hf : IsFlip (rotateBack p) q) :
    ∃ a c : Point n, a < c ∧ p ≤ circleCut a c ∧ q ≤ circleCut a c ∧
      q = rotateBack (p.comap (Equiv.swap a c)) := by
  have h1 := isMatching_rotateBack hp
  have h2 := matching_comap_equiv h1 downOne (noncrossing_comap_downOne h1.1)
  have h3 := matching_comap_equiv hq downOne (noncrossing_comap_downOne hq.1)
  have hf' := flip_comap_equiv h1 hq downOne h2 h3 hf
  rw [rotateBack_then_comap_downOne] at hf'
  obtain ⟨a, c, hac, hcut, heq⟩ := flip_swap_cuts_matching hp h3 hf'
  have he : q = rotateBack (p.comap (Equiv.swap a c)) :=
    (rotateBack_comap_downOne q).symm.trans (congrArg rotateBack heq)
  refine ⟨a, c, hac, hcut, ?_, he⟩
  intro x y hr
  rw [he] at hr
  have hz : p.r (Equiv.swap a c (x + 1)) (Equiv.swap a c (y + 1)) := hr
  change (a ≤ x ∧ x < c) = (a ≤ y ∧ y < c)
  exact (propext (swap_succ_preserves_interval hac x)).symm.trans
    ((hcut hz).trans (propext (swap_succ_preserves_interval hac y)))

private theorem mate_comap_embedding {n k : ℕ} {p : Setoid (Point n)} (hp : IsMatching p)
    (e : Point k ↪o Point n) (hpe : IsMatching (p.comap e)) (x : Point k) :
    e (mate hpe x) = mate hp (e x) := by
  apply Eq.symm
  exact mate_eq hp (fun h => (mate_spec hpe x).1 (e.injective h)) (mate_spec hpe x).2

private theorem flip_support_in_block {n : ℕ} {p q r : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hf : IsFlip p q) (hpr : p ≤ r) (hqr : q ≤ r) :
    ∃ B ∈ blocks r, ∀ x, mate hp x ≠ mate hq x → x ∈ B := by
  obtain ⟨a, b, c, d, _, _, _, he, hpat⟩ := flip_has_ordered_support hp hq hf
  let B := (finitePartition r).part a
  refine ⟨B, (finitePartition r).part_mem.mpr (Finset.mem_univ _), ?_⟩
  have ha : a ∈ B := (finitePartition r).mem_part (Finset.mem_univ _)
  have he' : r.r a b ∧ r.r c d ∧ r.r a d ∧ r.r b c := by
    rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨hpr h1, hpr h2, hqr h3, hqr h4⟩
    · exact ⟨hqr h1, hqr h2, hpr h3, hpr h4⟩
  intro x hx
  rcases (he x).mp hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact mem_finitePartition_part.mpr he'.1
  · exact mem_finitePartition_part.mpr (r.trans he'.1 he'.2.2.2)
  · exact mem_finitePartition_part.mpr he'.2.2.1

private theorem flip_comap_orderEmb {n k : ℕ} {p q : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hf : IsFlip p q) (e : Point k ↪o Point n)
    (hpe : IsMatching (p.comap e)) (hqe : IsMatching (q.comap e))
    (hmem : ∀ x, mate hp x ≠ mate hq x → x ∈ Set.range e) :
    IsFlip (p.comap e) (q.comap e) := by
  apply (isFlip_iff_four_changed_points hpe hqe).mpr
  rw [← (isFlip_iff_four_changed_points hp hq).mp hf]
  have hs : (Finset.univ.filter fun x => mate hpe x ≠ mate hqe x).map e.toEmbedding =
      Finset.univ.filter fun x => mate hp x ≠ mate hq x := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change mate hp (e y) ≠ mate hq (e y)
      rw [← mate_comap_embedding hp e hpe, ← mate_comap_embedding hq e hqe]
      exact fun he => hy (e.injective he)
    · intro hx
      obtain ⟨y, rfl⟩ := hmem x hx
      refine ⟨y, fun he => hx ?_, rfl⟩
      rw [← mate_comap_embedding hp e hpe, ← mate_comap_embedding hq e hqe, he]
  rw [← hs, Finset.card_map]

private theorem circleCut_preserved_outside_block {n : ℕ} {r : Setoid (Point n)}
    (hr : Noncrossing r) {a c x y : Point n}
    (har : r.r a c) (hx : ¬ r.r a x) (hxy : r.r x y) :
    (circleCut a c).r x y := by
  change (a ≤ x ∧ x < c) = (a ≤ y ∧ y < c)
  have hy : ¬ r.r a y := fun h => hx (r.trans h (r.symm hxy))
  have one {u v : Point n} (hu : ¬ r.r a u) (hv : ¬ r.r a v) (huv : r.r u v)
      (hin : a ≤ u ∧ u < c) : a ≤ v ∧ v < c := by
    have hau : a < u := lt_of_le_of_ne hin.1 (fun e => hu (e ▸ r.refl a))
    by_contra hn
    rcases lt_or_ge v a with hva | hav
    · exact hv (r.symm (hr v a u c hva hau hin.2 (r.symm huv) har))
    · have hcv : c < v := lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨hav, h⟩))
        (fun h => hv (h ▸ har))
      exact hu (hr a u c v hau hin.2 hcv har huv)
  exact propext ⟨one hx hy hxy, one hy hx (r.symm hxy)⟩

private theorem cut_next_no_between {n : ℕ} {a c x t : Point n}
    (hac : a < c) (hcut : (circleCut a c).r x t) :
    ¬ clockwiseBetween x t (Equiv.swap a c (x + 1)) := by
  intro h
  change (a ≤ x ∧ x < c) = (a ≤ t ∧ t < c) at hcut
  have hc := Iff.of_eq hcut
  have ha : a.val < c.val := hac
  have hxlt := x.isLt
  have htlt := t.isLt
  have hclt := c.isLt
  have hone : (1 : Point n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hs : (x + 1).val = (x.val + 1) % (2 * (n + 1)) := by rw [Fin.val_add, hone]
  unfold clockwiseBetween at h
  by_cases hxa : x + 1 = a
  · rw [hxa, Equiv.swap_apply_left] at h
    have hex := congrArg Fin.val hxa
    split_ifs at h <;> simp only [Fin.lt_def, Fin.le_def] at *
    all_goals
      by_cases hh : x.val + 1 < 2 * (n + 1)
      · rw [Nat.mod_eq_of_lt hh] at hs
        omega
      · have he : x.val + 1 = 2 * (n + 1) := by omega
        rw [he, Nat.mod_self] at hs
        omega
  by_cases hxc : x + 1 = c
  · rw [hxc, Equiv.swap_apply_right] at h
    have hex := congrArg Fin.val hxc
    split_ifs at h <;> simp only [Fin.lt_def, Fin.le_def] at *
    all_goals
      by_cases hh : x.val + 1 < 2 * (n + 1)
      · rw [Nat.mod_eq_of_lt hh] at hs
        omega
      · have he : x.val + 1 = 2 * (n + 1) := by omega
        rw [he, Nat.mod_self] at hs
        omega
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxc] at h
  split_ifs at h <;> simp only [Fin.lt_def] at *
  all_goals
    by_cases hh : x.val + 1 < 2 * (n + 1)
    · rw [Nat.mod_eq_of_lt hh] at hs
      omega
    · have he : x.val + 1 = 2 * (n + 1) := by omega
      rw [he, Nat.mod_self] at hs
      omega

private theorem eq_of_rank_sandwich {n : ℕ} {p q r : Setoid (Point n)}
    (hpq : p ≤ q) (hqr : q ≤ r) (hqr' : q ≠ r)
    (hcard : (blocks p).card = (blocks r).card + 1) : p = q := by
  have hlo := card_blocks_antitone hqr
  have hhi := card_blocks_antitone hpq
  have hn : (blocks q).card ≠ (blocks r).card := fun h =>
    hqr' (eq_of_le_of_card_blocks hqr h)
  exact eq_of_le_of_card_blocks hpq (by omega)

private theorem cut_coordinates {n k : ℕ} (e : Point k ↪o Point n) (a c x y : Point k) :
    (circleCut (e a) (e c)).r (e x) (e y) ↔ (circleCut a c).r x y := by
  change ((e a ≤ e x ∧ e x < e c) = (e a ≤ e y ∧ e y < e c)) ↔
    ((a ≤ x ∧ x < c) = (a ≤ y ∧ y < c))
  simp only [e.le_iff_le, e.lt_iff_lt]

private theorem between_coordinates {n k : ℕ} (e : Point k ↪o Point n) (x y z : Point k) :
    clockwiseBetween (e x) (e y) (e z) ↔ clockwiseBetween x y z := by
  simp only [clockwiseBetween, e.lt_iff_lt]

private theorem next_of_cut_in_block {n : ℕ} {p r : Setoid (Point n)}
    (hp : IsMatching p) (hpr : p ≤ r) {B : Finset (Point n)} (hB : B ∈ blocks r)
    (a c x : Point (blockParam B)) (hac : a < c)
    (hcut : p ≤ r ⊓ circleCut (B.orderEmbOfFin (card_blockParam hp hpr hB) a)
      (B.orderEmbOfFin (card_blockParam hp hpr hB) c)) :
    let e := B.orderEmbOfFin (card_blockParam hp hpr hB)
    partitionNext hp hcut (e x) = e (Equiv.swap a c (x + 1)) := by
  let e := B.orderEmbOfFin (card_blockParam hp hpr hB)
  let s := r ⊓ circleCut (e a) (e c)
  let v := Equiv.swap a c (x + 1)
  let D := (finitePartition s).part (e x)
  have hD : D ∈ blocks s := (finitePartition s).part_mem.mpr (Finset.mem_univ _)
  have hxD : e x ∈ D := (finitePartition s).mem_part (Finset.mem_univ _)
  have he (i : Point (blockParam B)) : e i ∈ B := B.orderEmbOfFin_mem _ i
  apply cycleEdge_unique (partitionNext_edge hp hcut hD hxD)
  refine ⟨hxD, ?_, ?_⟩
  · apply mem_finitePartition_part.mpr
    change r.r (e x) (e v) ∧ (circleCut (e a) (e c)).r (e x) (e v)
    exact ⟨(block_mem_iff_rel hB (he x)).mp (he v),
      (cut_coordinates e a c x v).mpr (propext (swap_succ_preserves_interval hac x).symm)⟩
  · intro t ht hb
    have hr : r.r (e x) t ∧ (circleCut (e a) (e c)).r (e x) t :=
      mem_finitePartition_part.mp ht
    have htB := (block_mem_iff_rel hB (he x)).mpr hr.1
    have ht' : t ∈ Set.range e := (B.range_orderEmbOfFin _).symm ▸ htB
    obtain ⟨i, rfl⟩ := ht'
    exact cut_next_no_between hac ((cut_coordinates e a c x i).mp hr.2) ((between_coordinates e _ _ _).mp hb)

private theorem next_of_cut_outside_block {n : ℕ} {p r : Setoid (Point n)}
    (hp : IsMatching p) (hpr : p ≤ r) (hr : Noncrossing r)
    {a c x : Point n} (hac : r.r a c) (hx : ¬ r.r a x)
    (hcut : p ≤ r ⊓ circleCut a c) :
    partitionNext hp hcut x = partitionNext hp hpr x := by
  let s := r ⊓ circleCut a c
  let D := (finitePartition r).part x
  have hD : D ∈ blocks r := (finitePartition r).part_mem.mpr (Finset.mem_univ _)
  have hxD : x ∈ D := (finitePartition r).mem_part (Finset.mem_univ _)
  have hsame : (finitePartition s).part x = D := by
    ext y
    simp only [D, mem_finitePartition_part]
    exact ⟨And.left, fun h => ⟨h, circleCut_preserved_outside_block hr hac hx h⟩⟩
  have hDs : D ∈ blocks s := hsame ▸ (finitePartition s).part_mem.mpr (Finset.mem_univ _)
  exact cycleEdge_unique (partitionNext_edge hp hcut hDs hxD) (partitionNext_edge hp hpr hD hxD)

private theorem le_lifted_cut {n k : ℕ} {u r : Setoid (Point n)} (hr : Noncrossing r)
    (hur : u ≤ r) {B : Finset (Point n)} (hB : B ∈ blocks r)
    (hk : B.card = 2 * (k + 1)) (a c : Point k)
    (hlocal : u.comap (B.orderEmbOfFin hk) ≤ circleCut a c) :
    u ≤ r ⊓ circleCut (B.orderEmbOfFin hk a) (B.orderEmbOfFin hk c) := by
  let e := B.orderEmbOfFin hk
  have he (i : Point k) : e i ∈ B := B.orderEmbOfFin_mem hk i
  have hrep {x : Point n} (hx : x ∈ B) : ∃ i, e i = x :=
    show x ∈ Set.range e from (B.range_orderEmbOfFin hk).symm ▸ hx
  intro x y hxy
  change r.r x y ∧ (circleCut (e a) (e c)).r x y
  refine ⟨hur hxy, ?_⟩
  by_cases hx : x ∈ B
  · have hy := (block_mem_iff_rel hB hx).mpr (hur hxy)
    obtain ⟨i, rfl⟩ := hrep hx
    obtain ⟨j, rfl⟩ := hrep hy
    exact (cut_coordinates e a c i j).mpr (hlocal hxy)
  · exact circleCut_preserved_outside_block hr ((block_mem_iff_rel hB (he a)).mp (he c))
      (fun h => hx ((block_mem_iff_rel hB (he a)).mpr h)) (hur hxy)

private theorem reverse_rotatedWithin_step {n : ℕ} {p q r : Setoid (Point n)}
    (hp : IsMatching p) (hq : IsMatching q) (hr : Noncrossing r)
    (hpr : p ≤ r) (hqr : q ≤ r)
    (hf : IsFlip q (rotatedWithin hp hpr))
    (hcard : (blocks (p ⊔ q)).card = (blocks r).card + 1) :
    Noncrossing (p ⊔ q) ∧ q = rotatedWithin hp (le_sup_left : p ≤ p ⊔ q) := by
  let m := rotatedWithin hp hpr
  have hm := rotatedWithin_nonempty_matching hp hpr hr
  have hmr : m ≤ r := stitch_le _ _
  obtain ⟨B, hB, hsupport⟩ := flip_support_in_block hq hm hf hqr hmr
  let hcB := card_blockParam hp hpr hB
  let e := B.orderEmbOfFin hcB
  let pl := p.comap e
  let ql := q.comap e
  have hpl := local_matching hp hpr hB hcB
  have hql := local_matching hq hqr hB hcB
  have hml := local_matching hm hmr hB hcB
  have hM : m.comap e = rotateBack pl := by
    ext x y
    exact localRotation_r_iff hp hpr hB x y
  have hfl : IsFlip ql (m.comap e) := flip_comap_orderEmb hq hm hf e hql hml (fun x hx =>
    (B.range_orderEmbOfFin hcB).symm ▸ hsupport x hx)
  rw [hM] at hfl
  have hfr : IsFlip (rotateBack pl) ql := ⟨hfl.2, hfl.1⟩
  obtain ⟨a, c, hac, hpC, hqC, hloc⟩ := reverse_flip_cut hpl hql hfr
  let s := r ⊓ circleCut (e a) (e c)
  have hps : p ≤ s := le_lifted_cut hr hpr hB hcB a c hpC
  have hqs : q ≤ s := le_lifted_cut hr hqr hB hcB a c hqC
  have hne : s ≠ r := by
    intro he
    have hrs : r.r (e a) (e c) := (block_mem_iff_rel hB (B.orderEmbOfFin_mem hcB a)).mp
      (B.orderEmbOfFin_mem hcB c)
    have hcs : (circleCut (e a) (e c)).r (e a) (e c) :=
      (show s.r (e a) (e c) from he.symm ▸ hrs).2
    have hbad := (cut_coordinates e a c a c).mp hcs
    change (a ≤ a ∧ a < c) = (a ≤ c ∧ c < c) at hbad
    exact (lt_irrefl c) (hbad ▸ ⟨le_rfl, hac⟩ : a ≤ c ∧ c < c).2
  have he : p ⊔ q = s := eq_of_rank_sandwich (sup_le hps hqs) inf_le_left hne hcard
  refine ⟨he.symm ▸ noncrossing_inf_circleCut hr (e a) (e c), ?_⟩
  suffices hh : q = rotatedWithin hp hps by
    have help (u : Setoid (Point n)) (hle : p ≤ u) (hh' : u = s) :
        q = rotatedWithin hp hle := by
      subst u
      exact hh
    exact help _ _ he
  ext x y
  by_cases hxy : r.r x y
  · by_cases hxB : x ∈ B
    · have hyB := (block_mem_iff_rel hB hxB).mpr hxy
      have hrep {t : Point n} (ht : t ∈ B) : ∃ i, e i = t :=
        show t ∈ Set.range e from (B.range_orderEmbOfFin hcB).symm ▸ ht
      obtain ⟨i, rfl⟩ := hrep hxB
      obtain ⟨j, rfl⟩ := hrep hyB
      rw [rotatedWithin_r_iff_partitionNext hp hps, next_of_cut_in_block hp hpr hB a c i hac hps,
        next_of_cut_in_block hp hpr hB a c j hac hps]
      change ql.r i j ↔ p.r (e (Equiv.swap a c (i + 1))) (e (Equiv.swap a c (j + 1)))
      change ql = rotateBack (pl.comap (Equiv.swap a c)) at hloc
      rw [hloc]
      rfl
    · have haB : e a ∈ B := B.orderEmbOfFin_mem hcB a
      have hxout : ¬ r.r (e a) x := fun h => hxB ((block_mem_iff_rel hB haB).mpr h)
      have hyout : ¬ r.r (e a) y := fun h => hxout (r.trans h (r.symm hxy))
      have har : r.r (e a) (e c) :=
        (block_mem_iff_rel hB haB).mp (B.orderEmbOfFin_mem hcB c)
      have hmEq : mate hq x = mate hm x := by
        by_contra hn
        exact hxB (hsupport x hn)
      rw [rotatedWithin_r_iff_partitionNext hp hps,
        next_of_cut_outside_block hp hpr hr har hxout hps,
        next_of_cut_outside_block hp hpr hr har hyout hps,
        ← rotatedWithin_r_iff_partitionNext hp hpr,
        rel_iff_eq_or_mate hq, rel_iff_eq_or_mate hm, hmEq]
  · have hsr : rotatedWithin hp hps ≤ r := (stitch_le _ _).trans inf_le_left
    exact iff_of_false (fun h => hxy (hqr h)) (fun h => hxy (hsr h))

private theorem necklaceJoin_noncrossing_and_canonical {n : ℕ} (m : Necklace n)
    (i : Fin (n + 1)) :
    Noncrossing (necklaceJoin m i) ∧
    m.val i = rotatedWithin (m.property.1 0) (le_sup_left : m.val 0 ≤ necklaceJoin m i) := by
  induction i using Fin.reverseInduction with
  | last =>
    have hp := m.property.1 0
    have h := m.property.2.2
    have he : necklaceJoin m (Fin.last n) = ⊤ := by
      rw [necklaceJoin, h, matching_sup_rotateBack_eq_top hp]
    have help (r : Setoid (Point n)) (hle : m.val 0 ≤ r) (hr : r = ⊤) :
        Noncrossing r ∧ m.val (Fin.last n) = rotatedWithin hp hle := by
      subst r
      exact ⟨fun _ _ _ _ _ _ _ _ _ => trivial, h.trans (rotatedWithin_top hp).symm⟩
    exact help _ _ he
  | cast j ih =>
    have href := necklaceJoin_step m j
    have hrq : m.val j.castSucc ≤ necklaceJoin m j.succ := le_sup_right.trans href
    have hp := m.property.1 0
    have hq := m.property.1 j.castSucc
    have hpr : m.val 0 ≤ necklaceJoin m j.succ := le_sup_left
    have hf := m.property.2.1 j
    rw [ih.2] at hf
    apply reverse_rotatedWithin_step hp hq ih.1 hpr hrq hf
    change (blocks (necklaceJoin m j.castSucc)).card = (blocks (necklaceJoin m j.succ)).card + 1
    rw [necklaceJoin_card, necklaceJoin_card]
    have hj := j.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

private noncomputable def necklaceToChain {n : ℕ} (m : Necklace n) : EvenChain n :=
  necklaceJoin_chain_if_noncrossing m (fun i => (necklaceJoin_noncrossing_and_canonical m i).1)

private noncomputable def necklaceEquivEvenChain (n : ℕ) : Necklace n ≃ EvenChain n where
  toFun := necklaceToChain
  invFun := chainToNecklace
  left_inv m := by
    apply Subtype.ext
    funext i
    change chainMatching (necklaceToChain m) i = m.val i
    have he : (necklaceToChain m).val 0 = m.val 0 := sup_idem _
    have help (q : Setoid (Point n)) (hn : IsMatching q) (hle : q ≤ necklaceJoin m i)
        (heq : q = m.val 0) : rotatedWithin hn hle = m.val i := by
      subst q
      exact (necklaceJoin_noncrossing_and_canonical m i).2.symm
    exact help _ _ _ he
  right_inv p := by
    apply Subtype.ext
    funext i
    exact join_chainToNecklace p i

private theorem necklaceEquivEvenChain_apply {n : ℕ} (m : Necklace n) (i : Fin (n + 1)) :
    (necklaceEquivEvenChain n m).val i = (m.val 0 ⊔ m.val i) := rfl

private theorem tail_block_in_first {n : ℕ} (p : EvenChain n) (cut : ℕ)
    (hmax : ∀ i, parkingLabels p i ≤ cut) (i : Fin (n + 1)) (d : Finset (Point n))
    (hd : d ∈ blocks (p.val i)) (htail : ∀ x ∈ d, cut ≤ x.val) :
    d ∈ blocks (p.val 0) := by
  induction i using Fin.induction with
  | zero => exact hd
  | succ i ih =>
    obtain ⟨b, c, x, y, hb, hc, hne, hbc, hy, hx, hk⟩ := parkingLabels_spec p i
    have hparts : blocks (p.val i.succ) =
        insert (b ∪ c) (((blocks (p.val i.castSucc)).erase b).erase c) :=
      parts_after_merge (finitePartition_mono (p.property.2 i)) (evenChain_step p i) hb hc hne hbc
    rw [hparts, Finset.mem_insert] at hd
    rcases hd with hd | hd
    · have hsmall := hmax i
      have hlarge := htail x (hd.symm ▸ Finset.mem_union_left c hx.1.1)
      omega
    · exact ih (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2

private theorem next_point_after_max_in_first_pair {n : ℕ} (p : EvenChain n) (i : Fin n)
    (hmax : ∀ j, parkingLabels p j ≤ parkingLabels p i) :
    ∃ t : Point n, t.val = parkingLabels p i ∧
      ∃ d ∈ blocks (p.val 0), t ∈ d ∧ d.card = 2 ∧
        ∀ x ∈ d, parkingLabels p i ≤ x.val := by
  obtain ⟨b, c, x, y, hb, hc, hne, hbc, hy, hx, hk⟩ := parkingLabels_spec p i
  let r := parkingLabels p i
  let q := p.val i.castSucc
  let s := p.val i.succ
  have hxy : x.val < y.val := hx.1.2
  have hry : r ≤ y.val := by dsimp [r]; omega
  let t : Point n := ⟨r, hry.trans_lt y.isLt⟩
  let d := (finitePartition q).part t
  have hd : d ∈ blocks q := (finitePartition q).part_mem.mpr (Finset.mem_univ _)
  have ht : t ∈ d := (finitePartition q).mem_part (Finset.mem_univ _)
  have htail : ∀ v ∈ d, r ≤ v.val := by
    intro v hv
    have hty : t ≤ y := hry
    rcases eq_or_lt_of_le hty with h | h
    · have he := (finitePartition q).part_eq_of_mem hc (h.symm ▸ hy.1)
      change v ∈ (finitePartition q).part t at hv
      exact hry.trans (show y.val ≤ v.val from hy.2 (he ▸ hv))
    have htb : t ∉ b := by
      intro htb
      have hn : t ≤ x := hx.2 ⟨htb, h⟩
      change r ≤ x.val at hn
      dsimp [r] at hn
      omega
    have htc : t ∉ c := fun ht' => (not_lt_of_ge (hy.2 ht')) h
    by_contra hn
    have hvt : v < t := lt_of_not_ge hn
    have hvx : v < x := by
      have hve : v ≠ x := by
        intro he
        exact htb ((finitePartition q).eq_of_mem_parts hd hb (he ▸ hv) hx.1.1 ▸ ht)
      apply lt_of_le_of_ne _ hve
      change v.val ≤ x.val
      change v.val < r at hvt
      dsimp [r] at hvt
      omega
    have hxt : x < t := show x.val < r by dsimp [r]; omega
    have hvt' : q.r v t := q.symm (mem_finitePartition_part.mp hv)
    have hxu : x ∈ b ∪ c := Finset.mem_union_left _ hx.1.1
    have hyu : y ∈ b ∪ c := Finset.mem_union_right _ hy.1
    have hcross : s.r v x := (p.property.1 i.succ).1 _ _ _ _ hvx hxt h
      (p.property.2 i hvt') ((block_mem_iff_rel hbc hxu).mp hyu)
    have hvu := (block_mem_iff_rel hbc hxu).mpr (s.symm hcross)
    rcases Finset.mem_union.mp hvu with h | h
    · exact htb ((finitePartition q).eq_of_mem_parts hd hb hv h ▸ ht)
    · exact htc ((finitePartition q).eq_of_mem_parts hd hc hv h ▸ ht)
  have hfirst := tail_block_in_first p r hmax i.castSucc d hd htail
  exact ⟨t, rfl, d, hfirst, ht, (evenChain_first_matching p).2 _ hfirst, htail⟩

private theorem necklace_half_checked : ∀ n : ℕ,
    ∃ e : Necklace n ≃ EvenChain n,
      ∀ m : Necklace n, ∀ i : Fin (n + 1), (e m).val i = (m.val 0 ⊔ m.val i) :=
  fun n => ⟨necklaceEquivEvenChain n, necklaceEquivEvenChain_apply⟩

private theorem noncrossing_separate_block_stays_inside {n : ℕ} {p : Setoid (Point n)}
    (hp : Noncrossing p) {a b x y : Point n}
    (hax : a < x) (hxb : x < b) (hab : p.r a b) (hsep : ¬ p.r a x) (hxy : p.r x y) :
    a < y ∧ y < b := by
  have hna : y ≠ a := fun e => hsep (p.symm (e ▸ hxy))
  have hnb : y ≠ b := fun e => hsep (p.trans hab (p.symm (e ▸ hxy)))
  constructor
  · rcases lt_or_gt_of_ne hna with h | h
    · exact (hsep (p.trans (p.symm (hp y a x b h hax hxb (p.symm hxy) hab))
        (p.symm hxy))).elim
    · exact h
  · rcases lt_or_gt_of_ne hnb with h | h
    · exact h
    · exact (hsep (hp a x b y hax hxb h hab hxy)).elim

private theorem enclosed_point_forces_later_large_label {n : ℕ} (p : EvenChain n)
    (k : Fin (n + 1)) {a b x : Point n}
    (hax : a < x) (hxb : x < b) (hr : (p.val k).r a b) (hx : ¬ (p.val k).r a x) :
    ∃ i : Fin n, k ≤ i.castSucc ∧ a.val < parkingLabels p i := by
  by_contra hn
  have hmax (i : Fin n) (hki : k ≤ i.castSucc) : parkingLabels p i ≤ a.val :=
    le_of_not_gt (fun h => hn ⟨i, hki, h⟩)
  have hsep : ∀ i : Fin (n + 1), k ≤ i → ¬ (p.val i).r a x := by
    refine Fin.induction ?_ ?_
    · intro h
      have he : k = 0 := Fin.le_zero_iff.mp h
      exact he ▸ hx
    · intro i ih hki hnew
      by_cases he : k = i.succ
      · exact hx (he.symm ▸ hnew)
      have hklt : k < i.succ := lt_of_le_of_ne hki he
      have hk : k ≤ i.castSucc := Nat.le_of_lt_succ hklt
      have hsep := ih hk
      let q := p.val i.castSucc
      let s := p.val i.succ
      have hqr : q.r a b := evenChain_refines p k i.castSucc hk hr
      obtain ⟨U, V, u, v, hU, hV, hne, hUV, hv, hu, he⟩ := parkingLabels_spec p i
      have hparts : blocks s = insert (U ∪ V) (((blocks q).erase U).erase V) :=
        parts_after_merge (finitePartition_mono (p.property.2 i)) (evenChain_step p i) hU hV hne hUV
      let C := (finitePartition s).part a
      have hC : C ∈ blocks s := (finitePartition s).part_mem.mpr (Finset.mem_univ _)
      have haC : a ∈ C := (finitePartition s).mem_part (Finset.mem_univ _)
      have hxC : x ∈ C := mem_finitePartition_part.mpr hnew
      rw [hparts, Finset.mem_insert] at hC
      rcases hC with hC | hC
      · rw [hC, Finset.mem_union] at haC hxC
        rcases haC with haU | haV <;> rcases hxC with hxU | hxV
        · exact hsep ((block_mem_iff_rel hU haU).mp hxU)
        · have hv' := noncrossing_separate_block_stays_inside (p.property.1 i.castSucc).1
            hax hxb hqr hsep ((block_mem_iff_rel hV hxV).mp hv.1)
          have hle : a.val ≤ u.val := hu.2 ⟨haU, hv'.1⟩
          have hsmall := hmax i hk
          omega
        · have hu' := noncrossing_separate_block_stays_inside (p.property.1 i.castSucc).1
            hax hxb hqr hsep ((block_mem_iff_rel hU hxU).mp hu.1.1)
          exact (not_lt_of_ge ((hv.2 haV).trans hu'.1.le)) hu.1.2
        · exact hsep ((block_mem_iff_rel hV haV).mp hxV)
      · exact hsep ((block_mem_iff_rel (Finset.mem_erase.mp (Finset.mem_erase.mp hC).2).2 haC).mp hxC)
  have he := evenChain_last_top p
  have htop : (⊤ : Setoid (Point n)).r a x := trivial
  exact hsep (Fin.last n) (Fin.le_last k) (he.symm ▸ htop)

private theorem matching_pair_after_all_labels_is_adjacent {n : ℕ} (p : EvenChain n)
    (cut : ℕ) (hmax : ∀ i, parkingLabels p i ≤ cut)
    {a b : Point n} (hab : a < b) (hr : (p.val 0).r a b) (ha : cut ≤ a.val) :
    b.val = a.val + 1 := by
  have hlt : a.val < b.val := hab
  by_contra hn
  let x : Point n := ⟨a.val + 1, by have := b.isLt; omega⟩
  have hax : a < x := show a.val < a.val + 1 by omega
  have hxb : x < b := show a.val + 1 < b.val by omega
  have hsep : ¬ (p.val 0).r a x := by
    have hp := evenChain_first_matching p
    intro hx
    exact hxb.ne ((mate_eq hp hax.ne.symm hx).symm.trans (mate_eq hp hab.ne.symm hr))
  obtain ⟨i, _, hi⟩ := enclosed_point_forces_later_large_label p 0 hax hxb hr hsep
  exact (not_lt_of_ge ((hmax i).trans ha)) hi

private theorem next_pair_after_max_forced {n : ℕ} (p : EvenChain n) (i : Fin n)
    (hmax : ∀ j, parkingLabels p j ≤ parkingLabels p i) :
    ∃ a b : Point n, a.val = parkingLabels p i ∧ b.val = a.val + 1 ∧ (p.val 0).r a b := by
  obtain ⟨t, ht, d, hd, htd, _, htail⟩ := next_point_after_max_in_first_pair p i hmax
  let hp := evenChain_first_matching p
  let u := mate hp t
  have htu := (mate_spec hp t).2
  have hud := (block_mem_iff_rel hd htd).mpr htu
  have hle : t.val ≤ u.val := ht ▸ htail u hud
  have hlt : t < u := lt_of_le_of_ne hle (mate_spec hp t).1.symm
  exact ⟨t, u, ht, matching_pair_after_all_labels_is_adjacent p (parkingLabels p i)
    hmax hlt htu (le_of_eq ht.symm), htu⟩

private theorem last_max_merges_forced_pair {n : ℕ} (p : EvenChain n) (i : Fin n)
    (hmax : ∀ j, parkingLabels p j ≤ parkingLabels p i)
    (hlast : ∀ j, i < j → parkingLabels p j < parkingLabels p i) :
    ∃ B : Finset (Point n), ∃ x y z : Point n,
      B ∈ blocks (p.val i.castSucc) ∧ {y, z} ∈ blocks (p.val i.castSucc) ∧
      B ≠ {y, z} ∧ B ∪ {y, z} ∈ blocks (p.val i.succ) ∧
      x ∈ B ∧ x.val + 1 = parkingLabels p i ∧
      y.val = parkingLabels p i ∧ z.val = y.val + 1 := by
  obtain ⟨B, C, x, y, hB, hC, hne, hBC, hy, hx, he⟩ := parkingLabels_spec p i
  have hxy : x.val < y.val := hx.1.2
  have hle : parkingLabels p i ≤ y.val := by omega
  have hye : y.val = parkingLabels p i := by
    by_contra hn
    let t : Point n := ⟨parkingLabels p i, hle.trans_lt y.isLt⟩
    have hxt : x < t := show x.val < parkingLabels p i by omega
    have hty : t < y := show parkingLabels p i < y.val by omega
    have hxin : x ∈ B ∪ C := Finset.mem_union_left _ hx.1.1
    have hyin : y ∈ B ∪ C := Finset.mem_union_right _ hy.1
    have hxy' := (block_mem_iff_rel hBC hxin).mp hyin
    have hsep : ¬ (p.val i.succ).r x t := by
      intro hr
      rcases Finset.mem_union.mp ((block_mem_iff_rel hBC hxin).mpr hr) with ht | ht
      · exact (not_lt_of_ge (hx.2 ⟨ht, hty⟩)) hxt
      · exact (not_lt_of_ge (hy.2 ht)) hty
    obtain ⟨j, hj, hj'⟩ := enclosed_point_forces_later_large_label p i.succ hxt hty hxy' hsep
    have hij : i < j := Nat.lt_of_succ_le hj
    have hsmall := hlast j hij
    omega
  obtain ⟨t, z, ht, hz, htz⟩ := next_pair_after_max_forced p i hmax
  have hty : t = y := Fin.ext (ht.trans hye.symm)
  subst t
  have hyz : (p.val i.castSucc).r y z := evenChain_refines p 0 i.castSucc (Fin.zero_le _) htz
  have hzC := (block_mem_iff_rel hC hy.1).mpr hyz
  have htail (u : Point n) (hu : u ∈ C) : parkingLabels p i ≤ u.val :=
    hye ▸ (show y.val ≤ u.val from hy.2 hu)
  have hc0 := tail_block_in_first p (parkingLabels p i) hmax i.castSucc C hC htail
  have hsub : ({y, z} : Finset (Point n)) ⊆ C :=
    Finset.insert_subset_iff.mpr ⟨hy.1, Finset.singleton_subset_iff.mpr hzC⟩
  have hpair : C = {y, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [(evenChain_first_matching p).2 C hc0]
    simp [show y ≠ z from fun h => by have he := congrArg Fin.val h; omega]
  exact ⟨B, x, y, z, hB, hpair ▸ hC, hpair ▸ hne, hpair ▸ hBC, hx.1.1, he.symm, hye, hz⟩

private structure PairGap (n : ℕ) where
  cut : ℕ
  pos : 0 < cut
  bound : cut ≤ 2 * (n + 1)

private def PairGap.anchor {n : ℕ} (g : PairGap n) : Point n :=
  ⟨g.cut - 1, by have := g.pos; have := g.bound; omega⟩

private def PairGap.low {n : ℕ} (g : PairGap n) : Point (n + 1) :=
  ⟨g.cut, by have := g.bound; omega⟩

private def PairGap.high {n : ℕ} (g : PairGap n) : Point (n + 1) :=
  ⟨g.cut + 1, by have := g.bound; omega⟩

private def PairGap.pair {n : ℕ} (g : PairGap n) : Finset (Point (n + 1)) :=
  {g.low, g.high}

private theorem PairGap.card_pair {n : ℕ} (g : PairGap n) : g.pair.card = 2 := by
  apply Finset.card_eq_two.mpr
  refine ⟨g.low, g.high, ?_, rfl⟩
  intro he
  have h := congrArg Fin.val he
  change g.cut = g.cut + 1 at h
  omega

private def PairGap.embed {n : ℕ} (g : PairGap n) : Point n ↪o Point (n + 1) :=
  OrderEmbedding.ofStrictMono
    (fun x : Point n => ⟨if x.val < g.cut then x.val else x.val + 2, by
      have := x.isLt
      split <;> omega⟩)
    (by
      intro a b h
      change a.val < b.val at h
      change (if a.val < g.cut then a.val else a.val + 2) <
        (if b.val < g.cut then b.val else b.val + 2)
      split_ifs <;> omega)

private theorem PairGap.embed_val {n : ℕ} (g : PairGap n) (x : Point n) :
    (g.embed x).val = if x.val < g.cut then x.val else x.val + 2 := rfl

private theorem PairGap.embed_val_low {n : ℕ} (g : PairGap n) (x : Point n) (hx : x.val < g.cut) :
    (g.embed x).val = x.val := by rw [g.embed_val, if_pos hx]

private theorem PairGap.embed_anchor_val {n : ℕ} (g : PairGap n) :
    (g.embed g.anchor).val + 1 = g.cut := by
  have h := g.pos
  have meet : g.anchor.val < g.cut := by change g.cut - 1 < g.cut; omega
  rw [g.embed_val_low g.anchor meet]
  change g.cut - 1 + 1 = g.cut
  omega

private theorem PairGap.embed_not_mem_pair {n : ℕ} (g : PairGap n) (x : Point n) :
    g.embed x ∉ g.pair := by
  intro h
  simp only [PairGap.pair, Finset.mem_insert, Finset.mem_singleton] at h
  have h' : (g.embed x).val = g.cut ∨ (g.embed x).val = g.cut + 1 :=
    h.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h))
  rw [g.embed_val] at h'
  split_ifs at h' <;> omega

private theorem PairGap.cases_point {n : ℕ} (g : PairGap n) (y : Point (n + 1)) :
    y ∈ g.pair ∨ ∃ x : Point n, g.embed x = y := by
  have hb := g.bound
  have hy := y.isLt
  by_cases hl : y.val < g.cut
  · let x : Point n := ⟨y.val, by omega⟩
    exact Or.inr ⟨x, Fin.ext (g.embed_val_low x hl)⟩
  by_cases hh : g.cut + 1 < y.val
  · let x : Point n := ⟨y.val - 2, by omega⟩
    have hne : ¬ x.val < g.cut := by change ¬ y.val - 2 < g.cut; omega
    refine Or.inr ⟨x, ?_⟩
    apply Fin.ext
    rw [g.embed_val, if_neg hne]
    change y.val - 2 + 2 = y.val
    omega
  have he : y.val = g.cut ∨ y.val = g.cut + 1 := by omega
  exact Or.inl (he.elim (fun h => Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    (fun h => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h)))))

private theorem PairGap.mem_pair_val {n : ℕ} (g : PairGap n) {x : Point (n + 1)}
    (hx : x ∈ g.pair) : x.val = g.cut ∨ x.val = g.cut + 1 := by
  rcases Finset.mem_insert.mp hx with e | e
  · exact Or.inl (congrArg Fin.val e)
  · exact Or.inr (congrArg Fin.val (Finset.mem_singleton.mp e))

private def PairGap.collapse {n : ℕ} (g : PairGap n) (x : Point (n + 1)) : Point n :=
  ⟨if x.val < g.cut then x.val else if x.val ≤ g.cut + 1 then g.cut - 1 else x.val - 2,
    by
      have := g.bound
      have := g.pos
      have := x.isLt
      split
      · omega
      · split <;> omega⟩

private theorem PairGap.collapse_embed {n : ℕ} (g : PairGap n) (x : Point n) :
    g.collapse (g.embed x) = x := by
  apply Fin.ext
  change (if (g.embed x).val < g.cut then (g.embed x).val else
    if (g.embed x).val ≤ g.cut + 1 then g.cut - 1 else (g.embed x).val - 2) = x.val
  rw [g.embed_val]
  split_ifs <;> omega

private theorem PairGap.collapse_pair {n : ℕ} (g : PairGap n) {x : Point (n + 1)}
    (hx : x ∈ g.pair) : g.collapse x = g.anchor := by
  apply Fin.ext
  change (if x.val < g.cut then x.val else if x.val ≤ g.cut + 1 then g.cut - 1 else x.val - 2) =
    g.cut - 1
  rcases g.mem_pair_val hx with h | h <;> rw [h] <;> split_ifs <;> omega

private theorem PairGap.monotone_collapse {n : ℕ} (g : PairGap n) : Monotone g.collapse := by
  intro x y hxy
  change x.val ≤ y.val at hxy
  have := g.pos
  change (if x.val < g.cut then x.val else if x.val ≤ g.cut + 1 then g.cut - 1 else x.val - 2) ≤
    (if y.val < g.cut then y.val else if y.val ≤ g.cut + 1 then g.cut - 1 else y.val - 2)
  split_ifs <;> omega

private theorem PairGap.embed_anchor_lt_pair {n : ℕ} (g : PairGap n) {x : Point (n + 1)}
    (hx : x ∈ g.pair) : g.embed g.anchor < x := by
  have hh := g.embed_anchor_val
  have hx' := g.mem_pair_val hx
  change (g.embed g.anchor).val < x.val
  omega

private theorem PairGap.le_embed_of_collapse_lt {n : ℕ} (g : PairGap n)
    {x : Point (n + 1)} {y : Point n} (h : g.collapse x < y) : x < g.embed y := by
  by_contra hn
  have hh := g.monotone_collapse (le_of_not_gt hn)
  rw [g.collapse_embed] at hh
  exact (not_lt_of_ge hh) h

private def liftPair {n : ℕ} (g : PairGap n) (attached : Bool) (p : Setoid (Point n)) :
    Setoid (Point (n + 1)) :=
  if attached then p.comap g.collapse else p.comap g.collapse ⊓ Setoid.ker (· ∈ g.pair)

private theorem liftPair_rel {n : ℕ} (g : PairGap n) (attached : Bool) (p : Setoid (Point n))
    (x y : Point (n + 1)) :
    (liftPair g attached p).r x y ↔
      p.r (g.collapse x) (g.collapse y) ∧ (attached = true ∨ (x ∈ g.pair ↔ y ∈ g.pair)) := by
  cases attached
  · simp only [Bool.false_eq_true, false_or]
    exact ⟨fun h => ⟨h.1, Iff.of_eq h.2⟩, fun h => ⟨h.1, propext h.2⟩⟩
  · simp only [true_or, and_true]
    rfl

private theorem liftPair_le {n : ℕ} (g : PairGap n) {p q : Setoid (Point n)} (h : p ≤ q)
    {a b : Bool} (hab : a = true → b = true) : liftPair g a p ≤ liftPair g b q := by
  intro x y hxy
  rw [liftPair_rel] at hxy ⊢
  exact ⟨h hxy.1, hxy.2.imp hab id⟩

private theorem liftPair_pullback {n : ℕ} (g : PairGap n) (a : Bool) (p : Setoid (Point n)) :
    (liftPair g a p).comap g.embed = p := by
  ext x y
  change (liftPair g a p).r (g.embed x) (g.embed y) ↔ p.r x y
  rw [liftPair_rel, g.collapse_embed, g.collapse_embed]
  simp [g.embed_not_mem_pair]

private theorem noncrossing_liftPair {n : ℕ} (g : PairGap n) (a : Bool) {p : Setoid (Point n)}
    (hp : Noncrossing p) : Noncrossing (liftPair g a p) := by
  intro x y z w hxy hyz hzw hxz hyw
  have hxz' := (liftPair_rel g a p x z).mp hxz
  have hyw' := (liftPair_rel g a p y w).mp hyw
  have h_anc (u v : Point (n + 1)) (h : u < v) (_h : g.collapse u = g.collapse v) :
      u ∈ g.pair ∨ v ∈ g.pair := by
    rcases g.cases_point u with hu | ⟨s, rfl⟩
    · exact Or.inl hu
    rcases g.cases_point v with hv | ⟨t, rfl⟩
    · exact Or.inr hv
    rw [g.collapse_embed, g.collapse_embed] at _h
    exact (h.ne (congrArg g.embed _h)).elim
  have hh (u v w : Point (n + 1)) (huv : u < v) (hvw : v < w)
      (hu : u ∈ g.pair) (hw : w ∈ g.pair) : False := by
    have h1 := g.mem_pair_val hu
    have h2 := g.mem_pair_val hw
    change u.val < v.val at huv
    change v.val < w.val at hvw
    omega
  have htags : a = true ∨ (x ∈ g.pair ↔ y ∈ g.pair) := by
    rcases hxz'.2 with ha | hx'
    · exact Or.inl ha
    rcases hyw'.2 with ha | hy'
    · exact Or.inl ha
    exact Or.inr (iff_of_false (fun h => hh x y z hxy hyz h (hx'.mp h))
      (fun h => hh y z w hyz hzw h (hy'.mp h)))
  refine (liftPair_rel g a p x y).mpr ⟨?_, htags⟩
  have h1 := g.monotone_collapse hxy.le
  have h2 := g.monotone_collapse hyz.le
  have h3 := g.monotone_collapse hzw.le
  rcases lt_or_eq_of_le h1 with h1 | h1
  · rcases lt_or_eq_of_le h2 with h2 | h2
    · rcases lt_or_eq_of_le h3 with h3 | h3
      · exact hp _ _ _ _ h1 h2 h3 hxz'.1 hyw'.1
      · exact p.trans hxz'.1 (p.symm (h3.symm ▸ hyw'.1))
    · exact h2.symm ▸ hxz'.1
  · exact h1.symm ▸ p.refl (g.collapse x)

private def liftClass {n : ℕ} (g : PairGap n) (attached : Bool) (C : Finset (Point n)) :
    Finset (Point (n + 1)) :=
  C.map g.embed.toEmbedding ∪ (if attached = true ∧ g.anchor ∈ C then g.pair else ∅)

private theorem mem_liftClass_embed {n : ℕ} (g : PairGap n) (a : Bool)
    (C : Finset (Point n)) (x : Point n) : g.embed x ∈ liftClass g a C ↔ x ∈ C := by
  have hm : g.embed x ∈ C.map g.embed.toEmbedding ↔ x ∈ C := Finset.mem_map' _
  unfold liftClass
  rw [Finset.mem_union, hm]
  split_ifs <;> simp [g.embed_not_mem_pair]

private theorem mem_liftClass_pair {n : ℕ} (g : PairGap n) (a : Bool) (C : Finset (Point n))
    {x : Point (n + 1)} (hx : x ∈ g.pair) :
    x ∈ liftClass g a C ↔ a = true ∧ g.anchor ∈ C := by
  have hn : x ∉ C.map g.embed.toEmbedding := by
    intro hm
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hm
    exact g.embed_not_mem_pair y hx
  unfold liftClass
  rw [Finset.mem_union, or_iff_right hn]
  split_ifs <;> simp_all

private theorem liftClass_inj {n : ℕ} (g : PairGap n) (a : Bool) :
    Function.Injective (liftClass g a) := by
  intro B C h
  ext x
  rw [← mem_liftClass_embed g a B x, ← mem_liftClass_embed g a C x, h]

private theorem liftClass_union {n : ℕ} (g : PairGap n) (a : Bool) (B C : Finset (Point n)) :
    liftClass g a (B ∪ C) = liftClass g a B ∪ liftClass g a C := by
  ext x
  rcases g.cases_point x with hx | ⟨t, rfl⟩
  · simp only [Finset.mem_union, mem_liftClass_pair g a _ hx, and_or_left]
  · simp only [Finset.mem_union, mem_liftClass_embed]

private theorem liftClass_part {n : ℕ} (g : PairGap n) (a : Bool) (p : Setoid (Point n))
    (x : Point n) :
    (finitePartition (liftPair g a p)).part (g.embed x) =
      liftClass g a ((finitePartition p).part x) := by
  ext t
  rcases g.cases_point t with ht | ⟨y, rfl⟩
  · rw [mem_finitePartition_part, liftPair_rel, g.collapse_embed, g.collapse_pair ht,
      mem_liftClass_pair g a _ ht, mem_finitePartition_part]
    simp [g.embed_not_mem_pair, ht, and_comm]
  · rw [mem_finitePartition_part, liftPair_rel, g.collapse_embed, g.collapse_embed,
      mem_liftClass_embed, mem_finitePartition_part]
    simp [g.embed_not_mem_pair]

private theorem liftClass_mem_blocks {n : ℕ} (g : PairGap n) (a : Bool) {p : Setoid (Point n)}
    {C : Finset (Point n)} (hC : C ∈ blocks p) : liftClass g a C ∈ blocks (liftPair g a p) := by
  obtain ⟨x, hx⟩ := exists_block_rep hC
  rw [← hx, ← liftClass_part]
  exact (finitePartition (liftPair g a p)).part_mem.mpr (Finset.mem_univ _)

private theorem liftPair_pair_part {n : ℕ} (g : PairGap n) (p : Setoid (Point n))
    {x : Point (n + 1)} (hx : x ∈ g.pair) :
    (finitePartition (liftPair g false p)).part x = g.pair := by
  ext t
  rw [mem_finitePartition_part, liftPair_rel, g.collapse_pair hx]
  simp only [Bool.false_eq_true, false_or, hx, true_iff]
  exact ⟨And.right, fun ht => ⟨g.collapse_pair ht ▸ p.refl g.anchor, ht⟩⟩

private theorem liftPair_pair_mem {n : ℕ} (g : PairGap n) (p : Setoid (Point n)) :
    g.pair ∈ blocks (liftPair g false p) := by
  rw [← liftPair_pair_part g p (show g.low ∈ g.pair from Finset.mem_insert_self _ _)]
  exact (finitePartition (liftPair g false p)).part_mem.mpr (Finset.mem_univ _)

private theorem liftPair_all_blocks {n : ℕ} (g : PairGap n) (a : Bool) (p : Setoid (Point n))
    (C : Finset (Point (n + 1))) :
    C ∈ blocks (liftPair g a p) ↔
      (∃ B ∈ blocks p, liftClass g a B = C) ∨ (a = false ∧ C = g.pair) := by
  constructor
  · intro hC
    obtain ⟨x, hx⟩ := exists_block_rep hC
    rcases g.cases_point x with hxp | ⟨t, rfl⟩
    · cases a
      · exact Or.inr ⟨rfl, hx.symm.trans (liftPair_pair_part g p hxp)⟩
      · have he : (liftPair g true p).r (g.embed g.anchor) x := by
          rw [liftPair_rel, g.collapse_embed, g.collapse_pair hxp]
          exact ⟨p.refl _, Or.inl rfl⟩
        refine Or.inl ⟨_, (finitePartition p).part_mem.mpr (Finset.mem_univ g.anchor), ?_⟩
        rw [← liftClass_part, same_part_iff.mpr he, hx]
    · refine Or.inl ⟨_, (finitePartition p).part_mem.mpr (Finset.mem_univ t), ?_⟩
      rw [← liftClass_part, hx]
  · rintro (⟨B, hB, rfl⟩ | ⟨rfl, rfl⟩)
    · exact liftClass_mem_blocks g a hB
    · exact liftPair_pair_mem g p

private theorem pair_ne_liftClass {n : ℕ} (g : PairGap n) (a : Bool) {p : Setoid (Point n)}
    {B : Finset (Point n)} (hB : B ∈ blocks p) : g.pair ≠ liftClass g a B := by
  obtain ⟨x, hx⟩ := (finitePartition p).nonempty_of_mem_parts hB
  intro h
  exact g.embed_not_mem_pair x (h.symm ▸ (mem_liftClass_embed g a B x).mpr hx)

private theorem liftPair_card_blocks {n : ℕ} (g : PairGap n) (a : Bool)
    (p : Setoid (Point n)) :
    (blocks (liftPair g a p)).card = (blocks p).card + if a then 0 else 1 := by
  let image := (blocks p).image (liftClass g a)
  have hc : image.card = (blocks p).card :=
    Finset.card_image_of_injective _ (liftClass_inj g a)
  cases a
  · have he : blocks (liftPair g false p) = insert g.pair image := by
      ext C
      simp only [liftPair_all_blocks, Finset.mem_insert, image, Finset.mem_image, true_and, or_comm]
    have hn : g.pair ∉ image := by
      rintro hm
      obtain ⟨B, hB, he'⟩ := Finset.mem_image.mp hm
      exact pair_ne_liftClass g false hB he'.symm
    rw [he, Finset.card_insert_of_notMem hn, hc]
    rfl
  · have he : blocks (liftPair g true p) = image := by
      ext C
      simp only [liftPair_all_blocks, image, Finset.mem_image, Bool.true_eq_false, false_and, or_false]
    rw [he, hc]
    rfl

private theorem liftClass_card {n : ℕ} (g : PairGap n) (a : Bool) (B : Finset (Point n)) :
    (liftClass g a B).card = B.card + if a = true ∧ g.anchor ∈ B then 2 else 0 := by
  unfold liftClass
  split_ifs
  · have hd : Disjoint (B.map g.embed.toEmbedding) g.pair :=
      Finset.disjoint_left.mpr fun x hx hy => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
        exact g.embed_not_mem_pair u hy
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, g.card_pair]
  · rw [Finset.union_empty, Finset.card_map, Nat.add_zero]

private theorem liftPair_even_iff {n : ℕ} (g : PairGap n) (a : Bool) (p : Setoid (Point n)) :
    (∀ B ∈ blocks (liftPair g a p), Even B.card) ↔ (∀ B ∈ blocks p, Even B.card) := by
  constructor
  · intro h B hB
    have H := h _ (liftClass_mem_blocks g a hB)
    rw [liftClass_card] at H
    rcases H with ⟨k, hk⟩
    split_ifs at hk
    · exact ⟨k - 1, by omega⟩
    · exact ⟨k, by omega⟩
  · intro h C hC
    rcases (liftPair_all_blocks g a p C).mp hC with ⟨B, hB, rfl⟩ | ⟨rfl, rfl⟩
    · rw [liftClass_card]
      obtain ⟨k, hk⟩ := h B hB
      split_ifs
      · exact ⟨k + 1, by omega⟩
      · exact ⟨k, by omega⟩
    · rw [g.card_pair]
      exact ⟨1, rfl⟩

private theorem liftClass_min {n : ℕ} (g : PairGap n) (a : Bool) {C : Finset (Point n)}
    {y : Point n} (hy : IsLeast (↑C : Set (Point n)) y) :
    IsLeast (↑(liftClass g a C) : Set (Point (n + 1))) (g.embed y) := by
  refine ⟨(mem_liftClass_embed g a C y).mpr hy.1, ?_⟩
  intro t ht
  rcases g.cases_point t with hgap | ⟨u, rfl⟩
  · have hh := (mem_liftClass_pair g a C hgap).mp ht
    exact (g.embed.monotone (hy.2 hh.2)).trans (g.embed_anchor_lt_pair hgap).le
  · exact g.embed.monotone (hy.2 ((mem_liftClass_embed g a C u).mp ht))

private theorem liftLabel_core {n : ℕ} (g : PairGap n) (a : Bool)
    {p q : Setoid (Point n)} {k : ℕ} (hk : HasMergeLabel p q k) :
    ∃ B C : Finset (Point (n + 1)), ∃ x y : Point (n + 1),
      B ∈ blocks (liftPair g a p) ∧ C ∈ blocks (liftPair g a p) ∧ B ≠ C ∧
      B ∪ C ∈ blocks (liftPair g a q) ∧ IsLeast (↑C : Set (Point (n + 1))) y ∧
      x ∈ B ∧ x < y ∧ k ≤ x.val + 1 ∧
      ((k ≤ g.cut ∧ (a = true → k < g.cut)) →
        IsGreatest {z : Point (n + 1) | z ∈ B ∧ z < y} x ∧ k = x.val + 1) := by
  obtain ⟨B, C, x, y, hB, hC, hne, hBC, hy, hx, rfl⟩ := hk
  let M := liftClass g a B
  let N := liftClass g a C
  have hh : M ∪ N ∈ blocks (liftPair g a q) := by
    change liftClass g a B ∪ liftClass g a C ∈ blocks (liftPair g a q)
    rw [← liftClass_union]
    exact liftClass_mem_blocks g a hBC
  have h_ex := (mem_liftClass_embed g a B x).mpr hx.1.1
  have h_ele : g.embed x < g.embed y := g.embed.strictMono hx.1.2
  have hval : x.val ≤ (g.embed x).val := by rw [g.embed_val]; split_ifs <;> omega
  refine ⟨M, N, g.embed x, g.embed y, liftClass_mem_blocks g a hB, liftClass_mem_blocks g a hC,
    fun he => hne (liftClass_inj g a he), hh, liftClass_min g a hy, h_ex, h_ele, by omega, ?_⟩
  intro hl
  have he : x.val < g.cut := by omega
  refine ⟨⟨⟨h_ex, h_ele⟩, ?_⟩, by rw [g.embed_val_low x he]⟩
  rintro t ⟨ht, hty⟩
  rcases g.cases_point t with hgap | ⟨z, rfl⟩
  · have hg := (mem_liftClass_pair g a B hgap).mp ht
    have haz : g.anchor < y := g.embed.lt_iff_lt.mp ((g.embed_anchor_lt_pair hgap).trans hty)
    have hax : g.anchor ≤ x := hx.2 ⟨hg.2, haz⟩
    have hcut : x.val + 1 < g.cut := hl.2 hg.1
    have hv : g.anchor.val ≤ x.val := hax
    change g.cut - 1 ≤ x.val at hv
    omega
  · exact g.embed.monotone (hx.2 ⟨(mem_liftClass_embed g a B z).mp ht, g.embed.lt_iff_lt.mp hty⟩)

private theorem liftLabel_monotone {n : ℕ} (g : PairGap n) (a : Bool)
    {p q : Setoid (Point n)} {k : ℕ} (hk : HasMergeLabel p q k) :
    ∃ j, k ≤ j ∧ HasMergeLabel (liftPair g a p) (liftPair g a q) j := by
  obtain ⟨B, C, x, y, hB, hC, hne, hBC, hy, hxB, hxy, hle, _⟩ := liftLabel_core g a hk
  let below := B.filter (· < y)
  have he : below.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxB, hxy⟩⟩
  let z := below.max' he
  have hz : IsGreatest {t : Point (n + 1) | t ∈ B ∧ t < y} z := by
    simpa only [below, Finset.coe_filter] using Finset.isGreatest_max' below he
  have hle' : x.val ≤ z.val := hz.2 ⟨hxB, hxy⟩
  exact ⟨z.val + 1, by omega, B, C, z, y, hB, hC, hne, hBC, hy, hz, rfl⟩

private theorem liftLabel_preserved {n : ℕ} (g : PairGap n) (a : Bool)
    {p q : Setoid (Point n)} {k : ℕ} (hk : HasMergeLabel p q k)
    (hle : k ≤ g.cut) (hLa : a = true → k < g.cut) :
    HasMergeLabel (liftPair g a p) (liftPair g a q) k := by
  obtain ⟨B, C, x, y, hB, hC, hne, hBC, hy, _, _, _, hm⟩ := liftLabel_core g a hk
  have ⟨hx, he⟩ := hm ⟨hle, hLa⟩
  exact ⟨B, C, x, y, hB, hC, hne, hBC, hy, hx, he⟩

private theorem attachPair_label {n : ℕ} (g : PairGap n) (p : Setoid (Point n)) :
    HasMergeLabel (liftPair g false p) (liftPair g true p) g.cut := by
  let B := (finitePartition p).part g.anchor
  have hB : B ∈ blocks p := (finitePartition p).part_mem.mpr (Finset.mem_univ _)
  have hx : g.anchor ∈ B := (finitePartition p).mem_part (Finset.mem_univ _)
  let C := liftClass g false B
  have hCB : C ∪ g.pair = liftClass g true B := by simp [C, liftClass, hx]
  have hlow : IsLeast (↑g.pair : Set (Point (n + 1))) g.low := by
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    intro t ht
    have hh := g.mem_pair_val ht
    change g.cut ≤ t.val
    omega
  refine ⟨C, g.pair, g.embed g.anchor, g.low, liftClass_mem_blocks g false hB,
    liftPair_pair_mem g p, (pair_ne_liftClass g false hB).symm, ?_, hlow, ?_, g.embed_anchor_val.symm⟩
  · rw [hCB]
    exact liftClass_mem_blocks g true hB
  · refine ⟨⟨(mem_liftClass_embed g false B g.anchor).mpr hx,
      g.embed_anchor_lt_pair hlow.1⟩, ?_⟩
    rintro z ⟨hz, hzlt⟩
    change z.val < g.cut at hzlt
    change z.val ≤ (g.embed g.anchor).val
    have := g.embed_anchor_val
    omega

private def afterMerge {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) : Bool :=
  decide (i.val < j.val)

private def shortStage {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin (n + 1) :=
  ⟨j.val - if i.val < j.val then 1 else 0, by
    have := i.isLt
    have := j.isLt
    split_ifs <;> omega⟩

private def longStage {n : ℕ} (i j : Fin (n + 1)) : Fin (n + 2) :=
  ⟨j.val + if i.val < j.val then 1 else 0, by
    have := j.isLt
    split_ifs <;> omega⟩

private theorem afterMerge_castSucc {n : ℕ} (i : Fin (n + 1)) :
    afterMerge i i.castSucc = false := by simp [afterMerge]

private theorem afterMerge_succ {n : ℕ} (i : Fin (n + 1)) :
    afterMerge i i.succ = true := by simp [afterMerge]

private theorem shortStage_castSucc {n : ℕ} (i : Fin (n + 1)) :
    shortStage i i.castSucc = i := by ext; simp [shortStage]

private theorem shortStage_succ {n : ℕ} (i : Fin (n + 1)) :
    shortStage i i.succ = i := by ext; simp [shortStage]

private theorem shortStage_longStage {n : ℕ} (i j : Fin (n + 1)) :
    shortStage i (longStage i j) = j := by
  apply Fin.ext
  change j.val + (if i.val < j.val then 1 else 0) -
    (if i.val < j.val + (if i.val < j.val then 1 else 0) then 1 else 0) = j.val
  split_ifs <;> omega

private theorem longStage_shortStage_or_removed {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    longStage i (shortStage i j) = j ∨ j = i.succ := by
  by_cases h : j.val = i.val + 1
  · exact Or.inr (Fin.ext h)
  · apply Or.inl
    apply Fin.ext
    change j.val - (if i.val < j.val then 1 else 0) +
      (if i.val < j.val - (if i.val < j.val then 1 else 0) then 1 else 0) = j.val
    split_ifs <;> omega

private theorem timeline_other_step {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    let k := i.succAbove j
    shortStage i k.castSucc = j.castSucc ∧ shortStage i k.succ = j.succ ∧
      afterMerge i k.castSucc = afterMerge i k.succ := by
  dsimp only
  by_cases hj : j.val < i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    have h1 : ¬ i.val < j.val := by omega
    have h2 : ¬ i.val < j.val + 1 := by omega
    refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
    · simp [shortStage, h1]
    · simp [shortStage, h2]
    · simp [afterMerge, h1, h2]
  · have h' : i ≤ j.castSucc := Nat.le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ h']
    have h1 : i.val < j.val + 1 := by omega
    have h2 : i.val < j.val + 1 + 1 := by omega
    refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
    · simp [shortStage, h1]
    · simp [shortStage, h2]
    · simp [afterMerge, h1, h2]

private noncomputable def insertChain {n : ℕ} (p : EvenChain n) (g : PairGap n)
    (i : Fin (n + 1)) : EvenChain (n + 1) := by
  let f (j : Fin (n + 2)) := liftPair g (afterMerge i j) (p.val (shortStage i j))
  refine ⟨f, fun j => ⟨noncrossing_liftPair g _ (p.property.1 _).1,
    (liftPair_even_iff g _ _).mpr (p.property.1 _).2.1, ?_⟩, ?_⟩
  · change (blocks (liftPair g (afterMerge i j) (p.val (shortStage i j)))).card = _
    rw [liftPair_card_blocks, (p.property.1 _).2.2]
    unfold afterMerge shortStage
    simp only [decide_eq_true_eq]
    have := i.isLt
    have := j.isLt
    split_ifs <;> omega
  · intro j
    change liftPair g (afterMerge i j.castSucc) (p.val (shortStage i j.castSucc)) ≤
      liftPair g (afterMerge i j.succ) (p.val (shortStage i j.succ))
    by_cases h : j = i
    · subst j
      rw [afterMerge_castSucc, afterMerge_succ, shortStage_castSucc, shortStage_succ]
      exact liftPair_le g le_rfl (fun _ => rfl)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    obtain ⟨h0, h1, ha⟩ := timeline_other_step i k
    rw [h0, h1, ha]
    exact liftPair_le g (p.property.2 k) id

private theorem insertChain_label_at {n : ℕ} (p : EvenChain n) (g : PairGap n)
    (i : Fin (n + 1)) : parkingLabels (insertChain p g i) i = g.cut := by
  let P := insertChain p g i
  have hh : HasMergeLabel (P.val i.castSucc) (P.val i.succ) g.cut := by
    change HasMergeLabel
      (liftPair g (afterMerge i i.castSucc) (p.val (shortStage i i.castSucc)))
      (liftPair g (afterMerge i i.succ) (p.val (shortStage i i.succ))) g.cut
    rw [afterMerge_castSucc, afterMerge_succ, shortStage_castSucc, shortStage_succ]
    exact attachPair_label g (p.val i)
  exact (existsUnique_mergeLabel (P.property.2 i) (evenChain_step P i)).unique
    (parkingLabels_spec P i) hh

private theorem insertChain_label_other {n : ℕ} (p : EvenChain n) (g : PairGap n)
    (i : Fin (n + 1)) (j : Fin n) (hle : parkingLabels p j ≤ g.cut)
    (hafter : i < i.succAbove j → parkingLabels p j < g.cut) :
    parkingLabels (insertChain p g i) (i.succAbove j) = parkingLabels p j := by
  let P := insertChain p g i
  let k := i.succAbove j
  have hh : HasMergeLabel (P.val k.castSucc) (P.val k.succ) (parkingLabels p j) := by
    obtain ⟨h0, h1, ha⟩ := timeline_other_step i j
    change HasMergeLabel
      (liftPair g (afterMerge i k.castSucc) (p.val (shortStage i k.castSucc)))
      (liftPair g (afterMerge i k.succ) (p.val (shortStage i k.succ))) _
    change shortStage i k.castSucc = _ at h0
    change shortStage i k.succ = _ at h1
    change afterMerge i k.castSucc = afterMerge i k.succ at ha
    rw [h0, h1, ← ha]
    exact liftLabel_preserved g _ (parkingLabels_spec p j) hle (fun h => hafter (of_decide_eq_true h))
  exact (existsUnique_mergeLabel (P.property.2 k) (evenChain_step P k)).unique
    (parkingLabels_spec P k) hh

private theorem liftPair_recovers_before {n : ℕ} (g : PairGap n) (p : Setoid (Point (n + 1)))
    (hpair : g.pair ∈ blocks p) : liftPair g false (p.comap g.embed) = p := by
  ext x y
  rw [liftPair_rel]
  simp only [Bool.false_eq_true, false_or]
  rcases g.cases_point x with hx | ⟨u, rfl⟩ <;> rcases g.cases_point y with hy | ⟨v, rfl⟩
  · rw [g.collapse_pair hx, g.collapse_pair hy]
    exact iff_of_true ⟨p.refl _, iff_of_true hx hy⟩ ((block_mem_iff_rel hpair hx).mp hy)
  · have hn := g.embed_not_mem_pair v
    exact iff_of_false (fun h => hn (h.2.mp hx)) (fun h => hn ((block_mem_iff_rel hpair hx).mpr h))
  · have hn := g.embed_not_mem_pair u
    exact iff_of_false (fun h => hn (h.2.mpr hy)) (fun h =>
      hn ((block_mem_iff_rel hpair hy).mpr (p.symm h)))
  · rw [g.collapse_embed, g.collapse_embed]
    simp [g.embed_not_mem_pair, Setoid.comap_rel]

private theorem liftPair_recovers_after {n : ℕ} (g : PairGap n) (p : Setoid (Point (n + 1)))
    (hpair : ∀ t ∈ g.pair, p.r (g.embed g.anchor) t) :
    liftPair g true (p.comap g.embed) = p := by
  have hr (t : Point (n + 1)) : p.r (g.embed (g.collapse t)) t := by
    rcases g.cases_point t with ht | ⟨x, rfl⟩
    · rw [g.collapse_pair ht]
      exact hpair t ht
    · rw [g.collapse_embed]
  ext x y
  change p.r (g.embed (g.collapse x)) (g.embed (g.collapse y)) ↔ p.r x y
  exact ⟨fun h => p.trans (p.symm (hr x)) (p.trans h (hr y)),
    fun h => p.trans (hr x) (p.trans h (p.symm (hr y)))⟩

private structure GapAt {n : ℕ} (p : EvenChain (n + 1)) (g : PairGap n) (i : Fin (n + 1)) : Prop where
  separate : g.pair ∈ blocks (p.val i.castSucc)
  attached : ∀ t ∈ g.pair, (p.val i.succ).r (g.embed g.anchor) t

private theorem forced_gap_at {n : ℕ} (p : EvenChain (n + 1)) (g : PairGap n)
    (i : Fin (n + 1)) (he : g.cut = parkingLabels p i)
    (hmax : ∀ j, parkingLabels p j ≤ g.cut)
    (hlast : ∀ j, i < j → parkingLabels p j < g.cut) : GapAt p g i := by
  obtain ⟨B, x, y, z, hB, hpair, _, hBC, hx, hr, hy, hz⟩ :=
    last_max_merges_forced_pair p i (fun j => he ▸ hmax j) (fun j hj => he ▸ hlast j hj)
  have ex : x = g.embed g.anchor := Fin.ext (by have := g.embed_anchor_val; omega)
  have ey : y = g.low := Fin.ext (by change y.val = g.cut; omega)
  have ez : z = g.high := Fin.ext (by change z.val = g.cut + 1; omega)
  refine ⟨?_, ?_⟩
  · simpa only [ey, ez, PairGap.pair] using hpair
  · intro t ht
    have hx' : x ∈ B ∪ ({y, z} : Finset (Point (n + 1))) := Finset.mem_union_left _ hx
    rw [← ex]
    apply (block_mem_iff_rel hBC hx').mp
    exact Finset.mem_union_right _ (by simpa only [ey, ez, PairGap.pair] using ht)

private theorem separate_before_gap {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) {j : Fin (n + 2)} (hj : j ≤ i.castSucc) :
    g.pair ∈ blocks (p.val j) := by
  let C := (finitePartition (p.val j)).part g.low
  have hc : C ∈ blocks (p.val j) := (finitePartition (p.val j)).part_mem.mpr (Finset.mem_univ _)
  have hx : g.low ∈ g.pair := Finset.mem_insert_self _ _
  have sub : C ⊆ g.pair := fun y hy =>
    (block_mem_iff_rel H.separate hx).mpr (evenChain_refines p j i.castSucc hj
      (mem_finitePartition_part.mp hy))
  have pos := Finset.card_pos.mpr ((finitePartition (p.val j)).nonempty_of_mem_parts hc)
  obtain ⟨k, hk⟩ := (p.property.1 j).2.1 C hc
  have he : C = g.pair := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [g.card_pair]
    omega
  exact he ▸ hc

private theorem gap_stage_recover {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) (j : Fin (n + 2)) :
    liftPair g (afterMerge i j) ((p.val j).comap g.embed) = p.val j := by
  by_cases hj : i.val < j.val
  · have hlo : i.succ ≤ j := Nat.succ_le_of_lt hj
    rw [show afterMerge i j = true from decide_eq_true hj]
    exact liftPair_recovers_after g _ (fun t ht =>
      evenChain_refines p i.succ j hlo (H.attached t ht))
  · have hhi : j ≤ i.castSucc := Nat.le_of_not_gt hj
    rw [show afterMerge i j = false from decide_eq_false hj]
    exact liftPair_recovers_before g _ (separate_before_gap H hhi)

private theorem gap_pullback_same_at_merge {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) :
    (p.val i.castSucc).comap g.embed = (p.val i.succ).comap g.embed := by
  have h0 := gap_stage_recover H i.castSucc
  have h1 := gap_stage_recover H i.succ
  rw [afterMerge_castSucc] at h0
  rw [afterMerge_succ] at h1
  have hcard := evenChain_step p i
  rw [← h0, ← h1, liftPair_card_blocks, liftPair_card_blocks] at hcard
  have hle : (p.val i.castSucc).comap g.embed ≤ (p.val i.succ).comap g.embed :=
    fun _ _ h => p.property.2 i h
  apply eq_of_le_of_card_blocks hle
  simp at hcard
  omega

private theorem gap_pullback_shortStage {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) (j : Fin (n + 2)) :
    (p.val (longStage i (shortStage i j))).comap g.embed = (p.val j).comap g.embed := by
  rcases longStage_shortStage_or_removed i j with he | rfl
  · rw [he]
  · have hl : longStage i i = i.castSucc := Fin.ext (by simp [longStage])
    rw [shortStage_succ, hl, gap_pullback_same_at_merge H]

private noncomputable def deleteChain {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) : EvenChain n := by
  let f (j : Fin (n + 1)) := (p.val (longStage i j)).comap g.embed
  refine ⟨f, fun j => ⟨noncrossing_comap (p.property.1 _).1 g.embed, ?_, ?_⟩, ?_⟩
  · apply (liftPair_even_iff g (afterMerge i (longStage i j)) (f j)).mp
    change ∀ B ∈ blocks (liftPair g (afterMerge i (longStage i j))
      ((p.val (longStage i j)).comap g.embed)), Even B.card
    rw [gap_stage_recover H]
    exact (p.property.1 _).2.1
  · have hc := (p.property.1 (longStage i j)).2.2
    rw [← gap_stage_recover H (longStage i j), liftPair_card_blocks] at hc
    change (blocks ((p.val (longStage i j)).comap g.embed)).card = _
    have hj := j.isLt
    have hi := i.isLt
    by_cases h : i.val < j.val
    · have hval : (longStage i j).val = j.val + 1 := by simp [longStage, h]
      have hflag : afterMerge i (longStage i j) = true := by
        unfold afterMerge
        rw [hval]
        exact decide_eq_true (by omega)
      rw [hval, hflag] at hc
      simp only [if_true, Nat.add_zero] at hc
      omega
    · have hval : (longStage i j).val = j.val := by simp [longStage, h]
      have hflag : afterMerge i (longStage i j) = false := by simp [afterMerge, hval, h]
      rw [hval, hflag] at hc
      simp only [Bool.false_eq_true, if_false] at hc
      omega
  · intro j
    have h : longStage i j.castSucc ≤ longStage i j.succ := by
      change j.val + (if i.val < j.val then 1 else 0) ≤
        j.val + 1 + (if i.val < j.val + 1 then 1 else 0)
      split_ifs <;> omega
    exact fun _ _ hxy => evenChain_refines p _ _ h hxy

private theorem insert_deleteChain {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i) :
    insertChain (deleteChain H) g i = p := by
  apply Subtype.ext
  funext j
  change liftPair g (afterMerge i j) ((p.val (longStage i (shortStage i j))).comap g.embed) = p.val j
  rw [gap_pullback_shortStage H, gap_stage_recover H]

private theorem insertChain_label_lower {n : ℕ} (p : EvenChain n) (g : PairGap n)
    (i : Fin (n + 1)) (j : Fin n) :
    parkingLabels p j ≤ parkingLabels (insertChain p g i) (i.succAbove j) := by
  let P := insertChain p g i
  let k := i.succAbove j
  obtain ⟨h0, h1, ha⟩ := timeline_other_step i j
  have hh : ∃ J, parkingLabels p j ≤ J ∧ HasMergeLabel (P.val k.castSucc) (P.val k.succ) J := by
    change ∃ J, _ ∧ HasMergeLabel
      (liftPair g (afterMerge i k.castSucc) (p.val (shortStage i k.castSucc)))
      (liftPair g (afterMerge i k.succ) (p.val (shortStage i k.succ))) J
    change shortStage i k.castSucc = _ at h0
    change shortStage i k.succ = _ at h1
    change afterMerge i k.castSucc = afterMerge i k.succ at ha
    rw [h0, h1, ← ha]
    exact liftLabel_monotone g _ (parkingLabels_spec p j)
  obtain ⟨J, hle, hJ⟩ := hh
  have he := (existsUnique_mergeLabel (P.property.2 k) (evenChain_step P k)).unique
    hJ (parkingLabels_spec P k)
  exact he ▸ hle

private theorem deleteChain_label {n : ℕ} {p : EvenChain (n + 1)} {g : PairGap n}
    {i : Fin (n + 1)} (H : GapAt p g i)
    (hmax : ∀ j, parkingLabels p j ≤ g.cut)
    (hlast : ∀ j, i < j → parkingLabels p j < g.cut)
    (j : Fin n) : parkingLabels (deleteChain H) j = parkingLabels p (i.succAbove j) := by
  have he := insert_deleteChain H
  have h := insertChain_label_lower (deleteChain H) g i j
  rw [he] at h
  have hv := insertChain_label_other (deleteChain H) g i j (h.trans (hmax _))
    (fun hj => h.trans_lt (hlast _ hj))
  rw [he] at hv
  exact hv.symm

private noncomputable def lastMaxIndex {n : ℕ} (a : Fin (n + 1) → ℕ) : Fin (n + 1) := by
  let values := Finset.univ.image a
  have hv : values.Nonempty := Finset.univ_nonempty.image _
  let maxVal := values.max' hv
  let indices := Finset.univ.filter (fun j => a j = maxVal)
  have he : indices.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem values hv)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact indices.max' he

private theorem lastMaxIndex_spec {n : ℕ} (a : Fin (n + 1) → ℕ) :
    (∀ j, a j ≤ a (lastMaxIndex a)) ∧ (∀ j, lastMaxIndex a < j → a j < a (lastMaxIndex a)) := by
  let values := Finset.univ.image a
  have hv : values.Nonempty := Finset.univ_nonempty.image _
  let maxVal := values.max' hv
  let indices := Finset.univ.filter (fun j => a j = maxVal)
  have he : indices.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem values hv)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hval : a (lastMaxIndex a) = maxVal := (Finset.mem_filter.mp (Finset.max'_mem indices he)).2
  have hmax (j : Fin (n + 1)) : a j ≤ maxVal :=
    Finset.le_max' values (a j) (Finset.mem_image_of_mem a (Finset.mem_univ _))
  refine ⟨fun j => hval.symm ▸ hmax j, ?_⟩
  intro j hj
  rw [hval]
  apply lt_of_le_of_ne (hmax j)
  intro h
  have h' : j ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact (not_lt_of_ge (Finset.le_max' indices j h')) hj

private def parkingGap {n : ℕ} (a : TwoParking (n + 1)) (i : Fin (n + 1)) : PairGap n :=
  ⟨a.val i, a.property.1 i, twoParking_label_le a i⟩

private noncomputable def chainZero : EvenChain 0 := by
  refine ⟨fun _ => ⊤, fun i => ⟨?_, ?_, ?_⟩, Fin.elim0⟩
  · intro a b c d hab hbc hcd h1 h2
    exact trivial
  · intro B hB
    obtain ⟨x, hx⟩ := exists_block_rep hB
    have hu : B = Finset.univ := by
      rw [← hx]
      exact Finset.eq_univ_of_forall (fun t => mem_finitePartition_part.mpr trivial)
    rw [hu, Finset.card_univ, Fintype.card_fin]
    exact ⟨1, rfl⟩
  · rw [card_blocks_top]
    simp

private theorem toTwoParking_surjective (n : ℕ) : Function.Surjective (toTwoParking (n := n)) := by
  induction n with
  | zero =>
    intro a
    refine ⟨chainZero, Subtype.ext ?_⟩
    funext j
    exact Fin.elim0 j
  | succ n ih =>
    intro a
    let i := lastMaxIndex a.val
    let g := parkingGap a i
    have hm := (lastMaxIndex_spec a.val).1
    have hl := (lastMaxIndex_spec a.val).2
    obtain ⟨p, hp⟩ := ih (twoParking_delete_max a i hm)
    have hlabels (j : Fin n) : parkingLabels p j = a.val (i.succAbove j) :=
      congrArg (fun t : TwoParking n => t.val j) hp
    refine ⟨insertChain p g i, Subtype.ext ?_⟩
    funext j
    change parkingLabels (insertChain p g i) j = a.val j
    by_cases hej : j = i
    · subst j
      exact insertChain_label_at p g i
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hej
    rw [insertChain_label_other p g i j, hlabels j]
    · rw [hlabels]
      change a.val (i.succAbove j) ≤ a.val i
      exact hm (i.succAbove j)
    · intro hj
      rw [hlabels]
      change a.val (i.succAbove j) < a.val i
      exact hl (i.succAbove j) hj

private theorem toTwoParking_injective (n : ℕ) : Function.Injective (toTwoParking (n := n)) := by
  induction n with
  | zero =>
    intro p q _
    apply Subtype.ext
    funext j
    have hj : j = Fin.last 0 := Fin.ext (Fin.val_eq_zero j)
    rw [hj, evenChain_last_top p, evenChain_last_top q]
  | succ n ih =>
    intro p q he
    let a := toTwoParking p
    let i := lastMaxIndex a.val
    let g := parkingGap a i
    have hm : ∀ j, parkingLabels p j ≤ g.cut := (lastMaxIndex_spec a.val).1
    have hl : ∀ j, i < j → parkingLabels p j < g.cut := (lastMaxIndex_spec a.val).2
    have e (j : Fin (n + 1)) : parkingLabels p j = parkingLabels q j :=
      congrArg (fun f : TwoParking (n + 1) => f.val j) he
    have hm' : ∀ j, parkingLabels q j ≤ g.cut := fun j => e j ▸ hm j
    have hl' : ∀ j, i < j → parkingLabels q j < g.cut := fun j hj => e j ▸ hl j hj
    have hp := forced_gap_at p g i rfl hm hl
    have hq := forced_gap_at q g i (e i) hm' hl'
    have hsmall : deleteChain hp = deleteChain hq := by
      apply ih
      apply Subtype.ext
      funext j
      exact (deleteChain_label hp hm hl j).trans
        ((e (i.succAbove j)).trans (deleteChain_label hq hm' hl' j).symm)
    rw [← insert_deleteChain hp, ← insert_deleteChain hq, hsmall]

private noncomputable def parkingEquiv (n : ℕ) : EvenChain n ≃ TwoParking n :=
  Equiv.ofBijective toTwoParking ⟨toTwoParking_injective n, toTwoParking_surjective n⟩

private theorem parking_half_checked : ∀ n : ℕ,
    ∃ e : EvenChain n ≃ TwoParking n,
      ∀ p : EvenChain n, ∀ i : Fin n,
        HasMergeLabel (p.val i.castSucc) (p.val i.succ) ((e p).val i) :=
  fun n => ⟨parkingEquiv n, parkingLabels_spec⟩

end OMA.S_mo_125279

open OMA.S_mo_125279

theorem OMA.solution : type_of% @OMA.S_mo_125279.main :=
  fun n => ⟨necklace_half_checked n, parking_half_checked n⟩
