import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1

open Finset
namespace E19EightAbsorption

section

open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Entry := Block × Fin 5
private abbrev Assignment := Finset Entry

private def degree (M : Finset Block) (x : Point) : ℕ :=
  (M.filter fun b => b.card = 2 ∧ x ∈ b).card

private def large (M : Finset Block) : Finset Block := M.filter fun b => 3 ≤ b.card

private def valid (M : Finset Block) (C : Assignment) : Prop :=
  (∀ p ∈ C, p.1 ∈ M) ∧
  (∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1))

private def hit (C : Assignment) (x : Point) : Prop :=
  ∃ p ∈ C, p.1.card = 2 ∧ x ∈ p.1

private noncomputable def score (M : Finset Block) (C : Assignment) : Finset Point :=
  univ.filter fun x => degree M x = 8 ∧ hit C x

private lemma hit_mono {C D : Assignment} (h : C ⊆ D) {x : Point} :
    hit C x → hit D x := by
  rintro ⟨p, hp, h2, hx⟩
  exact ⟨p, h hp, h2, hx⟩

private lemma score_mono (M : Finset Block) {C D : Assignment} (h : C ⊆ D) :
    score M C ⊆ score M D := by
  intro x hx
  obtain ⟨_, hd, hh⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, hd, hit_mono h hh⟩

private lemma valid_mono {M : Finset Block} {C D : Assignment}
    (h : C ⊆ D) (hv : valid M D) : valid M C :=
  ⟨fun p hp => hv.1 p (h hp), fun p hp q hq => hv.2 p (h hp) q (h hq)⟩

private lemma insert_valid {M : Finset Block} {C : Assignment} (hC : valid M C)
    (p : Entry) (hp : p.1 ∈ M)
    (hcompat : ∀ q ∈ C, p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)) :
    valid M (insert p C) := by
  constructor
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hC.1 q hq
  · intro q hq r hr hqr
    rcases mem_insert.mp hq with he | hq
    · subst q
      rcases mem_insert.mp hr with he | hr
      · exact (hqr he.symm).elim
      · exact hcompat r hr
    · rcases mem_insert.mp hr with he | hr
      · subst r
        exact ⟨(hcompat q hq).1.symm, fun hc => ((hcompat q hq).2 hc.symm).symm⟩
      · exact hC.2 q hq r hr hqr

private lemma erase_covers {M : Finset Block} {C : Assignment} {p : Entry}
    (hp : p.1.card = 2) (hC : large M ⊆ C.image Prod.fst) :
    large M ⊆ (C.erase p).image Prod.fst := by
  intro b hb
  obtain ⟨q, hq, heq⟩ := mem_image.mp (hC hb)
  have hb3 := (mem_filter.mp hb).2
  have hne : q ≠ p := by
    intro h
    rw [← heq, h, hp] at hb3
    omega
  exact mem_image.mpr ⟨q, mem_erase.mpr ⟨hne, hq⟩, heq⟩

private lemma add_increases {M : Finset Block} {C D : Assignment} {x : Point}
    (hmax : (score M D).card ≤ (score M C).card)
    (hx : degree M x = 8) (hmiss : ¬ hit C x) (hnew : hit D x) :
    ¬ score M C ⊆ score M D := by
  intro hsub
  have hxnew : x ∈ score M D := mem_filter.mpr ⟨mem_univ _, hx, hnew⟩
  have hxold : x ∉ score M C := fun h => hmiss (mem_filter.mp h).2.2
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hxold (he.symm ▸ hxnew)⟩)
  omega

private lemma optimum (M : Finset Block)
    (hstart : ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst) :
    ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst ∧
      (∀ D : Assignment, valid M D → large M ⊆ D.image Prod.fst →
        (score M D).card ≤ (score M C).card) ∧
      ∀ p ∈ C, p.1.card = 2 →
        ∃ x ∈ p.1, degree M x = 8 ∧ ¬ hit (C.erase p) x := by
  let candidates := (M.product (univ : Finset (Fin 5))).powerset.filter
    fun C => valid M C ∧ large M ⊆ C.image Prod.fst
  have hmem (C : Assignment) : C ∈ candidates ↔ valid M C ∧ large M ⊆ C.image Prod.fst := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro h
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (fun p hp => mem_product.mpr ⟨h.1.1 p hp, mem_univ _⟩), h⟩
  obtain ⟨C₀, hC₀⟩ := hstart
  obtain ⟨D, hD, hmax⟩ :=
    exists_max_image candidates (fun C => (score M C).card) ⟨C₀, (hmem C₀).mpr hC₀⟩
  let winners := candidates.filter fun C => (score M C).card = (score M D).card
  obtain ⟨C, hCw, hmin⟩ := exists_min_image winners Finset.card
    ⟨D, mem_filter.mpr ⟨hD, rfl⟩⟩
  obtain ⟨hCc, heq⟩ := mem_filter.mp hCw
  obtain ⟨hC, hcov⟩ := (hmem C).mp hCc
  refine ⟨C, hC, hcov, fun E hE hEc => heq.symm ▸ hmax E ((hmem E).mpr ⟨hE, hEc⟩), ?_⟩
  intro p hp h2
  by_contra hnone
  have hEqScore : score M (C.erase p) = score M C := by
    apply Subset.antisymm (score_mono M (erase_subset p C))
    intro x hx
    obtain ⟨_, hd, q, hq, hq2, hxq⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, hd, ?_⟩
    by_cases he : q = p
    · subst q
      by_contra hh
      exact hnone ⟨x, hxq, hd, hh⟩
    · exact ⟨q, mem_erase.mpr ⟨he, hq⟩, hq2, hxq⟩
  have hw : C.erase p ∈ winners := mem_filter.mpr
    ⟨(hmem _).mpr ⟨valid_mono (erase_subset p C) hC, erase_covers h2 hcov⟩,
      by rw [hEqScore, heq]⟩
  have hh := hmin _ hw
  rw [card_erase_of_mem hp] at hh
  have hc := card_pos.mpr ⟨p, hp⟩
  omega

/-- Each uncovered high vertex has eight distinct pair-neighbors. -/
private def neighbors (M : Finset Block) (x : Point) : Block :=
  univ.filter fun y => x ≠ y ∧ ({x, y} : Block) ∈ M

private lemma card_neighbors (M : Finset Block) (x : Point) :
    (neighbors M x).card = degree M x := by
  have hi : Set.InjOn (fun y : Point => ({x, y} : Block)) (neighbors M x : Set Point) := by
    intro y hy z hz he
    have hyx := (mem_filter.mp (show y ∈ neighbors M x from hy)).2.1
    change ({x,y} : Block) = {x,z} at he
    have hm : y ∈ ({x, z} : Block) := by
      rw [← he]
      exact mem_insert_of_mem (mem_singleton_self _)
    exact (show y = x ∨ y = z by simpa only [mem_insert, mem_singleton] using hm).resolve_left
      hyx.symm
  have hEq : (neighbors M x).image (fun y => ({x, y} : Block)) =
      M.filter (fun b => b.card = 2 ∧ x ∈ b) := by
    ext b
    constructor
    · rintro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨_, hne, hM⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hM, card_pair hne, mem_insert_self _ _⟩
    · intro h
      obtain ⟨hb, h2, hx⟩ := mem_filter.mp h
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp h2
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, huv, hb⟩, rfl⟩
      · rw [pair_comm] at hb
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv.symm, hb⟩, pair_comm _ _⟩
  rw [← card_image_of_injOn hi, hEq]
  rfl


private def free (C : Assignment) (i : Fin 5) (x : Point) : Prop :=
  ∀ q ∈ C, q.2 = i → x ∉ q.1

private lemma covered_by_color {M : Finset Block} {C : Assignment} (hC : valid M C)
    (hcover : large M ⊆ C.image Prod.fst)
    (hmax : ∀ D : Assignment, valid M D → large M ⊆ D.image Prod.fst →
      (score M D).card ≤ (score M C).card)
    {x y : Point} (hd : degree M x = 8) (hm : ¬ hit C x)
    (hy : y ∈ neighbors M x) (i : Fin 5) (hi : free C i x) :
    ∃ p ∈ C, p.2 = i ∧ y ∈ p.1 := by
  obtain ⟨_, hxy, heM⟩ := mem_filter.mp hy
  by_contra hn
  let e : Entry := ({x, y}, i)
  have hcompat (q : Entry) (hq : q ∈ C) :
      e.1 ≠ q.1 ∧ (e.2 = q.2 → Disjoint e.1 q.1) := by
    constructor
    · intro heq
      apply hm
      refine ⟨q, hq, ?_, ?_⟩
      · rw [← heq]
        exact card_pair hxy
      · rw [← heq]
        exact mem_insert_self _ _
    · intro heq
      rw [disjoint_left]
      intro z hz hzq
      simp only [e, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hi q hq heq.symm hzq
      · exact hn ⟨q, hq, heq.symm, hzq⟩
  have hv := insert_valid hC e heM hcompat
  have hs : C ⊆ insert e C := subset_insert _ _
  exact add_increases (hmax _ hv (hcover.trans (image_subset_image hs))) hd hm
    ⟨e, mem_insert_self _ _, card_pair hxy, mem_insert_self _ _⟩ (score_mono M hs)

private lemma incident_large_unique {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hfull : ((large L).biUnion id).card = 12)
    {x : Point} (hd : degree M x = 8) :
    ∃ b ∈ large L, x ∈ b ∧ ∀ a ∈ large L, x ∈ a → a = b := by
  have hdL : 8 ≤ degree L x := by
    rw [← hd]
    exact card_le_card (filter_subset_filter (fun e => e.card = 2 ∧ x ∈ e) hML)
  obtain ⟨hu, _⟩ := E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L hsize hlin hcov hfull x hdL
  obtain ⟨b, hb⟩ := card_eq_one.mp hu
  have hm : b ∈ (large L).filter fun a => x ∈ a := by
    change b ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => x ∈ a)
    rw [hb]
    exact mem_singleton_self b
  refine ⟨b, (mem_filter.mp hm).1, (mem_filter.mp hm).2, fun a ha hx => ?_⟩
  have ham : a ∈ (L.filter (fun a => 3 ≤ a.card)).filter (fun a => x ∈ a) :=
    mem_filter.mpr ⟨ha, hx⟩
  rw [hb] at ham
  exact mem_singleton.mp ham

private lemma large_eq {L M : Finset Block} (hML : M ⊆ L) (hLM : large L ⊆ M) :
    large M = large L := by
  refine Subset.antisymm (filter_subset_filter _ hML) ?_
  intro b hb
  exact mem_filter.mpr ⟨hLM hb, (mem_filter.mp hb).2⟩

private lemma outside_neighbors {L M : Finset Block} (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {x : Point} {b : Block} (hb : b ∈ large L) (hx : x ∈ b) :
    Disjoint b (neighbors M x) := by
  rw [disjoint_left]
  intro y hy hyN
  obtain ⟨_, hxy, he⟩ := mem_filter.mp hyN
  have hs : ({x, y} : Block) ⊆ ({x, y} : Block) ∩ b := by
    refine subset_inter Subset.rfl ?_
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard := card_le_card hs
  have h2 : ({x, y} : Block).card = 2 := card_pair hxy
  have hb3 := (mem_filter.mp hb).2
  have hne : ({x, y} : Block) ≠ b := by
    intro heq
    rw [heq] at h2
    omega
  have hh := hlin _ (hML he) _ (mem_filter.mp hb).1 hne
  omega

private lemma covers_ready (M : Finset Block) (C : Assignment)
    (hC : valid M C) (h8 : ∀ v, degree M v ≤ 8) (hh : ∀ v, degree M v = 8 → hit C v) :
    (∀ v : Point, (((M.filter fun e => e.card = 2) \ C.image Prod.fst).filter
      fun e => v ∈ e).card ≤ 7) ∧
    (∀ v : Point, degree M v = 9 →
      (((M.filter fun e => e.card = 2) \ C.image Prod.fst).filter
        fun e => v ∈ e).card ≤ 6) := by
  refine ⟨fun v => ?_, fun v h => by have := h8 v; omega⟩
  have heq := E19FiveColorAbsorption.residual_degree M C v
  change (((M.filter fun e => e.card = 2) \ C.image Prod.fst).filter fun e => v ∈ e) =
    (M.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst at heq
  rw [heq]
  let E := M.filter (fun e => e.card = 2 ∧ v ∈ e)
  change (E \ C.image Prod.fst).card ≤ 7
  have hE : E.card ≤ 8 := h8 v
  by_cases he : E.card = 8
  · obtain ⟨q, hq, hq2, hvq⟩ := hh v he
    by_cases hqM : q.1 ∈ E
    · have hnot : q.1 ∉ E \ C.image Prod.fst := by
        intro h
        exact (mem_sdiff.mp h).2 (mem_image_of_mem _ hq)
      have hs : E \ C.image Prod.fst ⊆ E.erase q.1 :=
        fun z hz => mem_erase.mpr ⟨fun h => hnot (h ▸ hz), (mem_sdiff.mp hz).1⟩
      have hc := card_le_card hs
      rw [card_erase_of_mem hqM] at hc
      omega
    · exact (hqM (mem_filter.mpr ⟨hC.1 _ hq, hq2, hvq⟩)).elim
  · have hc := card_le_card (sdiff_subset (s := E) (t := C.image Prod.fst))
    omega


private def others (x : Point) (N : Block) : Block :=
  (univ : Block) \ insert x N

private lemma card_others (x : Point) (N : Block) (hN : N.card = 8) (hx : x ∉ N) :
    (others x N).card = 3 := by
  rw [others, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem hx, hN]

private lemma pairs_of_optimum {M : Finset Block} {C : Assignment}
    (hC : valid M C) (hcover : large M ⊆ C.image Prod.fst)
    (hmax : ∀ D : Assignment, valid M D → large M ⊆ D.image Prod.fst →
      (score M D).card ≤ (score M C).card)
    (hpriv : ∀ p ∈ C, p.1.card = 2 →
      ∃ x ∈ p.1, degree M x = 8 ∧ ¬ hit (C.erase p) x)
    (huniq : ∀ x, degree M x = 8 →
      ∃ b ∈ large M, x ∈ b ∧ ∀ a ∈ large M, x ∈ a → a = b)
    {x : Point} (hx : degree M x = 8) (hm : ¬ hit C x)
    {B : Block} (hxuniq : ∀ a ∈ large M, x ∈ a → a = B)
    (j : Fin 5) (hj : (B, j) ∈ C) (hsize : ∀ b ∈ M, 2 ≤ b.card) :
    ∃ f : (C.filter (fun p => p.1.card = 2)) → Point, Function.Injective f ∧
      ∀ p, f p ∈ others x (neighbors M x) ∧ f p ∈ p.val.1 ∧ degree M (f p) = 8 := by
  have hfree (i : Fin 5) (hi : i ≠ j) : free C i x := by
    intro p hp hpi hxp
    by_cases h2 : p.1.card = 2
    · exact hm ⟨p, hp, h2, hxp⟩
    have hl := hsize _ (hC.1 _ hp)
    have hlarge : p.1 ∈ large M := mem_filter.mpr ⟨hC.1 _ hp, by omega⟩
    have he := hxuniq _ hlarge hxp
    have hn : p ≠ (B, j) := by
      intro heq
      exact hi (hpi.symm.trans (congrArg Prod.snd heq))
    exact (hC.2 p hp (B, j) hj hn).1 he
  have hex (p : ↑(C.filter (fun p => p.1.card = 2))) :
      ∃ z ∈ p.val.1, degree M z = 8 ∧ ¬ hit (C.erase p.val) z := by
    obtain ⟨hp, h2⟩ := mem_filter.mp p.property
    exact hpriv _ hp h2
  choose f hfmem hf8 hfpriv using hex
  refine ⟨f, ?_, ?_⟩
  · intro p q he
    by_contra hne
    apply hfpriv p
    obtain ⟨hq, hq2⟩ := mem_filter.mp q.property
    exact ⟨q, mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hq⟩,
      hq2, he.symm ▸ hfmem q⟩
  · intro p
    obtain ⟨hp, h2⟩ := mem_filter.mp p.property
    have hne : f p ≠ x := fun he => hm ⟨p, hp, h2, he ▸ hfmem p⟩
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hfmem p, hf8 p⟩
    intro hbad
    rcases mem_insert.mp hbad with he | hn
    · exact hne he
    obtain ⟨D, hD, hfD, hfuniq⟩ := huniq _ (hf8 p)
    obtain ⟨q, hq, heq⟩ := mem_image.mp (hcover hD)
    have hcol : (({j, p.val.2, q.2} : Finset (Fin 5))).card ≤ 3 := by
      have h₁ := card_insert_le j ({p.val.2, q.2} : Finset (Fin 5))
      have h₂ := card_insert_le p.val.2 ({q.2} : Finset (Fin 5))
      rw [card_singleton] at h₂
      omega
    have hmissing : ((univ : Finset (Fin 5)) \ {j, p.val.2, q.2}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := hmissing
    have hi' := (mem_sdiff.mp hi).2
    simp only [mem_insert, mem_singleton, not_or] at hi'
    obtain ⟨r, hr, hri, hfr⟩ := covered_by_color hC hcover hmax hx hm hn i (hfree i hi'.1)
    have hrp : r ≠ p.val := fun he => hi'.2.1 (hri.symm.trans (congrArg Prod.snd he))
    by_cases hr2 : r.1.card = 2
    · exact hfpriv p ⟨r, mem_erase.mpr ⟨hrp, hr⟩, hr2, hfr⟩
    · have hrsize := hsize _ (hC.1 _ hr)
      have hrD := hfuniq _ (mem_filter.mpr ⟨hC.1 _ hr, by omega⟩) hfr
      have hrq : r ≠ q := fun he => hi'.2.2 (hri.symm.trans (congrArg Prod.snd he))
      exact (hC.2 r hr q hq hrq).1 (hrD.trans heq.symm)

private lemma recolor {M : Finset Block} {C : Assignment} (hC : valid M C)
    (hcover : large M ⊆ C.image Prod.fst)
    {p : Entry} (hp : p ∈ C) (hp3 : 3 ≤ p.1.card)
    (j : Fin 5) (hdis : ∀ q ∈ C.erase p, q.2 = j → Disjoint p.1 q.1) :
    ∃ D : Assignment, valid M D ∧ large M ⊆ D.image Prod.fst ∧
      (∀ x, hit D x ↔ hit C x) ∧
      ∀ q, q ∈ D ↔ q = (p.1, j) ∨ q ∈ C.erase p := by
  let D := insert (p.1, j) (C.erase p)
  have hins : valid M D := by
    apply insert_valid (valid_mono (erase_subset p C) hC) (p.1, j) (hC.1 p hp)
    intro q hq
    obtain ⟨hne, hqC⟩ := mem_erase.mp hq
    exact ⟨(hC.2 p hp q hqC hne.symm).1, fun he => hdis q hq he.symm⟩
  refine ⟨D, hins, ?_, ?_, fun q => mem_insert⟩
  · intro b hb
    obtain ⟨q, hq, heq⟩ := mem_image.mp (hcover hb)
    by_cases he : q = p
    · subst q
      exact mem_image.mpr ⟨(p.1, j), mem_insert_self _ _, heq⟩
    · exact mem_image.mpr ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨he, hq⟩), heq⟩
  · intro x
    constructor
    · rintro ⟨q, hq, h2, hqx⟩
      rcases mem_insert.mp hq with rfl | hq
      · change p.1.card = 2 at h2
        omega
      · exact ⟨q, (mem_erase.mp hq).2, h2, hqx⟩
    · rintro ⟨q, hq, h2, hqx⟩
      have he : q ≠ p := by
        intro he
        rw [he] at h2
        omega
      exact ⟨q, mem_insert_of_mem (mem_erase.mpr ⟨he, hq⟩), h2, hqx⟩


end

private def shape (s a : ℕ) : Prop :=
  (s = 0 ∨ s = 3 ∨ s = 4) ∧ a ≤ s

private def excess (s : ℕ) : ℕ := s.choose 2 - 1

private def rowFacts (k s t u a b c : ℕ) : Prop :=
  let pairs := a.choose 2 + b.choose 2 + c.choose 2
  let cost := excess s + excess t + excess u
  let quad := s = 4 ∨ t = 4 ∨ u = 4
  let full := (if a = 3 ∧ s = 3 then 1 else 0) +
    (if b = 3 ∧ t = 3 then 1 else 0) + (if c = 3 ∧ u = 3 then 1 else 0)
  let short := (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
    (if c = 2 then 1 else 0)
  k ≤ 2 ∧
  (k = 0 → 7 ≤ pairs ∧ 6 ≤ cost ∧ (quad → 9 ≤ cost) ∧
    (¬ quad → 2 ≤ full) ∧ (pairs = 7 → short = 1)) ∧
  (k = 1 → 5 ≤ pairs ∧ 6 ≤ cost ∧ (quad → 7 ≤ cost) ∧
    (quad → cost ≤ 8 → 9 ≤ pairs)) ∧
  (k = 2 → 6 ≤ pairs ∧ 4 ≤ cost ∧ (quad → 7 ≤ cost)) ∧
  (s + t + u = a + b + c → (k = 0 → 12 ≤ pairs) ∧ (k = 1 → 9 ≤ pairs)) ∧
  (s + t + u ≤ a + b + c + 1 → pairs = 7 → k = 0 → ¬ quad) ∧
  (k = 2 → pairs = 6 → (s = 4 → a = 3) ∧ (t = 4 → b = 3) ∧ (u = 4 → c = 3))

private def rowBool (k s t u a b c : ℕ) : Bool :=
  let pairs := a.choose 2 + b.choose 2 + c.choose 2
  let cost := excess s + excess t + excess u
  let quad := decide (s = 4) || decide (t = 4) || decide (u = 4)
  let full := (if a = 3 ∧ s = 3 then 1 else 0) +
    (if b = 3 ∧ t = 3 then 1 else 0) + (if c = 3 ∧ u = 3 then 1 else 0)
  let short := (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
    (if c = 2 then 1 else 0)
  decide (k ≤ 2) &&
  (!decide (k = 0) || (decide (7 ≤ pairs) && decide (6 ≤ cost) &&
    (!quad || decide (9 ≤ cost)) &&
    (quad || decide (2 ≤ full)) && (!decide (pairs = 7) || decide (short = 1)))) &&
  (!decide (k = 1) || (decide (5 ≤ pairs) && decide (6 ≤ cost) &&
    (!quad || decide (7 ≤ cost)) && (!quad || !decide (cost ≤ 8) || decide (9 ≤ pairs)))) &&
  (!decide (k = 2) || (decide (6 ≤ pairs) && decide (4 ≤ cost) &&
    (!quad || decide (7 ≤ cost)))) &&
  (!decide (s + t + u = a + b + c) ||
    ((!decide (k = 0) || decide (12 ≤ pairs)) && (!decide (k = 1) || decide (9 ≤ pairs)))) &&
  (!decide (s + t + u ≤ a + b + c + 1) || !decide (pairs = 7) || !decide (k = 0) || !quad) &&
  (!decide (k = 2) || !decide (pairs = 6) ||
    ((!decide (s = 4) || decide (a = 3)) && (!decide (t = 4) || decide (b = 3)) &&
      (!decide (u = 4) || decide (c = 3))))

private lemma bool_not_true (b : Bool) : (!b) = true ↔ b = false := by
  cases b <;> decide

private lemma rowBool_valid (k s t u a b c : ℕ) (h : rowBool k s t u a b c = true) :
    rowFacts k s t u a b c := by
  simp only [rowBool, Bool.and_eq_true_iff, Bool.or_eq_true_iff, bool_not_true,
    Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
  simpa only [rowFacts, imp_iff_not_or, not_not, not_or, not_and_or, and_assoc, or_assoc] using h

private def profileSize (r : Fin 10) : ℕ :=
  if r.val = 0 then 0 else if r.val ≤ 4 then 3 else 4

private def profileInside (r : Fin 10) : ℕ :=
  if r.val ≤ 4 then r.val - 1 else r.val - 5

private lemma encode_shape {s a : ℕ} (h : shape s a) :
    ∃ r : Fin 10, profileSize r = s ∧ profileInside r = a := by
  obtain ⟨hsize, hins⟩ := h
  rcases hsize with rfl | rfl | rfl
  · have ha : a = 0 := by omega
    subst a
    exact ⟨0, by decide, by decide⟩
  · refine ⟨⟨a + 1, by omega⟩, ?_, ?_⟩
    · simp [profileSize, show a + 1 ≤ 4 by omega]
    · simp [profileInside, show a + 1 ≤ 4 by omega]
  · refine ⟨⟨a + 5, by omega⟩, ?_, ?_⟩
    · simp [profileSize, show ¬ a + 5 ≤ 4 by omega]
    · simp [profileInside, show ¬ a + 5 ≤ 4 by omega]

private def admissibleRow (k : Fin 4) (p q r : Fin 10) : Bool :=
  !decide (profileSize p + profileSize q + profileSize r + 2 * k.val ≤ 11) ||
  !decide (profileInside p + profileInside q + profileInside r + k.val = 8) ||
  rowBool k.val (profileSize p) (profileSize q) (profileSize r)
    (profileInside p) (profileInside q) (profileInside r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Enumerate the sizes of at most three large blocks of one color and their
intersections with the eight neighbors of the missed vertex. -/
private lemma checkedRows : ∀ (k : Fin 4) (p q r : Fin 10), admissibleRow k p q r = true := by
  intro k p
  fin_cases k <;> fin_cases p <;> decide +kernel

private lemma checkRows (k : Fin 4) (p q r : Fin 10)
    (hs : profileSize p + profileSize q + profileSize r + 2 * k.val ≤ 11)
    (hn : profileInside p + profileInside q + profileInside r + k.val = 8) :
    rowFacts k.val (profileSize p) (profileSize q) (profileSize r)
      (profileInside p) (profileInside q) (profileInside r) := by
  apply rowBool_valid
  simpa [admissibleRow, hs, hn] using checkedRows k p q r

private lemma checkRows_nat (k s t u a b c : ℕ)
    (hk : k ≤ 3) (hs : shape s a) (ht : shape t b) (hu : shape u c)
    (hsize : s + t + u + 2 * k ≤ 11) (hcover : a + b + c + k = 8) :
    rowFacts k s t u a b c := by
  obtain ⟨p, rfl, rfl⟩ := encode_shape hs
  obtain ⟨q, rfl, rfl⟩ := encode_shape ht
  obtain ⟨r, rfl, rfl⟩ := encode_shape hu
  exact checkRows ⟨k, by omega⟩ p q r hsize hcover

section

open scoped Classical

private def nPts (N : Block) (p : Entry) : ℕ := (p.1 ∩ N).card

private def pairMass (N : Block) (S : Finset Entry) : ℕ :=
  ∑ p ∈ S, (nPts N p).choose 2

private def cost (S : Finset Entry) : ℕ := ∑ p ∈ S, excess p.1.card

private def quad (S : Finset Entry) : Prop := ∃ p ∈ S, p.1.card = 4

private structure Statistics (N : Block) (S : Finset Entry) (k : ℕ) : Prop where
  upper : k ≤ 2
  zero : k = 0 → 7 ≤ pairMass N S ∧ 6 ≤ cost S ∧ (quad S → 9 ≤ cost S) ∧
    (¬ quad S → 2 ≤ (S.filter fun p => nPts N p = 3 ∧ p.1.card = 3).card) ∧
    (pairMass N S = 7 → (S.filter fun p => nPts N p = 2).card = 1)
  one : k = 1 → 5 ≤ pairMass N S ∧ 6 ≤ cost S ∧ (quad S → 7 ≤ cost S) ∧
    (quad S → cost S ≤ 8 → 9 ≤ pairMass N S)
  two : k = 2 → 6 ≤ pairMass N S ∧ 4 ≤ cost S ∧ (quad S → 7 ≤ cost S)
  allInside : (∑ p ∈ S, p.1.card) = (∑ p ∈ S, nPts N p) →
    (k = 0 → 12 ≤ pairMass N S) ∧ (k = 1 → 9 ≤ pairMass N S)
  onlyOneOutside : (∑ p ∈ S, p.1.card) ≤ (∑ p ∈ S, nPts N p) + 1 →
    pairMass N S = 7 → k = 0 → ¬ quad S
  quadAtTwo : k = 2 → pairMass N S = 6 →
    ∀ p ∈ S, p.1.card = 4 → nPts N p = 3

private lemma statistics_iff (N : Block) (S : Finset Entry) (k : ℕ) :
    Statistics N S k ↔
    k ≤ 2 ∧
    (k = 0 → 7 ≤ pairMass N S ∧ 6 ≤ cost S ∧ (quad S → 9 ≤ cost S) ∧
      (¬ quad S → 2 ≤ (S.filter fun p => nPts N p = 3 ∧ p.1.card = 3).card) ∧
      (pairMass N S = 7 → (S.filter fun p => nPts N p = 2).card = 1)) ∧
    (k = 1 → 5 ≤ pairMass N S ∧ 6 ≤ cost S ∧ (quad S → 7 ≤ cost S) ∧
      (quad S → cost S ≤ 8 → 9 ≤ pairMass N S)) ∧
    (k = 2 → 6 ≤ pairMass N S ∧ 4 ≤ cost S ∧ (quad S → 7 ≤ cost S)) ∧
    ((∑ p ∈ S, p.1.card) = (∑ p ∈ S, nPts N p) →
      (k = 0 → 12 ≤ pairMass N S) ∧ (k = 1 → 9 ≤ pairMass N S)) ∧
    ((∑ p ∈ S, p.1.card) ≤ (∑ p ∈ S, nPts N p) + 1 →
      pairMass N S = 7 → k = 0 → ¬ quad S) ∧
    (k = 2 → pairMass N S = 6 →
      ∀ p ∈ S, p.1.card = 4 → nPts N p = 3) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

private lemma card_filter_sum (S : Finset Entry) (P : Entry → Prop) [DecidablePred P] :
    (S.filter P).card = ∑ p ∈ S, (if P p then 1 else 0 : ℕ) :=
  (sum_boole (R := ℕ) P S).symm

set_option maxHeartbeats 2000000 in
private lemma statistics (N : Block) (S : Finset Entry) (k : ℕ)
    (hk : k ≤ 3) (h3 : ∀ p ∈ S, 3 ≤ p.1.card) (h4 : ∀ p ∈ S, p.1.card ≤ 4)
    (hs : (∑ p ∈ S, p.1.card) + 2 * k ≤ 11)
    (hn : (∑ p ∈ S, nPts N p) + k = 8) :
    Statistics N S k := by
  have hcard : S.card ≤ 3 := by
    have hsum := sum_le_sum h3
    rw [sum_const, smul_eq_mul] at hsum
    omega
  have hr (p : Entry) (hp : p ∈ S) : shape p.1.card (nPts N p) :=
    ⟨by have h₃ := h3 p hp; have h₄ := h4 p hp; omega, card_le_card inter_subset_left⟩
  have hz : shape 0 0 := by simp [shape]
  have hzchoose : (0 : ℕ).choose 2 = 0 := by decide
  have hzex : excess 0 = 0 := by decide
  rw [statistics_iff]
  interval_cases h : S.card
  · have he : S = ∅ := card_eq_zero.mp h
    simp [he] at hn
    omega
  · obtain ⟨p, rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton] at hs hn
    have hrow := checkRows_nat k p.1.card 0 0 (nPts N p) 0 0 hk
      (hr p (mem_singleton_self p)) hz hz (by omega) (by omega)
    simp only [rowFacts, hzchoose, hzex, Nat.add_zero] at hrow
    simp only [pairMass, cost, quad, card_filter_sum, sum_singleton,
      mem_singleton, exists_eq_left, forall_eq]
    simpa using hrow
  · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp h
    have hnot : p ∉ ({q} : Finset Entry) := by simpa using hpq
    simp only [sum_insert hnot, sum_singleton] at hs hn
    have hrow := checkRows_nat k p.1.card q.1.card 0 (nPts N p) (nPts N q) 0 hk
      (hr p (mem_insert_self _ _)) (hr q (by simp)) hz (by omega) (by omega)
    simp only [rowFacts, hzchoose, hzex, Nat.add_zero] at hrow
    simp only [pairMass, cost, quad, card_filter_sum, sum_insert hnot, sum_singleton,
      exists_mem_insert, forall_mem_insert, mem_singleton, exists_eq_left, forall_eq]
    simpa using hrow
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp h
    have hnp : p ∉ ({q, r} : Finset Entry) := by simp [hpq, hpr]
    have hnq : q ∉ ({r} : Finset Entry) := by simpa using hqr
    simp only [sum_insert hnp, sum_insert hnq, sum_singleton] at hs hn
    have hrow := checkRows_nat k p.1.card q.1.card r.1.card (nPts N p) (nPts N q) (nPts N r) hk
      (hr p (by simp)) (hr q (by simp)) (hr r (by simp)) (by omega) (by omega)
    simp only [rowFacts, Nat.add_assoc] at hrow
    simpa only [Nat.add_assoc, pairMass, cost, quad, card_filter_sum, sum_insert hnp, sum_insert hnq,
      sum_singleton, exists_mem_insert, forall_mem_insert, mem_singleton, exists_eq_left,
      forall_eq] using hrow

private def big (C : Assignment) (i : Fin 5) : Finset Entry :=
  C.filter fun p => p.2 = i ∧ 3 ≤ p.1.card

private def cross (C : Assignment) (N : Block) (i : Fin 5) : Finset Entry :=
  C.filter fun p => p.2 = i ∧ p.1.card = 2 ∧ (p.1 ∩ N).Nonempty

private def countCross (C : Assignment) (N : Block) (i : Fin 5) : ℕ :=
  (cross C N i).card

private lemma same_color_disjoint {M : Finset Block} {C : Assignment} (hC : valid M C)
    {i : Fin 5} {S : Finset Entry} (hS : ∀ p ∈ S, p ∈ C ∧ p.2 = i) :
    (S : Set Entry).PairwiseDisjoint Prod.fst := by
  intro p hp q hq hne
  exact (hC.2 p (hS p hp).1 q (hS q hq).1 hne).2
    ((hS p hp).2.trans (hS q hq).2.symm)

private lemma card_biUnion_inter {S : Finset Entry} {N : Block}
    (hS : (S : Set Entry).PairwiseDisjoint Prod.fst) :
    (S.biUnion (fun p => p.1 ∩ N)).card = ∑ p ∈ S, nPts N p := by
  apply card_biUnion
  intro p hp q hq hne
  exact (hS hp hq hne).mono inter_subset_left inter_subset_left

private lemma sum_pair_card {S : Finset Entry}
    (hS : ∀ p ∈ S, p.1.card = 2) :
    ∑ p ∈ S, p.1.card = 2 * S.card := by
  rw [sum_congr rfl hS, sum_const, smul_eq_mul, Nat.mul_comm]

private lemma sum_inter_le_add_one {N : Block} {S : Finset Entry}
    (hS : (S : Set Entry).PairwiseDisjoint Prod.fst)
    (hout : ∀ p ∈ S, ∀ z ∈ p.1, z ∉ N → ∃ w : Point, z = w ∧
      ∀ q ∈ S, ∀ y ∈ q.1, y ∉ N → y = w) :
    (∑ p ∈ S, p.1.card) ≤ (∑ p ∈ S, nPts N p) + 1 := by
  rw [← card_biUnion hS, ← card_biUnion_inter hS]
  let U := S.biUnion Prod.fst
  have he : S.biUnion (fun p => p.1 ∩ N) = U ∩ N := by
    ext v
    simp only [U, mem_biUnion, mem_inter]
    constructor
    · rintro ⟨p, hp, hv, hvN⟩
      exact ⟨⟨p, hp, hv⟩, hvN⟩
    · rintro ⟨⟨p, hp, hv⟩, hvN⟩
      exact ⟨p, hp, hv, hvN⟩
  rw [he]
  have hpart := card_sdiff_add_card_inter U N
  have hd : (U \ N).card ≤ 1 := by
    by_cases h : (U \ N).Nonempty
    · obtain ⟨z, hz⟩ := h
      obtain ⟨hzU, hzN⟩ := mem_sdiff.mp hz
      obtain ⟨p, hp, hzp⟩ := mem_biUnion.mp hzU
      obtain ⟨w, hzw, hw⟩ := hout p hp z hzp hzN
      have hsub : U \ N ⊆ {w} := by
        intro v hv
        obtain ⟨hvU, hvN⟩ := mem_sdiff.mp hv
        obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp hvU
        exact mem_singleton.mpr (hw q hq v hvq hvN)
      simpa using card_le_card hsub
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  change U.card ≤ (U ∩ N).card + 1
  omega

private lemma lane_stats {M : Finset Block} {C : Assignment} (hC : valid M C)
    (hsize : ∀ p ∈ C, 2 ≤ p.1.card ∧ p.1.card ≤ 4)
    {x : Point} {N : Block} (hN : N.card = 8) (i : Fin 5)
    (hfree : free C i x) (hcover : ∀ y ∈ N, ∃ p ∈ C, p.2 = i ∧ y ∈ p.1)
    (hcross : ∀ p ∈ C, p.1.card = 2 → (p.1 ∩ N).Nonempty → nPts N p = 1)
    (hk : countCross C N i ≤ 3) :
    Statistics N (big C i) (countCross C N i) := by
  let S := big C i
  let T := cross C N i
  let U := S ∪ T
  have hS (p : Entry) (hp : p ∈ S) : p ∈ C ∧ p.2 = i ∧ 3 ≤ p.1.card :=
    mem_filter.mp hp
  have hT (p : Entry) (hp : p ∈ T) :
      p ∈ C ∧ p.2 = i ∧ p.1.card = 2 ∧ (p.1 ∩ N).Nonempty := mem_filter.mp hp
  have hU (p : Entry) (hp : p ∈ U) : p ∈ C ∧ p.2 = i := by
    rcases mem_union.mp hp with hp | hp
    · exact ⟨(hS p hp).1, (hS p hp).2.1⟩
    · exact ⟨(hT p hp).1, (hT p hp).2.1⟩
  have hPU := same_color_disjoint hC hU
  have hdis : Disjoint S T := by
    rw [disjoint_left]
    intro p hp hq
    have hs := (hS p hp).2.2
    have ht := (hT p hq).2.2.1
    omega
  have hUsub : U.biUnion Prod.fst ⊆ (univ : Block).erase x := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨fun e => hfree p (hU p hp).1 (hU p hp).2 (e ▸ hvp), mem_univ _⟩
  have hs := card_le_card hUsub
  rw [card_biUnion hPU, sum_union hdis, sum_pair_card (fun p hp => (hT p hp).2.2.1),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hs
  have hUeq : U.biUnion (fun p => p.1 ∩ N) = N := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨p, _, hvp⟩ := mem_biUnion.mp hv
      exact (mem_inter.mp hvp).2
    · intro v hv
      obtain ⟨p, hp, hi, hvp⟩ := hcover v hv
      have hvint := mem_inter.mpr ⟨hvp, hv⟩
      refine mem_biUnion.mpr ⟨p, ?_, hvint⟩
      by_cases h : p.1.card = 2
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hi, h, ⟨v, hvint⟩⟩)
      · have hle := (hsize p hp).1
        exact mem_union_left _ (mem_filter.mpr ⟨hp, hi, by omega⟩)
  have htn : ∑ p ∈ T, nPts N p = T.card := by
    rw [sum_congr rfl (fun p hp => hcross p (hT p hp).1 (hT p hp).2.2.1 (hT p hp).2.2.2)]
    simp
  have hn := congrArg Finset.card hUeq
  rw [card_biUnion_inter hPU, sum_union hdis, htn, hN] at hn
  exact statistics N S T.card hk (fun p hp => (hS p hp).2.2)
    (fun p hp => (hsize p (hS p hp).1).2) (by omega) hn


private lemma pair_mass_bound {L M : Finset Block} {C : Assignment} (hML : M ⊆ L)
    (hC : valid M C) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (N : Block) (S : Finset Entry) (hS : S ⊆ C) :
    pairMass N S ≤ N.card.choose 2 := by
  let P (p : Entry) := (p.1 ∩ N).powersetCard 2
  have hdis : (S : Set Entry).PairwiseDisjoint P := by
    intro p hp q hq hne
    change Disjoint (P p) (P q)
    rw [disjoint_left]
    intro e hep heq
    obtain ⟨hsubp, he2⟩ := mem_powersetCard.mp hep
    obtain ⟨hsubq, _⟩ := mem_powersetCard.mp heq
    have hle := card_le_card
      (subset_inter (hsubp.trans inter_subset_left) (hsubq.trans inter_subset_left))
    have hb := hlin _ (hML (hC.1 _ (hS hp))) _ (hML (hC.1 _ (hS hq)))
      (hC.2 p (hS hp) q (hS hq) hne).1
    omega
  have hsub : S.biUnion P ⊆ N.powersetCard 2 := by
    intro e he
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp he
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨hs.trans inter_subset_right, hc⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdis, card_powersetCard] at hle
  simpa only [P, card_powersetCard, pairMass, nPts] using hle

private lemma cost_bound {L M : Finset Block} {C : Assignment} (hML : M ⊆ L)
    (hC : valid M C) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hL : 36 ≤ L.card) (S : Finset Entry) (hS : S ⊆ C) :
    cost S ≤ 30 := by
  have hinj : Set.InjOn Prod.fst (S : Set Entry) := by
    intro p hp q hq he
    by_contra hne
    exact (hC.2 p (hS hp) q (hS hq) hne).1 he
  have hsub : S.image Prod.fst ⊆ L := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact hML (hC.1 p (hS hp))
  have hle := sum_le_sum_of_subset hsub (f := fun b => excess b.card)
  rw [sum_image (fun _ hp _ hq he => hinj hp hq he)] at hle
  have hsum := E19H4Analytic.sum_excess_add_card L hsize hlin hcov
  change (∑ b ∈ L, excess b.card) + L.card = 66 at hsum
  change cost S ≤ _ at hle
  omega

private def selectedBig (C : Assignment) (I : Finset (Fin 5)) : Finset Entry :=
  C.filter fun p => p.2 ∈ I ∧ 3 ≤ p.1.card

private lemma sum_big (C : Assignment) (I : Finset (Fin 5)) (f : Entry → ℕ) :
    (∑ i ∈ I, ∑ p ∈ big C i, f p) = ∑ p ∈ selectedBig C I, f p := by
  rw [← sum_fiberwise_of_maps_to (s := selectedBig C I) (g := Prod.snd) (t := I)
    (fun p hp => (mem_filter.mp hp).2.1)]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext p
  simp only [big, selectedBig, mem_filter]
  constructor
  · rintro ⟨hp, hpi, h3⟩
    exact ⟨⟨hp, hpi.symm ▸ hi, h3⟩, hpi⟩
  · rintro ⟨⟨hp, _, h3⟩, hpi⟩
    exact ⟨hp, hpi, h3⟩

private lemma sum_cross (C : Assignment) (N : Block) (I : Finset (Fin 5)) :
    (∑ i ∈ I, countCross C N i) =
      (C.filter fun p => p.2 ∈ I ∧ p.1.card = 2 ∧ (p.1 ∩ N).Nonempty).card := by
  let T := C.filter fun p => p.2 ∈ I ∧ p.1.card = 2 ∧ (p.1 ∩ N).Nonempty
  change (∑ i ∈ I, (cross C N i).card) = T.card
  calc
    _ = ∑ i ∈ I, ∑ p ∈ cross C N i, (1 : ℕ) := by simp
    _ = ∑ p ∈ T, (1 : ℕ) := by
      rw [← sum_fiberwise_of_maps_to (s := T) (g := Prod.snd) (t := I)
        (fun p hp => (mem_filter.mp hp).2.1) (fun _ => (1 : ℕ))]
      apply sum_congr rfl
      intro i hi
      congr 1
      ext p
      simp only [cross, T, mem_filter]
      constructor
      · rintro ⟨hp, hpi, h2, hN⟩
        exact ⟨⟨hp, hpi.symm ▸ hi, h2, hN⟩, hpi⟩
      · rintro ⟨⟨hp, _, h2, hN⟩, hpi⟩
        exact ⟨hp, hpi, h2, hN⟩
    _ = _ := by simp

private lemma sum_nat_weight (I : Finset (Fin 5)) (f g : Fin 5 → ℕ)
    (a b : ℕ) (h : ∀ i ∈ I, a ≤ f i + b * g i) :
    a * I.card ≤ (∑ i ∈ I, f i) + b * (∑ i ∈ I, g i) := by
  have hsum := sum_le_sum h
  simpa only [sum_const, smul_eq_mul, Nat.mul_comm I.card, sum_add_distrib, mul_sum] using hsum

private lemma some_simple_color {N : Block} {I : Finset (Fin 5)} (hI : I.card = 4)
    {S : Fin 5 → Finset Entry} {k : Fin 5 → ℕ}
    (hstats : ∀ i ∈ I, Statistics N (S i) (k i))
    (hk : ∑ i ∈ I, k i ≤ 2) (hcost : ∑ i ∈ I, cost (S i) ≤ 28) :
    ∃ i ∈ I, k i = 0 ∧ ¬ quad (S i) := by
  by_contra hn
  have hweight := sum_nat_weight I (fun i => cost (S i)) k 9 3 (fun i hi => by
    have hs := hstats i hi
    have hki := hs.upper
    interval_cases h : k i
    · have hq : quad (S i) := by
        by_contra hh
        exact hn ⟨i, hi, h, hh⟩
      have := (hs.zero rfl).2.2.1 hq
      omega
    · have := (hs.one rfl).2.1
      omega
    · have := (hs.two rfl).2.1
      omega)
  omega

private lemma at_most_two_colors {N : Block} {I : Finset (Fin 5)} (hI : I.card = 4)
    {S : Fin 5 → Finset Entry} {k : Fin 5 → ℕ}
    (hstats : ∀ i ∈ I, Statistics N (S i) (k i))
    (hk : ∑ i ∈ I, k i ≤ 3) (hmass : ∑ i ∈ I, pairMass N (S i) ≤ 28)
    (hinside : (∑ i ∈ I, k i) = 3 →
      ∃ j ∈ I, ∀ i ∈ I.erase j, (∑ p ∈ S i, p.1.card) = ∑ p ∈ S i, nPts N p) :
    ∑ i ∈ I, k i ≤ 2 := by
  by_contra hh
  have h3 : (∑ i ∈ I, k i) = 3 := by omega
  obtain ⟨j, hj, hinside'⟩ := hinside h3
  have hweigh := sum_nat_weight (I.erase j) (fun i => pairMass N (S i)) k 12 3
    (fun i hi => by
      have hs := hstats i (erase_subset j I hi)
      have he := hs.allInside (hinside' i hi)
      have hki := hs.upper
      interval_cases h : k i
      · have := he.1 rfl
        omega
      · have := he.2 rfl
        omega
      · have := (hs.two rfl).1
        omega)
  rw [card_erase_of_mem hj, hI] at hweigh
  have hJ : 7 ≤ pairMass N (S j) + 2 * k j := by
    have hs := hstats j hj
    have hki := hs.upper
    interval_cases h : k j
    · have := (hs.zero rfl).1
      omega
    · have := (hs.one rfl).1
      omega
    · have := (hs.two rfl).1
      omega
  have hsplit := sum_erase_add I (fun i => pairMass N (S i)) hj
  have hksplit := sum_erase_add I k hj
  omega


private lemma exact_or_no_extra {N : Block} {I : Finset (Fin 5)} (hI : I.card = 4)
    {S : Fin 5 → Finset Entry} {k : Fin 5 → ℕ}
    (hstats : ∀ i ∈ I, Statistics N (S i) (k i))
    (hk : ∑ i ∈ I, k i ≤ 2)
    (hcost : ∑ i ∈ I, cost (S i) ≤ 26)
    (hmass : ∑ i ∈ I, pairMass N (S i) + 1 ≤ 28)
    (hquad : (∑ i ∈ I, cost (S i) ≤ 23) ∨ ∃ i ∈ I, quad (S i)) :
    ∃ j ∈ I, k j = 2 ∧ pairMass N (S j) = 6 ∧
      ∀ i ∈ I.erase j, k i = 0 ∧ pairMass N (S i) = 7 := by
  by_cases htwo : ∃ j ∈ I, k j = 2
  · obtain ⟨j, hj, hj2⟩ := htwo
    have hsplit := sum_erase_add I (fun i => pairMass N (S i)) hj
    have hksplit := sum_erase_add I k hj
    have h0 (i : Fin 5) (hi : i ∈ I.erase j) : k i = 0 := by
      have hle := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi
      omega
    have hi7 (i : Fin 5) (hi : i ∈ I.erase j) : 7 ≤ pairMass N (S i) :=
      ((hstats i (erase_subset j I hi)).zero (h0 i hi)).1
    have h21 : 21 ≤ ∑ i ∈ I.erase j, pairMass N (S i) := by
      have hle := sum_le_sum hi7
      rw [sum_const, smul_eq_mul, card_erase_of_mem hj, hI] at hle
      exact hle
    have h6 := ((hstats j hj).two hj2).1
    refine ⟨j, hj, hj2, by omega, fun i hi => ⟨h0 i hi, ?_⟩⟩
    have hsplit' := sum_erase_add (I.erase j) (fun t => pairMass N (S t)) hi
    have h14 : 14 ≤ ∑ t ∈ (I.erase j).erase i, pairMass N (S t) := by
      have hle := sum_le_sum (fun t (ht : t ∈ (I.erase j).erase i) => hi7 t (erase_subset _ _ ht))
      rw [sum_const, smul_eq_mul, card_erase_of_mem hi, card_erase_of_mem hj, hI] at hle
      exact hle
    have := hi7 i hi
    omega
  · have hle (i : Fin 5) (hi : i ∈ I) : k i ≤ 1 := by
      have hb := (hstats i hi).upper
      have hn : k i ≠ 2 := fun h => htwo ⟨i, hi, h⟩
      omega
    have h6 (i : Fin 5) (hi : i ∈ I) : 6 ≤ cost (S i) := by
      have hb := hle i hi
      interval_cases h : k i
      · exact ((hstats i hi).zero h).2.1
      · exact ((hstats i hi).one h).2.1
    have h24 : 24 ≤ ∑ i ∈ I, cost (S i) := by
      have hc := sum_le_sum h6
      rw [sum_const, smul_eq_mul, hI] at hc
      exact hc
    rcases hquad with he | ⟨j, hj, hjq⟩
    · omega
    have h18 : 18 ≤ ∑ i ∈ I.erase j, cost (S i) := by
      have hc := sum_le_sum (fun i (hi : i ∈ I.erase j) => h6 i (erase_subset _ _ hi))
      rw [sum_const, smul_eq_mul, card_erase_of_mem hj, hI] at hc
      exact hc
    have hc := sum_erase_add I (fun i => cost (S i)) hj
    have h8 : cost (S j) ≤ 8 := by omega
    have hj1 : k j = 1 := by
      have hh := hle j hj
      by_contra hn
      have h0 : k j = 0 := by omega
      have := ((hstats j hj).zero h0).2.2.1 hjq
      omega
    have hj9 := ((hstats j hj).one hj1).2.2.2 hjq h8
    have hweights := sum_nat_weight (I.erase j) (fun i => pairMass N (S i)) k 7 2
      (fun i hi => by
        have hi' := erase_subset j I hi
        have hb := hle i hi'
        interval_cases h : k i
        · have := ((hstats i hi').zero h).1
          omega
        · have := ((hstats i hi').one h).1
          omega)
    rw [card_erase_of_mem hj, hI] at hweights
    have hks := sum_erase_add I k hj
    have hms := sum_erase_add I (fun i => pairMass N (S i)) hj
    omega


private lemma card_complement {N B : Block} (hN : N.card = 8) (hB : 3 ≤ B.card)
    (hdis : Disjoint N B) :
    ((univ : Block) \ (N ∪ B)).card ≤ 1 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_union_of_disjoint hdis, hN]
  omega

private lemma both_in_singleton {N : Block} (hc : N.card ≤ 1)
    {u v : Point} (hu : u ∈ N) (hv : v ∈ N) : u = v := by
  by_contra hne
  have hs : ({u,v} : Block) ⊆ N := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have he := card_le_card hs
  rw [card_pair hne] at he
  omega

private lemma sum_add_entries {C : Assignment} {I : Finset (Fin 5)} {T : Finset Entry}
    (hT : T ⊆ C) (hd : ∀ p ∈ T, p.2 ∉ I) (f : Entry → ℕ) :
    (∑ i ∈ I, ∑ p ∈ big C i, f p) + (∑ p ∈ T, f p) ≤ ∑ p ∈ C, f p := by
  rw [sum_big]
  have hdis : Disjoint (selectedBig C I) T := by
    rw [disjoint_left]
    intro p hp ht
    exact hd p ht (mem_filter.mp hp).2.1
  rw [← sum_union hdis]
  exact sum_le_sum_of_subset (union_subset (filter_subset _ _) hT)

private lemma same_block_color {M : Finset Block} {C : Assignment} (hC : valid M C)
    {p q : Entry} (hp : p ∈ C) (hq : q ∈ C) (he : p.1 = q.1) : p = q := by
  by_contra hn
  exact (hC.2 p hp q hq hn).1 he

private lemma cross_count_le {C : Assignment} {N O : Block}
    {f : ↑(C.filter fun p => p.1.card = 2) → Point}
    (hfinj : Function.Injective f) (hfO : ∀ p, f p ∈ O) (I : Finset (Fin 5)) :
    (∑ i ∈ I, countCross C N i) ≤ O.card := by
  rw [sum_cross]
  let T := C.filter fun p => p.2 ∈ I ∧ p.1.card = 2 ∧ (p.1 ∩ N).Nonempty
  let P := C.filter fun p => p.1.card = 2
  have hsub : T ⊆ P := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩
  let g : ↑T → ↑O := fun a => ⟨f ⟨a.val, hsub a.property⟩, hfO _⟩
  have hg : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    have hh : f ⟨a.val, hsub a.property⟩ = f ⟨b.val, hsub b.property⟩ :=
      congrArg Subtype.val he
    exact congrArg (fun e : ↑P => e.val) (hfinj hh)
  have := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_coe] using this

private lemma cross_high_count {M : Finset Block} {C : Assignment} {N O : Block}
    {f : ↑(C.filter fun p => p.1.card = 2) → Point}
    (hfinj : Function.Injective f) (hfO : ∀ p, f p ∈ O) (hf8 : ∀ p, degree M (f p) = 8)
    (I : Finset (Fin 5)) :
    (∑ i ∈ I, countCross C N i) ≤ (O.filter fun z => degree M z = 8).card :=
  cross_count_le hfinj (fun p => mem_filter.mpr ⟨hfO p, hf8 p⟩) I

private lemma cross_once {C : Assignment} {N O : Block} (hON : Disjoint O N)
    {f : ↑(C.filter fun p => p.1.card = 2) → Point}
    (hfO : ∀ p, f p ∈ O) (hfmem : ∀ p, f p ∈ p.val.1)
    {p : Entry} (hp : p ∈ C) (h2 : p.1.card = 2) (hN : (p.1 ∩ N).Nonempty) :
    nPts N p = 1 := by
  have hl : 0 < nPts N p := card_pos.mpr hN
  let q : ↑(C.filter fun p => p.1.card = 2) := ⟨p, mem_filter.mpr ⟨hp, h2⟩⟩
  have hs : p.1 ∩ N ⊆ p.1.erase (f q) := by
    intro z hz
    obtain ⟨hzp, hzN⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun he => disjoint_left.mp hON (hfO q) (he ▸ hzN), hzp⟩
  have hu := card_le_card hs
  rw [card_erase_of_mem (hfmem q), h2] at hu
  change 0 < (p.1 ∩ N).card at hl
  unfold nPts
  omega

private lemma full_triple_disjoint {M : Finset Block} {C : Assignment} (hC : valid M C)
    {N B O : Block} (hNB : Disjoint N B) (hON : Disjoint O N)
    (hcomp : ((univ : Block) \ (N ∪ B)).card ≤ 1) (hB : 3 ≤ B.card)
    {f : ↑(C.filter fun p => p.1.card = 2) → Point}
    (hfO : ∀ p, f p ∈ O) (hfmem : ∀ p, f p ∈ p.val.1)
    {i j : Fin 5} (hp : (B, j) ∈ C)
    (hj : ∀ q ∈ big C j, q = (B, j))
    (hsize : ∀ q ∈ C, 2 ≤ q.1.card)
    (hfull : 2 ≤ ((big C i).filter fun p => nPts N p = 3 ∧ p.1.card = 3).card) :
    ∃ r ∈ big C i, r.1 ⊆ N ∧ ∀ q ∈ C, q.2 = j → Disjoint r.1 q.1 := by
  let F := (big C i).filter fun p => nPts N p = 3 ∧ p.1.card = 3
  change 2 ≤ F.card at hfull
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < F.card by omega)
  have hF (p : Entry) (hp : p ∈ F) : p ∈ big C i ∧ p.1 ⊆ N := by
    obtain ⟨hm, hn, hs⟩ := mem_filter.mp hp
    have he : p.1 ∩ N = p.1 := eq_of_subset_of_card_le inter_subset_left (by
      change p.1.card ≤ nPts N p
      omega)
    exact ⟨hm, he ▸ inter_subset_right⟩
  have hbd (q : Entry) (hq : q ∈ C) (hq2 : q.1.card = 2) (hc : q.2 = j) :
      f ⟨q, mem_filter.mpr ⟨hq, hq2⟩⟩ ∈ (univ : Block) \ (N ∪ B) := by
    let p : ↑(C.filter fun p => p.1.card = 2) := ⟨q, mem_filter.mpr ⟨hq, hq2⟩⟩
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro ht
    rcases mem_union.mp ht with h | h
    · exact disjoint_left.mp hON (hfO p) h
    · have hn : q ≠ (B, j) := by
        intro he
        have ht : B.card = 2 := by
          rw [he] at hq2
          exact hq2
        omega
      exact disjoint_left.mp ((hC.2 q hq (B, j) hp hn).2 hc) (hfmem p) h
  have him (q q' : Entry) (hq : q ∈ C) (hq' : q' ∈ C) (h2 : q.1.card = 2)
      (h2' : q'.1.card = 2) (hc : q.2 = j) (hc' : q'.2 = j) : q = q' := by
    let p : ↑(C.filter fun p => p.1.card = 2) := ⟨q, mem_filter.mpr ⟨hq, h2⟩⟩
    let p' : ↑(C.filter fun p => p.1.card = 2) := ⟨q', mem_filter.mpr ⟨hq', h2'⟩⟩
    have he : f p = f p' := both_in_singleton hcomp (hbd q hq h2 hc) (hbd q' hq' h2' hc')
    by_contra hn
    exact disjoint_left.mp ((hC.2 q hq q' hq' hn).2 (hc.trans hc'.symm))
      (hfmem p) (he.symm ▸ hfmem p')
  by_cases hR : ∀ q ∈ C, q.2 = j → Disjoint r.1 q.1
  · exact ⟨r, (hF r hr).1, (hF r hr).2, hR⟩
  push Not at hR
  obtain ⟨q, hq, hqj, hnd⟩ := hR
  have hq2 : q.1.card = 2 := by
    by_contra hn
    have hqsz := hsize q hq
    have hqbig : q ∈ big C j := mem_filter.mpr ⟨hq, hqj, by omega⟩
    rw [hj q hqbig] at hnd
    exact hnd (hNB.mono_left (hF r hr).2)
  have hnext : (F.erase r).Nonempty := by
    rw [← card_pos, card_erase_of_mem hr]
    omega
  obtain ⟨s, hs⟩ := hnext
  obtain ⟨hsr, hsF⟩ := mem_erase.mp hs
  refine ⟨s, (hF s hsF).1, (hF s hsF).2, ?_⟩
  intro q' hq' hq'j
  by_cases h2' : q'.1.card = 2
  · have he := him q q' hq hq' hq2 h2' hqj hq'j
    subst q'
    by_contra hbad
    rw [disjoint_left] at hnd hbad
    push Not at hnd hbad
    obtain ⟨u, hur, huq⟩ := hnd
    obtain ⟨v, hvs, hvq⟩ := hbad
    have hdis := same_color_disjoint hC (S := big C i) (fun p hp =>
      ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
    have hne : u ≠ v := fun he => disjoint_left.mp (hdis (hF r hr).1 (hF s hsF).1 hsr.symm)
      hur (he.symm ▸ hvs)
    have hin : ({u,v} : Block) ⊆ q.1 ∩ N := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨huq, (hF r hr).2 hur⟩
      · exact mem_inter.mpr ⟨hvq, (hF s hsF).2 hvs⟩
    have hu := card_le_card hin
    have hn := cross_once hON hfO hfmem hq hq2 ⟨u, mem_inter.mpr ⟨huq, (hF r hr).2 hur⟩⟩
    rw [card_pair hne] at hu
    change (q.1 ∩ N).card = 1 at hn
    omega
  · have hqsz := hsize q' hq'
    have he := hj q' (mem_filter.mpr ⟨hq', hq'j, by omega⟩)
    rw [he]
    exact hNB.mono_left (hF s hsF).2


private lemma no_free_quad_exact {L M : Finset Block} {C : Assignment}
    (hML : M ⊆ L) (hC : valid M C)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {N O : Block} (hN : N.card = 8)
    (hO : O.card ≤ 1) {I : Finset (Fin 5)} (hI : I.card = 4)
    (hout : ∀ i ∈ I, ∀ p ∈ big C i, p.1 \ N ⊆ O)
    {d : Fin 5} (hd : d ∈ I)
    (hstats : ∀ i ∈ I, Statistics N (big C i) (countCross C N i))
    (hd2 : countCross C N d = 2) (hd6 : pairMass N (big C d) = 6)
    (hex : ∀ i ∈ I.erase d, countCross C N i = 0 ∧ pairMass N (big C i) = 7) :
    ∀ i ∈ I, ¬ quad (big C i) := by
  have hS (i : Fin 5) :
      (big C i : Set Entry).PairwiseDisjoint Prod.fst :=
    same_color_disjoint hC (fun p hp => ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
  have hSle (i : Fin 5) (hi : i ∈ I) :
      (∑ p ∈ big C i, p.1.card) ≤ (∑ p ∈ big C i, nPts N p) + 1 := by
    apply sum_inter_le_add_one (hS i)
    intro p hp z hz hzN
    exact ⟨z, rfl, fun q hq y hy hyN =>
      both_in_singleton hO (hout i hi q hq (mem_sdiff.mpr ⟨hy, hyN⟩))
        (hout i hi p hp (mem_sdiff.mpr ⟨hz, hzN⟩))⟩
  have hshort (i : ↑(I.erase d)) : ∃ p ∈ big C i.val, nPts N p = 2 := by
    have hi := erase_subset d I i.property
    have ⟨h0, h7⟩ := hex i.val i.property
    have hcard := ((hstats i.val hi).zero h0).2.2.2.2 h7
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < ((big C i.val).filter fun p => nPts N p = 2).card by omega)
    exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  choose short hshortmem hshortn using hshort
  have hshortcolor (i : ↑(I.erase d)) : (short i).2 = i.val :=
    (mem_filter.mp (hshortmem i)).2.1
  have hinj : Function.Injective short := fun i j he =>
    Subtype.ext ((hshortcolor i).symm.trans ((congrArg Prod.snd he).trans (hshortcolor j)))
  let G := (I.erase d).attach.image short
  have hGc : G.card = 3 := by
    rw [card_image_of_injective _ hinj, card_attach, card_erase_of_mem hd, hI]
  have hG (p : Entry) (hp : p ∈ G) :
      p ∈ C ∧ p.2 ≠ d ∧ nPts N p = 2 ∧ p.1 \ N ⊆ O ∧ 3 ≤ p.1.card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have hpm := mem_filter.mp (hshortmem i)
    exact ⟨hpm.1, fun h => (mem_erase.mp i.property).1 ((hshortcolor i).symm.trans h),
      hshortn i, hout i.val (erase_subset _ _ i.property) _ (hshortmem i), hpm.2.2⟩
  intro i hi hq
  by_cases he : i = d
  · subst i
    obtain ⟨q, hq, hq4⟩ := hq
    have hqN := (hstats d hd).quadAtTwo hd2 hd6 q hq hq4
    have hqC := (mem_filter.mp hq).1
    have hqd := (mem_filter.mp hq).2.1
    have hqG : q ∉ G := fun h => (hG q h).2.1 hqd
    let U := insert q G
    have hU (p : Entry) (hp : p ∈ U) :
        p ∈ C ∧ p.1 \ N ⊆ O ∧ (p.1 \ N).Nonempty := by
      rcases mem_insert.mp hp with he | hp
      · subst p
        have hpart := card_sdiff_add_card_inter q.1 N
        exact ⟨hqC, hout d hd q hq, card_pos.mp (by
          change (q.1 ∩ N).card = 3 at hqN
          omega)⟩
      · have ⟨hpC, _, hpN, hpO, hp3⟩ := hG p hp
        have hpart := card_sdiff_add_card_inter p.1 N
        exact ⟨hpC, hpO, card_pos.mp (by
          change (p.1 ∩ N).card = 2 at hpN
          omega)⟩
    have hUdis : (U : Set Entry).PairwiseDisjoint (fun p => p.1 ∩ N) := by
      intro p hp r hr hn
      change Disjoint (p.1 ∩ N) (r.1 ∩ N)
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy⟩ := (hU p hp).2.2
      obtain ⟨z, hz⟩ := (hU r hr).2.2
      have hyz := both_in_singleton hO ((hU p hp).2.1 hy) ((hU r hr).2.1 hz)
      have hxy : x ≠ y := fun he => (mem_sdiff.mp hy).2 (he ▸ (mem_inter.mp hx).2)
      have hsub : ({x, y} : Block) ⊆ p.1 ∩ r.1 := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp hx').1⟩
        · exact mem_inter.mpr ⟨(mem_sdiff.mp hy).1, hyz.symm ▸ (mem_sdiff.mp hz).1⟩
      have hu := card_le_card hsub
      rw [card_pair hxy] at hu
      have hh := hlin _ (hML (hC.1 _ (hU p hp).1)) _ (hML (hC.1 _ (hU r hr).1))
        (hC.2 p (hU p hp).1 r (hU r hr).1 hn).1
      omega
    have hUs : U.biUnion (fun p => p.1 ∩ N) ⊆ N := by
      intro x hx
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hp).2
    have hle := card_le_card hUs
    rw [card_biUnion hUdis, hN] at hle
    change (∑ p ∈ insert q G, nPts N p) ≤ 8 at hle
    rw [sum_insert hqG, hqN, sum_congr rfl (fun p hp => (hG p hp).2.2.1), sum_const,
      smul_eq_mul, hGc] at hle
    omega
  · have hmem : i ∈ I.erase d := mem_erase.mpr ⟨he, hi⟩
    have ⟨h0, h7⟩ := hex i hmem
    exact (hstats i hi).onlyOneOutside (hSle i hi) h7 h0 hq


set_option maxHeartbeats 4000000 in
private theorem cover_high (L M : Finset Block)
    (hML : M ⊆ L) (hLM : large L ⊆ M)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h4 : ∀ a ∈ L, a.card ≤ 4)
    (hquad : ∃ a ∈ L, a.card = 4)
    (hL : 36 ≤ L.card)
    (hfull : ((large L).biUnion id).card = 12)
    (hfive : ∃ c : ↑(large L) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst ∧
      ∀ v, degree M v = 8 → hit C v := by
  classical
  have hEq := large_eq hML hLM
  have hfiveM : ∃ c : ↑(large M) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    rw [hEq]
    exact hfive
  obtain ⟨c, hc⟩ := hfiveM
  have hstart : ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst :=
    E19FiveColorAbsorption.start M c hc
  obtain ⟨C, hC, hcover, hmax, hpriv⟩ := optimum M hstart
  refine ⟨C, hC, hcover, ?_⟩
  intro x hx
  by_contra hm
  have hu (v : Point) (hv : degree M v = 8) :
      ∃ b ∈ large M, v ∈ b ∧ ∀ a ∈ large M, v ∈ a → a = b := by
    rw [hEq]
    exact incident_large_unique hML hsize hlin hcov hfull hv
  obtain ⟨B, hB, hxB, hxuniq⟩ := hu x hx
  obtain ⟨⟨b, j⟩, hb, heq⟩ := mem_image.mp (hcover hB)
  change b = B at heq
  subst b
  let N := neighbors M x
  let O := others x N
  let I := (univ : Finset (Fin 5)).erase j
  let S := big C
  let k := countCross C N
  have hN : N.card = 8 := (card_neighbors M x).trans hx
  have hxN : x ∉ N := fun h => (mem_filter.mp h).2.1 rfl
  have hO : O.card = 3 := card_others x N hN hxN
  have hI : I.card = 4 := by simp [I, card_erase_of_mem]
  have hB3 := (mem_filter.mp hB).2
  have hNB : Disjoint N B :=
    (outside_neighbors hML hlin (hEq ▸ hB) hxB).symm
  have hON : Disjoint O N := by
    rw [disjoint_left]
    intro y hy hn
    exact (mem_sdiff.mp hy).2 (mem_insert_of_mem hn)
  have hcomp := card_complement hN hB3 hNB
  have hsz (p : Entry) (hp : p ∈ C) : 2 ≤ p.1.card ∧ p.1.card ≤ 4 :=
    ⟨hsize _ (hML (hC.1 _ hp)), h4 _ (hML (hC.1 _ hp))⟩
  obtain ⟨f, hfinj, hf⟩ := pairs_of_optimum hC hcover hmax hpriv hu hx hm hxuniq
    j hb (fun a ha => hsize a (hML ha))
  have hfO (p) : f p ∈ O := (hf p).1
  have hfmem (p) : f p ∈ p.val.1 := (hf p).2.1
  have hf8 (p) : degree M (f p) = 8 := (hf p).2.2
  have hunique (p q : Entry) (hp : p ∈ C) (hq : q ∈ C)
      (hp3 : 3 ≤ p.1.card) (hq3 : 3 ≤ q.1.card)
      {v : Point} (hv : degree M v = 8) (hvp : v ∈ p.1) (hvq : v ∈ q.1) : p = q := by
    obtain ⟨a, ha, _, hvu⟩ := hu v hv
    exact same_block_color hC hp hq
      ((hvu _ (mem_filter.mpr ⟨hC.1 _ hp, hp3⟩) hvp).trans
        (hvu _ (mem_filter.mpr ⟨hC.1 _ hq, hq3⟩) hvq).symm)
  have hfree (i : Fin 5) (hi : i ∈ I) : free C i x := by
    intro p hp he hxp
    by_cases hp2 : p.1.card = 2
    · exact hm ⟨p, hp, hp2, hxp⟩
    have hp3 : 3 ≤ p.1.card := by have := (hsz p hp).1; omega
    have hpeq := hunique p (B,j) hp hb hp3 hB3 hx hxp hxB
    exact (mem_erase.mp hi).1 (he.symm.trans (congrArg Prod.snd hpeq))
  have hout (i : Fin 5) (hi : i ∈ I) (p : Entry) (hp : p ∈ S i)
      (z : Point) (hzp : z ∈ p.1) (hzN : z ∉ N) : z ∈ O := by
    obtain ⟨hpC, hpi, _⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    rcases mem_insert.mp h with rfl | h
    · exact hfree i hi p hpC hpi hzp
    · exact hzN h
  have hkHigh : (∑ i ∈ I, k i) ≤ (O.filter fun v => degree M v = 8).card :=
    cross_high_count hfinj hfO hf8 I
  have hk3 : (∑ i ∈ I, k i) ≤ 3 :=
    hkHigh.trans ((card_le_card (filter_subset _ _)).trans_eq hO)
  have hstats (i : Fin 5) (hi : i ∈ I) : Statistics N (S i) (k i) := by
    have hk : k i ≤ 3 := (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans hk3
    exact lane_stats hC hsz hN i (hfree i hi)
      (fun y hy => covered_by_color hC hcover hmax hx hm hy i (hfree i hi))
      (fun p hp hp2 hpN => cross_once hON hfO hfmem hp hp2 hpN) hk
  have hmC : pairMass N C ≤ 28 := by
    have h := pair_mass_bound hML hC hlin N C Subset.rfl
    rw [hN] at h
    exact h
  have hcostC : cost C ≤ 30 := cost_bound hML hC hsize hlin hcov hL C Subset.rfl
  have hmSub := sum_le_sum_of_subset (filter_subset (fun p : Entry => p.2 ∈ I ∧ 3 ≤ p.1.card) C)
    (f := fun p => (nPts N p).choose 2)
  have hmSum : (∑ i ∈ I, pairMass N (S i)) ≤ 28 := by
    simp only [pairMass, S, sum_big]
    exact hmSub.trans hmC
  have hcost28 : (∑ i ∈ I, cost (S i)) ≤ 28 := by
    have h := sum_add_entries (C := C) (I := I) (T := {(B,j)})
      (by simpa using hb) (by simp [I]) (fun p => excess p.1.card)
    change (∑ i ∈ I, cost (S i)) + (∑ p ∈ ({(B,j)} : Finset Entry), excess p.1.card) ≤ cost C at h
    rw [sum_singleton] at h
    change (∑ i ∈ I, cost (S i)) + excess B.card ≤ cost C at h
    have hb4 := (hsz (B,j) hb).2
    have hc : 2 ≤ excess B.card := by
      have ht : B.card = 3 ∨ B.card = 4 := by change B.card ≤ 4 at hb4; omega
      rcases ht with ht | ht <;> rw [ht] <;> decide
    omega
  have hk2 : (∑ i ∈ I, k i) ≤ 2 := by
    apply at_most_two_colors hI hstats hk3 hmSum
    intro h3
    have hall : O ⊆ O.filter (fun v => degree M v = 8) := by
      have hcard : O.card ≤ (O.filter fun v => degree M v = 8).card := by omega
      rw [eq_of_subset_of_card_le (filter_subset _ _) hcard]
    have hsole (i : Fin 5) (hi : i ∈ I) (p : Entry) (hp : p ∈ S i)
        (z : Point) (hz : z ∈ p.1) (hzN : z ∉ N) :
        z ∈ (univ : Block) \ (N ∪ B) := by
      have hov := hout i hi p hp z hz hzN
      have hz8 := (mem_filter.mp (hall hov)).2
      obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hin
      rcases mem_union.mp hin with h | h
      · exact hzN h
      · have he := hunique p (B,j) hpC hb hp3 hB3 hz8 hz h
        exact (mem_erase.mp hi).1 (hpi.symm.trans (congrArg Prod.snd he))
    let existsOut (i : Fin 5) := ∃ p ∈ S i, ∃ z ∈ p.1, z ∉ N
    have hIne : I.Nonempty := card_pos.mp (by omega)
    have hselect : ∃ d ∈ I, ∀ i ∈ I.erase d, ¬ existsOut i := by
      by_cases ho : ∃ d ∈ I, existsOut d
      · obtain ⟨d, hd, q, hq, w, hw, hwN⟩ := ho
        refine ⟨d, hd, fun i hi ⟨p, hp, z, hz, hzN⟩ => ?_⟩
        have hi' := erase_subset d I hi
        have he := both_in_singleton hcomp (hsole i hi' p hp z hz hzN) (hsole d hd q hq w hw hwN)
        subst w
        have hz8 := (mem_filter.mp (hall (hout i hi' p hp z hz hzN))).2
        obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp
        obtain ⟨hqC, hqd, hq3⟩ := mem_filter.mp hq
        have hpq := hunique p q hpC hqC hp3 hq3 hz8 hz hw
        exact (mem_erase.mp hi).1 (hpi.symm.trans ((congrArg Prod.snd hpq).trans hqd))
      · obtain ⟨d, hd⟩ := hIne
        exact ⟨d, hd, fun i hi h => ho ⟨i, erase_subset _ _ hi, h⟩⟩
    obtain ⟨d, hd, hdout⟩ := hselect
    refine ⟨d, hd, fun i hi => sum_congr rfl (fun p hp => ?_)⟩
    have hsub : p.1 ⊆ N := fun z hz => by
      by_contra hn
      exact hdout i hi ⟨p, hp, z, hz, hn⟩
    simp [nPts, inter_eq_left.mpr hsub]
  have hjNoExtra : ∀ T ∈ S j, T = (B,j) := by
    intro T hT
    by_contra hne
    have ⟨hTC, hTj, hT3⟩ := mem_filter.mp hT
    have hTB := (hC.2 T hTC (B,j) hb hne).2 hTj
    have hTs : T.1 \ N ⊆ (univ : Block) \ (N ∪ B) := by
      intro z hz
      have ⟨hzT, hzN⟩ := mem_sdiff.mp hz
      exact mem_sdiff.mpr ⟨mem_univ _, fun he =>
        (mem_union.mp he).elim hzN (disjoint_left.mp hTB hzT)⟩
    have hTOut := (card_le_card hTs).trans hcomp
    have hTpart := card_sdiff_add_card_inter T.1 N
    have hT2 : 2 ≤ nPts N T := by
      unfold nPts
      omega
    have hTmass : 1 ≤ (nPts N T).choose 2 := Nat.choose_le_choose 2 hT2
    have hTmassSum : (∑ i ∈ I, pairMass N (S i)) + (nPts N T).choose 2 ≤ 28 := by
      have h := sum_add_entries (C := C) (I := I) (T := {T}) (by simpa using hTC)
        (by simp [I, hTj]) (fun p => (nPts N p).choose 2)
      simpa [pairMass, S] using h.trans hmC
    have hcosttwo (q r : Entry) (hq : q ∈ C) (hr : r ∈ C) (hqj : q.2 = j)
        (hrj : r.2 = j) (hne' : q ≠ r) :
        (∑ i ∈ I, cost (S i)) + excess q.1.card + excess r.1.card ≤ 30 := by
      have hab : ({q, r} : Finset Entry) ⊆ C := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption
      have hnot (p : Entry) (hp : p ∈ ({q, r} : Finset Entry)) : p.2 ∉ I := by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [I, hqj]
        · simp [I, hrj]
      have h := sum_add_entries hab hnot (fun p => excess p.1.card)
      rw [sum_insert (by simpa using hne'), sum_singleton] at h
      have hh := h.trans hcostC
      change (∑ i ∈ I, cost (S i)) + (excess q.1.card + excess r.1.card) ≤ 30 at hh
      omega
    have hg2 (q : Entry) (hq : q ∈ C) (h3 : 3 ≤ q.1.card) : 2 ≤ excess q.1.card := by
      have hh := (hsz q hq).2
      have ht : q.1.card = 3 ∨ q.1.card = 4 := by omega
      rcases ht with ht | ht <;> rw [ht] <;> decide
    have hg5 : excess 4 = 5 := by decide
    have hBB := hcosttwo T (B,j) hTC hb hTj rfl hne
    have hbc := hg2 (B,j) hb hB3
    have htc := hg2 T hTC hT3
    have hmass1 : (∑ i ∈ I, pairMass N (S i)) + 1 ≤ 28 := by omega
    have hcost26 : (∑ i ∈ I, cost (S i)) ≤ 26 := by omega
    obtain ⟨Q, hQL, hQ4⟩ := hquad
    have hQbig : Q ∈ large M := hEq.symm ▸ (mem_filter.mpr ⟨hQL, by omega⟩ : Q ∈ large L)
    obtain ⟨q, hq, hqQ⟩ := mem_image.mp (hcover hQbig)
    have hq4 : q.1.card = 4 := hqQ.symm ▸ hQ4
    have hglobalQuad : (∑ i ∈ I, cost (S i) ≤ 23) ∨ ∃ i ∈ I, quad (S i) := by
      by_cases hqj : q.2 = j
      · left
        by_cases he : q = (B,j)
        · have hbc' : excess (B,j).1.card = 5 := by rw [← he, hq4, hg5]
          omega
        · have hh := hcosttwo q (B,j) hq hb hqj rfl he
          rw [hq4, hg5] at hh
          omega
      · right
        exact ⟨q.2, mem_erase.mpr ⟨hqj, mem_univ _⟩, q,
          mem_filter.mpr ⟨hq, rfl, by omega⟩, hq4⟩
    obtain ⟨d, hd, hd2, hd6, hxact⟩ :=
      exact_or_no_extra hI hstats hk2 hcost26 hmass1 hglobalQuad
    have hex27 : 27 ≤ ∑ i ∈ I, pairMass N (S i) := by
      have hh := sum_erase_add I (fun i => pairMass N (S i)) hd
      have hh' : (∑ i ∈ I.erase d, pairMass N (S i)) = 21 := by
        rw [sum_congr rfl (fun i hi => (hxact i hi).2), sum_const, smul_eq_mul,
          card_erase_of_mem hd, hI]
      omega
    have hTn : nPts N T = 2 := by
      by_contra hn
      have h3 : 3 ≤ nPts N T := by omega
      have hle := Nat.choose_le_choose 2 h3
      change 3 ≤ (nPts N T).choose 2 at hle
      omega
    have hTex : (T.1 \ N).Nonempty := by
      change (T.1 ∩ N).card = 2 at hTn
      exact card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hTex
    have hzR := hTs hz
    have hR (w : Point) (hw : w ∈ (univ : Block) \ (N ∪ B)) : w = z :=
      both_in_singleton hcomp hw hzR
    have hzT := (mem_sdiff.mp hz).1
    have hTcard : T.1.card = 3 := by
      change (T.1 ∩ N).card = 2 at hTn
      omega
    have hBcard : B.card = 3 := by
      have hle := card_le_card (subset_univ (insert z (N ∪ B)))
      rw [card_insert_of_notMem (mem_sdiff.mp hzR).2, card_union_of_disjoint hNB, hN,
        card_univ, Fintype.card_fin] at hle
      omega
    have hqj : q.2 ≠ j := by
      intro hqj
      have hqb : q ≠ (B,j) := by
        intro he
        rw [he] at hq4
        change B.card = 4 at hq4
        omega
      have hqt : q ≠ T := by
        intro he
        rw [he, hTcard] at hq4
        omega
      have hqB := (hC.2 q hq (B,j) hb hqb).2 hqj
      have hqout : q.1 \ N ⊆ (univ : Block) \ (N ∪ B) := by
        intro y hy
        have ⟨hyq, hyN⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _, fun he =>
          (mem_union.mp he).elim hyN (disjoint_left.mp hqB hyq)⟩
      have hco := (card_le_card hqout).trans hcomp
      have hpart := card_sdiff_add_card_inter q.1 N
      have hqn : 3 ≤ nPts N q := by unfold nPts; omega
      have hqm := Nat.choose_le_choose 2 hqn
      change 3 ≤ (nPts N q).choose 2 at hqm
      have hh := sum_add_entries (C := C) (I := I) (T := {q})
        (by simpa using hq) (by simp [I, hqj]) (fun p => (nPts N p).choose 2)
      have hle : (∑ i ∈ I, pairMass N (S i)) + (nPts N q).choose 2 ≤ 28 := by
        simpa [pairMass, S] using hh.trans hmC
      omega
    let W := O.filter fun w => degree M w ≠ 8
    have hW : W.card ≤ 1 := by
      have hh := E19H4Analytic.card_filter_add_not O (fun v => degree M v = 8)
        (fun v => degree M v ≠ 8) (fun _ => Iff.rfl)
      have hkd := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hd
      change k d = 2 at hd2
      change (O.filter fun v => degree M v = 8).card + W.card = O.card at hh
      omega
    have hWout (i : Fin 5) (hi : i ∈ I) (p : Entry) (hp : p ∈ S i) :
        p.1 \ N ⊆ W := by
      intro w hw
      have ⟨hwp, hwN⟩ := mem_sdiff.mp hw
      have hwO := hout i hi p hp w hwp hwN
      refine mem_filter.mpr ⟨hwO, fun hw8 => ?_⟩
      obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp
      by_cases hwB : w ∈ B
      · have he := hunique p (B,j) hpC hb hp3 hB3 hw8 hwp hwB
        exact (mem_erase.mp hi).1 (hpi.symm.trans (congrArg Prod.snd he))
      · have hwR : w ∈ (univ : Block) \ (N ∪ B) :=
          mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_union.mp he).elim hwN hwB⟩
        have he := hR w hwR
        have hwT : w ∈ T.1 := he.symm ▸ hzT
        have hpe := hunique p T hpC hTC hp3 hT3 hw8 hwp hwT
        exact (mem_erase.mp hi).1 (hpi.symm.trans ((congrArg Prod.snd hpe).trans hTj))
    have hnq := no_free_quad_exact hML hC hlin hN hW hI hWout hd hstats hd2 hd6 hxact
    exact hnq q.2 (mem_erase.mpr ⟨hqj, mem_univ _⟩)
      ⟨q, mem_filter.mpr ⟨hq, rfl, by omega⟩, hq4⟩
  obtain ⟨i, hi, hki, hiq⟩ := some_simple_color hI hstats hk2 hcost28
  have hfulli := ((hstats i hi).zero hki).2.2.2.1 hiq
  obtain ⟨p, hp, hpN, hdis⟩ := full_triple_disjoint hC hNB hON hcomp hB3 hfO hfmem
    hb hjNoExtra (fun q hq => (hsz q hq).1) hfulli
  obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp
  obtain ⟨D, hD, hDcov, hDhit, hDmem⟩ := recolor hC hcover hpC hp3 j
    (fun q hq hqj => hdis q (mem_erase.mp hq).2 hqj)
  have hscore : score M D = score M C := by
    ext y
    simp only [score, mem_filter, mem_univ, true_and, hDhit]
  have hmaxD (E : Assignment) (hE : valid M E) (hEc : large M ⊆ E.image Prod.fst) :
      (score M E).card ≤ (score M D).card := by
    rw [hscore]
    exact hmax E hE hEc
  have hmissD : ¬ hit D x := fun h => hm ((hDhit x).mp h)
  have hfreeD : free D i x := by
    intro r hr hri hrx
    rcases (hDmem r).mp hr with rfl | hr
    · exact (mem_erase.mp hi).1 hri.symm
    · exact hfree i hi r (mem_erase.mp hr).2 hri hrx
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < p.1.card by omega)
  obtain ⟨r, hr, hri, hyr⟩ :=
    covered_by_color hD hDcov hmaxD hx hmissD (hpN hy) i hfreeD
  rcases (hDmem r).mp hr with rfl | hr
  · exact (mem_erase.mp hi).1 hri.symm
  · obtain ⟨hne, hrC⟩ := mem_erase.mp hr
    exact disjoint_left.mp ((hC.2 r hrC p hpC hne).2 (hri.trans hpi.symm)) hyr hy

end

end E19EightAbsorption

open E19EightAbsorption in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro L M hsetup hpeeled h8 _
  rcases hsetup with ⟨hs, hl, hc, h4, hq, hlo, _, _, hf, _, hfive, _⟩
  obtain ⟨hML, hLM, _⟩ := hpeeled
  obtain ⟨C, hC, hcover, hh⟩ := cover_high L M hML hLM hs hl hc h4 hq hlo hf hfive
  exact ⟨C, hC, hcover, covers_ready M C hC h8 hh⟩
