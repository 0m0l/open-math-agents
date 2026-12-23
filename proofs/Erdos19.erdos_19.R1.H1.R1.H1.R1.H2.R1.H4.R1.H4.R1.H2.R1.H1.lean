import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

open Finset
namespace E19TripleEight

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

private def residual (L : Finset Block) (C : Assignment) :=
  L.filter (fun e => e.card = 2) \ C.image Prod.fst

private lemma start (L : Finset Block) (c : ↑(large L) → Fin 5)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : Assignment, valid L C ∧ large L ⊆ C.image Prod.fst := by
  let C : Assignment := (large L).attach.image fun a => (a.val, c a)
  have hmem : ∀ p ∈ C, ∃ a : ↑(large L), (a.val, c a) = p := by
    intro p hp
    obtain ⟨a, _, ha⟩ := mem_image.mp hp
    exact ⟨a, ha⟩
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨a, rfl⟩ := hmem p hp
    exact (mem_filter.mp a.property).1
  · intro p hp q hq hpq
    obtain ⟨a, rfl⟩ := hmem p hp
    obtain ⟨b, rfl⟩ := hmem q hq
    have hne : a ≠ b := fun h => hpq (by rw [h])
    refine ⟨fun h => hne (Subtype.ext h), fun h => ?_⟩
    rw [disjoint_left]
    exact fun v hva hvb => hc a b hne ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ h
  · intro b hb
    exact mem_image.mpr ⟨(b, c ⟨b, hb⟩),
      mem_image_of_mem _ (mem_attach _ (⟨b, hb⟩ : ↑(large L))), rfl⟩

private lemma residual_degree (L : Finset Block) (C : Assignment) (v : Fin 12) :
    (residual L C).filter (fun e => v ∈ e) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e) \ C.image Prod.fst := by
  ext e
  simp only [residual, mem_filter, mem_sdiff]
  tauto

private lemma incident_large_unique {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hle3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    {x : Point} (hd : degree M x = 8) :
    ∃ b ∈ large L, x ∈ b ∧ ∀ a ∈ large L, x ∈ a → a = b := by
  have hdL : 8 ≤ degree L x := by
    rw [← hd]
    exact card_le_card (filter_subset_filter (fun e => e.card = 2 ∧ x ∈ e) hML)
  have hdeg := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov hle3 x
  have hpos := E19H4R1Analytic.deg3_pos_of_full_support_12 L hfull x
  have hu : ((large L).filter fun a => x ∈ a).card = 1 := by
    have hdL' : 8 ≤ (L.filter fun e => e.card = 2 ∧ x ∈ e).card := by convert hdL; rfl
    have hpos' : 1 ≤ ((large L).filter fun b => x ∈ b).card := by convert hpos; rfl
    have hdeg' : (L.filter fun e => e.card = 2 ∧ x ∈ e).card +
        2 * ((large L).filter fun b => x ∈ b).card = 11 := by convert hdeg; rfl
    omega
  obtain ⟨b, hb⟩ := card_eq_one.mp hu
  have hm : b ∈ (large L).filter fun a => x ∈ a := by
    rw [hb]
    exact mem_singleton_self b
  refine ⟨b, (mem_filter.mp hm).1, (mem_filter.mp hm).2, fun a ha hx => ?_⟩
  have ham : a ∈ (large L).filter fun a => x ∈ a := mem_filter.mpr ⟨ha, hx⟩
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
  have heq := residual_degree M C v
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
      ∀ p, f p ∈ others x (neighbors M x) ∧ f p ∈ p.val.1 ∧ degree M (f p) = 8 ∧ ¬ hit (C.erase p.val) (f p) := by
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
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hfmem p, hf8 p, hfpriv p⟩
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

private def nPts (N : Block) (p : Entry) : ℕ := (p.1 ∩ N).card

private def pairMass (N : Block) (S : Finset Entry) : ℕ :=
  ∑ p ∈ S, (nPts N p).choose 2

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

private structure Lane (N : Block) (S : Assignment) (k : ℕ) : Prop where
  size : 3 * S.card + 2 * k ≤ 11
  cover : (∑ p ∈ S, nPts N p) + k = 8

private lemma lane_stats {M : Finset Block} {C : Assignment} (hC : valid M C)
    (hsize : ∀ p ∈ C, 2 ≤ p.1.card ∧ p.1.card ≤ 3)
    {x : Point} {N : Block} (hN : N.card = 8) (i : Fin 5)
    (hfree : free C i x) (hcover : ∀ y ∈ N, ∃ p ∈ C, p.2 = i ∧ y ∈ p.1)
    (hcross : ∀ p ∈ C, p.1.card = 2 → (p.1 ∩ N).Nonempty → nPts N p = 1) :
    Lane N (big C i) (countCross C N i) ∧
    (countCross C N i = 1 → ∀ y ≠ x, ∃ p ∈ big C i ∪ cross C N i, y ∈ p.1) := by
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
  have ht : (∑ p ∈ S, p.1.card) = 3 * S.card := by
    rw [sum_congr rfl (fun p hp => show p.1.card = 3 by
      have := (hS p hp).2.2
      have := (hsize p (hS p hp).1).2
      omega), sum_const, smul_eq_mul, Nat.mul_comm]
  refine ⟨⟨by change 3 * S.card + 2 * T.card ≤ 11; omega, hn⟩, fun hk y hy => ?_⟩
  change T.card = 1 at hk
  have hbound : ∑ p ∈ S, nPts N p ≤ 3 * S.card := by
    calc
      _ ≤ ∑ _p ∈ S, (3 : ℕ) := sum_le_sum fun p hp =>
        (card_le_card inter_subset_left).trans (hsize p (hS p hp).1).2
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hcard : (U.biUnion Prod.fst).card = ((univ : Block).erase x).card := by
    rw [card_biUnion hPU, sum_union hdis, sum_pair_card (fun p hp => (hT p hp).2.2.1),
      ht, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have heq := eq_of_subset_of_card_le hUsub hcard.ge
  exact mem_biUnion.mp (heq.symm ▸ mem_erase.mpr ⟨hy, mem_univ _⟩)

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


private lemma lane_numbers {N : Block} {S : Assignment} {k : ℕ}
    (h : Lane N S k) (hk : k ≤ 3) (h3 : ∀ p ∈ S, p.1.card ≤ 3) :
    k ≤ 2 ∧ (k = 0 → 7 ≤ pairMass N S) ∧ (k = 1 → 5 ≤ pairMass N S) ∧
    (k = 2 → 6 ≤ pairMass N S) ∧
    (k = 0 → 2 ≤ (S.filter fun p => p.1 ⊆ N).card) := by
  have hn (p : Entry) (hp : p ∈ S) : nPts N p ≤ 3 :=
    (card_le_card inter_subset_left).trans (h3 p hp)
  have ht : ∑ p ∈ S, nPts N p ≤ 3 * S.card := by
    simpa [Nat.mul_comm] using sum_le_sum (g := fun _ => 3) hn
  have hm : 2 * (∑ p ∈ S, nPts N p) ≤ pairMass N S + 3 * S.card := by
    rw [mul_sum, pairMass, show 3 * S.card = ∑ _p ∈ S, 3 by simp [Nat.mul_comm], ← sum_add_distrib]
    exact sum_le_sum fun p hp => by
      have hb := hn p hp
      interval_cases nPts N p <;> decide
  have hf : ∑ p ∈ S, nPts N p ≤ 2 * S.card + (S.filter fun p => p.1 ⊆ N).card := by
    rw [show 2 * S.card = ∑ _p ∈ S, 2 by simp [Nat.mul_comm],
      card_filter, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hb := hn p hp
    by_cases hs : p.1 ⊆ N
    · simpa [hs] using hb
    · simp only [hs, if_false, add_zero]
      by_contra! hnot
      have he : p.1 ∩ N = p.1 :=
        eq_of_subset_of_card_le inter_subset_left (by have := h3 p hp; unfold nPts at hnot; omega)
      exact hs (he ▸ inter_subset_right)
  have hs := h.size
  have hc := h.cover
  exact ⟨by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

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

private lemma sum_cross_le (C : Assignment) (N : Block) (I : Finset (Fin 5)) :
    (∑ i ∈ I, countCross C N i) ≤ (C.filter fun p => p.1.card = 2).card := by
  rw [sum_cross]
  exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩

/-- Swap two colors on selected triples. The pairs and their covered vertices stay fixed. -/
private lemma switch_contradiction {M : Finset Block} {C S : Assignment} (hC : valid M C)
    (hcover : large M ⊆ C.image Prod.fst)
    (hmax : ∀ D : Assignment, valid M D → large M ⊆ D.image Prod.fst →
      (score M D).card ≤ (score M C).card)
    {x y : Point} (hd : degree M x = 8) (hm : ¬ hit C x) (hy : y ∈ neighbors M x)
    {i j : Fin 5} (hij : i ≠ j) (hfree : free C i x)
    (hS : ∀ p ∈ S, p ∈ C ∧ 3 ≤ p.1.card ∧ x ∉ p.1)
    (hdis : ∀ p ∈ S, ∀ q ∈ C, q ∉ S → Equiv.swap i j p.2 = q.2 → Disjoint p.1 q.1)
    {r : Entry} (hr : r ∈ S) (hri : r.2 = i) (hyr : y ∈ r.1)
    (hyS : ∀ p ∈ S, p.2 = j → y ∉ p.1) : False := by
  let F (p : Entry) : Entry := (p.1, if p ∈ S then Equiv.swap i j p.2 else p.2)
  let D := C.image F
  have hD : valid M D := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact hC.1 q hq
    · intro p hp q hq hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
      have hab : a ≠ b := fun he => hne (congrArg F he)
      have hv := hC.2 a ha b hb hab
      refine ⟨hv.1, fun hc => ?_⟩
      change (if a ∈ S then Equiv.swap i j a.2 else a.2) =
        (if b ∈ S then Equiv.swap i j b.2 else b.2) at hc
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> simp only [haS, hbS, if_true, if_false] at hc
      · exact hv.2 ((Equiv.swap i j).injective hc)
      · exact hdis a haS b hb hbS hc
      · exact (hdis b hbS a ha haS hc.symm).symm
      · exact hv.2 hc
  have hcD : large M ⊆ D.image Prod.fst := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := mem_image.mp (hcover ha)
    exact mem_image.mpr ⟨F p, mem_image_of_mem F hp, hpa⟩
  have hhit (v : Point) : hit D v ↔ hit C v := by
    constructor
    · rintro ⟨p, hp, h2, hv⟩
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact ⟨q, hq, h2, hv⟩
    · rintro ⟨p, hp, h2, hv⟩
      exact ⟨F p, mem_image_of_mem F hp, h2, hv⟩
  have heq : score M D = score M C := by
    ext v
    simp [score, hhit]
  have hfreeD : free D i x := by
    intro p hp hpi hxp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    by_cases h : q ∈ S
    · exact (hS q h).2.2 hxp
    · exact hfree q hq (by simpa [F, h] using hpi) hxp
  obtain ⟨p, hp, hpi, hyp⟩ := covered_by_color hD hcD
    (fun E he hce => heq.symm ▸ hmax E he hce) hd (fun h => hm ((hhit x).mp h)) hy i hfreeD
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  by_cases h : q ∈ S
  · have hqj : q.2 = j := (Equiv.swap i j).injective (by simpa [F, h] using hpi)
    exact hyS q h hqj hyp
  · have hqi : q.2 = i := by simpa [F, h] using hpi
    have hne : r ≠ q := fun he => h (he ▸ hr)
    exact disjoint_left.mp ((hC.2 r (hS r hr).1 q hq hne).2 (hri.trans hqi.symm)) hyr hyp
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



set_option maxHeartbeats 3000000 in
private theorem cover_high (L M : Finset Block)
    (hML : M ⊆ L) (hLM : large L ⊆ M)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3)
    (hfull : ((large L).biUnion id).card = 12)
    (hfive : ∃ c : ↑(large L) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : Assignment, valid M C ∧ large M ⊆ C.image Prod.fst ∧
      ∀ v, degree M v = 8 → hit C v := by
  classical
  have hEq := large_eq hML hLM
  obtain ⟨c, hc⟩ : ∃ c : ↑(large M) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := hEq.symm ▸ hfive
  obtain ⟨C, hC, hcover, hmax, hpriv⟩ := optimum M (start M c hc)
  refine ⟨C, hC, hcover, fun x hx => ?_⟩
  by_contra hm
  have hu (v : Point) (hv : degree M v = 8) :
      ∃ b ∈ large M, v ∈ b ∧ ∀ a ∈ large M, v ∈ a → a = b := by
    rw [hEq]
    exact incident_large_unique hML hsize hlin hcov h3 hfull hv
  obtain ⟨B, hB, hxB, hxuniq⟩ := hu x hx
  obtain ⟨⟨b, j⟩, hb, heq⟩ := mem_image.mp (hcover hB)
  change b = B at heq
  subst b
  let N := neighbors M x
  let O := others x N
  let I := (univ : Finset (Fin 5)).erase j
  let P := C.filter fun p => p.1.card = 2
  let k := countCross C N
  let R := (univ : Block) \ (N ∪ B)
  have hN : N.card = 8 := (card_neighbors M x).trans hx
  have hxN : x ∉ N := fun h => (mem_filter.mp h).2.1 rfl
  have hO : O.card = 3 := card_others x N hN hxN
  have hI : I.card = 4 := by simp [I, card_erase_of_mem]
  have hB3 := (mem_filter.mp hB).2
  have hNB : Disjoint N B := (outside_neighbors hML hlin (hEq ▸ hB) hxB).symm
  have hON : Disjoint O N := by
    rw [disjoint_left]
    intro y hy hn
    exact (mem_sdiff.mp hy).2 (mem_insert_of_mem hn)
  have hR : R.card ≤ 1 := card_complement hN hB3 hNB
  have hsz (p : Entry) (hp : p ∈ C) : 2 ≤ p.1.card ∧ p.1.card ≤ 3 :=
    ⟨hsize _ (hML (hC.1 _ hp)), h3 _ (hML (hC.1 _ hp))⟩
  obtain ⟨f, hfinj, hf⟩ := pairs_of_optimum hC hcover hmax hpriv hu hx hm hxuniq
    j hb (fun a ha => hsize a (hML ha))
  have hfO (p : ↑P) : f p ∈ O := (hf p).1
  have hfmem (p : ↑P) : f p ∈ p.val.1 := (hf p).2.1
  have hP : P.card ≤ 3 := by
    let g : ↑P → ↑O := fun p => ⟨f p, hfO p⟩
    have hg : Function.Injective g := fun _ _ h => hfinj (congrArg Subtype.val h)
    have hh := Fintype.card_le_of_injective g hg
    simpa only [Fintype.card_coe, hO] using hh
  have hfree (i : Fin 5) (hi : i ∈ I) : free C i x := by
    intro p hp he hxp
    by_cases hp2 : p.1.card = 2
    · exact hm ⟨p, hp, hp2, hxp⟩
    have hp3 : 3 ≤ p.1.card := by have := (hsz p hp).1; omega
    have hpeq := same_block_color hC hp hb (hxuniq _ (mem_filter.mpr ⟨hC.1 _ hp, hp3⟩) hxp)
    exact (mem_erase.mp hi).1 (he.symm.trans (congrArg Prod.snd hpeq))
  have hsum : (∑ i ∈ I, k i) ≤ P.card := sum_cross_le C N I
  have hstats (i : Fin 5) (hi : i ∈ I) := lane_stats hC hsz hN i (hfree i hi)
    (fun y hy => covered_by_color hC hcover hmax hx hm hy i (hfree i hi))
    (fun _ hp hp2 hpN => cross_once hON hfO hfmem hp hp2 hpN)
  have hnum (i : Fin 5) (hi : i ∈ I) := lane_numbers (hstats i hi).1
    (((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) hi).trans hsum).trans hP)
    (fun p hp => (hsz p (mem_filter.mp hp).1).2)
  have hone (i : Fin 5) (hi : i ∈ I) (hk : k i = 1) :
      ∃ p : ↑P, p.val.2 = i ∧ ∀ q : ↑P, q ≠ p → f q ∈ R := by
    obtain ⟨p, hp⟩ := card_eq_one.mp (show (cross C N i).card = 1 from hk)
    have hpC : p ∈ cross C N i := by rw [hp]; simp
    obtain ⟨hpC', hpi, hp2, _⟩ := mem_filter.mp hpC
    refine ⟨⟨p, mem_filter.mpr ⟨hpC', hp2⟩⟩, hpi, fun q hqp => ?_⟩
    have hxq : f q ≠ x := fun he => (mem_sdiff.mp (hfO q)).2 (he.symm ▸ mem_insert_self x N)
    obtain ⟨a, ha, hfa⟩ := (hstats i hi).2 hk (f q) hxq
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨haC, hai, ha3⟩ := mem_filter.mp ha
      have hn : f q ∉ N := fun hn => disjoint_left.mp hON (hfO q) hn
      refine mem_sdiff.mpr ⟨mem_univ _, fun he => (mem_union.mp he).elim hn ?_⟩
      intro hBq
      obtain ⟨W, _, _, hW⟩ := hu (f q) (hf q).2.2.1
      have hsame : a.1 = B := (hW _ (mem_filter.mpr ⟨hC.1 _ haC, ha3⟩) hfa).trans
        (hW _ hB hBq).symm
      exact (mem_erase.mp hi).1 (hai.symm.trans (congrArg Prod.snd (same_block_color hC haC hb hsame)))
    · rw [hp] at ha
      have he : a = p := mem_singleton.mp ha
      subst a
      exact ((hf q).2.2.2 ⟨p, mem_erase.mpr ⟨fun he => hqp (Subtype.ext he.symm), hpC'⟩,
        hp2, hfa⟩).elim
  have htwo (i l : Fin 5) (hi : i ∈ I) (hl : l ∈ I) (hne : i ≠ l)
      (hki : 0 < k i) (hkl : 0 < k l) : False := by
    have hklim : k i + k l ≤ P.card := by
      have hh := sum_le_sum_of_subset
        (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hl⟩ : ({i,l} : Finset (Fin 5)) ⊆ I)
        (f := k)
      rw [sum_insert (by simpa using hne), sum_singleton] at hh
      exact hh.trans hsum
    have hlim (a : Fin 5) (ha : a ∈ I) (hk : k a = 1) :
        ∃ p : ↑P, p.val.2 = a ∧ ∀ q : ↑P, q ≠ p → f q ∈ R := hone a ha hk
    have hP2 (a : Fin 5) (ha : a ∈ I) (hk : k a = 1) : P.card ≤ 2 := by
      obtain ⟨p, _, hp⟩ := hlim a ha hk
      have hl : (P.erase p.val).card ≤ R.card := by
        let g : ↑(P.erase p.val) → ↑R := fun q =>
          let q' : ↑P := ⟨q.val, (mem_erase.mp q.property).2⟩
          ⟨f q', hp q' (fun h => (mem_erase.mp q.property).1 (congrArg Subtype.val h))⟩
        have hg : Function.Injective g := fun _ _ he =>
          Subtype.ext (congrArg (Subtype.val : ↑P → Entry) (hfinj (congrArg Subtype.val he)))
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
      rw [card_erase_of_mem p.property] at hl
      omega
    have hp2 : P.card ≤ 2 := by
      by_cases e : k i = 1
      · exact hP2 i hi e
      · exact hP2 l hl (by omega)
    obtain ⟨p, hpi, hp⟩ := hlim i hi (by omega)
    obtain ⟨q, hql, hq⟩ := hlim l hl (by omega)
    have hpq : p ≠ q := by
      intro he
      exact hne (hpi.symm.trans ((congrArg (fun p : ↑P => p.val.2) he).trans hql))
    exact hpq (hfinj (both_in_singleton hR (hq p hpq) (hp q hpq.symm)))
  have hmass : 26 ≤ ∑ i ∈ I, pairMass N (big C i) := by
    obtain ⟨d, hd, hd'⟩ : ∃ d ∈ I, ∀ i ∈ I.erase d, k i = 0 := by
      by_cases h : ∃ d ∈ I, 0 < k d
      · obtain ⟨d, hd, hp⟩ := h
        exact ⟨d, hd, fun i hi => Nat.eq_zero_of_not_pos (fun hin =>
          htwo i d (erase_subset _ _ hi) hd (mem_erase.mp hi).1 hin hp)⟩
      · obtain ⟨d, hd⟩ := card_pos.mp (show 0 < I.card by omega)
        exact ⟨d, hd, fun i hi => Nat.eq_zero_of_not_pos (fun hin => h ⟨i, erase_subset _ _ hi, hin⟩)⟩
    have hmd : 5 ≤ pairMass N (big C d) := by
      have h := hnum d hd
      have hle : k d ≤ 2 := h.1
      interval_cases hkd : k d
      · exact (by have := h.2.1 hkd; omega)
      · exact h.2.2.1 hkd
      · exact (by have := h.2.2.2.1 hkd; omega)
    have hh : 21 ≤ ∑ i ∈ I.erase d, pairMass N (big C i) := by
      have hh' := sum_le_sum (s := I.erase d) (f := fun _ => 7) (g := fun i => pairMass N (big C i))
        (fun i hi => (hnum i (erase_subset d I hi)).2.1 (hd' i hi))
      rw [sum_const, smul_eq_mul, card_erase_of_mem hd, hI] at hh'
      exact hh'
    have he := sum_erase_add I (fun i => pairMass N (big C i)) hd
    omega
  obtain ⟨i, hi, hclean⟩ : ∃ i ∈ I, ∀ p ∈ P, p.2 ≠ i := by
    have hle := (card_image_le (s := P) (f := Prod.snd)).trans hP
    obtain ⟨i, hi, him⟩ := exists_mem_notMem_of_card_lt_card
      (s := P.image Prod.snd) (t := I) (by omega)
    exact ⟨i, hi, fun p hp he => him (mem_image.mpr ⟨p, hp, he⟩)⟩
  have hij := (mem_erase.mp hi).1
  have hki : k i = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hclean p (mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.1⟩))
        (mem_filter.mp hp).2.1
  let F := (big C i).filter fun p => p.1 ⊆ N
  have hF : 2 ≤ F.card := (hnum i hi).2.2.2.2 hki
  have hmassC : pairMass N C ≤ 28 := by
    have hh := pair_mass_bound hML hC hlin N C Subset.rfl
    rwa [hN] at hh
  have hother (q : Entry) (hq : q ∈ C) (hqj : q.2 = j) (hne : q ≠ (B,j)) :
      q.1 \ N ⊆ R := by
    intro z hz
    obtain ⟨hzq, hzN⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨mem_univ _, fun he =>
      (mem_union.mp he).elim hzN (disjoint_left.mp ((hC.2 q hq (B,j) hb hne).2 hqj) hzq)⟩
  have htriple (q : Entry) (hq : q ∈ C) (hqj : q.2 = j)
      (hne : q ≠ (B,j)) (hq3 : 3 ≤ q.1.card) :
      nPts N q = 2 ∧ (q.1 \ N).Nonempty := by
    have hle := (card_le_card (hother q hq hqj hne)).trans hR
    have hpart := card_sdiff_add_card_inter q.1 N
    have hupper := (hsz q hq).2
    have hmSum := sum_add_entries (C := C) (I := I) (T := {q})
      (by simpa using hq) (by simp [I, hqj]) (fun p => (nPts N p).choose 2)
    rw [sum_singleton] at hmSum
    have hmSum' := hmSum.trans hmassC
    change (∑ i ∈ I, pairMass N (big C i)) + (nPts N q).choose 2 ≤ 28 at hmSum'
    have hn : nPts N q ≤ 2 := by
      by_contra! hz
      have h3 := Nat.choose_le_choose 2 hz
      change 3 ≤ (nPts N q).choose 2 at h3
      omega
    change _ + nPts N q = _ at hpart
    exact ⟨by omega, card_pos.mp (by omega)⟩
  have hsingle (r : Entry) (hr : r ∈ F)
      (hdis : ∀ q ∈ C, q.2 = j → Disjoint r.1 q.1) : False := by
    obtain ⟨hrb, hrN⟩ := mem_filter.mp hr
    obtain ⟨hrC, hri, hr3⟩ := mem_filter.mp hrb
    obtain ⟨y, hyr⟩ := card_pos.mp (show 0 < r.1.card by omega)
    apply switch_contradiction hC hcover hmax hx hm (hrN hyr) hij (hfree i hi)
      (S := {r}) (r := r) (hr := mem_singleton_self _) (hri := hri) (hyr := hyr)
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact ⟨hrC, hr3, fun h => hxN (hrN h)⟩
    · intro p hp q hq _ he
      obtain rfl := mem_singleton.mp hp
      exact hdis q hq (by simpa [hri] using he.symm)
    · intro p hp hpj
      obtain rfl := mem_singleton.mp hp
      exact (hij (hri.symm.trans hpj)).elim
  by_cases hExtra : ∃ t ∈ big C j, t ≠ (B,j)
  · obtain ⟨t, ht, htB⟩ := hExtra
    obtain ⟨htC, htj, ht3⟩ := mem_filter.mp ht
    obtain ⟨ht2, z, hz⟩ := htriple t htC htj htB ht3
    have hzR := hother t htC htj htB hz
    have hj (q : Entry) (hq : q ∈ C) (hqj : q.2 = j) : q = (B,j) ∨ q = t := by
      by_contra! hh
      have hne : (q.1 \ N).Nonempty := by
        by_cases hq2 : q.1.card = 2
        · let p : ↑P := ⟨q, mem_filter.mpr ⟨hq, hq2⟩⟩
          exact ⟨f p, mem_sdiff.mpr ⟨hfmem p, fun hn => disjoint_left.mp hON (hfO p) hn⟩⟩
        · exact (htriple q hq hqj hh.1 (by have := (hsz q hq).1; omega)).2
      obtain ⟨w, hw⟩ := hne
      have he := both_in_singleton hR (hother q hq hqj hh.1 hw) hzR
      exact disjoint_left.mp ((hC.2 q hq t htC hh.2).2 (hqj.trans htj.symm))
        (mem_sdiff.mp hw).1 (he.symm ▸ (mem_sdiff.mp hz).1)
    by_cases heasy : ∃ r ∈ F, Disjoint r.1 t.1
    · obtain ⟨r, hr, hrt⟩ := heasy
      apply hsingle r hr
      intro q hq hqj
      rcases hj q hq hqj with rfl | rfl
      · exact hNB.mono_left (mem_filter.mp hr).2
      · exact hrt
    push Not at heasy
    obtain ⟨r, hr⟩ := card_pos.mp (show 0 < F.card by omega)
    obtain ⟨s, hs⟩ : (F.erase r).Nonempty := by
      rw [← card_pos, card_erase_of_mem hr]
      omega
    obtain ⟨hsr, hs⟩ := mem_erase.mp hs
    have hFmem (p : Entry) (hp : p ∈ F) := mem_filter.mp hp
    obtain ⟨hrb, hrN⟩ := hFmem r hr
    obtain ⟨hsb, hsN⟩ := hFmem s hs
    obtain ⟨hrC, hri, hr3⟩ := mem_filter.mp hrb
    obtain ⟨hsC, hsi, _⟩ := mem_filter.mp hsb
    have getPoint (p : Entry) (hp : p ∈ F) : ∃ a ∈ p.1, a ∈ t.1 := by
      have h := heasy p hp
      rw [disjoint_left] at h
      push Not at h
      exact h
    obtain ⟨a, har, hat⟩ := getPoint r hr
    obtain ⟨b, hbs, hbt⟩ := getPoint s hs
    have hab : a ≠ b := fun he =>
      disjoint_left.mp ((hC.2 r hrC s hsC hsr.symm).2 (hri.trans hsi.symm)) har (he.symm ▸ hbs)
    have htN : t.1 ∩ N = {a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact mem_inter.mpr ⟨hat, hrN har⟩
        · exact mem_inter.mpr ⟨hbt, hsN hbs⟩
      · rw [card_pair hab]
        exact ht2.le
    let U := (big C i).biUnion Prod.fst
    have hNU : N ⊆ U := by
      intro w hw
      obtain ⟨p, hp, hpi, hwp⟩ := covered_by_color hC hcover hmax hx hm hw i (hfree i hi)
      have hn : p.1.card ≠ 2 := fun he => hclean p (mem_filter.mpr ⟨hp, he⟩) hpi
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hpi, by have := (hsz p hp).1; omega⟩, hwp⟩
    have hU : U.card ≤ 9 := by
      have h := (hstats i hi).1.size
      have hd := same_color_disjoint hC (S := big C i) (fun p hp =>
        ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
      rw [show U.card = ∑ p ∈ big C i, p.1.card from card_biUnion hd]
      have hle := sum_le_sum (s := big C i) (f := fun p => p.1.card) (g := fun _ => (3 : ℕ))
        (fun p hp => (hsz p (mem_filter.mp hp).1).2)
      rw [sum_const, smul_eq_mul] at hle
      omega
    have hUout : (U \ N).card ≤ 1 := by
      rw [card_sdiff_of_subset hNU, hN]
      omega
    let S := insert t ((big C i).filter fun p => ¬ Disjoint p.1 t.1)
    have hmS (p : Entry) (hp : p ∈ S) : p = t ∨ p ∈ big C i ∧ ¬ Disjoint p.1 t.1 := by
      simpa only [S, mem_insert, mem_filter] using hp
    have hselect (p : Entry) (hp : p ∈ S) (hne : p ≠ t) : Disjoint p.1 B := by
      by_cases hr' : p = r
      · exact hr' ▸ hNB.mono_left hrN
      by_cases hs' : p = s
      · exact hs' ▸ hNB.mono_left hsN
      obtain ⟨hp, hnd⟩ := (hmS p hp).resolve_left hne
      obtain ⟨hpC, hpi, _⟩ := mem_filter.mp hp
      rw [disjoint_left] at hnd
      push Not at hnd
      obtain ⟨w, hwp, hwt⟩ := hnd
      have hwN : w ∉ N := by
        intro hin
        have hw : w ∈ ({a,b} : Block) := htN ▸ mem_inter.mpr ⟨hwt, hin⟩
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact disjoint_left.mp ((hC.2 p hpC r hrC hr').2 (hpi.trans hri.symm)) hwp har
        · exact disjoint_left.mp ((hC.2 p hpC s hsC hs').2 (hpi.trans hsi.symm)) hwp hbs
      have hwR := hother t htC htj htB (mem_sdiff.mpr ⟨hwt, hwN⟩)
      rw [disjoint_left]
      intro v hvp hvB
      have hvN : v ∉ N := fun h => disjoint_left.mp hNB h hvB
      have ho (u : Point) (hu : u ∈ p.1) (hun : u ∉ N) : u ∈ U \ N :=
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p, hp, hu⟩, hun⟩
      have he := both_in_singleton hUout (ho v hvp hvN) (ho w hwp hwN)
      exact (mem_sdiff.mp hwR).2 (mem_union_right _ (he ▸ hvB))
    have hrS : r ∈ S := mem_insert_of_mem (mem_filter.mpr ⟨hrb, heasy r hr⟩)
    have hry : (r.1 \ t.1).Nonempty := by
      by_contra hn
      have hs : r.1 ⊆ t.1 ∩ N := fun v hv => mem_inter.mpr
        ⟨by_contra (fun h => hn ⟨v, mem_sdiff.mpr ⟨hv,h⟩⟩), hrN hv⟩
      have hh := card_le_card hs
      change r.1.card ≤ nPts N t at hh
      omega
    obtain ⟨y, hy⟩ := hry
    obtain ⟨hyr, hyt⟩ := mem_sdiff.mp hy
    apply switch_contradiction hC hcover hmax hx hm (hrN hyr) hij (hfree i hi)
      (hr := hrS) (hri := hri) (hyr := hyr)
    · intro p hp
      rcases hmS p hp with rfl | hp
      · exact ⟨htC, ht3, fun h => disjoint_left.mp ((hC.2 p htC (B,j) hb htB).2 htj) h hxB⟩
      · obtain ⟨hpC, hpi, hp3⟩ := mem_filter.mp hp.1
        exact ⟨hpC, hp3, hfree i hi p hpC hpi⟩
    · intro p hp q hq hqS he
      rcases hmS p hp with rfl | hp'
      · have hqi : q.2 = i := by simpa [htj] using he.symm
        have hq2 : q.1.card ≠ 2 := fun hh => hclean q (mem_filter.mpr ⟨hq, hh⟩) hqi
        have hqb : q ∈ big C i := mem_filter.mpr ⟨hq, hqi, by have := (hsz q hq).1; omega⟩
        by_contra hh
        exact hqS (mem_insert_of_mem (mem_filter.mpr ⟨hqb, fun h => hh h.symm⟩))
      · have hpi := (mem_filter.mp hp'.1).2.1
        have hqj : q.2 = j := by simpa [hpi] using he.symm
        rcases hj q hq hqj with rfl | rfl
        · exact hselect p hp (fun ht => hij (hpi.symm.trans ((congrArg Prod.snd ht).trans htj)))
        · exact (hqS (mem_insert_self _ _)).elim
    · intro p hp hpj
      rcases hmS p hp with rfl | hp
      · exact hyt
      · exact (hij ((mem_filter.mp hp.1).2.1.symm.trans hpj)).elim
  · have hF' : (big C i).filter (fun p => nPts N p = 3 ∧ p.1.card = 3) = F := by
      ext p
      simp only [F, mem_filter]
      refine and_congr_right fun hp => ⟨?_, ?_⟩
      · rintro ⟨hn, hc⟩
        have he : p.1 ∩ N = p.1 :=
          eq_of_subset_of_card_le inter_subset_left (by change p.1.card ≤ nPts N p; omega)
        exact he ▸ inter_subset_right
      · intro hs
        have hb := (mem_filter.mp hp).2.2
        have hc := (hsz p (mem_filter.mp hp).1).2
        have he : p.1.card = 3 := by omega
        exact ⟨by simpa [nPts, inter_eq_left.mpr hs] using he, he⟩
    obtain ⟨r, hr, hrN, hdis⟩ := full_triple_disjoint hC hNB hON hR hB3 hfO hfmem hb
      (fun q hq => by_contra (fun h => hExtra ⟨q, hq, h⟩))
      (fun p hp => (hsz p hp).1) (by rw [hF']; exact hF)
    exact hsingle r (mem_filter.mpr ⟨hr, hrN⟩) hdis

/-- Count assigned colors at each tight vertex. A tight vertex uses at most two. -/
private lemma tight_colors {L M : Finset Block} {C : Assignment}
    (hC : valid M C) (hML : M ⊆ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3) (h8 : ∀ v, degree M v ≤ 8)
    (v : Point) (hv : ((residual M C).filter fun e => v ∈ e).card = 7) :
    (((C.filter fun p => v ∈ p.1).image Prod.snd).card) ≤ 2 := by
  let E := M.filter fun e => e.card = 2 ∧ v ∈ e
  let A := C.filter fun p => p.1.card = 2 ∧ v ∈ p.1
  let T := C.filter fun p => 3 ≤ p.1.card ∧ v ∈ p.1
  have hinj : Set.InjOn Prod.fst (C : Set Entry) :=
    fun _ hp _ hq h => same_block_color hC hp hq h
  have ha : A.image Prod.fst = E ∩ C.image Prod.fst := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hp, h2, hvp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hC.1 _ hp, h2, hvp⟩, mem_image_of_mem _ hp⟩
    · intro he
      obtain ⟨he, hmem⟩ := mem_inter.mp he
      obtain ⟨_, h2, hve⟩ := mem_filter.mp he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hp, h2, hve⟩)
  have hp := card_sdiff_add_card_inter E (C.image Prod.fst)
  rw [← ha, card_image_of_injOn (hinj.mono (filter_subset _ C))] at hp
  rw [residual_degree] at hv
  change (E \ C.image Prod.fst).card = 7 at hv
  rw [hv] at hp
  have hm : E.card ≤ 8 := h8 v
  have hE : E.card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
    card_le_card (filter_subset_filter _ hML)
  have hT : T.card ≤ ((large L).filter fun e => v ∈ e).card := by
    rw [← card_image_of_injOn (f := Prod.fst) (s := T) (hinj.mono (filter_subset _ C))]
    apply card_le_card
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hp, hp3, hvp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hML (hC.1 _ hp), hp3⟩, hvp⟩
  have hel := E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hsize hlin hcov h3 v
  have hel' : (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((large L).filter fun e => v ∈ e).card = 11 := by convert hel; rfl
  change 7 + A.card = E.card at hp
  refine card_image_le.trans ?_
  have hu : C.filter (fun p => v ∈ p.1) = A ∪ T := by
    ext p
    simp only [A, T, mem_filter, mem_union]
    constructor
    · rintro ⟨hp, hvp⟩
      have hs := hsize _ (hML (hC.1 _ hp))
      by_cases h2 : p.1.card = 2
      · exact Or.inl ⟨hp, h2, hvp⟩
      · exact Or.inr ⟨hp, by omega, hvp⟩
    · rintro (⟨hp, _, hvp⟩ | ⟨hp, _, hvp⟩) <;> exact ⟨hp,hvp⟩
  rw [hu]
  have hle := card_union_le A T
  omega

set_option maxHeartbeats 1500000 in
private theorem finish_seed {L M : Finset Block} (hML : M ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (h3 : ∀ a ∈ L, a.card ≤ 3) (h8 : ∀ v, degree M v ≤ 8)
    {C₀ : Assignment} (hC₀ : valid M C₀) (hh : ∀ v, degree M v = 8 → hit C₀ v) :
    ∃ C : Assignment, valid M C ∧ C₀ ⊆ C ∧
      (∀ v, ((residual M C).filter fun e => v ∈ e).card ≤ 7) ∧
      ∀ e ∈ residual M C, ∃ v ∈ e, ((residual M C).filter fun a => v ∈ a).card ≠ 7 := by
  classical
  let candidates := (M.product (univ : Finset (Fin 5))).powerset.filter
    fun C => valid M C ∧ C₀ ⊆ C
  have hmem (C : Assignment) : C ∈ candidates ↔ valid M C ∧ C₀ ⊆ C := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (fun p hp => mem_product.mpr ⟨h.1.1 p hp, mem_univ _⟩), h⟩
  obtain ⟨C, hCc, hmax⟩ := exists_max_image candidates Finset.card
    ⟨C₀, (hmem C₀).mpr ⟨hC₀, Subset.rfl⟩⟩
  obtain ⟨hC, hsub⟩ := (hmem C).mp hCc
  refine ⟨C, hC, hsub, (covers_ready M C hC h8 (fun v hv => hit_mono hsub (hh v hv))).1, ?_⟩
  intro e he
  by_contra! ht
  obtain ⟨heM, hno⟩ := mem_sdiff.mp he
  obtain ⟨heM, he2⟩ := mem_filter.mp heM
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
  let U (w : Point) := (C.filter fun p => w ∈ p.1).image Prod.snd
  have hu := tight_colors hC hML hsize hlin hcov h3 h8 u (ht u (by simp))
  have hv := tight_colors hC hML hsize hlin hcov h3 h8 v (ht v (by simp))
  have hsmall : (U u ∪ U v).card < (univ : Finset (Fin 5)).card := by
    rw [card_univ, Fintype.card_fin]
    have hle := card_union_le (U u) (U v)
    change (U u).card ≤ 2 at hu
    change (U v).card ≤ 2 at hv
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hsmall
  let p : Entry := ({u,v}, i)
  have hcompat (q : Entry) (hq : q ∈ C) :
      p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1) := by
    refine ⟨fun h => hno (mem_image.mpr ⟨q, hq, h.symm⟩), fun h => ?_⟩
    rw [disjoint_left]
    intro w hw hwq
    have hwc : i ∈ U w := by
      exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hwq⟩, h.symm⟩
    simp only [p, mem_insert, mem_singleton] at hw
    exact hi (hw.elim (fun he => mem_union_left _ (he ▸ hwc))
      (fun he => mem_union_right _ (he ▸ hwc)))
  have hnot : p ∉ C := fun hp => (hcompat p hp).1 rfl
  have hbest := hmax _ ((hmem _).mpr
    ⟨insert_valid hC p heM hcompat, hsub.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem hnot] at hbest
  omega

end
end E19TripleEight

open Finset E19TripleEight in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  classical
  intro L M hsetup hpeeled h8 _
  rcases hsetup with ⟨hs, hl, hc, h3, _, _, _, hf, _, _, hfive, _⟩
  obtain ⟨hML, hLM, _⟩ := hpeeled
  have h8' (v : Point) : degree M v ≤ 8 := by
    have he : M.filter (fun e => e.card = 2 ∧ v ∈ e) =
        (M.filter (fun e => e.card = 2)).filter (fun e => v ∈ e) := by
      ext e
      simp only [mem_filter, and_assoc]
    change (M.filter (fun e => e.card = 2 ∧ v ∈ e)).card ≤ 8
    rw [he]
    exact h8 v
  obtain ⟨C₀, hC₀, hcover, hh⟩ := cover_high L M hML hLM hs hl hc h3 hf hfive
  obtain ⟨C, hC, hsub, hdeg, hforest⟩ := finish_seed hML hs hl hc h3 h8' hC₀ hh
  have hex (a : ↑(large M)) : ∃ i : Fin 5, (a.val, i) ∈ C := by
    obtain ⟨⟨e,i⟩, he, hei⟩ := mem_image.mp (hcover a.property)
    change e = a.val at hei
    subst e
    exact ⟨i, hsub he⟩
  choose c hcolor using hex
  let N (i : Fin 5) : Finset Block :=
    (C.filter fun q => q.1.card = 2 ∧ q.2 = i).image Prod.fst
  have hn (i : Fin 5) (e : Block) : e ∈ N i ↔ (e,i) ∈ C ∧ e.card = 2 := by
    simp only [N, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a,j⟩, ⟨h, h2, rfl⟩, rfl⟩
      exact ⟨h, h2⟩
    · rintro ⟨h,h2⟩
      exact ⟨(e,i), ⟨h,h2,rfl⟩, rfl⟩
  have hres : (M.filter (fun e => e.card = 2)) \ univ.biUnion N = E19TripleEight.residual M C := by
    ext e
    simp only [E19TripleEight.residual, mem_sdiff, mem_filter, mem_biUnion, mem_univ, true_and, hn, mem_image]
    constructor
    · rintro ⟨⟨he, h2⟩, hno⟩
      refine ⟨⟨he,h2⟩, ?_⟩
      rintro ⟨⟨a,i⟩, ha, rfl⟩
      exact hno ⟨i,ha,h2⟩
    · rintro ⟨⟨he,h2⟩, hno⟩
      exact ⟨⟨he,h2⟩, fun ⟨i,hi,_⟩ => hno ⟨(e,i),hi,rfl⟩⟩
  refine ⟨c, N, ?_, ?_⟩
  · intro a b hne ⟨v, hv⟩ hcol
    have hab : (a.val,c a) ≠ (b.val,c b) :=
      fun he => hne (Subtype.ext (congrArg Prod.fst he))
    exact disjoint_left.mp ((hC.2 _ (hcolor a) _ (hcolor b) hab).2 hcol)
      (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · constructor
    · constructor
      · intro i e he
        obtain ⟨heC, h2⟩ := (hn i e).mp he
        exact mem_filter.mpr ⟨hC.1 _ heC,h2⟩
      · intro i a ha b hb hab
        exact (hC.2 _ ((hn i a).mp ha).1 _ ((hn i b).mp hb).1
          (fun he => hab (congrArg Prod.fst he))).2 rfl
      · intro a e he
        obtain ⟨heC, h2⟩ := (hn (c a) e).mp he
        have ha3 := (mem_filter.mp a.property).2
        have hne : (a.val,c a) ≠ (e,c a) := by
          intro he
          have hh := congrArg (fun p : Entry => p.1.card) he
          change a.val.card = e.card at hh
          omega
        exact (hC.2 _ (hcolor a) _ heC hne).2 rfl
    · intro v
      change (((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter fun e => v ∈ e).card ≤ 7
      rw [hres]
      exact hdeg v
    · intro B hB hBn
      obtain ⟨x, hxB⟩ := hBn
      refine ⟨x, hxB, ?_⟩
      have heq : ((((M.filter (fun e => e.card = 2)) \ univ.biUnion N).filter
          (fun e => ∃ v ∈ e, 7 < ((M.filter fun a => a.card = 2).filter fun a => v ∈ a).card)).filter
          (fun e => x ∈ e ∧ e ⊆ B)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨he1, hx, heB⟩ := mem_filter.mp he
        obtain ⟨heRes, _⟩ := mem_filter.mp he1
        rw [hres] at heRes
        obtain ⟨v, hve, hv7⟩ := hforest e heRes
        have hvB : v ∈ B := heB hve
        have hvT := hB hvB
        have hv7' : ((E19TripleEight.residual M C).filter fun a => v ∈ a).card = 7 := by
          have := (mem_filter.mp hvT).2
          rw [hres] at this
          exact this
        exact hv7 hv7'
      rw [heq]
      simp
