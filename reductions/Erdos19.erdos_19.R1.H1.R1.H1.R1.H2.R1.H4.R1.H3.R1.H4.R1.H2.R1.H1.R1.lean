import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

/-! Matching absorption for tight pair degrees in the Erdős 19 quad case. -/

namespace E19QuadTight
open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block

private abbrev pairs (M : Space) : Space := M.filter fun b => b.card = 2
private abbrev large (M : Space) : Space := M.filter fun b => 3 ≤ b.card
private abbrev pairDegree (M : Space) (x : Point) : ℕ :=
  (M.filter fun b => b.card = 2 ∧ x ∈ b).card
private abbrev largeDegree (M : Space) (x : Point) : ℕ :=
  (M.filter fun b => 3 ≤ b.card ∧ x ∈ b).card
private abbrev Proper {M : Space} {k : ℕ} (c : M → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

private lemma color_bound {M : Space} (v : Point) :
    ((large M).attach.filter fun A => v ∈ A.val).card = largeDegree M v := by
  classical
  refine card_bij (fun A _ => A.val) ?_ ?_ ?_
  · intro A hA
    exact mem_filter.mpr ⟨(mem_filter.mp A.property).1, (mem_filter.mp A.property).2,
      (mem_filter.mp hA).2⟩
  · intro A _ B _ he
    exact Subtype.ext he
  · intro b hb
    obtain ⟨hbM, hb3, hv⟩ := mem_filter.mp hb
    exact ⟨⟨b, mem_filter.mpr ⟨hbM, hb3⟩⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩

private lemma allowed_color {M : Space} {k : ℕ} (c : large M → Fin k)
    {e : Block} (he : e.card = 2)
    (hdeg : ∀ v ∈ e, 2 * largeDegree M v < k) :
    ∃ i : Fin k, ∀ A : large M, c A = i → Disjoint A.val e := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
  let F (v : Point) := ((large M).attach.filter fun A => v ∈ A.val).image c
  have hF (v : Point) : (F v).card ≤ largeDegree M v :=
    card_image_le.trans_eq (color_bound v)
  have hx := hdeg x (by simp)
  have hy := hdeg y (by simp)
  have hcard : (F x ∪ F y).card < k := by
    have hu := card_union_le (F x) (F y)
    have hfx := hF x
    have hfy := hF y
    omega
  have hlt : (F x ∪ F y).card < (univ : Finset (Fin k)).card := by simpa using hcard
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, fun A hAi => disjoint_left.mpr fun v hvA hve => hi ?_⟩
  simp only [mem_insert, mem_singleton] at hve
  rcases hve with rfl | rfl
  · exact mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, hAi⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, hAi⟩)

/-- A maximal matching on the tight points makes the residual tight points independent. -/
theorem certificate_of_degree_bound {M : Space} {k : ℕ} (c : large M → Fin k)
    (hbudget : ∀ v : Point, pairDegree M v + 2 * largeDegree M v ≤ 11)
    (hcap : ∀ v : Point, k + pairDegree M v ≤ 12) :
    ∃ N : Fin k → Space,
      (∀ i, N i ⊆ pairs M) ∧
      (∀ i, ∀ e ∈ N i, ∀ f ∈ N i, e ≠ f → Disjoint e f) ∧
      (∀ (A : large M) e, e ∈ N (c A) → Disjoint A.val e) ∧
      (∀ v : Point, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 12) ∧
      (∀ B : Block,
        B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, (((pairs M) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) := by
  classical
  let T : Block := univ.filter fun v => k + pairDegree M v = 12
  obtain ⟨F, hFP, hFT, hFd, hFmax⟩ :=
    E19H3R1Analytic.exists_maximal_matching (pairs M)
      (fun e he => (mem_filter.mp he).2) T.card T rfl
  have hcolors : ∀ e ∈ F, ∃ i : Fin k, ∀ A : large M, c A = i → Disjoint A.val e := by
    intro e he
    apply allowed_color c (mem_filter.mp (hFP he)).2
    intro v hv
    have ht := (mem_filter.mp (hFT e he hv)).2
    have hb := hbudget v
    omega
  let N (i : Fin k) : Space := F.filter fun e => ∃ he : e ∈ F, (hcolors e he).choose = i
  have hNF (i : Fin k) : N i ⊆ F := fun _ he => (mem_filter.mp he).1
  have hU : univ.biUnion N = F := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      exact hNF i hi
    · intro he
      exact mem_biUnion.mpr ⟨(hcolors e he).choose, mem_univ _,
        mem_filter.mpr ⟨he, he, rfl⟩⟩
  refine ⟨N, fun i => (hNF i).trans hFP,
    fun i e he f hf => hFd e (hNF i he) f (hNF i hf), ?_, ?_, ?_⟩
  · intro A e he
    obtain ⟨hE, hec⟩ := (mem_filter.mp he).2
    exact (hcolors e hE).choose_spec A hec.symm
  · intro v
    have hle := card_le_card (sdiff_subset :
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N) ⊆ _)
    exact (Nat.add_le_add_left hle k).trans (hcap v)
  · rw [hU]
    intro B hB hne
    have hsub : B ⊆ T \ F.biUnion id := by
      intro v hv
      have ht := (mem_filter.mp (hB hv)).2
      have hc := hcap v
      let D := M.filter fun e => e.card = 2 ∧ v ∈ e
      have hle : (D \ F).card ≤ D.card := card_le_card sdiff_subset
      have hc' : k + D.card ≤ 12 := hc
      have ht' : k + (D \ F).card = 12 := ht
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by change k + D.card = 12; omega⟩, ?_⟩
      intro hVF
      obtain ⟨e, he, hv⟩ := mem_biUnion.mp hVF
      have heD : e ∈ D := mem_filter.mpr
        ⟨(mem_filter.mp (hFP he)).1, (mem_filter.mp (hFP he)).2, hv⟩
      have hp : D \ F ⊂ D := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun h => (mem_sdiff.mp (h.symm ▸ heD)).2 he⟩
      have hlt := card_lt_card hp
      omega
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have heq : (((pairs M) \ F).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hEP := (mem_sdiff.mp (mem_filter.mp he).1).1
      exact hFmax e hEP ((mem_filter.mp he).2.2.trans hsub)
    rw [heq, card_empty]
    exact Nat.zero_le _

private abbrev CanAbsorb (M : Space) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ 12) (cM : large M → Fin k) (N : Fin k → Space),
      Proper cM ∧
      (∀ i e, e ∈ N i → e ∈ pairs M) ∧
      (∀ i, ∀ e ∈ N i, ∀ f ∈ N i, e ≠ f → Disjoint e f) ∧
      (∀ (A : large M) e, e ∈ N (cM A) → Disjoint A.val e) ∧
      (∀ v : Point, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 12) ∧
      (∀ B : Block,
        B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 12) →
        B.Nonempty →
        ∃ x ∈ B, (((pairs M) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

theorem high_degree_of_obstruction {L M : Space} (hML : M ⊆ L)
    (c : large L → Fin 8) (hc : Proper c)
    (hbudget : ∀ v : Point, pairDegree M v + 2 * largeDegree L v ≤ 11)
    (hobs : ¬ CanAbsorb M) :
    ∃ v : Point, 5 ≤ pairDegree M v := by
  classical
  by_contra! hall
  apply hobs
  let inc (A : large M) : large L :=
    ⟨A.val, mem_filter.mpr ⟨hML (mem_filter.mp A.property).1, (mem_filter.mp A.property).2⟩⟩
  let cM (A : large M) := c (inc A)
  have hcM : Proper cM := by
    intro A B hne hmeet
    exact hc (inc A) (inc B) (fun hh => hne (Subtype.ext
      (congrArg (fun Z : large L => Z.val) hh))) hmeet
  have hb (v : Point) : pairDegree M v + 2 * largeDegree M v ≤ 11 := by
    have hle : largeDegree M v ≤ largeDegree L v :=
      card_le_card (filter_subset_filter _ hML)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hle) _).trans (hbudget v)
  have hcap (v : Point) : 8 + pairDegree M v ≤ 12 := by
    have hv := hall v
    omega
  obtain ⟨N, hNP, hd, hcN, hbound, hf⟩ := certificate_of_degree_bound cM hb hcap
  exact ⟨8, by decide, cM, N, hcM, fun i _ he => hNP i he, hd, hcN, hbound, hf⟩

private abbrev ColorBlocks {M : Space} (c : large M → Fin 8) (i : Fin 8) :=
  (large M).attach.filter fun A => c A = i

private abbrev Support {M : Space} (c : large M → Fin 8) (i : Fin 8) : Block :=
  (ColorBlocks c i).biUnion Subtype.val

private lemma support_overlap {M : Space} (c : large M → Fin 8)
    (hlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1)
    (hsmall : ∀ i, (ColorBlocks c i).card ≤ 2)
    {i j : Fin 8} (hne : i ≠ j) : (Support c i ∩ Support c j).card ≤ 4 := by
  classical
  let P := (ColorBlocks c i) ×ˢ (ColorBlocks c j)
  let edges (p : large M × large M) : Block := p.1.val ∩ p.2.val
  have hsub : Support c i ∩ Support c j ⊆ P.biUnion edges := by
    intro x hx
    obtain ⟨hi, hj⟩ := mem_inter.mp hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hi
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨hxA, hxB⟩⟩
  have hsum : ∑ p ∈ P, (edges p).card ≤ P.card := by
    calc
      _ ≤ ∑ _p ∈ P, 1 := sum_le_sum fun p hp => ?_
      _ = P.card := by simp
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    apply hlin _ (mem_filter.mp p.1.property).1 _ (mem_filter.mp p.2.property).1
    intro he
    have he' : p.1 = p.2 := Subtype.ext he
    exact hne ((mem_filter.mp hi).2.symm.trans
      ((congrArg c he').trans (mem_filter.mp hj).2))
  have hcard : P.card ≤ 4 := by
    rw [card_product]
    exact Nat.mul_le_mul (hsmall i) (hsmall j)
  exact (card_le_card hsub).trans (card_biUnion_le.trans (hsum.trans hcard))

private lemma pair_eq_of_mem {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y : Point, y ≠ x ∧ ({x, y} : Block) = e := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, by rw [pair_comm]⟩

private lemma star_removal {M : Space} (c : large M → Fin 8) (x : Point)
    (hlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1)
    (hsmall : ∀ i, (ColorBlocks c i).card ≤ 2)
    (hbudget : pairDegree M x + 2 * largeDegree M x ≤ 11) :
    ∃ N : Fin 8 → Space,
      (∀ i e, e ∈ N i → e ∈ pairs M ∧ x ∈ e ∧ Disjoint (Support c i) e) ∧
      (∀ i, (N i).card ≤ 1) ∧
      (((M.filter fun e => e.card = 2 ∧ x ∈ e) \ univ.biUnion N).card ≤ 4) := by
  classical
  let D := M.filter fun e => e.card = 2 ∧ x ∈ e
  let Valid (C : Finset (Fin 8 × Block)) : Prop :=
    (∀ p ∈ C, p.2 ∈ D ∧ Disjoint (Support c p.1) p.2) ∧
    Set.InjOn Prod.fst (C : Set (Fin 8 × Block)) ∧
    Set.InjOn Prod.snd (C : Set (Fin 8 × Block))
  let candidates := univ.filter Valid
  obtain ⟨C, hCm, hmax⟩ := exists_max_image candidates card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Valid, Set.InjOn]⟩⟩
  have hC : Valid C := (mem_filter.mp hCm).2
  let N (i : Fin 8) : Space := (C.filter fun p => p.1 = i).image Prod.snd
  have hN (i : Fin 8) (e : Block) :
      e ∈ N i ↔ (i, e) ∈ C := by
    simp only [N, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨j, b⟩, ⟨hm, rfl⟩, rfl⟩
      exact hm
    · intro hm
      exact ⟨(i, e), ⟨hm, rfl⟩, rfl⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i e he
    obtain ⟨heD, hd⟩ := hC.1 (i, e) ((hN i e).mp he)
    obtain ⟨hm, h2, hx⟩ := mem_filter.mp heD
    exact ⟨mem_filter.mpr ⟨hm, h2⟩, hx, hd⟩
  · intro i
    apply card_le_one.mpr
    intro a ha b hb
    exact congrArg Prod.snd (hC.2.1 ((hN i a).mp ha) ((hN i b).mp hb) rfl)
  have hU : univ.biUnion N = C.image Prod.snd := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and, hN, mem_image]
    constructor
    · rintro ⟨i, hm⟩
      exact ⟨(i, e), hm, rfl⟩
    · rintro ⟨⟨i, b⟩, hm, rfl⟩
      exact ⟨i, hm⟩
  change (D \ univ.biUnion N).card ≤ 4
  rw [hU]
  let U := C.image Prod.snd
  have hUD : U ⊆ D := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact (hC.1 p hp).1
  have hUcard : U.card = C.card := card_image_of_injOn hC.2.2
  let T := (univ : Block).filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ D \ U
  have hTcard : T.card = (D \ U).card := by
    refine card_bij (fun y _ => ({x, y} : Block)) ?_ ?_ ?_
    · exact fun y hy => (mem_filter.mp hy).2.2
    · intro y hy z hz he
      have hyx := (mem_filter.mp hy).2.1
      have hm : y ∈ ({x, z} : Block) := he ▸ (by simp : y ∈ ({x, y} : Block))
      simpa [hyx] using hm
    · intro e he
      obtain ⟨y, hne, heq⟩ := pair_eq_of_mem (mem_filter.mp (mem_sdiff.mp he).1).2.1
        (mem_filter.mp (mem_sdiff.mp he).1).2.2
      exact ⟨y, mem_filter.mpr ⟨mem_univ _, hne, heq.symm ▸ he⟩, heq⟩
  by_contra! hbad
  change 4 < (D \ U).card at hbad
  let G := ((large M).attach.filter fun A => x ∈ A.val).image c
  let W := (univ : Finset (Fin 8)) \ (G ∪ C.image Prod.fst)
  have hG : G.card ≤ largeDegree M x := card_image_le.trans_eq (color_bound x)
  have hcol : (C.image Prod.fst).card = C.card := card_image_of_injOn hC.2.1
  have hlarge : 2 ≤ W.card := by
    have hsum : W.card + (G ∪ C.image Prod.fst).card = 8 := by
      simpa only [card_univ, Fintype.card_fin] using
        card_sdiff_add_card_eq_card (subset_univ (G ∪ C.image Prod.fst))
    have hu := card_union_le G (C.image Prod.fst)
    have hD : (D \ U).card + C.card = pairDegree M x := by
      simpa only [hUcard] using card_sdiff_add_card_eq_card hUD
    omega
  have hblocked (i : Fin 8) (hi : i ∈ W) : T ⊆ Support c i := by
    intro y hy
    by_contra hn
    have hx : x ∉ Support c i := by
      intro hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_image.mpr
        ⟨A, mem_filter.mpr ⟨mem_attach _ _, hxA⟩, (mem_filter.mp hA).2⟩))
    let p : Fin 8 × Block := (i, {x, y})
    have hpi : p.1 ∉ C.image Prod.fst := fun h => (mem_sdiff.mp hi).2 (mem_union_right _ h)
    have he := (mem_sdiff.mp (mem_filter.mp hy).2.2)
    have hpC : p ∉ C := fun h => hpi (mem_image_of_mem _ h)
    have hpe : p.2 ∉ U := he.2
    have hd : Disjoint (Support c i) p.2 := by
      rw [disjoint_left]
      intro v hv he
      simp only [p, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hx hv
      · exact hn hv
    have hinj {α : Type} [DecidableEq α] (f : Fin 8 × Block → α) (hf : Set.InjOn f (C : Set (Fin 8 × Block)))
        (hfresh : f p ∉ C.image f) : Set.InjOn f (↑(insert p C) : Set (Fin 8 × Block)) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · rfl
      · exact (hfresh (mem_image.mpr ⟨b, hb, hab.symm⟩)).elim
      · exact (hfresh (mem_image.mpr ⟨a, ha, hab⟩)).elim
      · exact hf ha hb hab
    have hnew : Valid (insert p C) := by
      refine ⟨?_, hinj Prod.fst hC.2.1 hpi, hinj Prod.snd hC.2.2 hpe⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨he.1, hd⟩
      · exact hC.1 q hq
    have hm := hmax _ (mem_filter.mpr ⟨mem_univ _, hnew⟩)
    rw [card_insert_of_notMem hpC] at hm
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < W.card)
  have hsub : T ⊆ Support c i ∩ Support c j :=
    fun v hv => mem_inter.mpr ⟨hblocked i hi hv, hblocked j hj hv⟩
  have hle := (card_le_card hsub).trans (support_overlap c hlin hsmall hij)
  omega


private abbrev incident (M : Space) (v : Point) : Space :=
  M.filter fun e => e.card = 2 ∧ v ∈ e

private lemma residual_tight_avoids {M U : Space} {v : Point}
    (hc : pairDegree M v ≤ 4) (ht : (incident M v \ U).card = 4)
    {e : Block} (he : e ∈ pairs M) (hu : e ∈ U) : v ∉ e := by
  intro hv
  have heD : e ∈ incident M v := mem_filter.mpr
    ⟨(mem_filter.mp he).1, (mem_filter.mp he).2, hv⟩
  have hp : incident M v \ U ⊂ incident M v := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h.symm ▸ heD)).2 hu⟩
  have hlt := card_lt_card hp
  change (incident M v \ U).card < pairDegree M v at hlt
  omega

private lemma forest_of_star {E : Space} {B : Block} (x : Point)
    (h2 : ∀ e ∈ E, e.card = 2) (hstar : ∀ e ∈ E, e ⊆ B → x ∈ e)
    (hB : B.Nonempty) :
    ∃ v ∈ B, (E.filter fun e => v ∈ e ∧ e ⊆ B).card ≤ 1 := by
  classical
  by_cases h : ∃ v ∈ B, v ≠ x
  · obtain ⟨v, hv, hvx⟩ := h
    refine ⟨v, hv, card_le_one.mpr ?_⟩
    intro e he f hf
    have heq (b : Block) (hb : b ∈ E.filter fun e => v ∈ e ∧ e ⊆ B) :
        ({v, x} : Block) = b := by
      obtain ⟨hbE, hvb, hbB⟩ := mem_filter.mp hb
      apply eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hvb
        · exact hstar b hbE hbB
      · rw [card_pair hvx, h2 b hbE]
    exact (heq e he).symm.trans (heq f hf)
  · push Not at h
    obtain ⟨v, hv⟩ := hB
    have hcard : B.card ≤ 1 := card_le_one.mpr
      (fun a ha b hb => (h a ha).trans (h b hb).symm)
    have hempty : (E.filter fun e => v ∈ e ∧ e ⊆ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heE, _, heB⟩ := mem_filter.mp he
      have hle := (card_le_card heB).trans hcard
      rw [h2 e heE] at hle
      omega
    exact ⟨v, hv, by simp [hempty]⟩

set_option maxHeartbeats 1200000 in
theorem absorb_of_one_center {M : Space} (c : large M → Fin 8) (hc : Proper c)
    (hlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1)
    (hsmall : ∀ i, (ColorBlocks c i).card ≤ 2)
    (hbudget : ∀ v : Point, pairDegree M v + 2 * largeDegree M v ≤ 11)
    (x : Point) (hother : ∀ v : Point, v ≠ x → pairDegree M v ≤ 4) :
    CanAbsorb M := by
  classical
  obtain ⟨N, hN, hN1, hx4⟩ := star_removal c x hlin hsmall (hbudget x)
  let U := univ.biUnion N
  let E := pairs M \ U
  let T : Block := univ.filter fun v => v ≠ x ∧ (incident M v \ U).card = 4
  have h2E (e : Block) (he : e ∈ E) : e.card = 2 :=
    (mem_filter.mp (mem_sdiff.mp he).1).2
  obtain ⟨F, hFE, hFT, hFd, hFmax⟩ :=
    E19H3R1Analytic.exists_maximal_matching E h2E T.card T rfl
  have hcolors : ∀ e ∈ F, ∃ i : Fin 8, ∀ A : large M, c A = i → Disjoint A.val e := by
    intro e he
    apply allowed_color c (h2E e (hFE he))
    intro v hv
    obtain ⟨hvx, ht⟩ := (mem_filter.mp (hFT e he hv)).2
    have hle : (incident M v \ U).card ≤ pairDegree M v := card_le_card sdiff_subset
    have hb := hbudget v
    omega
  let P (i : Fin 8) : Space := F.filter fun e => ∃ he : e ∈ F, (hcolors e he).choose = i
  have hPF (i : Fin 8) : P i ⊆ F := fun _ he => (mem_filter.mp he).1
  let N' (i : Fin 8) : Space := N i ∪ P i
  have hU' : univ.biUnion N' = U ∪ F := by
    ext e
    simp only [mem_biUnion, mem_union, mem_univ, true_and, N', U]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr (hPF i hi)
    · rintro (⟨i, hi⟩ | he)
      · exact ⟨i, Or.inl hi⟩
      · exact ⟨(hcolors e he).choose, Or.inr (mem_filter.mpr ⟨he, he, rfl⟩)⟩
  have hcross (i : Fin 8) {a b : Block} (ha : a ∈ N i) (hb : b ∈ P i) :
      Disjoint a b := by
    rw [disjoint_left]
    intro v hva hvb
    obtain ⟨hvx, hvt⟩ := (mem_filter.mp (hFT b (hPF i hb) hvb)).2
    exact residual_tight_avoids (hother v hvx) hvt (hN i a ha).1
      (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩) hva
  have hbound (v : Point) : (incident M v \ U).card ≤ 4 := by
    by_cases hv : v = x
    · exact hv ▸ hx4
    · exact (card_le_card (sdiff_subset : incident M v \ U ⊆ incident M v)).trans (hother v hv)
  refine ⟨8, by decide, c, N', hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    rcases mem_union.mp he with he | he
    · exact (hN i e he).1
    · exact (mem_sdiff.mp (hFE (hPF i he))).1
  · intro i a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact (hab (card_le_one.mp (hN1 i) a ha b hb)).elim
    · exact hcross i ha hb
    · exact (hcross i hb ha).symm
    · exact hFd a (hPF i ha) b (hPF i hb) hab
  · intro A e he
    rcases mem_union.mp he with he | he
    · apply disjoint_left.mpr
      intro v hv hve
      have hvs : v ∈ Support c (c A) :=
        mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv⟩
      exact disjoint_left.mp (hN (c A) e he).2.2 hvs hve
    · obtain ⟨hf, hec⟩ := (mem_filter.mp he).2
      exact (hcolors e hf).choose_spec A hec.symm
  · intro v
    rw [hU']
    have hsub : incident M v \ (U ∪ F) ⊆ incident M v \ U :=
      fun e he => mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
        fun hu => (mem_sdiff.mp he).2 (mem_union_left _ hu)⟩
    have hle := (card_le_card hsub).trans (hbound v)
    exact Nat.add_le_add_left hle 8
  · rw [hU']
    intro B hBT hB
    refine forest_of_star (E := pairs M \ (U ∪ F)) (B := B) x ?_ ?_ hB
    · exact fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
    · intro e he heB
      by_contra hx
      apply hFmax e
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
          fun heu => (mem_sdiff.mp he).2 (mem_union_left _ heu)⟩
      intro v hv
      have hvx : v ≠ x := fun h => hx (h ▸ hv)
      have ht : 8 + (incident M v \ (U ∪ F)).card = 12 :=
        (mem_filter.mp (hBT (heB hv))).2
      have hle : (incident M v \ (U ∪ F)).card ≤ (incident M v \ U).card :=
        card_le_card (fun f hf => mem_sdiff.mpr ⟨(mem_sdiff.mp hf).1,
          fun hu => (mem_sdiff.mp hf).2 (mem_union_left _ hu)⟩)
      have hb := hbound v
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvx, by omega⟩, ?_⟩
      intro hvF
      obtain ⟨f, hf, hvf⟩ := mem_biUnion.mp hvF
      obtain ⟨hfP, hfu⟩ := mem_sdiff.mp (hFE hf)
      have hfd : f ∈ incident M v \ U := mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨(mem_filter.mp hfP).1, (mem_filter.mp hfP).2, hvf⟩, hfu⟩
      have hlt : (incident M v \ (U ∪ F)).card < (incident M v \ U).card := by
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact fun f hf => mem_sdiff.mpr ⟨(mem_sdiff.mp hf).1,
            fun hu => (mem_sdiff.mp hf).2 (mem_union_left _ hu)⟩
        · exact fun h => (mem_sdiff.mp (h.symm ▸ hfd)).2 (mem_union_right _ hf)
      omega

theorem two_high_degrees_of_obstruction {L M : Space} (hML : M ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c : large L → Fin 8) (hc : Proper c)
    (hsmall : ∀ i, (ColorBlocks c i).card ≤ 2)
    (hbudget : ∀ v : Point, pairDegree M v + 2 * largeDegree L v ≤ 11)
    (hobs : ¬ CanAbsorb M) :
    ∃ x y : Point, x ≠ y ∧ 5 ≤ pairDegree M x ∧ 5 ≤ pairDegree M y := by
  classical
  obtain ⟨x, hx⟩ := high_degree_of_obstruction hML c hc hbudget hobs
  by_contra! h
  apply hobs
  let inc (A : large M) : large L :=
    ⟨A.val, mem_filter.mpr ⟨hML (mem_filter.mp A.property).1, (mem_filter.mp A.property).2⟩⟩
  let cM (A : large M) := c (inc A)
  have hinj : Function.Injective inc := fun A B he => Subtype.ext
    (congrArg (fun Z : large L => Z.val) he)
  have hcM : Proper cM :=
    fun A B hne hmeet => hc (inc A) (inc B) (fun he => hne (hinj he)) hmeet
  have hsmallM (i : Fin 8) : (ColorBlocks cM i).card ≤ 2 := by
    have hsub : (ColorBlocks cM i).image inc ⊆ ColorBlocks c i := by
      intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      exact mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hB).2⟩
    rw [← card_image_of_injOn hinj.injOn]
    exact (card_le_card hsub).trans (hsmall i)
  have hb (v : Point) : pairDegree M v + 2 * largeDegree M v ≤ 11 := by
    have hle : largeDegree M v ≤ largeDegree L v :=
      card_le_card (filter_subset_filter _ hML)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hle) _).trans (hbudget v)
  refine absorb_of_one_center cM hcM
    (fun a ha b hb' => hlin a (hML ha) b (hML hb')) hsmallM hb x ?_
  intro v hv
  have hv' := h x v hv.symm hx
  omega

private abbrev quadDegree (L : Space) (v : Point) : ℕ :=
  (L.filter fun b => b.card = 4 ∧ v ∈ b).card

theorem exact_vertex_budget (L : Space)
    (hs : ∀ b ∈ L, 2 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 4) (v : Point) :
    pairDegree L v + 2 * largeDegree L v + quadDegree L v = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hs hlin hcov v
  let S := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
  have hf : S.filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
    ext b
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hb, _, hv⟩, h4⟩
      exact ⟨hb, h4, hv⟩
    · rintro ⟨hb, h4, hv⟩
      exact ⟨⟨hb, by omega, hv⟩, h4⟩
  have hw : ∑ b ∈ S, (b.card - 1) = 2 * S.card + quadDegree L v := by
    calc
      _ = ∑ b ∈ S, (2 + if b.card = 4 then 1 else 0) := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨hbL, hb3, _⟩ := mem_filter.mp hb
        have hb4 := hmax b hbL
        interval_cases b.card <;> decide
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, hf, mul_comm]
        rfl
  change pairDegree L v + ∑ b ∈ S, (b.card - 1) = 11 at h
  rw [hw] at h
  change pairDegree L v + 2 * S.card + quadDegree L v = 11
  omega

private structure QuadFrame (L : Space) : Prop where
  minSize : ∀ b ∈ L, 2 ≤ b.card
  linear : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cover : ∀ x y : Point, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e
  maxSize : ∀ b ∈ L, b.card ≤ 4
  hasQuad : ∃ b ∈ L, b.card = 4
  enoughBlocks : 36 ≤ L.card
  enoughLarge : 9 ≤ (large L).card
  fullSupport : ((large L).biUnion id).card = 12
  budget : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30
  paint : ∃ c : large L → Fin 8, Proper c ∧
    ∀ i, ((large L).attach.filter fun A => c A = i).card ≤ 2
  vertexBudget : ∀ v, pairDegree L v + 2 * largeDegree L v + quadDegree L v = 11
  noThree : ¬ ∃ c : large L → Fin 3, Proper c

private structure QuadCore (L M : Space) : Prop where
  subset : M ⊆ L
  enoughBlocks : 19 ≤ M.card
  conflict : ∀ b ∈ M, 12 ≤ ((M.erase b).filter fun a => (b ∩ a).Nonempty).card
  vertexBudget : ∀ v, pairDegree M v + 2 * largeDegree L v + quadDegree L v ≤ 11
  endpoints : ∀ x y : Point, x ≠ y → ({x, y} : Block) ∈ M →
    14 ≤ pairDegree M x + pairDegree M y + largeDegree L x + largeDegree L y ∧
    6 + quadDegree L x + quadDegree L y ≤ pairDegree M x + pairDegree M y
  twoHigh : ∃ x y : Point, x ≠ y ∧ 5 ≤ pairDegree M x ∧ 5 ≤ pairDegree M y
  upper : ∀ v, pairDegree M v ≤ 9
  noAbsorption : ¬ CanAbsorb M

theorem QuadCore.noColorWithinBudget {L M : Space} (hM : QuadCore L M)
    {k : ℕ} (hk : k ≤ 12) (hcap : ∀ v, k + pairDegree M v ≤ 12) :
    ¬ ∃ c : large M → Fin k, Proper c := by
  rintro ⟨c, hc⟩
  have hbudget (v : Point) : pairDegree M v + 2 * largeDegree M v ≤ 11 := by
    have hl : largeDegree M v ≤ largeDegree L v :=
      card_le_card (filter_subset_filter _ hM.subset)
    have h := hM.vertexBudget v
    omega
  obtain ⟨N, hNP, hd, hcN, hbound, hf⟩ := certificate_of_degree_bound c hbudget hcap
  exact hM.noAbsorption ⟨k, hk, c, N, hc, fun i _ he => hNP i he, hd, hcN, hbound, hf⟩

theorem unique_large_of_high {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    (x : Point) (hx : 8 ≤ pairDegree M x) :
    ∃ b ∈ large L, x ∈ b ∧
      (∀ a ∈ large L, x ∈ a → a = b) ∧
      pairDegree L x + b.card = 12 := by
  have hle : pairDegree M x ≤ pairDegree L x := card_le_card (filter_subset_filter _ hM.subset)
  obtain ⟨hd, hbc⟩ := E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L
    hL.minSize hL.linear hL.cover hL.fullSupport x (show 8 ≤ pairDegree L x from hx.trans hle)
  obtain ⟨b, hb, hxB⟩ := E19H3R1Analytic.mem_support_of_full_support_12 L hL.fullSupport x
  refine ⟨b, hb, hxB, ?_, by simpa only [Nat.add_comm] using hbc b hb hxB⟩
  intro a ha hxa
  apply card_le_one.mp (Nat.le_of_eq hd)
  · exact mem_filter.mpr ⟨ha, hxa⟩
  · exact mem_filter.mpr ⟨hb, hxB⟩

end E19QuadTight

/- Absorb pairs into an eight-color palette by maximizing coverage of degree-five points. -/

namespace E19QuadDegreeFive

open Finset E19QuadTight
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 8
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) := M.filter fun e => e.card = 2
private abbrev Triples (M : S) := M.filter fun e => 3 ≤ e.card
private abbrev PairDegree (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev Paint (M : S) (k : ℕ) := ↑(Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) :=
  ∀ a b, a ≠ b → (a.1 ∩ b.1).Nonempty → c a ≠ c b
private abbrev Linear (E : S) := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a ∩ b).card ≤ 1
private structure Core (L M : S) : Prop where
  frame : QuadFrame L
  core : QuadCore L M
  subset : M ⊆ L
  linear : Linear L

private abbrev pd (M : S) := PairDegree (Pairs M)
private abbrev td (M : S) := PairDegree (Triples M)

private def Valid {M : S} (c : Paint M 8) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 8) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 8) (A : Assign) (x : V) := tc c x ∪ pc A x

private lemma mem_tc {M : S} {c : Paint M 8} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 8} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

private lemma valid_sub {M : S} {c : Paint M 8} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

private lemma used_sub {M : S} {c : Paint M 8} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma fresh_erase {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro hi
  obtain ⟨q,hq,he⟩ := mem_image.mp hi
  exact (hA.2 q (mem_erase.mp hq).2 p hp (mem_erase.mp hq).1).1 he

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

/-- The first absorbed pair gains two points. The second gains one. -/
private def value (n : ℕ) := if n = 0 then 0 else if n = 1 then 2 else 3
private def weight (M : S) (A : Assign) (x : V) := if pd M x = 5 then value (ac A x) else 0
private def score (M : S) (A : Assign) := ∑ x : V, weight M A x

private lemma value_mono : Monotone value := by
  intro i j hij
  unfold value
  split_ifs <;> omega

private lemma best {M : S} (c : Paint M 8) :
    ∃ A, Valid c A ∧ (∀ D, Valid c D → score M D ≤ score M A) ∧
      (∀ D, Valid c D → score M D = score M A → D.card ≤ A.card) := by
  classical
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Valid c)
  have hm (A : Assign) : A ∈ cand ↔ Valid c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1 p hp).1, mem_univ _⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand (score M) ⟨∅, (hm _).mpr (by simp [Valid])⟩
  let wins := cand.filter fun A => score M A = score M D
  obtain ⟨A, hA, hcard⟩ := exists_max_image wins card ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma no_add {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    (hmax : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    (used c A x ∪ used c A y) = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hi
  let p : Entry := ({x,y},i)
  have hp : p ∉ A := fun h => hf (mem_image.mpr ⟨p, h, rfl⟩)
  have hv : Valid c (insert p A) := valid_ins hA he hf (by
    intro z hz hj
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact hi (mem_union_left _ hj)
    · exact hi (mem_union_right _ hj))
  have hle : score M A ≤ score M (insert p A) := by
    apply sum_le_sum
    intro z _
    unfold weight
    split_ifs
    · apply value_mono
      rw [insert_card_inc hp]
      omega
    · rfl
  have hn := hcard _ hv (le_antisymm (hmax _ hv) hle)
  rw [card_insert_of_notMem hp] at hn
  omega

private lemma no_add_gt {M : S} {c : Paint M 8} {A : Assign}
    (hfull : ∀ x y : V, ({x,y} : B) ∈ Pairs M → ({x,y} : B) ∉ A.image Prod.fst →
      used c A x ∪ used c A y = univ)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    8 ≤ (used c A x).card + (used c A y).card := by
  have := card_union_le (used c A x) (used c A y)
  rw [hfull x y he hf, card_univ, Fintype.card_fin] at this
  exact this


private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = PairDegree E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simp at this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2

private lemma d_bound {L M : S} (hC : Core L M) (x : V) : pd M x + 2 * td M x ≤ 11 := by
  have h := hC.core.vertexBudget x
  have hl : td M x ≤ largeDegree L x := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ hC.subset)
  have he : pd M x = pairDegree M x := by simp only [pd, PairDegree, Pairs, filter_filter]
  omega

private lemma swap_counts {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({y,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    D.card = A.card ∧ ac D x = ac A x + 1 ∧ ac D z + 1 = ac A z ∧
      ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
  let p : Entry := ({y,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image.mpr ⟨q, mem_of_mem_erase h, rfl⟩)
  change (insert q (A.erase p)).card = _ ∧ _ ∧ _ ∧ _
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], ?_, ?_, ?_⟩
  · have h := erase_card_inc hp x
    rw [insert_card_inc hq]
    simp [hxy, hxz] at h
    simpa [q, hxy, h]
  · have h := erase_card_inc hp z
    rw [insert_card_inc hq]
    simpa [p, q, hxz.symm, hyz.symm] using h
  · intro w hwx hwz
    rw [insert_card_inc hq]
    simpa [p, q, hwx, hwz] using erase_card_inc hp w

private lemma score_swap {M : S} {A D : Assign} {x z : V} (hxz : x ≠ z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) :
    score M D + weight M A x + weight M A z =
      score M A + weight M D x + weight M D z := by
  let R := ((univ : B).erase x).erase z
  have hz : z ∈ (univ : B).erase x := mem_erase.mpr ⟨hxz.symm, mem_univ _⟩
  have split (C : Assign) : (∑ v ∈ R, weight M C v) + weight M C z + weight M C x = score M C := by
    unfold score
    rw [show (∑ v ∈ R, weight M C v) + weight M C z = ∑ v ∈ (univ : B).erase x, weight M C v
      from sum_erase_add _ _ hz, sum_erase_add _ _ (mem_univ x)]
  have he : ∑ v ∈ R, weight M D v = ∑ v ∈ R, weight M A v := by
    apply sum_congr rfl
    intro w hw
    simp [weight, hs w (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have h₁ := split A
  have h₂ := split D
  omega

private lemma swap_valid {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {x y z : V} {i : I} (hp : (({y,z} : B),i) ∈ A) (hn : i ∉ used c A x)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    Valid c (insert (({x,y} : B),i) (A.erase (({y,z} : B),i))) := by
  refine valid_ins (valid_sub hA (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) ?_
  intro w hw
  rcases (show w = x ∨ w = y by simpa using hw) with hwx | hwy
  · subst w
    exact fun h => hn (used_sub (erase_subset (({y,z} : B),i) A) x h)
  · subst w
    exact erase_free hA hp (by simp)


private lemma unused_pair {A : Assign} {x : V} (hx : ac A x = 0) {e : B} (he : x ∈ e) :
    e ∉ A.image Prod.fst := by
  rintro hh
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
  exact (Nat.ne_of_gt (card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, he⟩⟩)) hx

private lemma single_eq {A : Assign} {z : V} (hz : ac A z = 1)
    {p q : Entry} (hp : p ∈ A) (hq : q ∈ A) (hzp : z ∈ p.1) (hzq : z ∈ q.1) : p = q := by
  obtain ⟨s, hs⟩ := card_eq_one.mp hz
  have eq (r : Entry) (hr : r ∈ A) (hzr : z ∈ r.1) : r = s :=
    mem_singleton.mp (hs ▸ (mem_filter.mpr ⟨hr,hzr⟩ : r ∈ ai A z))
  exact (eq p hp hzp).trans (eq q hq hzq).symm

private lemma high_single_of_miss {M : S} {A D : Assign} {x z : V}
    (hxz : x ≠ z) (hdx : pd M x = 5) (hx : ac A x = 0)
    (hxd : ac D x = ac A x + 1) (hzd : ac D z + 1 = ac A z)
    (hs : ∀ w, w ≠ x → w ≠ z → ac D w = ac A w) (hle : score M D ≤ score M A) :
    pd M z = 5 ∧ ac A z = 1 ∧ score M D = score M A := by
  have hh := score_swap (M := M) hxz hs
  unfold weight at hh
  rw [if_pos hdx, if_pos hdx, hx, hxd, hx] at hh
  simp only [value, Nat.reduceEqDiff, if_false, if_true, Nat.zero_add] at hh
  by_cases hd : pd M z = 5
  · rw [if_pos hd, if_pos hd] at hh
    split_ifs at hh <;> omega
  · simp [hd] at hh
    omega

private lemma sum_group_colors {α : Type*} (K : Finset α) (F : Finset I)
    (g : α → I) (w : α → ℕ) :
    ∑ i ∈ F, ∑ a ∈ K.filter (fun a => g a = i), w a =
      ∑ a ∈ K.filter (fun a => g a ∈ F), w a := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp only [eq_comm (a := g a)]
  rw [sum_ite_eq']

/-- Two triples per color can account for at most two neighbors plus their internal pairs. -/
private lemma sum_choose_two_inter_le {H : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).card ≤ 1)
    (U : Finset (Fin 12)) :
    ∑ b ∈ H, (b ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  have hdisj : Set.PairwiseDisjoint (H : Set (Finset (Fin 12)))
      (fun b => (b ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpa hpb
    have hpa' := Finset.mem_powersetCard.mp hpa
    have hpb' := Finset.mem_powersetCard.mp hpb
    have hsub : p ⊆ a ∩ b := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hpa'.1 hx)).1, (Finset.mem_inter.mp (hpb'.1 hx)).1⟩
    have h2 : 2 ≤ (a ∩ b).card := hpa'.2 ▸ Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hsubU : H.biUnion (fun b => (b ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    have hpb' := Finset.mem_powersetCard.mp hpb
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => (Finset.mem_inter.mp (hpb'.1 hx)).2, hpb'.2⟩
  calc ∑ b ∈ H, (b ∩ U).card.choose 2
      = ∑ b ∈ H, ((b ∩ U).powersetCard 2).card := by
        refine Finset.sum_congr rfl fun b _ => (Finset.card_powersetCard 2 (b ∩ U)).symm
    _ = (H.biUnion fun b => (b ∩ U).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := Finset.card_le_card hsubU
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U

private lemma color_count {L M : S} {A : Assign} {c : Paint M 8} (hC : Core L M)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    (Y : B) (hY : Y.card = 5) (F : Finset I) (hF : 5 ≤ F.card)
    (hcover : ∀ y ∈ Y, ∀ i ∈ F, i ∈ used c A y) :
    5 ≤ ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card := by
  let T := (Triples M).attach
  let f (a : ↑(Triples M)) := (a.1 ∩ Y).card.choose 2
  let w (p : Entry) := (p.1 ∩ Y).card
  have hc (i : I) (hi : i ∈ F) : 5 ≤
      2 + (∑ a ∈ T.filter (fun a => c a = i), f a) +
        ∑ p ∈ A.filter (fun p => p.2 = i), w p := by
    have hy : Y ⊆ ((T.filter fun a => c a = i).biUnion fun a => a.1 ∩ Y) ∪
        ((A.filter fun p => p.2 = i).biUnion fun p => p.1 ∩ Y) := by
      intro y hy
      rcases mem_union.mp (hcover y hy i hi) with h | h
      · obtain ⟨a, ha, hci⟩ := mem_tc.mp h
        exact mem_union_left _ (mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨mem_attach _ _, hci⟩, mem_inter.mpr ⟨ha, hy⟩⟩)
      · obtain ⟨p, hp, hyp, hci⟩ := mem_pc.mp h
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨p, mem_filter.mpr ⟨hp, hci⟩, mem_inter.mpr ⟨hyp, hy⟩⟩)
    have hbound :=
      (card_le_card hy).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_biUnion_le) (card_biUnion_le)))
    rw [hY] at hbound
    have ht : ∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card ≤
        2 + ∑ a ∈ T.filter (fun a => c a = i), f a := by
      calc
        _ ≤ ∑ a ∈ T.filter (fun a => c a = i), (1 + f a) := by
          apply sum_le_sum
          intro a ha
          have h := card_le_card (inter_subset_right : a.1 ∩ Y ⊆ Y)
          rw [hY] at h
          unfold f
          interval_cases (a.1 ∩ Y).card <;> decide
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          exact Nat.add_le_add_right (hpaired i) _
    change 5 ≤ (∑ a ∈ T.filter (fun a => c a = i), (a.1 ∩ Y).card) +
      ∑ p ∈ A.filter (fun p => p.2 = i), w p at hbound
    omega
  have sum := sum_le_sum hc
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, sum_group_colors, sum_group_colors] at sum
  have hlin : Linear (Triples M) := fun a ha b hb hn =>
    hC.linear a (hC.subset (mem_filter.mp ha).1) b (hC.subset (mem_filter.mp hb).1) hn
  have hmass := sum_choose_two_inter_le hlin Y
  rw [hY] at hmass
  have hmass' : ∑ a ∈ T.filter (fun a => c a ∈ F), f a ≤ 10 := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun a => c a ∈ F) T) (fun a _ _ => Nat.zero_le (f a))
    have heq : ∑ a ∈ T, f a = ∑ a ∈ Triples M, (a ∩ Y).card.choose 2 := by
      unfold T f
      exact sum_attach (Triples M) (fun a : B => (a ∩ Y).card.choose 2)
    exact hsub.trans (heq.symm ▸ hmass)
  change 5 ≤ ∑ p ∈ A.filter (fun p => p.2 ∈ F), w p
  omega

private lemma sum_inter_incidences {α : Type*} (P : Finset α) (Y : B) (f : α → B) :
    ∑ p ∈ P, (f p ∩ Y).card = ∑ y ∈ Y, (P.filter fun p => y ∈ f p).card := by
  simp only [card_filter]
  have heq (p : α) : (f p ∩ Y).card = ∑ y ∈ Y, if y ∈ f p then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext y; simp [and_comm]
  simp only [heq, sum_comm (s := P) (t := Y)]

private lemma cross_count {M : S} (Y Z : B) :
    ∑ z ∈ Z, ((nb (Pairs M) z) ∩ Y).card =
      ∑ y ∈ Y, ((nb (Pairs M) y) ∩ Z).card := by
  rw [sum_inter_incidences]
  apply sum_congr rfl
  intro y _
  congr 1
  ext z
  simp [mem_nb, pair_comm y z, and_comm]

/-- An uncovered degree-five point would force five distinct singly covered points outside its neighborhood. Their cross pairs exceed the local degree budget. -/
private lemma all_hit {L M : S} (hC : Core L M) (_hd : ∀ x, pd M x ≤ 5)
    {c : Paint M 8} (hc : Proper c)
    (hpaired : ∀ i, ((Triples M).attach.filter fun a => c a = i).card ≤ 2)
    {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (x : V) (hdx : pd M x = 5) : 0 < ac A x := by
  by_contra! hm0
  have h0 : ac A x = 0 := by omega
  have ht := d_bound hC x
  have hu : (used c A x).card ≤ 3 := by rw [used_card hc hA, h0]; omega
  let Y := nb (Pairs M) x
  let F := (univ : Finset I) \ used c A x
  have hY : Y.card = 5 := (nb_card (fun _ => pair2) x).trans hdx
  have hF : 5 ≤ F.card := by
    rw [show F.card = 8 - (used c A x).card by
      simp [F, card_sdiff_of_subset (subset_univ _)]]
    omega
  have hFx (i : I) (hi : i ∈ F) : i ∉ used c A x := (mem_sdiff.mp hi).2
  have hcover (y : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F) : i ∈ used c A y := by
    have h := no_add hA hm hcard (mem_nb.mp hy) (unused_pair h0 (by simp))
    have hh : i ∈ used c A x ∪ used c A y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hh).resolve_left (hFx i hi)
  let P := A.filter fun p => p.2 ∈ F ∧ (p.1 ∩ Y).Nonempty
  have hstep (y z : V) (hy : y ∈ Y) (i : I) (hi : i ∈ F)
      (hp : (({y,z} : B),i) ∈ A) :
      z ≠ x ∧ z ∉ Y ∧ pd M z = 5 ∧ ac A z = 1 ∧
        ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧ ac D z = 0 ∧
          ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    have hxy := mem_pair_ne (mem_nb.mp hy)
    have hyz := mem_pair_ne (hA.1 _ hp).1
    have hxz : x ≠ z := by
      intro eq
      exact unused_pair h0 (show x ∈ ({y,z} : B) by simp [eq]) (mem_image.mpr ⟨_,hp,rfl⟩)
    have hxyp : ({x,y} : B) ∈ Pairs M := mem_nb.mp hy
    have hf := unused_pair (e := {x,y}) h0 (by simp)
    let D := insert (({x,y} : B),i) (A.erase (({y,z} : B),i))
    have hD : Valid c D := swap_valid hA hp (hFx i hi) hxyp hf
    obtain ⟨hDcard, hDx, hDz, hrest⟩ := swap_counts hxy hxz hyz hp hf
    obtain ⟨hz5, hz1, hscore⟩ := high_single_of_miss hxz hdx h0 hDx hDz hrest (hm D hD)
    have hnot : z ∉ Y := by
      intro hz
      have hn := no_add_gt (fun _ _ => no_add hA hm hcard) (mem_nb.mp hz) (unused_pair h0 (by simp))
      rw [used_card hc hA z, hz1] at hn
      have := d_bound hC z
      omega
    exact ⟨hxz.symm, hnot, hz5, hz1, D, hD, hscore, hDcard, by change ac D z + 1 = ac A z at hDz; omega, hrest⟩
  have hre (p : Entry) (hp : p ∈ P) : ∃ y ∈ Y, ∃ z ∉ Y, z ≠ x ∧
      p.1 = {y,z} ∧ pd M z = 5 ∧ ac A z = 1 := by
    obtain ⟨ha, hi, y, hy⟩ := mem_filter.mp hp
    obtain ⟨hye, hyY⟩ := mem_inter.mp hy
    obtain ⟨z, _, he⟩ := ends (pair2 (hA.1 p ha).1) hye
    have hp' : (({y,z} : B),p.2) ∈ A := by simpa [← he] using ha
    have ⟨hzx,hzY,hz5,hz1,_⟩ := hstep y z hyY p.2 hi hp'
    exact ⟨y, hyY, z, hzY, hzx, he, hz5, hz1⟩
  let Z := P.biUnion fun p => p.1 \ Y
  have hZ (z : V) (hz : z ∈ Z) : z ≠ x ∧ z ∉ Y ∧ pd M z = 5 ∧ ac A z = 1 ∧
      ∃ D, Valid c D ∧ score M D = score M A ∧ D.card = A.card ∧ ac D z = 0 ∧
        ∀ w, w ≠ x → w ≠ z → ac D w = ac A w := by
    obtain ⟨p,hp,hzp⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,w,hw,_,hep,_,_⟩ := hre p hp
    have heq : z = w := by
      have h := (mem_sdiff.mp hzp).1
      rw [hep] at h
      exact (show z = y ∨ z = w by simpa using h).resolve_left
        (fun eq => (mem_sdiff.mp hzp).2 (eq ▸ hy))
    subst w
    obtain ⟨ha,hi,_⟩ := mem_filter.mp hp
    exact hstep y z hy p.2 hi (by simpa [← hep] using ha)
  have hr (p : Entry) (hp : p ∈ P) : (p.1 ∩ Y).card = 1 ∧ (p.1 \ Y).card = 1 := by
    obtain ⟨y,hy,z,hz,_,he,_,_⟩ := hre p hp
    have he1 : p.1 ∩ Y = {y} := by ext v; simp [he, hy, hz]
    have he2 : p.1 \ Y = {z} := by
      ext v
      simp only [he, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | h, hn⟩
        · exact (hn hy).elim
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, hz⟩
    simp [he1,he2]
  have hZcard : Z.card = P.card := by
    dsimp only [Z]
    rw [card_biUnion]
    · rw [sum_congr rfl (fun p hp => (hr p hp).2)]
      simp
    · intro p hp q hq hn
      rw [Function.onFun, disjoint_left]
      intro z hzp hzq
      have hz := (hZ z (mem_biUnion.mpr ⟨p,hp,hzp⟩)).2.2.2.1
      exact hn (single_eq hz (mem_filter.mp hp).1 (mem_filter.mp hq).1
        (mem_sdiff.mp hzp).1 (mem_sdiff.mp hzq).1)
  have hsumP : ∑ p ∈ A.filter (fun p => p.2 ∈ F), (p.1 ∩ Y).card = P.card := by
    calc
      _ = ∑ p ∈ A.filter (fun p => p.2 ∈ F), (if (p.1 ∩ Y).Nonempty then (p.1 ∩ Y).card else 0) := by
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ = ∑ p ∈ P, (p.1 ∩ Y).card := by rw [← sum_filter, filter_filter]
      _ = P.card := by
        rw [sum_congr rfl (fun p hp => (hr p hp).1)]
        simp
  have hm5 := color_count hC hpaired Y hY F hF hcover
  rw [hsumP] at hm5
  have hZno (z w : V) (hz : z ∈ Z) (hw : w ∈ Z) :
      w ∉ nb (Pairs M) z := by
    intro hzw
    have hne := mem_pair_ne (mem_nb.mp hzw)
    obtain ⟨hzx,_,hz5,_,D,hD,hscore,hDcard,hz0,hrest⟩ := hZ z hz
    obtain ⟨hwx,_,hw5,hw1,_⟩ := hZ w hw
    have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
    have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
      hDcard.symm ▸ hcard E hE (hs.trans hscore)
    have h := no_add_gt (fun _ _ => no_add hD hm' hc') (mem_nb.mp hzw) (unused_pair hz0 (by simp))
    rw [used_card hc hD z, used_card hc hD w, hz0, hrest w hwx hne.symm, hw1] at h
    have := d_bound hC z
    have := d_bound hC w
    omega
  have hZout : Disjoint Y Z := disjoint_left.mpr fun z hy hz => (hZ z hz).2.1 hy
  have hxout : x ∉ Y ∪ Z := by
    intro h
    rcases mem_union.mp h with h | h
    · exact not_self_nb x h
    · exact (hZ x h).1 rfl
  have hsumZ : 4 * P.card ≤ ∑ z ∈ Z, ((nb (Pairs M) z) ∩ Y).card := by
    rw [← hZcard, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    have hW : (insert x (Y ∪ Z)).card = 1 + (5 + P.card) := by
      rw [card_insert_of_notMem hxout, card_union_of_disjoint hZout, hY, hZcard]
      omega
    have hcomp : ((univ : B) \ insert x (Y ∪ Z)).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
      omega
    let R := nb (Pairs M) z
    have hR : R.card = 5 := (nb_card (fun _ => pair2) z).trans (hZ z hz).2.2.1
    have hsub : R \ Y ⊆ (univ : B) \ insert x (Y ∪ Z) := by
      intro w hw
      obtain ⟨hwR,hwY⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro h
      rcases mem_insert.mp h with rfl | h
      · have hzx := mem_nb.mp hwR
        rw [pair_comm] at hzx
        exact (hZ z hz).2.1 (mem_nb.mpr hzx)
      · exact (mem_union.mp h).elim hwY (fun hwZ => hZno z w hz hwZ hwR)
    have hl := (card_le_card hsub).trans hcomp
    have hh := card_sdiff_add_card_inter R Y
    change 4 ≤ (R ∩ Y).card
    omega
  have hsumYZ := cross_count (M := M) Y Z
  have hyb (y : V) (hy : y ∈ Y) :
      1 + ((nb (Pairs M) y) ∩ Z).card + 2 * td M y ≤ 11 := by
    let R := nb (Pairs M) y
    have hs : insert x (R ∩ Z) ⊆ R := by
      refine insert_subset_iff.mpr ⟨mem_nb.mpr ?_, inter_subset_left⟩
      rw [pair_comm]; exact mem_nb.mp hy
    have h := card_le_card hs
    rw [card_insert_of_notMem (fun hx => hxout (mem_union_right _ (mem_inter.mp hx).2)),
      nb_card (fun _ => pair2)] at h
    have := d_bound hC y
    change _ ≤ pd M y at h
    change 1 + (R ∩ Z).card + 2 * td M y ≤ 11
    omega
  have hu' (y : V) (hy : y ∈ Y) :
      5 ≤ td M y + ((A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1).card := by
    let Ay := (A.filter fun p => p.2 ∈ F).filter fun p => y ∈ p.1
    have hs : F ⊆ tc c y ∪ Ay.image Prod.snd := by
      intro i hi
      rcases mem_union.mp (hcover y hy i hi) with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨p,hp,hyp,hpi⟩ := mem_pc.mp hp
        exact mem_union_right _ (mem_image.mpr ⟨p,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpi.symm ▸ hi⟩, hyp⟩, hpi⟩)
    have ht : (tc c y).card ≤ td M y := by
      have := card_image_le (s := ti (M := M) y) (f := c)
      rwa [ti_card] at this
    exact hF.trans ((card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht card_image_le)))
  have hub := sum_le_sum hu'
  rw [sum_add_distrib, sum_const, smul_eq_mul, hY,
    ← sum_inter_incidences (A.filter fun p => p.2 ∈ F) Y Prod.fst, hsumP] at hub
  have hbb := sum_le_sum hyb
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← mul_sum, smul_eq_mul, smul_eq_mul, hY] at hbb
  omega


private lemma used_insert {M : S} {c : Paint M 8} {A : Assign} (p : Entry) (x : V) :
    used c (insert p A) x =
      if x ∈ p.1 then insert p.2 (used c A x) else used c A x := by
  ext i
  by_cases h : x ∈ p.1
  · rw [if_pos h, mem_insert]
    constructor
    · intro hi
      rcases mem_union.mp hi with ht | hp
      · exact Or.inr (mem_union_left _ ht)
      · obtain ⟨q,hq,hx,he⟩ := mem_pc.mp hp
        rcases mem_insert.mp hq with rfl | hq
        · exact Or.inl he.symm
        · exact Or.inr (mem_union_right _ (mem_pc.mpr ⟨q,hq,hx,he⟩))
    · rintro (rfl | hi)
      · exact mem_union_right _ (mem_pc.mpr ⟨p,mem_insert_self _ _,h,rfl⟩)
      · exact used_sub (subset_insert _ _) x hi
  · rw [if_neg h]
    constructor
    · intro hi
      rcases mem_union.mp hi with ht | hp
      · exact mem_union_left _ ht
      · obtain ⟨q,hq,hx,he⟩ := mem_pc.mp hp
        rcases mem_insert.mp hq with rfl | hq
        · exact (h hx).elim
        · exact mem_union_right _ (mem_pc.mpr ⟨q,hq,hx,he⟩)
    · intro hi
      exact used_sub (subset_insert _ _) x hi

private lemma complement_of_union {U W : Finset I} (hU : U.card ≤ 4) (hW : W.card ≤ 4)
    (hu : U ∪ W = univ) : W = univ \ U := by
  have hsum := card_union_add_card_inter U W
  rw [hu, card_univ, Fintype.card_fin] at hsum
  have hi : U ∩ W = ∅ := card_eq_zero.mp (by omega)
  ext i
  rw [mem_sdiff]
  constructor
  · intro hw
    refine ⟨mem_univ _, fun hu => ?_⟩
    have hm := mem_inter.mpr ⟨hu,hw⟩
    rw [hi] at hm
    exact notMem_empty _ hm
  · rintro ⟨_,hn⟩
    have hm : i ∈ U ∪ W := by rw [hu]; exact mem_univ _
    exact (mem_union.mp hm).resolve_left hn

private lemma complement_twice (U : Finset I) : univ \ (univ \ U) = U := by
  ext i; simp

private lemma erase_insert_recolor {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {j : I} (hj : ∀ x ∈ p.1, j ∉ used c A x) :
    let D := insert (p.1,j) (A.erase p)
    Valid c D ∧ D.card = A.card ∧ ∀ x, ac D x = ac A x := by
  let q : Entry := (p.1,j)
  let C := A.erase p
  have hf := fresh_erase hA hp
  have hq : q ∉ C := fun h => hf (mem_image.mpr ⟨q,h,rfl⟩)
  refine ⟨valid_ins (valid_sub hA (erase_subset _ _)) (hA.1 p hp).1 hf (fun x hx hi =>
    hj x hx (used_sub (erase_subset _ _) x hi)), ?_, ?_⟩
  · change (insert q C).card = _
    rw [card_insert_of_notMem hq, card_erase_add_one hp]
  · intro x
    change ac (insert q C) x = _
    rw [insert_card_inc hq]
    exact erase_card_inc hp x

/-- The absorbed pair at a hard endpoint cannot be recolored. Exchanging it along the hard edge forces its other endpoint to have exactly two absorbed pairs. -/
private lemma force_mate {L M : S} (hC : Core L M)
    {c : Paint M 8} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (hy5 : pd M y = 5) (hy1 : ac A y = 1)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst)
    (hcompl : used c A y = univ \ used c A x) (hx4 : (used c A x).card = 4)
    {w : V} {i : I} (hp : (({x,w} : B),i) ∈ A) :
    pd M w = 5 ∧ td M w = 3 ∧ ac A w = 2 ∧
      univ \ used c A x ⊆ used c A w := by
  have hi (z : V) (hz : z ∈ ({x,w} : B)) : i ∈ used c A z :=
    mem_union_right _ (mem_pc.mpr ⟨_,hp,hz,rfl⟩)
  have hyw : y ≠ w := by
    intro h
    exact hf (mem_image.mpr ⟨_,hp,by rw [h]⟩)
  have hxy := mem_pair_ne he
  have hxw := mem_pair_ne (hA.1 _ hp).1
  have hsub : univ \ used c A x ⊆ used c A w := by
    intro j hj
    by_contra hjw
    have hjx := (mem_sdiff.mp hj).2
    have hji : j ≠ i := fun eq => hjx (eq.symm ▸ hi x (by simp))
    let p : Entry := ({x,w},i)
    let D := insert (p.1,j) (A.erase p)
    have hfree (z : V) (hz : z ∈ p.1) : j ∉ used c A z := by
      rcases (show z = x ∨ z = w by simpa [p] using hz) with rfl | rfl
      · exact hjx
      · exact hjw
    obtain ⟨hD,hDc,hcounts⟩ := erase_insert_recolor hA hp hfree
    have hscore : score M D = score M A := by
      unfold score
      exact sum_congr rfl (fun z _ => by
        have hz : ac D z = ac A z := hcounts z
        simp [weight, hz])
    have hm' (E : Assign) (hE : Valid c E) : score M E ≤ score M D := hscore.symm ▸ hm E hE
    have hc' (E : Assign) (hE : Valid c E) (hs : score M E = score M D) : E.card ≤ D.card :=
      hDc.symm ▸ hcard E hE (hs.trans hscore)
    have hf' : ({x,y} : B) ∉ D.image Prod.fst := by
      rintro hh
      obtain ⟨q,hq,heq⟩ := mem_image.mp hh
      rcases mem_insert.mp hq with rfl | hq
      · have hp' : p.1 = ({x,y} : B) := heq
        exact hf (mem_image.mpr ⟨p,hp,hp'⟩)
      · exact hf (mem_image.mpr ⟨q,mem_of_mem_erase hq,heq⟩)
    have h := no_add hD hm' hc' he hf'
    have hix : i ∉ used c D x := by
      rw [show D = insert (p.1,j) (A.erase p) from rfl, used_insert, if_pos (by simp [p])]
      exact fun h => (mem_insert.mp h).elim hji.symm (erase_free hA hp (by simp))
    have hiy : i ∉ used c D y := by
      rw [show D = insert (p.1,j) (A.erase p) from rfl, used_insert,
        if_neg (by simp [p, hxy.symm, hyw])]
      intro h
      have hh := used_sub (erase_subset p A) y h
      rw [hcompl] at hh
      exact (mem_sdiff.mp hh).2 (hi x (by simp))
    have hh : i ∈ used c D x ∪ used c D y := by rw [h]; exact mem_univ _
    exact (mem_union.mp hh).elim hix hiy
  have hsize : 5 ≤ (used c A w).card := by
    have hsub' : insert i (univ \ used c A x) ⊆ used c A w :=
      insert_subset_iff.mpr ⟨hi w (by simp), hsub⟩
    have h := card_le_card hsub'
    rw [card_insert_of_notMem (fun hh => (mem_sdiff.mp hh).2 (hi x (by simp))),
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hx4] at h
    exact h
  have hii : i ∉ used c A y := by
    rw [hcompl]
    exact fun h => (mem_sdiff.mp h).2 (hi x (by simp))
  have hwp : (({x,w} : B),i) ∈ A := hp
  rw [pair_comm x y] at he hf
  let D := insert (({y,x} : B),i) (A.erase (({x,w} : B),i))
  have hD : Valid c D := swap_valid hA hp hii he hf
  obtain ⟨_,hDy,hDw,hrest⟩ := swap_counts hxy.symm hyw hxw hp hf
  have hrest' : ∀ z, z ≠ y → z ≠ w → ac D z = ac A z := hrest
  have h := score_swap (M := M) hyw hrest'
  change ac D y = ac A y + 1 at hDy
  change ac D w + 1 = ac A w at hDw
  have hm' := hm D hD
  have hwbd := d_bound hC w
  rw [used_card hc hA w] at hsize
  unfold weight at h
  rw [if_pos hy5, if_pos hy5, hDy, hy1] at h
  simp only [value, Nat.reduceEqDiff, if_false, if_true] at h
  have hw5 : pd M w = 5 := by
    by_contra hw
    simp [hw] at h
    omega
  have ha2 : ac A w = 2 := by
    simp only [hw5, if_true] at h
    split_ifs at h <;> omega
  exact ⟨hw5, by omega, ha2, hsub⟩

private def good (M : S) : B := univ.filter fun x => pd M x = 5 ∧ td M x = 3

/-- A point of triple degree one has at most five good pair neighbors and at most two good triple neighbors. -/
private lemma dense_of_many_good {L M : S} (hC : Core L M) (hd : ∀ x, pd M x ≤ 5)
    (hf : 7 < (good M).card) :
    (good M).card = 8 ∧ (L.filter fun b : B => b.card = 4).card = 1 ∧
    12 ≤ (large L).card := by
  let G := good M
  have drop_large (v : V) : td M v ≤ largeDegree L v := by
    simp only [td, PairDegree, Triples, filter_filter]
    exact card_le_card (filter_subset_filter _ hC.subset)
  have good_info (v : V) (hv : v ∈ G) :
      pairDegree L v = 5 ∧ largeDegree L v = 3 ∧ quadDegree L v = 0 := by
    obtain ⟨_, hv5, hv3⟩ := mem_filter.mp hv
    have hsub : pd M v ≤ pairDegree L v := by
      simp only [pd, Pairs, PairDegree, filter_filter]
      exact card_le_card (filter_subset_filter _ hC.subset)
    have h := hC.frame.vertexBudget v
    have hl := drop_large v
    omega
  obtain ⟨Q, hQL, hQcard⟩ := hC.frame.hasQuad
  have positive (r : V) (hr : r ∈ Q) : 1 ≤ quadDegree L r :=
    card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQcard, hr⟩⟩
  have hdisj : Disjoint G Q := disjoint_left.mpr fun v hv hq => by
    have := (good_info v hv).2.2
    have := positive v hq
    omega
  have hG : G.card ≤ 8 := by
    have hu := card_le_univ (G ∪ Q)
    rw [card_union_of_disjoint hdisj, hQcard, Fintype.card_fin] at hu
    omega
  have h8 : G.card = 8 := by change 7 < G.card at hf; omega
  have hall : G ∪ Q = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdisj, h8, hQcard, card_univ, Fintype.card_fin]
  have qr (r : V) (hr : r ∈ Q) : 3 ≤ largeDegree L r ∧ quadDegree L r = 1 := by
    let T := L.filter fun b => b.card = 3 ∧ r ∈ b
    let U := T.biUnion fun b => b.erase r
    have hT : T.card + quadDegree L r = largeDegree L r := by
      have hdj : Disjoint T (L.filter fun b => b.card = 4 ∧ r ∈ b) := by
        rw [disjoint_left]
        intro b hb hc
        have := (mem_filter.mp hb).2.1
        have := (mem_filter.mp hc).2.1
        omega
      have he : T ∪ (L.filter fun b => b.card = 4 ∧ r ∈ b) =
          L.filter (fun b => 3 ≤ b.card ∧ r ∈ b) := by
        ext b
        simp only [T, mem_union, mem_filter]
        constructor
        · rintro (⟨hb, he, hv⟩ | ⟨hb, he, hv⟩) <;> exact ⟨hb, by omega, hv⟩
        · rintro ⟨hb, h3, hv⟩
          have h4 := hC.frame.maxSize b hb
          by_cases he : b.card = 3
          · exact Or.inl ⟨hb, he, hv⟩
          · exact Or.inr ⟨hb, by omega, hv⟩
      rw [← card_union_of_disjoint hdj, he]
    have hU : U.card ≤ 2 * T.card := by
      calc
        _ ≤ ∑ b ∈ T, (b.erase r).card := card_biUnion_le
        _ = ∑ _b ∈ T, 2 := by
          apply sum_congr rfl
          intro b hb
          obtain ⟨_, h3, hv⟩ := mem_filter.mp hb
          rw [card_erase_of_mem hv, h3]
        _ = _ := by simp [mul_comm]
    have hsub : G ⊆ nb (Pairs M) r ∪ U := by
      intro y hy
      have hyq : y ∉ Q := disjoint_left.mp hdisj hy
      have hry : r ≠ y := fun e => hyq (e ▸ hr)
      obtain ⟨b, hb, hrb, hyb⟩ := hC.frame.cover r y hry
      have hbb := hC.frame.minSize b hb
      have hb4 := hC.frame.maxSize b hb
      obtain ⟨hp5, _, hq0⟩ := good_info y hy
      have hn4 : b.card ≠ 4 := by
        intro h
        have hp : 0 < quadDegree L y := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, h, hyb⟩⟩
        omega
      by_cases hb3 : b.card = 3
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨b, mem_filter.mpr ⟨hb, hb3, hrb⟩, mem_erase.mpr ⟨hry.symm, hyb⟩⟩)
      have h2 : b.card = 2 := by omega
      have hbeq : ({r,y} : B) = b := eq_of_subset_of_card_le
        (by intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
        (by rw [card_pair hry, h2])
      have hsame : nb (Pairs M) y = nb (Pairs L) y := by
        apply eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨hM, h2⟩ := mem_filter.mp (mem_nb.mp ha)
          exact mem_nb.mpr (mem_filter.mpr ⟨hC.subset hM, h2⟩)
        · rw [nb_card (fun _ => pair2), nb_card (fun _ => pair2)]
          have hpm := (mem_filter.mp hy).2.1
          change pd L y ≤ pd M y
          have he : pd L y = pairDegree L y := by
            simp only [pd, Pairs, PairDegree, filter_filter]
          omega
      apply mem_union_left _
      apply mem_nb.mpr
      rw [pair_comm]
      apply mem_nb.mp
      rw [hsame]
      apply mem_nb.mpr
      rw [pair_comm, hbeq]
      exact mem_filter.mpr ⟨hb, h2⟩
    have hcount := (card_le_card hsub).trans (card_union_le _ _)
    rw [h8, nb_card (fun _ => pair2)] at hcount
    change 8 ≤ pd M r + U.card at hcount
    have hq := positive r hr
    have hbd := hC.core.vertexBudget r
    have hpd : pd M r = pairDegree M r := by
      simp only [pd, Pairs, PairDegree, filter_filter]
    have hr5 := hd r
    omega
  have hl3 (v : V) : 3 ≤ largeDegree L v := by
    have hv : v ∈ G ∪ Q := hall.symm ▸ mem_univ _
    rcases mem_union.mp hv with hv | hv
    · exact (good_info v hv).2.1.ge
    · exact (qr v hv).1
  have hquad : (large L).filter (fun b => b.card = 4) = {Q} := by
    ext b
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hb, hb4⟩
      apply eq_of_subset_of_card_le ?_ (by rw [hb4, hQcard])
      intro v hv
      have huv : v ∈ G ∪ Q := hall.symm ▸ mem_univ _
      rcases mem_union.mp huv with hvg | hvq
      · have h1 : 0 < quadDegree L v :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨hb.1, hb4, hv⟩⟩
        have h0 := (good_info v hvg).2.2
        omega
      · exact hvq
    · rintro rfl
      exact ⟨⟨hQL, by omega⟩, hQcard⟩
  have hsum : 36 ≤ ∑ b ∈ large L, b.card := by
    rw [E19Wave5.sum_card_eq_sum_deg]
    calc
      36 = ∑ _v : V, 3 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v _
        simpa only [large, largeDegree, filter_filter] using hl3 v
  have hcost : ∑ b ∈ large L, b.card = 3 * (large L).card + 1 := by
    calc
      _ = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
        have hb4 := hC.frame.maxSize b hbL
        interval_cases b.card <;> decide
      _ = _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, hquad, card_singleton, mul_comm]
        rfl
  have heq : L.filter (fun b => b.card = 4) = (large L).filter (fun b => b.card = 4) := by
    ext b
    simp only [large, mem_filter]
    constructor
    · rintro ⟨hb, hb4⟩
      exact ⟨⟨hb, by omega⟩, hb4⟩
    · rintro ⟨⟨hb, _⟩, hb4⟩
      exact ⟨hb, hb4⟩
  refine ⟨h8, by rw [heq, hquad, card_singleton], ?_⟩
  omega

theorem dense_of_many {L M : Space} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ x, pairDegree M x ≤ 5) (hf : 7 < (good M).card) :
    (good M).card = 8 ∧ (L.filter fun b : Block => b.card = 4).card = 1 ∧
    12 ≤ (large L).card :=
  dense_of_many_good ⟨hL, hM, hM.subset, hL.linear⟩
    (by simpa only [pd, Pairs, PairDegree, filter_filter] using hd) hf


private def remaining (M : S) (A : Assign) := Pairs M \ A.image Prod.fst

private lemma residual_split {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) (x : V) :
    PairDegree (remaining M A) x + ac A x = pd M x := by
  let F := (Pairs M).filter fun e => x ∈ e
  have he : F ∩ A.image Prod.fst = (ai A x).image Prod.fst := by
    ext e
    constructor
    · rintro h
      obtain ⟨hF,himg⟩ := mem_inter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp himg
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_filter.mp hF).2⟩,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ⟨ha,hxp⟩ := mem_filter.mp hp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hA.1 p ha).1,hxp⟩,mem_image.mpr ⟨p,ha,rfl⟩⟩
  have hc : (F ∩ A.image Prod.fst).card = ac A x := by
    rw [he]
    exact (card_image_of_injOn (by
      intro p hp q hq heq
      by_contra hne
      exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hne).1 heq)).trans rfl
  have hres : F \ A.image Prod.fst = (remaining M A).filter (fun e => x ∈ e) := by
    ext e
    simp only [F, remaining, mem_sdiff, mem_filter]
    tauto
  have h := card_sdiff_add_card_inter F (A.image Prod.fst)
  rw [hc, hres] at h
  exact h

private abbrev hard (M : S) (A : Assign) := (remaining M A).filter fun e =>
  8 ≤ ∑ x ∈ e, (td M x + (pd M x - 4))
private abbrev tight (M : S) (A : Assign) := univ.filter fun x =>
  PairDegree (remaining M A) x = 4

private lemma adjacent_info {L M : S} (hC : Core L M) (hd : ∀ x, pd M x ≤ 5)
    {c : Paint M 8} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    {x y : V} (hx : x ∈ tight M A) (hy : y ∈ tight M A)
    (he : ({x,y} : B) ∈ hard M A) :
    x ≠ y ∧ pd M x = 5 ∧ td M x = 3 ∧ ac A x = 1 ∧ (used c A x).card = 4 ∧
      used c A y = univ \ used c A x := by
  have ⟨⟨hp,hf⟩,hs⟩ := (mem_filter.mp he).imp mem_sdiff.mp id
  have hne := mem_pair_ne hp
  rw [sum_insert (by simp [hne]), sum_singleton] at hs
  have htx := d_bound hC x
  have hty := d_bound hC y
  have hdx := hd x
  have hdy := hd y
  have hpx := residual_split hA x
  have hpy := residual_split hA y
  rw [(mem_filter.mp hx).2] at hpx
  rw [(mem_filter.mp hy).2] at hpy
  have hx5 : pd M x = 5 := by omega
  have hx3 : td M x = 3 := by omega
  have hx1 : ac A x = 1 := by omega
  have hu : (used c A x).card = 4 := by rw [used_card hc hA, hx3, hx1]
  have hv : (used c A y).card ≤ 4 := by rw [used_card hc hA]; omega
  exact ⟨hne,hx5,hx3,hx1,hu,complement_of_union hu.le hv (no_add hA hm hcard hp hf)⟩

private lemma distinct_mates {M : S} {c : Paint M 8} (hc : Proper c)
    {A : Assign} (hA : Valid c A) {x y w : V} {i j : I}
    (hxy : x ≠ y) (hp : (({x,w} : B),i) ∈ A) (hq : (({y,w} : B),j) ∈ A)
    (hw3 : td M w = 3) (hw2 : ac A w = 2) (hx4 : (used c A x).card = 4)
    (hmx : univ \ used c A x ⊆ used c A w)
    (hmy : univ \ used c A y ⊆ used c A w)
    (hrel : used c A y = used c A x ∨ used c A y = univ \ used c A x) : False := by
  have hcard := used_card hc hA w
  rw [hw3, hw2] at hcard
  have hxw := mem_pair_ne (hA.1 _ hp).1
  have hin (z : V) (k : I) (hz : (({z,w} : B),k) ∈ A) (v : V) (hv : v ∈ ({z,w} : B)) :
      k ∈ used c A v := mem_union_right _ (mem_pc.mpr ⟨_,hz,hv,rfl⟩)
  rcases hrel with he | he
  · have hij : i ≠ j := by
      intro h
      have hpq : (({x,w} : B),i) ≠ (({y,w} : B),j) := by
        intro eq
        have hf : ({x,w} : B) = {y,w} := congrArg Prod.fst eq
        have hh : x ∈ ({y,w} : B) := hf ▸ (by simp : x ∈ ({x,w} : B))
        exact (show x = y ∨ x = w by simpa using hh).elim hxy hxw
      exact disjoint_left.mp ((hA.2 _ hp _ hq hpq).2 h) (by simp : w ∈ ({x,w} : B)) (by simp)
    have hi := hin x i hp x (by simp)
    have hj := hin y j hq y (by simp)
    rw [he] at hj
    let F := (univ : Finset I) \ used c A x
    have hF : F.card = 4 := by
      dsimp only [F]
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hx4]
    have hs : insert i (insert j F) ⊆ used c A w :=
      insert_subset_iff.mpr ⟨hin x i hp w (by simp),
        insert_subset_iff.mpr ⟨hin y j hq w (by simp), hmx⟩⟩
    have h := card_le_card hs
    rw [card_insert_of_notMem (by simp [F,hij,hi]),
      card_insert_of_notMem (by simp [F,hj]), hF, hcard] at h
    omega
  · rw [he, complement_twice] at hmy
    have hall : (univ : Finset I) ⊆ used c A w := by
      intro k hk
      by_cases hh : k ∈ used c A x
      · exact hmy hh
      · exact hmx (mem_sdiff.mpr ⟨hk,hh⟩)
    have h := card_le_card hall
    rw [card_univ, Fintype.card_fin, hcard] at h
    omega

private lemma another_neighbor {E : S} {W : B} {x y : V}
    (h2 : ∀ e ∈ E, e.card = 2) (h : 1 < (E.filter fun e => x ∈ e ∧ e ⊆ W).card) :
    ∃ z ∈ W, z ≠ y ∧ ({x,z} : B) ∈ E := by
  let Q := E.filter fun e => x ∈ e ∧ e ⊆ W
  have hsub : ¬ Q ⊆ {({x,y} : B)} := by
    intro hsub
    have hc := card_le_card hsub
    rw [card_singleton] at hc
    change 1 < Q.card at h
    omega
  obtain ⟨e,heQ,hn⟩ := not_subset.mp hsub
  obtain ⟨he,hxe,hW⟩ := mem_filter.mp heQ
  obtain ⟨z,_,rfl⟩ := ends (h2 e he) hxe
  exact ⟨z,hW (by simp),fun eq => hn (by simp [eq]),he⟩

/-- A subgraph of minimum degree two provides four points on a path and four distinct absorbed mates. All eight would be good. -/
private lemma hard_forest {L M : S} (hC : Core L M) (hd : ∀ x, pd M x ≤ 5)
    (hg : (good M).card ≤ 7)
    {c : Paint M 8} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hm : ∀ D, Valid c D → score M D ≤ score M A)
    (hcard : ∀ D, Valid c D → score M D = score M A → D.card ≤ A.card)
    (W : B) (hW : W ⊆ tight M A) (hne : W.Nonempty) :
    ∃ x ∈ W, ((hard M A).filter fun e => x ∈ e ∧ e ⊆ W).card ≤ 1 := by
  by_contra! hh
  obtain ⟨x,hx⟩ := hne
  have h₂ : ∀ e ∈ hard M A, e.card = 2 := fun e he =>
    pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
  obtain ⟨y,hy,hyx,hxy⟩ := another_neighbor (y := x) h₂ (hh x hx)
  obtain ⟨u,hu,huy,hxu⟩ := another_neighbor (y := y) h₂ (hh x hx)
  obtain ⟨v,hv,hvx,hyv⟩ := another_neighbor (y := x) h₂ (hh y hy)
  have edge_sym (a b : V) : ({a,b} : B) ∈ hard M A → ({b,a} : B) ∈ hard M A := by
    rw [pair_comm a b]; exact id
  have info (a b : V) (ha : a ∈ W) (hb : b ∈ W) (he : ({a,b} : B) ∈ hard M A) :=
    adjacent_info hC hd hc hA hm hcard (hW ha) (hW hb) he
  have ixy := info x y hx hy hxy
  have ixu := info x u hx hu hxu
  have iyv := info y v hy hv hyv
  have hvxUsed : used c A v = used c A x := by rw [iyv.2.2.2.2.2, ixy.2.2.2.2.2, complement_twice]
  have huv : u ≠ v := by
    intro he
    have hi := ixu.2.2.2.2.2
    rw [he, hvxUsed] at hi
    obtain ⟨i,hi'⟩ := card_pos.mp (by rw [ixy.2.2.2.2.1]; decide : 0 < (used c A x).card)
    have hii : i ∈ (univ : Finset I) \ used c A x := hi ▸ hi'
    exact (mem_sdiff.mp hii).2 hi'
  let Q : B := {x,y,u,v}
  have hQ : Q.card = 4 := by
    simp [Q, card_insert_of_notMem, ixy.1, ixu.1, hvx.symm, huy.symm, iyv.1, huv]
  have hqW : Q ⊆ W := by
    intro a ha
    simp only [Q, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have hneighbor (a : V) (ha : a ∈ Q) : ∃ b ∈ W, ({a,b} : B) ∈ hard M A := by
    simp only [Q, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨_,hy,hxy⟩
    · exact ⟨_,hx,edge_sym _ _ hxy⟩
    · exact ⟨_,hx,edge_sym _ _ hxu⟩
    · exact ⟨_,hy,edge_sym _ _ hyv⟩
  have hinfo (a : V) (ha : a ∈ Q) :
      pd M a = 5 ∧ td M a = 3 ∧ ac A a = 1 ∧ (used c A a).card = 4 := by
    obtain ⟨b,hb,he⟩ := hneighbor a ha
    have hi := (info a b (hqW ha) hb he).2
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1⟩
  have palette (a : V) (ha : a ∈ Q) :
      used c A a = used c A x ∨ used c A a = univ \ used c A x := by
    simp only [Q, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ixy.2.2.2.2.2
    · exact Or.inr ixu.2.2.2.2.2
    · exact Or.inl hvxUsed
  have hmated (a : Q) : ∃ w : V, ∃ i : I, (({a.1,w} : B),i) ∈ A ∧
      pd M w = 5 ∧ td M w = 3 ∧ ac A w = 2 ∧ univ \ used c A a.1 ⊆ used c A w := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (ai A a.1).card by change 0 < ac A a.1; rw [(hinfo a.1 a.2).2.2.1]; decide)
    obtain ⟨hpa,hap⟩ := mem_filter.mp hp
    obtain ⟨w,_,he⟩ := ends (pair2 (hA.1 p hpa).1) hap
    obtain ⟨b,hb,hab⟩ := hneighbor a.1 a.2
    have ⟨hp',hf⟩ := mem_sdiff.mp (mem_filter.mp hab).1
    have ib := info b a.1 hb (hqW a.2) (edge_sym _ _ hab)
    have ia := info a.1 b (hqW a.2) hb hab
    have ha' : (({a.1,w} : B),p.2) ∈ A := by simpa [← he] using hpa
    exact ⟨w,p.2,ha',force_mate hC hc hA hm hcard ib.2.1 ib.2.2.2.1 hp' hf
      ia.2.2.2.2.2 ia.2.2.2.2.1 ha'⟩
  choose mate col hmate using hmated
  have hm_inj : Function.Injective mate := by
    intro a b heq
    apply Subtype.ext
    by_contra hn
    have hrel : used c A b.1 = used c A a.1 ∨ used c A b.1 = univ \ used c A a.1 := by
      rcases palette a.1 a.2 with ha | ha <;> rcases palette b.1 b.2 with hb | hb
      · left; rw [ha,hb]
      · right; rw [ha,hb]
      · right; rw [ha,hb,complement_twice]
      · left; rw [ha,hb]
    have happ := hmate b
    rw [← heq] at happ
    exact distinct_mates hc hA hn (hmate a).1 happ.1 (hmate a).2.2.1
      (hmate a).2.2.2.1 (hinfo a.1 a.2).2.2.2 (hmate a).2.2.2.2 happ.2.2.2.2 hrel
  let R := (univ : Finset Q).image mate
  have hR : R.card = 4 := by
    dsimp only [R]
    rw [card_image_of_injective _ hm_inj, card_univ, Fintype.card_coe, hQ]
  have hdj : Disjoint Q R := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    have h1 := (hinfo _ ha).2.2.1
    have h2 := (hmate b).2.2.2.1
    omega
  have hs : Q ∪ R ⊆ good M := by
    intro a ha
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp ha with h | h
    · exact ⟨(hinfo a h).1,(hinfo a h).2.1⟩
    · obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact ⟨(hmate b).2.1,(hmate b).2.2.1⟩
  have h := (card_le_card hs).trans hg
  rw [card_union_of_disjoint hdj, hQ, hR] at h
  omega


private def classes (A : Assign) (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst

private lemma class_mem {A : Assign} {i : I} {e : B} : e ∈ classes A i ↔ (e,i) ∈ A := by
  constructor
  · intro he
    obtain ⟨⟨a,j⟩,hp,hpe⟩ := mem_image.mp he
    have hpi := (mem_filter.mp hp).2
    cases hpe
    cases hpi
    exact (mem_filter.mp hp).1
  · intro h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma absorbed_eq (A : Assign) : (univ : Finset I).biUnion (classes A) = A.image Prod.fst := by
  ext e
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact mem_image.mpr ⟨(e,i),class_mem.mp hi,rfl⟩
  · intro h
    obtain ⟨⟨a,i⟩,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,class_mem.mpr ha⟩

set_option maxHeartbeats 800000 in
theorem absorb {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hd : ∀ x, pairDegree M x ≤ 5) (hg : (good M).card ≤ 7) : CanAbsorb M := by
  classical
  have hFrame : Core L M := ⟨hL, hM, hM.subset, hL.linear⟩
  have hdeg (v : V) : pd M v ≤ 5 := by
    simpa only [pd, Pairs, PairDegree, filter_filter] using hd v
  obtain ⟨cL, hcL, hpL⟩ := hL.paint
  let inc (A : Triples M) : large L :=
    ⟨A.val, mem_filter.mpr ⟨hM.subset (mem_filter.mp A.property).1, (mem_filter.mp A.property).2⟩⟩
  have hinj : Function.Injective inc := by
    intro A B h
    exact Subtype.ext (congrArg (fun Z : large L => Z.val) h)
  let c : Paint M 8 := cL ∘ inc
  have hc : Proper c := fun A B hne hmeet =>
    hcL (inc A) (inc B) (fun h => hne (hinj h)) hmeet
  have hp (i : I) : ((Triples M).attach.filter fun A => c A = i).card ≤ 2 := by
    have hsub : ((Triples M).attach.filter fun A => c A = i).image inc ⊆
        (large L).attach.filter fun A => cL A = i := by
      intro A ha
      obtain ⟨a, hfa, rfl⟩ := mem_image.mp ha
      have h := (mem_filter.mp hfa).2
      exact mem_filter.mpr ⟨mem_attach _ _, h⟩
    rw [← card_image_of_injective _ hinj]
    exact (card_le_card hsub).trans (hpL i)
  obtain ⟨A, hA, hm, ha⟩ := best c
  have heq (v : V) : (SDiff.sdiff (M.filter (fun e : Block => e.card = 2 ∧ v ∈ e)) (univ.biUnion (classes A))).card =
      PairDegree (remaining M A) v := by
    rw [absorbed_eq]
    congr 1
    ext e
    simp only [Pairs, remaining, mem_sdiff, mem_filter]
    tauto
  refine ⟨8, by decide, c, classes A, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e he
    exact (hA.1 (e,i) (class_mem.mp he)).1
  · intro i e he f hf hn
    exact (hA.2 (e,i) (class_mem.mp he) (f,i) (class_mem.mp hf)
      (fun eq => hn (congrArg Prod.fst eq))).2 rfl
  · intro T e he
    exact (hA.1 (e,c T) (class_mem.mp he)).2 T rfl
  · intro x
    rw [heq]
    have h := residual_split hA x
    have hdx := hdeg x
    by_cases hd5 : pd M x = 5
    · have hh := all_hit hFrame hdeg hc hp hA hm ha x hd5
      omega
    · omega
  · rw [absorbed_eq]
    intro W hW hn
    have hWT : W ⊆ tight M A := by
      intro x hx
      have ht := (mem_filter.mp (hW hx)).2
      have he := heq x
      rw [absorbed_eq] at he
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    obtain ⟨x, hx, hb⟩ := hard_forest hFrame hdeg hg hc hA hm ha W hWT hn
    refine ⟨x, hx, (card_le_card ?_).trans hb⟩
    intro e he
    obtain ⟨heR, hxe, heW⟩ := mem_filter.mp he
    obtain ⟨y, hyx, rfl⟩ := ends (pair2 (mem_sdiff.mp heR).1) hxe
    have hyp := (mem_sdiff.mp heR).1
    have hnot := (mem_sdiff.mp heR).2
    have hxy := no_add hA hm ha hyp hnot
    have hu : 8 ≤ (used c A x).card + (used c A y).card := by
      simpa only [hxy, card_univ, Fintype.card_fin] using
        card_union_le (used c A x) (used c A y)
    rw [used_card hc hA, used_card hc hA] at hu
    have hx4 := (mem_filter.mp (hWT hx)).2
    have hyW : y ∈ W := heW (by simp)
    have hy4 := (mem_filter.mp (hWT hyW)).2
    have hsx := residual_split hA x
    have hsy := residual_split hA y
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨heR, ?_⟩, hxe, heW⟩
    rw [sum_insert (by simp [hyx.symm]), sum_singleton]
    omega

end E19QuadDegreeFive

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open Finset E19QuadTight
open scoped Classical

private abbrev AtMaximum (d : ℕ) : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ d) → (∃ v, pairDegree M v = d) →
    ∃ c : M → Fin 12, Proper c

def H1 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∀ v, pairDegree M v ≤ 5) →
    (E19QuadDegreeFive.good M).card = 8 →
    (L.filter fun b : Block => b.card = 4).card = 1 →
    12 ≤ (large L).card →
    ∃ c : M → Fin 12, Proper c

def H2 : Prop := AtMaximum 6
def H3 : Prop := AtMaximum 7
def H4 : Prop :=
  ∀ (L M : Space), QuadFrame L → QuadCore L M →
    (∃ x : Point, 8 ≤ pairDegree M x ∧
      ∃ b ∈ large L, x ∈ b ∧
        (∀ a ∈ large L, x ∈ a → a = b) ∧ pairDegree L x + b.card = 12) →
    ∃ c : M → Fin 12, Proper c

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro h5 h6 h7 h89 L M hs hlin hcov _ hquad h36 hlo _ hfull hcost hcol hmax hcore
  obtain ⟨hML, h19, hpeel, hbudget, hends, _, hobs⟩ := hcore
  change (¬ CanAbsorb M) at hobs
  by_cases hthree : ∃ c : large L → Fin 3, Proper c
  · obtain ⟨c, hc⟩ := hthree
    obtain ⟨p, hp⟩ := E19H3R1Analytic.close_chi_le_3_full_support_12 L hs hlin hcov hfull c hc
    let inc (b : M) : L := ⟨b.val, hML b.property⟩
    exact ⟨p ∘ inc, fun A B hne hmeet => hp _ _
      (fun h => hne (Subtype.ext (congrArg (fun Z : L => Z.val) h))) hmeet⟩
  have hquad' : ∃ b ∈ L, b.card = 4 := by
    obtain ⟨b, hb, h4⟩ := hquad
    exact ⟨b, hb, le_antisymm (hmax b hb) h4⟩
  have hcost' : 2 * (large L).card + 3 * (L.filter fun b => b.card = 4).card ≤ 30 := by
    have hf : (large L).filter (fun b => b.card = 4) = L.filter (fun b => b.card = 4) := by
      ext b
      simp only [large, mem_filter]
      constructor
      · rintro ⟨⟨hb, _⟩, h4⟩
        exact ⟨hb, h4⟩
      · rintro ⟨hb, h4⟩
        exact ⟨⟨hb, by omega⟩, h4⟩
    change 2 * (large L).card + 3 * ((large L).filter fun b => b.card = 4).card +
      7 * ((large L).filter fun b => b.card = 5).card ≤ 30 at hcost
    rw [hf] at hcost
    omega
  have hL : QuadFrame L := ⟨hs, hlin, hcov, hmax, hquad', h36, hlo, hfull, hcost', hcol,
    exact_vertex_budget L hs hlin hcov hmax, hthree⟩
  have hb (v : Point) : pairDegree M v + 2 * largeDegree L v + quadDegree L v ≤ 11 := by
    have hle : pairDegree M v ≤ pairDegree L v := card_le_card (filter_subset_filter _ hML)
    have hb := hL.vertexBudget v
    omega
  obtain ⟨c, hc, hsmall⟩ := hL.paint
  have hhigh := two_high_degrees_of_obstruction hML hlin c hc hsmall hbudget hobs
  have hu (v : Point) : pairDegree M v ≤ 9 := by
    obtain ⟨b, hBmem, hv⟩ := E19H3R1Analytic.mem_support_of_full_support_12 L hfull v
    have hpos : 0 < largeDegree L v :=
      card_pos.mpr ⟨b, mem_filter.mpr ⟨(mem_filter.mp hBmem).1, (mem_filter.mp hBmem).2, hv⟩⟩
    have hB := hb v
    omega
  have hM : QuadCore L M := by
    refine ⟨hML, h19, hpeel, hb, ?_, hhigh, hu, hobs⟩
    intro x y hxy he
    obtain ⟨hend, _⟩ := hends x y hxy he
    change 14 ≤ pairDegree M x + pairDegree M y + largeDegree L x + largeDegree L y at hend
    have hx := hb x
    have hy := hb y
    exact ⟨hend, by omega⟩
  obtain ⟨x, _, hx⟩ := exists_max_image (univ : Finset Point) (pairDegree M)
    ⟨0, mem_univ _⟩
  have hcap (v : Point) : pairDegree M v ≤ pairDegree M x := hx v (mem_univ _)
  obtain ⟨y, z, _, hy, _⟩ := hhigh
  have hlow := (show 5 ≤ pairDegree M y from hy).trans (hcap y)
  by_cases ht : 8 ≤ pairDegree M x
  · exact h89 L M hL hM ⟨x, ht, unique_large_of_high hL hM x ht⟩
  interval_cases hd : pairDegree M x
  · by_cases hg : (E19QuadDegreeFive.good M).card ≤ 7
    · exact (hM.noAbsorption (E19QuadDegreeFive.absorb hL hM hcap hg)).elim
    · obtain ⟨hg8, hquad1, hm12⟩ := E19QuadDegreeFive.dense_of_many hL hM hcap (by omega)
      exact h5 L M hL hM hcap hg8 hquad1 hm12
  · exact h6 L M hL hM (fun v => hcap v) ⟨x, hd⟩
  · exact h7 L M hL hM (fun v => hcap v) ⟨x, hd⟩


end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
