import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1

/-!
Proof of `Erdos723.erdos_723.variants.eq_12.R2.H1.R1.H2`:
deficiency-three net completion lemma at order 12.
-/

-- Step Erdos723.erdos_723.variants.eq_12.R2.H1.R1.H2: hypothesis H2 of reduction Erdos723.erdos_723.variants.eq_12.R2.H1.R1
-- Credit: @ordinarybob

namespace Erdos723H2

abbrev Pt := Fin 12 × Fin 12

private def Tr (f : Fin 10 → Pt → Fin 12) (L : Finset Pt) : Prop :=
  L.card = 12 ∧ ∀ i : Fin 10, Set.InjOn (f i) L

private def adj (f : Fin 10 → Pt → Fin 12) (x y : Pt) : Prop :=
  x ≠ y ∧ ∀ i : Fin 10, f i x ≠ f i y

private instance (f : Fin 10 → Pt → Fin 12) (x y : Pt) : Decidable (adj f x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ∀ i : Fin 10, f i x ≠ f i y))

private def N (f : Fin 10 → Pt → Fin 12) (x : Pt) : Finset Pt :=
  Finset.univ.filter (adj f x)

private lemma adj_symm {f : Fin 10 → Pt → Fin 12} {x y : Pt} (h : adj f x y) : adj f y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

private lemma adj_irrefl {f : Fin 10 → Pt → Fin 12} (x : Pt) : ¬ adj f x x :=
  fun h => h.1 rfl

private lemma mem_N {f : Fin 10 → Pt → Fin 12} {x y : Pt} : y ∈ N f x ↔ adj f x y := by
  simp [N]

private lemma pair_bij {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {i j : Fin 10} (hij : i ≠ j) :
    Function.Bijective (fun x => (f i x, f j x)) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨hf i j hij, rfl⟩

private lemma fiber_card {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (i : Fin 10) (v : Fin 12) :
    (Finset.univ.filter (fun x : Pt => f i x = v)).card = 12 := by
  obtain ⟨j, hij⟩ : ∃ j : Fin 10, i ≠ j :=
    ⟨if i = 0 then 1 else 0, by split_ifs with h <;> simp [h]⟩
  have hb := pair_bij hf hij
  have hcard : (Finset.univ.filter (fun x : Pt => f i x = v)).card =
      (Finset.univ : Finset (Fin 12)).card := by
    apply Finset.card_nbij (fun x => f j x)
    · intro x _; exact Finset.mem_univ _
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      exact hb.1 (Prod.ext (hx.trans hy.symm) hxy)
    · intro w _
      obtain ⟨x, hx⟩ := hb.2 (v, w)
      simp only [Prod.mk.injEq] at hx
      refine ⟨x, ?_, hx.2⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hx.1
  simpa using hcard

private def colSet (f : Fin 10 → Pt → Fin 12) (x : Pt) : Finset Pt :=
  Finset.univ.biUnion (fun i : Fin 10 => (Finset.univ.filter (fun y => f i y = f i x)).erase x)

private lemma mem_colSet {f : Fin 10 → Pt → Fin 12} {x y : Pt} :
    y ∈ colSet f x ↔ y ≠ x ∧ ∃ i : Fin 10, f i y = f i x := by
  simp [colSet]

private lemma card_colSet {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (x : Pt) : (colSet f x).card = 110 := by
  rw [colSet, Finset.card_biUnion]
  · have hpiece : ∀ i : Fin 10,
        ((Finset.univ.filter (fun y : Pt => f i y = f i x)).erase x).card = 11 := by
      intro i
      rw [Finset.card_erase_of_mem (by simp), fiber_card hf i (f i x)]
    simp [hpiece]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hyi hyj
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hyi hyj
    exact hyi.1 (hf i j hij (Prod.ext hyi.2 hyj.2))

private lemma card_N {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    (x : Pt) : (N f x).card = 33 := by
  have hunion : insert x (colSet f x) ∪ N f x = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, mem_colSet, mem_N, adj, Finset.mem_univ,
      iff_true]
    by_cases hyx : y = x
    · exact Or.inl (Or.inl hyx)
    · by_cases hex : ∃ i : Fin 10, f i y = f i x
      · exact Or.inl (Or.inr ⟨hyx, hex⟩)
      · right
        refine ⟨Ne.symm hyx, fun i h => hex ⟨i, h.symm⟩⟩
  have hdisj : Disjoint (insert x (colSet f x)) (N f x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [mem_N] at hy2
    rcases Finset.mem_insert.1 hy1 with rfl | hcol
    · exact hy2.1 rfl
    · rcases (mem_colSet.1 hcol).2 with ⟨i, hi⟩
      exact hy2.2 i hi.symm
  have hx_not : x ∉ colSet f x := fun h => (mem_colSet.1 h).1 rfl
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_insert_of_notMem hx_not, card_colSet hf x] at hcard
  have huniv : (Finset.univ : Finset Pt).card = 144 := by simp [Pt]
  omega

private lemma card_colSet_inter {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {u v : Pt} (huv : adj f u v) :
    (colSet f u ∩ colSet f v).card = 90 := by
  let S : Fin 10 × Fin 10 → Finset Pt :=
    fun p => Finset.univ.filter (fun y => f p.1 y = f p.1 u ∧ f p.2 y = f p.2 v)
  have heq : colSet f u ∩ colSet f v = (Finset.univ : Finset (Fin 10)).offDiag.biUnion S := by
    ext y
    simp only [Finset.mem_inter, mem_colSet, Finset.mem_biUnion, Finset.mem_offDiag,
      Finset.mem_univ, true_and, S, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨⟨hyu, i, hi⟩, ⟨hyv, j, hj⟩⟩
      refine ⟨i, j, ?_, hi, hj⟩
      intro hij
      subst hij
      exact huv.2 i (hi.symm.trans hj)
    · rintro ⟨i, j, hij, hi, hj⟩
      refine ⟨⟨?_, i, hi⟩, ⟨?_, j, hj⟩⟩
      · rintro rfl; exact huv.2 j hj
      · rintro rfl; exact huv.2 i hi.symm
  rw [heq, Finset.card_biUnion]
  · have hS1 : ∀ p ∈ (Finset.univ : Finset (Fin 10)).offDiag, (S p).card = 1 := by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      obtain ⟨y, hy⟩ := (pair_bij hf hp.2.2).2 (f p.1 u, f p.2 v)
      simp only [Prod.mk.injEq] at hy
      have hseq : S p = {y} := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          exact hf p.1 p.2 hp.2.2 (Prod.ext (h1.trans hy.1.symm) (h2.trans hy.2.symm))
        · rintro rfl; exact hy
      rw [hseq, Finset.card_singleton]
    rw [Finset.sum_congr rfl hS1, Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card]
    simp
  · intro p hp q hq hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hyp hyq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyp hyq
    have hyu : y ≠ u := by
      rintro rfl; exact huv.2 p.2 hyp.2
    have hyv : y ≠ v := by
      rintro rfl; exact huv.2 p.1 hyp.1.symm
    have h1 : p.1 = q.1 := by
      by_contra hne
      exact hyu (hf p.1 q.1 hne (Prod.ext hyp.1 hyq.1))
    have h2 : p.2 = q.2 := by
      by_contra hne
      exact hyv (hf p.2 q.2 hne (Prod.ext hyp.2 hyq.2))
    exact hpq (Prod.ext h1 h2)

private lemma card_N_inter {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {u v : Pt} (huv : adj f u v) :
    (N f u ∩ N f v).card = 12 := by
  let W : Finset Pt := (Finset.univ : Finset Pt) \ {u, v}
  have hWcard : W.card = 142 := by
    have hsub : ({u, v} : Finset Pt) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ({u, v} : Finset Pt).card = 2 := Finset.card_pair huv.1
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    have huniv : (Finset.univ : Finset Pt).card = 144 := by simp [Pt]
    change W.card + ({u, v} : Finset Pt).card = (Finset.univ : Finset Pt).card at hc
    omega
  have hUsub : colSet f u ∪ colSet f v ⊆ W := by
    intro y hy
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases Finset.mem_union.1 hy with hu | hv
    · rcases mem_colSet.1 hu with ⟨hyu, i, hi⟩
      rintro (rfl | rfl)
      · exact hyu rfl
      · exact huv.2 i hi.symm
    · rcases mem_colSet.1 hv with ⟨hyv, i, hi⟩
      rintro (rfl | rfl)
      · exact huv.2 i hi
      · exact hyv rfl
  have hpart : (colSet f u ∪ colSet f v) ∪ (N f u ∩ N f v) = W := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, mem_colSet, mem_N, adj, W, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((⟨hyu, i, hi⟩ | ⟨hyv, i, hi⟩) | ⟨⟨huy, _⟩, ⟨hvy, _⟩⟩)
      · rintro (rfl | rfl); exact hyu rfl; exact huv.2 i hi.symm
      · rintro (rfl | rfl); exact huv.2 i hi; exact hyv rfl
      · rintro (rfl | rfl); exact huy rfl; exact hvy rfl
    · intro hne
      have hyu : y ≠ u := fun h => hne (Or.inl h)
      have hyv : y ≠ v := fun h => hne (Or.inr h)
      by_cases h1 : ∃ i : Fin 10, f i y = f i u
      · exact Or.inl (Or.inl ⟨hyu, h1⟩)
      · by_cases h2 : ∃ i : Fin 10, f i y = f i v
        · exact Or.inl (Or.inr ⟨hyv, h2⟩)
        · exact Or.inr ⟨⟨hyu.symm, fun i h => h1 ⟨i, h.symm⟩⟩,
            ⟨hyv.symm, fun i h => h2 ⟨i, h.symm⟩⟩⟩
  have hdisj : Disjoint (colSet f u ∪ colSet f v) (N f u ∩ N f v) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_inter, mem_N, mem_N] at hy2
    rcases Finset.mem_union.1 hy1 with hu | hv
    · rcases (mem_colSet.1 hu).2 with ⟨i, hi⟩
      exact hy2.1.2 i hi.symm
    · rcases (mem_colSet.1 hv).2 with ⟨i, hi⟩
      exact hy2.2.2 i hi.symm
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hpart, hWcard] at h1
  have h2 := Finset.card_union_add_card_inter (colSet f u) (colSet f v)
  rw [card_colSet hf u, card_colSet hf v, card_colSet_inter hf huv] at h2
  omega

private lemma tr_iff_clique {f : Fin 10 → Pt → Fin 12} {L : Finset Pt} :
    Tr f L ↔ L.card = 12 ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → adj f x y := by
  constructor
  · rintro ⟨hcard, hinj⟩
    refine ⟨hcard, fun x hx y hy hxy => ⟨hxy, fun i h => hxy (hinj i hx hy h)⟩⟩
  · rintro ⟨hcard, hcl⟩
    refine ⟨hcard, fun i x hx y hy h => ?_⟩
    by_contra hxy
    exact (hcl x hx y hy hxy).2 i h

private lemma tr_adj {f : Fin 10 → Pt → Fin 12} {L : Finset Pt} (hL : Tr f L)
    {x y : Pt} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) : adj f x y :=
  (tr_iff_clique.1 hL).2 x hx y hy hxy

private lemma tr_erase_sub_N {f : Fin 10 → Pt → Fin 12} {L : Finset Pt} (hL : Tr f L)
    {x : Pt} (hx : x ∈ L) : L.erase x ⊆ N f x := by
  intro y hy
  rw [Finset.mem_erase] at hy
  exact mem_N.2 (tr_adj hL hx hy.2 hy.1.symm)

private lemma tr_image_univ {f : Fin 10 → Pt → Fin 12} {L : Finset Pt} (hL : Tr f L) (i : Fin 10) :
    L.image (f i) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (hL.2 i), hL.1]
  rfl

private lemma card_inter_N_of_notMem {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hL : Tr f L) {x : Pt} (hx : x ∉ L) :
    (L ∩ N f x).card = 2 := by
  let B : Finset Pt := Finset.univ.biUnion (fun i : Fin 10 => L.filter (fun y => f i y = f i x))
  have hBcard : B.card = 10 := by
    rw [Finset.card_biUnion]
    · have hpiece : ∀ i : Fin 10, (L.filter (fun y => f i y = f i x)).card = 1 := by
        intro i
        have hmem : f i x ∈ L.image (f i) := by rw [tr_image_univ hL i]; exact Finset.mem_univ _
        rcases Finset.mem_image.1 hmem with ⟨y, hyL, hy⟩
        have heq : L.filter (fun z => f i z = f i x) = {y} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hzL, hz⟩; exact hL.2 i hzL hyL (hz.trans hy.symm)
          · rintro rfl; exact ⟨hyL, hy⟩
        rw [heq, Finset.card_singleton]
      simp [hpiece]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hyi hyj
      simp only [Finset.mem_filter] at hyi hyj
      have : y = x := hf i j hij (Prod.ext hyi.2 hyj.2)
      exact hx (this ▸ hyi.1)
  have hunion : (L ∩ N f x) ∪ B = L := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, mem_N, adj, B, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (⟨hyL, _⟩ | ⟨_, hyL, _⟩) <;> exact hyL
    · intro hyL
      have hxy : x ≠ y := fun h => hx (h ▸ hyL)
      by_cases hex : ∃ i : Fin 10, f i y = f i x
      · rcases hex with ⟨i, hi⟩
        exact Or.inr ⟨i, hyL, hi⟩
      · exact Or.inl ⟨hyL, hxy, fun i h => hex ⟨i, h.symm⟩⟩
  have hdisj : Disjoint (L ∩ N f x) B := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_inter, mem_N, adj] at hy1
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hy2
    rcases hy2 with ⟨i, _, hi⟩
    exact hy1.2.2 i hi.symm
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hL.1, hBcard] at hcard
  omega

private lemma card_inter_le_one {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L M : Finset Pt} (hL : Tr f L) (hM : Tr f M) (hne : L ≠ M) :
    (L ∩ M).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hgt
  rw [Finset.mem_inter] at hu hv
  have hadj : adj f u v := tr_adj hL hu.1 hv.1 huv
  have hexw : ∃ w ∈ M, w ∉ L := by
    by_contra hall
    push Not at hall
    have hsub : M ⊆ L := hall
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hL.1, hM.1])).symm
  obtain ⟨w, hwM, hwL⟩ := hexw
  have hLM_le : (L ∩ M).card ≤ 2 := by
    have hsub : L ∩ M ⊆ L ∩ N f w := by
      intro z hz
      rw [Finset.mem_inter] at hz ⊢
      refine ⟨hz.1, mem_N.2 (tr_adj hM hwM hz.2 (fun h => hwL (h ▸ hz.1)))⟩
    calc (L ∩ M).card ≤ (L ∩ N f w).card := Finset.card_le_card hsub
      _ = 2 := card_inter_N_of_notMem hf hL hwL
  have hLsub : L \ {u, v} ⊆ N f u ∩ N f v := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
    have hzu : z ≠ u := fun h => hz.2 (Or.inl h)
    have hzv : z ≠ v := fun h => hz.2 (Or.inr h)
    exact Finset.mem_inter.2 ⟨mem_N.2 (tr_adj hL hu.1 hz.1 hzu.symm),
      mem_N.2 (tr_adj hL hv.1 hz.1 hzv.symm)⟩
  have hMsub : M \ L ⊆ N f u ∩ N f v := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    have hzu : z ≠ u := fun h => hz.2 (h ▸ hu.1)
    have hzv : z ≠ v := fun h => hz.2 (h ▸ hv.1)
    exact Finset.mem_inter.2 ⟨mem_N.2 (tr_adj hM hu.2 hz.1 hzu.symm),
      mem_N.2 (tr_adj hM hv.2 hz.1 hzv.symm)⟩
  have hdisj : Disjoint (L \ {u, v}) (M \ L) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_sdiff.1 hz2).2 (Finset.mem_sdiff.1 hz1).1
  have hsum_le : (L \ {u, v}).card + (M \ L).card ≤ 12 := by
    calc (L \ {u, v}).card + (M \ L).card
        = (L \ {u, v} ∪ M \ L).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (N f u ∩ N f v).card := Finset.card_le_card (Finset.union_subset hLsub hMsub)
      _ = 12 := card_N_inter hf hadj
  have hLdiff : (L \ {u, v}).card = 10 := by
    have hsub : ({u, v} : Finset Pt) ⊆ L := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hu.1
      · rw [Finset.mem_singleton.1 hz]; exact hv.1
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_pair huv, hL.1] at hc
    omega
  have hMsplit := Finset.card_sdiff_add_card_inter M L
  rw [Finset.inter_comm, hM.1] at hMsplit
  omega

private lemma eq_of_two_mem {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L M : Finset Pt} (hL : Tr f L) (hM : Tr f M)
    {u v : Pt} (huv : u ≠ v) (huL : u ∈ L) (hvL : v ∈ L) (huM : u ∈ M) (hvM : v ∈ M) :
    L = M := by
  by_contra hne
  have hle := card_inter_le_one hf hL hM hne
  have h2 : 1 < (L ∩ M).card :=
    Finset.one_lt_card.2 ⟨u, Finset.mem_inter.2 ⟨huL, huM⟩, v, Finset.mem_inter.2 ⟨hvL, hvM⟩, huv⟩
  omega

private def Reg (f : Fin 10 → Pt → Fin 12) (x : Pt) : Prop :=
  ∃ M₁ M₂, Tr f M₁ ∧ Tr f M₂ ∧ M₁ ≠ M₂ ∧ x ∈ M₁ ∧ x ∈ M₂

private lemma third_tr {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {M₁ M₂ : Finset Pt} (hM₁ : Tr f M₁) (hM₂ : Tr f M₂) (hne : M₁ ≠ M₂)
    {x : Pt} (hx₁ : x ∈ M₁) (hx₂ : x ∈ M₂) :
    let M₃ := insert x (N f x \ (M₁ ∪ M₂))
    Tr f M₃ ∧ x ∈ M₃ ∧ M₃ ≠ M₁ ∧ M₃ ≠ M₂ ∧
      N f x = M₁.erase x ∪ M₂.erase x ∪ M₃.erase x ∧
      (∀ M, Tr f M → x ∈ M → M = M₁ ∨ M = M₂ ∨ M = M₃) := by
  intro M₃
  have hsub1 : M₁.erase x ⊆ N f x := tr_erase_sub_N hM₁ hx₁
  have hsub2 : M₂.erase x ⊆ N f x := tr_erase_sub_N hM₂ hx₂
  have hdisj12 : Disjoint (M₁.erase x) (M₂.erase x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_erase] at hy1 hy2
    exact hne (eq_of_two_mem hf hM₁ hM₂ hy1.1.symm hx₁ hy1.2 hx₂ hy2.2)
  have hxN : x ∉ N f x := fun h => adj_irrefl x (mem_N.1 h)
  have hrem_eq : M₃.erase x = N f x \ (M₁ ∪ M₂) := by
    rw [Finset.erase_insert]
    intro h; exact hxN (Finset.mem_sdiff.1 h).1
  have hinter_eq : N f x ∩ (M₁ ∪ M₂) = M₁.erase x ∪ M₂.erase x := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro ⟨hyN, hy1 | hy2⟩
      · have hyx : y ≠ x := fun h => hxN (h ▸ hyN)
        exact Or.inl ⟨hyx, hy1⟩
      · have hyx : y ≠ x := fun h => hxN (h ▸ hyN)
        exact Or.inr ⟨hyx, hy2⟩
    · rintro (⟨hyx, hy1⟩ | ⟨hyx, hy2⟩)
      · exact ⟨hsub1 (Finset.mem_erase.2 ⟨hyx, hy1⟩), Or.inl hy1⟩
      · exact ⟨hsub2 (Finset.mem_erase.2 ⟨hyx, hy2⟩), Or.inr hy2⟩
  have hpartN : N f x = M₁.erase x ∪ M₂.erase x ∪ M₃.erase x := by
    rw [hrem_eq, ← hinter_eq]
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard1 : (M₁.erase x).card = 11 := by rw [Finset.card_erase_of_mem hx₁, hM₁.1]
  have hcard2 : (M₂.erase x).card = 11 := by rw [Finset.card_erase_of_mem hx₂, hM₂.1]
  have hcard3e : (M₃.erase x).card = 11 := by
    have hsplit := Finset.card_sdiff_add_card_inter (N f x) (M₁ ∪ M₂)
    rw [← hrem_eq, hinter_eq, Finset.card_union_of_disjoint hdisj12, hcard1, hcard2,
      card_N hf x] at hsplit
    omega
  have hx3 : x ∈ M₃ := Finset.mem_insert_self x _
  have hcard3 : M₃.card = 12 := by
    have := Finset.card_erase_add_one hx3
    omega
  have hdisj13 : Disjoint (M₁.erase x) (M₃.erase x) := by
    rw [hrem_eq, Finset.disjoint_left]
    intro y hy1 hy3
    exact (Finset.mem_sdiff.1 hy3).2 (Finset.mem_union_left _ (Finset.mem_erase.1 hy1).2)
  have hdisj23 : Disjoint (M₂.erase x) (M₃.erase x) := by
    rw [hrem_eq, Finset.disjoint_left]
    intro y hy2 hy3
    exact (Finset.mem_sdiff.1 hy3).2 (Finset.mem_union_right _ (Finset.mem_erase.1 hy2).2)
  have hTr3 : Tr f M₃ := by
    rw [tr_iff_clique]
    refine ⟨hcard3, fun y hy z hz hyz => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · have hz' : z ∈ N f y \ (M₁ ∪ M₂) := (Finset.mem_insert.1 hz).resolve_left hyz.symm
      exact mem_N.1 (Finset.mem_sdiff.1 hz').1
    · rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact adj_symm (mem_N.1 (Finset.mem_sdiff.1 hy').1)
      · have hyN : y ∈ N f x := (Finset.mem_sdiff.1 hy').1
        have hy1 : y ∉ M₁ := fun h => (Finset.mem_sdiff.1 hy').2 (Finset.mem_union_left _ h)
        have hy2 : y ∉ M₂ := fun h => (Finset.mem_sdiff.1 hy').2 (Finset.mem_union_right _ h)
        have hxNy : x ∈ N f y := mem_N.2 (adj_symm (mem_N.1 hyN))
        have hc1 : (M₁.erase x ∩ N f y).card = 1 := by
          have heq : (M₁ ∩ N f y).erase x = M₁.erase x ∩ N f y := by
            ext w; simp [Finset.mem_erase, Finset.mem_inter]
          rw [← heq, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hx₁, hxNy⟩),
            card_inter_N_of_notMem hf hM₁ hy1]
        have hc2 : (M₂.erase x ∩ N f y).card = 1 := by
          have heq : (M₂ ∩ N f y).erase x = M₂.erase x ∩ N f y := by
            ext w; simp [Finset.mem_erase, Finset.mem_inter]
          rw [← heq, Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hx₂, hxNy⟩),
            card_inter_N_of_notMem hf hM₂ hy2]
        have hpartNy : N f x ∩ N f y =
            (M₁.erase x ∩ N f y) ∪ (M₂.erase x ∩ N f y) ∪ (M₃.erase x ∩ N f y) := by
          rw [hpartN]
          ext w
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        have hd12' : Disjoint (M₁.erase x ∩ N f y) (M₂.erase x ∩ N f y) :=
          hdisj12.mono Finset.inter_subset_left Finset.inter_subset_left
        have hd12_3' : Disjoint ((M₁.erase x ∩ N f y) ∪ (M₂.erase x ∩ N f y))
            (M₃.erase x ∩ N f y) :=
          (Finset.disjoint_union_left.2 ⟨hdisj13, hdisj23⟩).mono
            (Finset.union_subset_union Finset.inter_subset_left Finset.inter_subset_left)
            Finset.inter_subset_left
        have hc3 : (M₃.erase x ∩ N f y).card = 10 := by
          have h12 := card_N_inter hf (mem_N.1 hyN)
          rw [hpartNy, Finset.card_union_of_disjoint hd12_3',
            Finset.card_union_of_disjoint hd12', hc1, hc2] at h12
          omega
        have hsuby : M₃.erase x ∩ N f y ⊆ (M₃.erase x).erase y := by
          intro w hw
          rw [Finset.mem_inter, mem_N] at hw
          exact Finset.mem_erase.2 ⟨fun h => adj_irrefl y (h ▸ hw.2), hw.1⟩
        have hy3e : y ∈ M₃.erase x := by rw [hrem_eq]; exact hy'
        have hz3e : z ∈ M₃.erase x := by rw [hrem_eq]; exact hz'
        have heqy : M₃.erase x ∩ N f y = (M₃.erase x).erase y := by
          apply Finset.eq_of_subset_of_card_le hsuby
          rw [Finset.card_erase_of_mem hy3e, hcard3e, hc3]
        have hzmem : z ∈ M₃.erase x ∩ N f y := by
          rw [heqy]
          exact Finset.mem_erase.2 ⟨hyz.symm, hz3e⟩
        exact mem_N.1 (Finset.mem_inter.1 hzmem).2
  have hne1 : M₃ ≠ M₁ := by
    intro h
    have hcard_pos : 0 < (M₃.erase x).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hcard_pos
    exact Finset.disjoint_left.1 hdisj13 (h ▸ hy) hy
  have hne2 : M₃ ≠ M₂ := by
    intro h
    have hcard_pos : 0 < (M₃.erase x).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hcard_pos
    exact Finset.disjoint_left.1 hdisj23 (h ▸ hy) hy
  refine ⟨hTr3, hx3, hne1, hne2, hpartN, ?_⟩
  intro M hM hxM
  have hpos : 0 < (M.erase x).card := by rw [Finset.card_erase_of_mem hxM, hM.1]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  have hyN : y ∈ N f x := tr_erase_sub_N hM hxM hy
  rw [hpartN] at hyN
  rw [Finset.mem_erase] at hy
  rcases Finset.mem_union.1 hyN with h12 | h3
  · rcases Finset.mem_union.1 h12 with h1 | h2
    · exact Or.inl (eq_of_two_mem hf hM hM₁ hy.1.symm hxM hy.2 hx₁ (Finset.mem_erase.1 h1).2)
    · exact Or.inr (Or.inl (eq_of_two_mem hf hM hM₂ hy.1.symm hxM hy.2 hx₂ (Finset.mem_erase.1 h2).2))
  · exact Or.inr (Or.inr (eq_of_two_mem hf hM hTr3 hy.1.symm hxM hy.2 hx3 (Finset.mem_erase.1 h3).2))

private lemma exists_three_tr_of_reg {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {x : Pt} (hx : Reg f x) :
    ∃ M₁ M₂ M₃, Tr f M₁ ∧ Tr f M₂ ∧ Tr f M₃ ∧
      M₁ ≠ M₂ ∧ M₁ ≠ M₃ ∧ M₂ ≠ M₃ ∧
      x ∈ M₁ ∧ x ∈ M₂ ∧ x ∈ M₃ ∧
      N f x = M₁.erase x ∪ M₂.erase x ∪ M₃.erase x ∧
      (∀ M, Tr f M → x ∈ M → M = M₁ ∨ M = M₂ ∨ M = M₃) := by
  rcases hx with ⟨M₁, M₂, hM₁, hM₂, hne, hx₁, hx₂⟩
  obtain ⟨hTr3, hx3, hne1, hne2, hpart, hall⟩ := third_tr hf hM₁ hM₂ hne hx₁ hx₂
  exact ⟨M₁, M₂, insert x (N f x \ (M₁ ∪ M₂)), hM₁, hM₂, hTr3, hne, hne1.symm, hne2.symm,
    hx₁, hx₂, hx3, hpart, hall⟩

private lemma exists_two_other_tr {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hL : Tr f L) {x : Pt} (hxL : x ∈ L) (hreg : Reg f x) :
    ∃ M₂ M₃, Tr f M₂ ∧ Tr f M₃ ∧ L ≠ M₂ ∧ L ≠ M₃ ∧ M₂ ≠ M₃ ∧
      x ∈ M₂ ∧ x ∈ M₃ ∧
      N f x = L.erase x ∪ M₂.erase x ∪ M₃.erase x ∧
      (∀ M, Tr f M → x ∈ M → M = L ∨ M = M₂ ∨ M = M₃) := by
  rcases hreg with ⟨A, B, hA, hB, hAB, hxA, hxB⟩
  have hex : ∃ M₂, Tr f M₂ ∧ L ≠ M₂ ∧ x ∈ M₂ := by
    by_cases h1 : L = A
    · exact ⟨B, hB, h1.symm ▸ hAB, hxB⟩
    · exact ⟨A, hA, h1, hxA⟩
  rcases hex with ⟨M₂, hM₂, hLM₂, hx₂⟩
  obtain ⟨hTr3, hx3, hne1, hne2, hpart, hall⟩ := third_tr hf hL hM₂ hLM₂ hxL hx₂
  exact ⟨M₂, insert x (N f x \ (L ∪ M₂)), hM₂, hTr3, hLM₂, hne1.symm, hne2.symm,
    hx₂, hx3, hpart, hall⟩

private lemma reg_iff_N_inter_sub_reg {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hL : Tr f L) {u : Pt} (hu : u ∉ L) :
    Reg f u ↔ ∀ z ∈ L ∩ N f u, Reg f z := by
  constructor
  · intro hreg z hz
    rw [Finset.mem_inter] at hz
    obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, _, _, _, hu₁, hu₂, hu₃, hpart, _⟩ :=
      exists_three_tr_of_reg hf hreg
    have hzN : z ∈ N f u := hz.2
    rw [hpart] at hzN
    rcases Finset.mem_union.1 hzN with h12 | h3
    · rcases Finset.mem_union.1 h12 with h1 | h2
      · exact ⟨L, M₁, hL, hM₁, fun h => hu (h ▸ hu₁), hz.1, (Finset.mem_erase.1 h1).2⟩
      · exact ⟨L, M₂, hL, hM₂, fun h => hu (h ▸ hu₂), hz.1, (Finset.mem_erase.1 h2).2⟩
    · exact ⟨L, M₃, hL, hM₃, fun h => hu (h ▸ hu₃), hz.1, (Finset.mem_erase.1 h3).2⟩
  · intro hall
    have hcard2 := card_inter_N_of_notMem hf hL hu
    obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.1 hcard2
    have hx : x ∈ L ∩ N f u := by rw [hpair]; simp
    have hy : y ∈ L ∩ N f u := by rw [hpair]; simp
    have hxL : x ∈ L := (Finset.mem_inter.1 hx).1
    have hyL : y ∈ L := (Finset.mem_inter.1 hy).1
    have hux : u ∈ N f x := mem_N.2 (adj_symm (mem_N.1 (Finset.mem_inter.1 hx).2))
    have huy : u ∈ N f y := mem_N.2 (adj_symm (mem_N.1 (Finset.mem_inter.1 hy).2))
    obtain ⟨Ax, Bx, hAx, hBx, hLAx, hLBx, _, hxAx, hxBx, hpartx, _⟩ :=
      exists_two_other_tr hf hL hxL (hall x hx)
    obtain ⟨Ay, By, hAy, hBy, hLAy, hLBy, _, hyAy, hyBy, hparty, _⟩ :=
      exists_two_other_tr hf hL hyL (hall y hy)
    have hex_x : ∃ Mx, Tr f Mx ∧ Mx ≠ L ∧ x ∈ Mx ∧ u ∈ Mx := by
      rw [hpartx] at hux
      rcases Finset.mem_union.1 hux with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · exact absurd (Finset.mem_erase.1 h1).2 hu
        · exact ⟨Ax, hAx, hLAx.symm, hxAx, (Finset.mem_erase.1 h2).2⟩
      · exact ⟨Bx, hBx, hLBx.symm, hxBx, (Finset.mem_erase.1 h3).2⟩
    have hex_y : ∃ My, Tr f My ∧ My ≠ L ∧ y ∈ My ∧ u ∈ My := by
      rw [hparty] at huy
      rcases Finset.mem_union.1 huy with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · exact absurd (Finset.mem_erase.1 h1).2 hu
        · exact ⟨Ay, hAy, hLAy.symm, hyAy, (Finset.mem_erase.1 h2).2⟩
      · exact ⟨By, hBy, hLBy.symm, hyBy, (Finset.mem_erase.1 h3).2⟩
    obtain ⟨Mx, hMx, hMxL, hxMx, huMx⟩ := hex_x
    obtain ⟨My, hMy, hMyL, hyMy, huMy⟩ := hex_y
    have hne : Mx ≠ My := by
      intro h
      subst h
      exact hMxL (eq_of_two_mem hf hMx hL hxy hxMx hyMy hxL hyL)
    exact ⟨Mx, My, hMx, hMy, hne, huMx, huMy⟩

private lemma disjoint_of_disjoint_L {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L D₁ D₂ : Finset Pt} (hL : Tr f L) (hD₁ : Tr f D₁) (hD₂ : Tr f D₂)
    (hdisj₁ : Disjoint D₁ L) (hdisj₂ : Disjoint D₂ L) (hne : D₁ ≠ D₂) :
    Disjoint D₁ D₂ := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have hvL : v ∉ L := Finset.disjoint_left.1 hdisj₁ hv₁
  obtain ⟨hTr3, hv₃, _, _, hpart, _⟩ := third_tr hf hD₁ hD₂ hne hv₁ hv₂
  set D₃ := insert v (N f v \ (D₁ ∪ D₂)) with hD₃_def
  change Tr f D₃ at hTr3
  change v ∈ D₃ at hv₃
  have hsub : L ∩ N f v ⊆ L ∩ D₃ := by
    intro z hz
    rw [Finset.mem_inter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    have hzN : z ∈ N f v := hz.2
    rw [hpart] at hzN
    rcases Finset.mem_union.1 hzN with h12 | h3
    · rcases Finset.mem_union.1 h12 with h1 | h2
      · exact absurd hz.1 (Finset.disjoint_left.1 hdisj₁ (Finset.mem_erase.1 h1).2)
      · exact absurd hz.1 (Finset.disjoint_left.1 hdisj₂ (Finset.mem_erase.1 h2).2)
    · exact (Finset.mem_erase.1 h3).2
  have hcard : 1 < (L ∩ D₃).card := by
    have hle := Finset.card_le_card hsub
    rw [card_inter_N_of_notMem hf hL hvL] at hle
    omega
  have hLD3 : L = D₃ := by
    by_contra hneL
    have := card_inter_le_one hf hL hTr3 hneL
    omega
  exact hvL (hLD3.symm ▸ hv₃)

open Classical in
private noncomputable def R₀ (f : Fin 10 → Pt → Fin 12) : Finset Pt :=
  Finset.univ.filter (Reg f)

private lemma mem_R₀ {f : Fin 10 → Pt → Fin 12} {x : Pt} : x ∈ R₀ f ↔ Reg f x := by
  simp [R₀]

open Classical in
private noncomputable def T_all (f : Fin 10 → Pt → Fin 12) : Finset (Finset Pt) :=
  Finset.univ.filter (Tr f)

private lemma mem_T_all {f : Fin 10 → Pt → Fin 12} {M : Finset Pt} : M ∈ T_all f ↔ Tr f M := by
  simp [T_all]

open Classical in
private noncomputable def T_cross (f : Fin 10 → Pt → Fin 12) (L : Finset Pt) : Finset (Finset Pt) :=
  (T_all f).filter (fun M => M ≠ L ∧ (M ∩ L).Nonempty)

private lemma mem_T_cross {f : Fin 10 → Pt → Fin 12} {L M : Finset Pt} :
    M ∈ T_cross f L ↔ Tr f M ∧ M ≠ L ∧ (M ∩ L).Nonempty := by
  simp [T_cross, mem_T_all]

open Classical in
private noncomputable def T_disj (f : Fin 10 → Pt → Fin 12) (L : Finset Pt) : Finset (Finset Pt) :=
  (T_all f).filter (fun D => Disjoint D L)

private lemma mem_T_disj {f : Fin 10 → Pt → Fin 12} {L D : Finset Pt} :
    D ∈ T_disj f L ↔ Tr f D ∧ Disjoint D L := by
  simp [T_disj, mem_T_all]

private lemma card_T_cross {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hTrL : Tr f L) :
    (T_cross f L).card = 2 * (L ∩ R₀ f).card := by
  classical
  let R_L : Finset Pt := L ∩ R₀ f
  let CrossAt : Pt → Finset (Finset Pt) := fun x => (T_cross f L).filter (fun M => x ∈ M)
  have hCrossAt_card : ∀ x ∈ R_L, (CrossAt x).card = 2 := by
    intro x hx
    have hxL : x ∈ L := (Finset.mem_inter.1 hx).1
    have hxReg : Reg f x := mem_R₀.1 (Finset.mem_inter.1 hx).2
    obtain ⟨M₂, M₃, hM₂, hM₃, hLM₂, hLM₃, h23, hx₂, hx₃, _, hall⟩ :=
      exists_two_other_tr hf hTrL hxL hxReg
    have heq : CrossAt x = {M₂, M₃} := by
      ext M
      simp only [CrossAt, Finset.mem_filter, mem_T_cross, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hM, hML, _⟩, hxM⟩
        rcases hall M hM hxM with rfl | rfl | rfl
        · exact absurd rfl hML
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨hM₂, hLM₂.symm, ⟨x, Finset.mem_inter.2 ⟨hx₂, hxL⟩⟩⟩, hx₂⟩
        · exact ⟨⟨hM₃, hLM₃.symm, ⟨x, Finset.mem_inter.2 ⟨hx₃, hxL⟩⟩⟩, hx₃⟩
    rw [heq, Finset.card_pair h23]
  have hT_cross_eq : T_cross f L = R_L.biUnion CrossAt := by
    ext M
    simp only [Finset.mem_biUnion, CrossAt, Finset.mem_filter]
    constructor
    · intro hM
      obtain ⟨hTrM, hML, ⟨x, hx⟩⟩ := mem_T_cross.1 hM
      rw [Finset.mem_inter] at hx
      refine ⟨x, Finset.mem_inter.2 ⟨hx.2, mem_R₀.2 ⟨L, M, hTrL, hTrM, hML.symm, hx.2, hx.1⟩⟩,
        hM, hx.1⟩
    · rintro ⟨_, _, hM, _⟩; exact hM
  rw [hT_cross_eq, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hCrossAt_card, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x hx y hy hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro M hMx hMy
    simp only [CrossAt, Finset.mem_filter, mem_T_cross] at hMx hMy
    exact hMx.1.2.1 (eq_of_two_mem hf hMx.1.1 hTrL hxy hMx.2 hMy.2
      (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hy).1)

private lemma card_M_inter_R0 {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L M : Finset Pt} (hTrL : Tr f L) (hM : M ∈ T_cross f L) :
    (M ∩ R₀ f).card = (L ∩ R₀ f).card ∧ ((M \ L) ∩ R₀ f).card = (L ∩ R₀ f).card - 1 := by
  classical
  let R_L : Finset Pt := L ∩ R₀ f
  rcases mem_T_cross.1 hM with ⟨hTrM, hML, ⟨x, hx⟩⟩
  rw [Finset.mem_inter] at hx
  have hML_eq : M ∩ L = {x} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzM, hzL⟩
      by_contra hzx
      exact hML (eq_of_two_mem hf hTrM hTrL hzx hzM hx.1 hzL hx.2)
    · rintro rfl; exact hx
  have hMdiff : M \ L = M.erase x := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨hzM, hzL⟩; exact ⟨fun h => hzL (h ▸ hx.2), hzM⟩
    · rintro ⟨hzx, hzM⟩
      refine ⟨hzM, fun hzL => hzx ?_⟩
      have : z ∈ M ∩ L := Finset.mem_inter.2 ⟨hzM, hzL⟩
      rw [hML_eq, Finset.mem_singleton] at this
      exact this
  have hxR0 : x ∈ R₀ f := mem_R₀.2 ⟨L, M, hTrL, hTrM, hML.symm, hx.2, hx.1⟩
  have hxRL : x ∈ R_L := Finset.mem_inter.2 ⟨hx.2, hxR0⟩
  have hRL_pos : 1 ≤ R_L.card := Finset.card_pos.2 ⟨x, hxRL⟩
  have hdouble :
      (∑ u ∈ M.erase x, ∑ y ∈ R_L.erase x, if adj f u y then 1 else 0) =
      (∑ y ∈ R_L.erase x, ∑ u ∈ M.erase x, if adj f u y then 1 else 0) :=
    Finset.sum_comm
  have hlhs : (∑ u ∈ M.erase x, ∑ y ∈ R_L.erase x, if adj f u y then 1 else 0) =
      ((M.erase x) ∩ R₀ f).card := by
    have hterm : ∀ u ∈ M.erase x,
        (∑ y ∈ R_L.erase x, if adj f u y then 1 else 0) = if u ∈ R₀ f then 1 else 0 := by
      intro u hu
      have huM : u ∈ M := (Finset.mem_erase.1 hu).2
      have hux : u ≠ x := (Finset.mem_erase.1 hu).1
      have huL : u ∉ L := by
        intro h
        have : u ∈ M ∩ L := Finset.mem_inter.2 ⟨huM, h⟩
        rw [hML_eq, Finset.mem_singleton] at this
        exact hux this
      have hxNu : x ∈ L ∩ N f u :=
        Finset.mem_inter.2 ⟨hx.2, mem_N.2 (tr_adj hTrM huM hx.1 hux)⟩
      have hcard1 : ((L ∩ N f u).erase x).card = 1 := by
        rw [Finset.card_erase_of_mem hxNu, card_inter_N_of_notMem hf hTrL huL]
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.1 hcard1
      have hy₀_mem : y₀ ∈ (L ∩ N f u).erase x := by rw [hy₀]; simp
      have hy₀_ne : y₀ ≠ x := (Finset.mem_erase.1 hy₀_mem).1
      have hy₀L : y₀ ∈ L := (Finset.mem_inter.1 (Finset.mem_erase.1 hy₀_mem).2).1
      have hy₀Nu : adj f u y₀ := mem_N.1 (Finset.mem_inter.1 (Finset.mem_erase.1 hy₀_mem).2).2
      have hfilt : (R_L.erase x).filter (fun y => adj f u y) =
          if u ∈ R₀ f then {y₀} else ∅ := by
        split_ifs with huR
        · ext y
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hyx, hyRL⟩, huy⟩
            have : y ∈ (L ∩ N f u).erase x :=
              Finset.mem_erase.2 ⟨hyx, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hyRL).1,
                mem_N.2 huy⟩⟩
            rw [hy₀, Finset.mem_singleton] at this
            exact this
          · intro hyy
            rw [hyy]
            have hreg_u : Reg f u := mem_R₀.1 huR
            have hreg_y₀ : Reg f y₀ := (reg_iff_N_inter_sub_reg hf hTrL huL).1 hreg_u y₀
              (Finset.mem_erase.1 hy₀_mem).2
            exact ⟨⟨hy₀_ne, Finset.mem_inter.2 ⟨hy₀L, mem_R₀.2 hreg_y₀⟩⟩, hy₀Nu⟩
        · ext y
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hyx, hyRL⟩, huy⟩
          have hy_eq : y = y₀ := by
            have : y ∈ (L ∩ N f u).erase x :=
              Finset.mem_erase.2 ⟨hyx, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hyRL).1,
                mem_N.2 huy⟩⟩
            rw [hy₀, Finset.mem_singleton] at this
            exact this
          subst hy_eq
          apply huR
          refine mem_R₀.2 ((reg_iff_N_inter_sub_reg hf hTrL huL).2 ?_)
          intro z hz
          by_cases hzx : z = x
          · subst hzx; exact mem_R₀.1 hxR0
          · have : z ∈ (L ∩ N f u).erase x := Finset.mem_erase.2 ⟨hzx, hz⟩
            rw [hy₀, Finset.mem_singleton] at this
            subst this
            exact mem_R₀.1 (Finset.mem_inter.1 hyRL).2
      rw [← Finset.card_filter, hfilt]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hrhs : (∑ y ∈ R_L.erase x, ∑ u ∈ M.erase x, if adj f u y then 1 else 0) = R_L.card - 1 := by
    have hterm : ∀ y ∈ R_L.erase x,
        (∑ u ∈ M.erase x, if adj f u y then 1 else 0) = 1 := by
      intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
      have hyL : y ∈ L := (Finset.mem_inter.1 (Finset.mem_erase.1 hy).2).1
      have hyM : y ∉ M := by
        intro h
        have : y ∈ M ∩ L := Finset.mem_inter.2 ⟨h, hyL⟩
        rw [hML_eq, Finset.mem_singleton] at this
        exact hyx this
      have hxNy : x ∈ M ∩ N f y :=
        Finset.mem_inter.2 ⟨hx.1, mem_N.2 (tr_adj hTrL hyL hx.2 hyx)⟩
      have hfilt : (M.erase x).filter (fun u => adj f u y) = (M ∩ N f y).erase x := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_N]
        exact ⟨fun ⟨⟨hux, huM⟩, huy⟩ => ⟨hux, huM, adj_symm huy⟩,
          fun ⟨hux, huM, hyu⟩ => ⟨⟨hux, huM⟩, adj_symm hyu⟩⟩
      rw [← Finset.card_filter, hfilt, Finset.card_erase_of_mem hxNy,
        card_inter_N_of_notMem hf hTrM hyM]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hxRL]
  have hdiff_card : ((M \ L) ∩ R₀ f).card = R_L.card - 1 := by
    rw [hMdiff, ← hlhs, hdouble, hrhs]
  have hins : insert x ((M.erase x) ∩ R₀ f) = M ∩ R₀ f := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨⟨_, hzM⟩, hzR⟩)
      · exact ⟨hx.1, hxR0⟩
      · exact ⟨hzM, hzR⟩
    · rintro ⟨hzM, hzR⟩
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨⟨hzx, hzM⟩, hzR⟩
  have hx_not : x ∉ (M.erase x) ∩ R₀ f :=
    fun h => (Finset.mem_erase.1 (Finset.mem_inter.1 h).1).1 rfl
  have hfull : (M ∩ R₀ f).card = R_L.card := by
    rw [← hins, Finset.card_insert_of_notMem hx_not, ← hMdiff, hdiff_card]
    omega
  exact ⟨hfull, hdiff_card⟩

private lemma card_cross_through {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hTrL : Tr f L) {u : Pt} (hu : u ∈ R₀ f \ L) :
    ((T_cross f L).filter (fun M => u ∈ M)).card = 2 := by
  classical
  rw [Finset.mem_sdiff] at hu
  have huReg : Reg f u := mem_R₀.1 hu.1
  have huL : u ∉ L := hu.2
  have hall_u := (reg_iff_N_inter_sub_reg hf hTrL huL).1 huReg
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.1 (card_inter_N_of_notMem hf hTrL huL)
  have hx : x ∈ L ∩ N f u := by rw [hpair]; simp
  have hy : y ∈ L ∩ N f u := by rw [hpair]; simp
  have hxL : x ∈ L := (Finset.mem_inter.1 hx).1
  have hyL : y ∈ L := (Finset.mem_inter.1 hy).1
  have hux : u ∈ N f x := mem_N.2 (adj_symm (mem_N.1 (Finset.mem_inter.1 hx).2))
  have huy : u ∈ N f y := mem_N.2 (adj_symm (mem_N.1 (Finset.mem_inter.1 hy).2))
  obtain ⟨Ax, Bx, hAx, hBx, hLAx, hLBx, _, hxAx, hxBx, hpartx, _⟩ :=
    exists_two_other_tr hf hTrL hxL (hall_u x hx)
  obtain ⟨Ay, By, hAy, hBy, hLAy, hLBy, _, hyAy, hyBy, hparty, _⟩ :=
    exists_two_other_tr hf hTrL hyL (hall_u y hy)
  have hex_x : ∃ Mx, Tr f Mx ∧ Mx ≠ L ∧ x ∈ Mx ∧ u ∈ Mx := by
    rw [hpartx] at hux
    rcases Finset.mem_union.1 hux with h12 | h3
    · rcases Finset.mem_union.1 h12 with h1 | h2
      · exact absurd (Finset.mem_erase.1 h1).2 huL
      · exact ⟨Ax, hAx, hLAx.symm, hxAx, (Finset.mem_erase.1 h2).2⟩
    · exact ⟨Bx, hBx, hLBx.symm, hxBx, (Finset.mem_erase.1 h3).2⟩
  have hex_y : ∃ My, Tr f My ∧ My ≠ L ∧ y ∈ My ∧ u ∈ My := by
    rw [hparty] at huy
    rcases Finset.mem_union.1 huy with h12 | h3
    · rcases Finset.mem_union.1 h12 with h1 | h2
      · exact absurd (Finset.mem_erase.1 h1).2 huL
      · exact ⟨Ay, hAy, hLAy.symm, hyAy, (Finset.mem_erase.1 h2).2⟩
    · exact ⟨By, hBy, hLBy.symm, hyBy, (Finset.mem_erase.1 h3).2⟩
  obtain ⟨Mx, hMx, hMxL, hxMx, huMx⟩ := hex_x
  obtain ⟨My, hMy, hMyL, hyMy, huMy⟩ := hex_y
  have hne : Mx ≠ My := by
    intro h; subst h
    exact hMxL (eq_of_two_mem hf hMx hTrL hxy hxMx hyMy hxL hyL)
  have heq : (T_cross f L).filter (fun M => u ∈ M) = {Mx, My} := by
    ext M
    simp only [Finset.mem_filter, mem_T_cross, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hM, hML, ⟨z, hz⟩⟩, huM⟩
      rw [Finset.mem_inter] at hz
      have hzu : z ≠ u := fun h => huL (h ▸ hz.2)
      have hzNu : z ∈ L ∩ N f u :=
        Finset.mem_inter.2 ⟨hz.2, mem_N.2 (tr_adj hM huM hz.1 hzu.symm)⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hzNu
      rcases hzNu with rfl | rfl
      · exact Or.inl (eq_of_two_mem hf hM hMx hzu hz.1 huM hxMx huMx)
      · exact Or.inr (eq_of_two_mem hf hM hMy hzu hz.1 huM hyMy huMy)
    · rintro (rfl | rfl)
      · exact ⟨⟨hMx, hMxL, ⟨x, Finset.mem_inter.2 ⟨hxMx, hxL⟩⟩⟩, huMx⟩
      · exact ⟨⟨hMy, hMyL, ⟨y, Finset.mem_inter.2 ⟨hyMy, hyL⟩⟩⟩, huMy⟩
  rw [heq, Finset.card_pair hne]

private lemma card_R0_diff_and_R0 {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hTrL : Tr f L) :
    (R₀ f \ L).card = (L ∩ R₀ f).card * ((L ∩ R₀ f).card - 1) ∧
    (R₀ f).card = (L ∩ R₀ f).card * (L ∩ R₀ f).card := by
  classical
  set t : ℕ := (L ∩ R₀ f).card with ht_def
  have hR0_diff_card : (R₀ f \ L).card = t * (t - 1) := by
    have hdouble :
        (∑ M ∈ T_cross f L, ∑ u ∈ R₀ f \ L, if u ∈ M then 1 else 0) =
        (∑ u ∈ R₀ f \ L, ∑ M ∈ T_cross f L, if u ∈ M then 1 else 0) :=
      Finset.sum_comm
    have hlhs : (∑ M ∈ T_cross f L, ∑ u ∈ R₀ f \ L, if u ∈ M then 1 else 0) =
        2 * t * (t - 1) := by
      have hterm : ∀ M ∈ T_cross f L, (∑ u ∈ R₀ f \ L, if u ∈ M then 1 else 0) = t - 1 := by
        intro M hM
        rw [← Finset.card_filter]
        have heq : (R₀ f \ L).filter (fun u => u ∈ M) = (M \ L) ∩ R₀ f := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h2⟩, h1⟩, fun ⟨⟨h3, h2⟩, h1⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq]
        exact (card_M_inter_R0 hf hTrL hM).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_T_cross hf hTrL]
    have hrhs : (∑ u ∈ R₀ f \ L, ∑ M ∈ T_cross f L, if u ∈ M then 1 else 0) =
        2 * (R₀ f \ L).card := by
      have hterm : ∀ u ∈ R₀ f \ L, (∑ M ∈ T_cross f L, if u ∈ M then 1 else 0) = 2 := by
        intro u hu
        rw [← Finset.card_filter]
        exact card_cross_through hf hTrL hu
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs] at hdouble
    have h2 : 2 * (R₀ f \ L).card = 2 * (t * (t - 1)) := by
      rw [← hdouble, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
  have hR0_card : (R₀ f).card = t * t := by
    have hsplit := Finset.card_sdiff_add_card_inter (R₀ f) L
    rw [Finset.inter_comm, hR0_diff_card, ← ht_def] at hsplit
    have hmul : t * (t - 1) + t = t * t := by
      cases t with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  exact ⟨hR0_diff_card, hR0_card⟩

private lemma card_D_inter_R0 {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L D : Finset Pt} (hTrL : Tr f L) (hD : D ∈ T_disj f L) :
    (D ∩ R₀ f).card = (L ∩ R₀ f).card := by
  classical
  let R_L : Finset Pt := L ∩ R₀ f
  rcases mem_T_disj.1 hD with ⟨hTrD, hdisjDL⟩
  have hdouble :
      (∑ x ∈ R_L, ∑ v ∈ D ∩ R₀ f, if adj f x v then 1 else 0) =
      (∑ v ∈ D ∩ R₀ f, ∑ x ∈ R_L, if adj f x v then 1 else 0) :=
    Finset.sum_comm
  have hlhs : (∑ x ∈ R_L, ∑ v ∈ D ∩ R₀ f, if adj f x v then 1 else 0) = 2 * R_L.card := by
    have hterm : ∀ x ∈ R_L, (∑ v ∈ D ∩ R₀ f, if adj f x v then 1 else 0) = 2 := by
      intro x hx
      have hxL : x ∈ L := (Finset.mem_inter.1 hx).1
      have hxReg : Reg f x := mem_R₀.1 (Finset.mem_inter.1 hx).2
      have hxD : x ∉ D := Finset.disjoint_right.1 hdisjDL hxL
      have hfilt : (D ∩ R₀ f).filter (fun v => adj f x v) = D ∩ N f x := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_inter, mem_N]
        constructor
        · rintro ⟨⟨hvD, _⟩, hxv⟩; exact ⟨hvD, hxv⟩
        · rintro ⟨hvD, hxv⟩
          refine ⟨⟨hvD, mem_R₀.2 ?_⟩, hxv⟩
          obtain ⟨M₂, M₃, hM₂, hM₃, _, _, _, hx₂, hx₃, hpart, _⟩ :=
            exists_two_other_tr hf hTrL hxL hxReg
          have hvN : v ∈ N f x := mem_N.2 hxv
          rw [hpart] at hvN
          have hvL : v ∉ L := Finset.disjoint_left.1 hdisjDL hvD
          rcases Finset.mem_union.1 hvN with h12 | h3
          · rcases Finset.mem_union.1 h12 with h1 | h2
            · exact absurd (Finset.mem_erase.1 h1).2 hvL
            · exact ⟨D, M₂, hTrD, hM₂, fun h => hxD (h ▸ hx₂), hvD, (Finset.mem_erase.1 h2).2⟩
          · exact ⟨D, M₃, hTrD, hM₃, fun h => hxD (h ▸ hx₃), hvD, (Finset.mem_erase.1 h3).2⟩
      rw [← Finset.card_filter, hfilt, card_inter_N_of_notMem hf hTrD hxD]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : (∑ v ∈ D ∩ R₀ f, ∑ x ∈ R_L, if adj f x v then 1 else 0) =
      2 * (D ∩ R₀ f).card := by
    have hterm : ∀ v ∈ D ∩ R₀ f, (∑ x ∈ R_L, if adj f x v then 1 else 0) = 2 := by
      intro v hv
      have hvD : v ∈ D := (Finset.mem_inter.1 hv).1
      have hvReg : Reg f v := mem_R₀.1 (Finset.mem_inter.1 hv).2
      have hvL : v ∉ L := Finset.disjoint_left.1 hdisjDL hvD
      have hfilt : R_L.filter (fun x => adj f x v) = L ∩ N f v := by
        ext x
        simp only [R_L, Finset.mem_filter, Finset.mem_inter, mem_N]
        constructor
        · rintro ⟨⟨hxL, _⟩, hxv⟩; exact ⟨hxL, adj_symm hxv⟩
        · rintro ⟨hxL, hvx⟩
          have hxReg := (reg_iff_N_inter_sub_reg hf hTrL hvL).1 hvReg x
            (Finset.mem_inter.2 ⟨hxL, mem_N.2 hvx⟩)
          exact ⟨⟨hxL, mem_R₀.2 hxReg⟩, adj_symm hvx⟩
      rw [← Finset.card_filter, hfilt, card_inter_N_of_notMem hf hTrL hvL]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs] at hdouble
  dsimp only [R_L] at hdouble
  omega

private lemma card_T_disj {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hTrL : Tr f L) (ht_pos : 0 < (L ∩ R₀ f).card) :
    (T_disj f L : Set (Finset Pt)).PairwiseDisjoint id ∧
    (T_disj f L).card = (L ∩ R₀ f).card - 1 := by
  classical
  have hT_disj_pw : (T_disj f L : Set (Finset Pt)).PairwiseDisjoint id := by
    intro D₁ hD₁ D₂ hD₂ hne
    have h1 := mem_T_disj.1 (Finset.mem_coe.1 hD₁)
    have h2 := mem_T_disj.1 (Finset.mem_coe.1 hD₂)
    exact disjoint_of_disjoint_L hf hTrL h1.1 h2.1 h1.2 h2.2 hne
  have hT_disj_cov : (T_disj f L).biUnion (fun D => D ∩ R₀ f) = R₀ f \ L := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨D, hD, huD, huR⟩
      exact ⟨huR, Finset.disjoint_left.1 (mem_T_disj.1 hD).2 huD⟩
    · rintro ⟨huR, huL⟩
      have huReg : Reg f u := mem_R₀.1 huR
      obtain ⟨M₁, M₂, M₃, hM₁, hM₂, hM₃, h12, h13, h23, hu₁, hu₂, hu₃, _, hall⟩ :=
        exists_three_tr_of_reg hf huReg
      have hcard_u : ((T_all f).filter (fun M => u ∈ M)).card = 3 := by
        have heq : (T_all f).filter (fun M => u ∈ M) = {M₁, M₂, M₃} := by
          ext M
          simp only [Finset.mem_filter, mem_T_all, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hM, huM⟩; exact hall M hM huM
          · rintro (rfl | rfl | rfl)
            · exact ⟨hM₁, hu₁⟩
            · exact ⟨hM₂, hu₂⟩
            · exact ⟨hM₃, hu₃⟩
        rw [heq, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hsplit_u : (T_all f).filter (fun M => u ∈ M) =
          (T_cross f L).filter (fun M => u ∈ M) ∪ (T_disj f L).filter (fun M => u ∈ M) := by
        ext M
        simp only [Finset.mem_union, Finset.mem_filter, mem_T_cross, mem_T_disj, mem_T_all]
        constructor
        · rintro ⟨hM, huM⟩
          have hML : M ≠ L := fun h => huL (h ▸ huM)
          by_cases hne : (M ∩ L).Nonempty
          · exact Or.inl ⟨⟨hM, hML, hne⟩, huM⟩
          · exact Or.inr ⟨⟨hM, Finset.disjoint_iff_inter_eq_empty.2
              (Finset.not_nonempty_iff_eq_empty.1 hne)⟩, huM⟩
        · rintro (⟨⟨hM, _, _⟩, huM⟩ | ⟨⟨hM, _⟩, huM⟩) <;> exact ⟨hM, huM⟩
      have hdisj_u : Disjoint ((T_cross f L).filter (fun M => u ∈ M))
          ((T_disj f L).filter (fun M => u ∈ M)) := by
        rw [Finset.disjoint_left]
        intro M h1 h2
        have h1' := mem_T_cross.1 (Finset.mem_filter.1 h1).1
        have h2' := mem_T_disj.1 (Finset.mem_filter.1 h2).1
        rcases h1'.2.2 with ⟨z, hz⟩
        rw [Finset.mem_inter] at hz
        exact Finset.disjoint_left.1 h2'.2 hz.1 hz.2
      have hc := Finset.card_union_of_disjoint hdisj_u
      rw [← hsplit_u, hcard_u, card_cross_through hf hTrL (Finset.mem_sdiff.2 ⟨huR, huL⟩)] at hc
      have hpos : 0 < ((T_disj f L).filter (fun M => u ∈ M)).card := by omega
      obtain ⟨D, hD⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_filter] at hD
      exact ⟨D, hD.1, hD.2, huR⟩
  have hpw : (T_disj f L : Set (Finset Pt)).PairwiseDisjoint (fun D => D ∩ R₀ f) :=
    fun D₁ hD₁ D₂ hD₂ hne =>
      (hT_disj_pw hD₁ hD₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hc := Finset.card_biUnion hpw
  rw [hT_disj_cov, (card_R0_diff_and_R0 hf hTrL).1,
    Finset.sum_congr rfl (fun D hD => card_D_inter_R0 hf hTrL hD), Finset.sum_const,
    smul_eq_mul] at hc
  have hmul : (T_disj f L).card * (L ∩ R₀ f).card =
      ((L ∩ R₀ f).card - 1) * (L ∩ R₀ f).card :=
    hc.symm.trans (Nat.mul_comm _ _)
  exact ⟨hT_disj_pw, Nat.eq_of_mul_eq_mul_right ht_pos hmul⟩

private lemma nat_t_eq_12 (t : ℕ) (h1 : 7 ≤ t) (h2 : t ≤ 12)
    (h3 : 3 * t * (12 - t) ≤ 144 - t * t) : t = 12 := by
  interval_cases t <;> omega

private lemma card_R_L_eq_twelve {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L S : Finset Pt} (hTrL : Tr f L) (hSL : S ⊆ L) (hScard : S.card = 7)
    (hSrays : ∀ x ∈ S, ∃ M, Tr f M ∧ M ≠ L ∧ x ∈ M) :
    (L ∩ R₀ f).card = 12 := by
  classical
  set t : ℕ := (L ∩ R₀ f).card with ht_def
  have ht_ge : 7 ≤ t := by
    have hsub : S ⊆ L ∩ R₀ f := by
      intro x hx
      refine Finset.mem_inter.2 ⟨hSL hx, mem_R₀.2 ?_⟩
      obtain ⟨M, hM, hML, hxM⟩ := hSrays x hx
      exact ⟨L, M, hTrL, hM, hML.symm, hSL hx, hxM⟩
    calc 7 = S.card := hScard.symm
      _ ≤ (L ∩ R₀ f).card := Finset.card_le_card hsub
  have ht_le : t ≤ 12 := by
    calc (L ∩ R₀ f).card ≤ L.card := Finset.card_le_card Finset.inter_subset_left
      _ = 12 := hTrL.1
  have hT_cross_card : (T_cross f L).card = 2 * t := card_T_cross hf hTrL
  have hR0_card : (R₀ f).card = t * t := (card_R0_diff_and_R0 hf hTrL).2
  have hT_disj_card : (T_disj f L).card = t - 1 := (card_T_disj hf hTrL (by omega)).2
  have hT_all_part : T_all f = insert L (T_cross f L ∪ T_disj f L) := by
    ext M
    simp only [Finset.mem_insert, Finset.mem_union, mem_T_cross, mem_T_disj, mem_T_all]
    constructor
    · intro hM
      by_cases hML : M = L
      · exact Or.inl hML
      · by_cases hne : (M ∩ L).Nonempty
        · exact Or.inr (Or.inl ⟨hM, hML, hne⟩)
        · exact Or.inr (Or.inr ⟨hM, Finset.disjoint_iff_inter_eq_empty.2
            (Finset.not_nonempty_iff_eq_empty.1 hne)⟩)
    · rintro (rfl | ⟨hM, _, _⟩ | ⟨hM, _⟩)
      · exact hTrL
      · exact hM
      · exact hM
  have hL_notMem : L ∉ T_cross f L ∪ T_disj f L := by
    simp only [Finset.mem_union, mem_T_cross, mem_T_disj]
    rintro (⟨_, hne, _⟩ | ⟨_, hdisj⟩)
    · exact hne rfl
    · have hEmpty : L = ∅ := disjoint_self.1 hdisj
      have h12 := hTrL.1
      rw [hEmpty] at h12
      simp at h12
  have hdisj_cd : Disjoint (T_cross f L) (T_disj f L) := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    rcases (mem_T_cross.1 h1).2.2 with ⟨z, hz⟩
    rw [Finset.mem_inter] at hz
    exact Finset.disjoint_left.1 (mem_T_disj.1 h2).2 hz.1 hz.2
  have hT_all_card : (T_all f).card = 3 * t := by
    rw [hT_all_part, Finset.card_insert_of_notMem hL_notMem,
      Finset.card_union_of_disjoint hdisj_cd, hT_cross_card, hT_disj_card]
    omega
  have hT_sdiff_card : ∀ M ∈ T_all f, (M \ R₀ f).card = 12 - t := by
    intro M hM
    have hM' := hM
    rw [hT_all_part] at hM'
    have hTrM : Tr f M := mem_T_all.1 hM
    have hMR0 : (M ∩ R₀ f).card = t := by
      rcases Finset.mem_insert.1 hM' with rfl | hcd
      · exact ht_def.symm
      · rcases Finset.mem_union.1 hcd with hc | hd
        · exact (card_M_inter_R0 hf hTrL hc).1
        · exact card_D_inter_R0 hf hTrL hd
    have hsplit := Finset.card_sdiff_add_card_inter M (R₀ f)
    rw [hTrM.1, hMR0] at hsplit
    omega
  have hT_sdiff_pw : (T_all f : Set (Finset Pt)).PairwiseDisjoint (fun M => M \ R₀ f) := by
    intro M₁ hM₁ M₂ hM₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_sdiff] at hv₁ hv₂
    exact hv₁.2 (mem_R₀.2 ⟨M₁, M₂, mem_T_all.1 (Finset.mem_coe.1 hM₁),
      mem_T_all.1 (Finset.mem_coe.1 hM₂), hne, hv₁.1, hv₂.1⟩)
  have hbiUnion_sub : (T_all f).biUnion (fun M => M \ R₀ f) ⊆ Finset.univ \ R₀ f :=
    Finset.biUnion_subset.2 (fun _ _ v hv =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ v, (Finset.mem_sdiff.1 hv).2⟩)
  have hineq : 3 * t * (12 - t) ≤ 144 - t * t := by
    have hle := Finset.card_le_card hbiUnion_sub
    rw [Finset.card_biUnion hT_sdiff_pw, Finset.sum_congr rfl hT_sdiff_card,
      Finset.sum_const, smul_eq_mul, hT_all_card] at hle
    have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (R₀ f))
    have huniv : (Finset.univ : Finset Pt).card = 144 := by simp [Pt]
    rw [hR0_card, huniv] at hcomp
    omega
  exact nat_t_eq_12 t ht_ge ht_le hineq

private lemma exists_orth_of_twelve {f : Fin 10 → Pt → Fin 12}
    (hf : ∀ i j, i ≠ j → Function.Injective (fun x => (f i x, f j x)))
    {L : Finset Pt} (hTrL : Tr f L) (ht12 : (L ∩ R₀ f).card = 12) :
    ∃ r : Pt → Fin 12, ∀ i : Fin 10, Function.Injective (fun x => (f i x, r x)) := by
  classical
  obtain ⟨hT_disj_pw, hT_disj_card⟩ := card_T_disj hf hTrL (by omega)
  let T_par : Finset (Finset Pt) := insert L (T_disj f L)
  have hL_not_disj : L ∉ T_disj f L := by
    intro h
    have hEmpty : L = ∅ := disjoint_self.1 (mem_T_disj.1 h).2
    have h12 := hTrL.1
    rw [hEmpty] at h12
    simp at h12
  have hT_par_card : T_par.card = 12 := by
    rw [Finset.card_insert_of_notMem hL_not_disj, hT_disj_card, ht12]
  have hT_par_pw : (T_par : Set (Finset Pt)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, T_par, Finset.mem_insert] at hA hB
    rcases hA with rfl | hAD
    · rcases hB with rfl | hBD
      · exact absurd rfl hne
      · exact (mem_T_disj.1 hBD).2.symm
    · rcases hB with rfl | hBD
      · exact (mem_T_disj.1 hAD).2
      · exact hT_disj_pw hAD hBD hne
  have hT_par_tr : ∀ M ∈ T_par, Tr f M := by
    intro M hM
    rcases Finset.mem_insert.1 hM with rfl | hMD
    · exact hTrL
    · exact (mem_T_disj.1 hMD).1
  have hT_par_univ : T_par.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hT_par_pw]
    have h12 : ∀ M ∈ T_par, (id M).card = 12 := fun M hM => (hT_par_tr M hM).1
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, hT_par_card]
    simp [Pt]
  have hcov : ∀ x : Pt, ∃ M ∈ T_par, x ∈ M := by
    intro x
    change ∃ M ∈ T_par, x ∈ id M
    rw [← Finset.mem_biUnion, hT_par_univ]
    exact Finset.mem_univ x
  obtain ⟨e⟩ : Nonempty (↥T_par ≃ Fin 12) :=
    ⟨Fintype.equivFinOfCardEq ((Fintype.card_coe T_par).trans hT_par_card)⟩
  refine ⟨fun x => e ⟨(hcov x).choose, (hcov x).choose_spec.1⟩, fun i x y hxy => ?_⟩
  simp only [Prod.mk.injEq] at hxy
  have hMeq : (hcov x).choose = (hcov y).choose :=
    congrArg Subtype.val (e.injective hxy.2)
  have hxM : x ∈ (hcov x).choose := (hcov x).choose_spec.2
  have hyM : y ∈ (hcov x).choose := hMeq ▸ (hcov y).choose_spec.2
  exact (hT_par_tr _ (hcov x).choose_spec.1).2 i hxM hyM hxy.1

private lemma main_proof : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1.H2 := by
  intro f hf
  dsimp only
  intro L S hL hSL hScard hSrays
  exact exists_orth_of_twelve hf hL (card_R_L_eq_twelve hf hL hSL hScard hSrays)

end Erdos723H2

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R1.H2 :=
  Erdos723H2.main_proof
