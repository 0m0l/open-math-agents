import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

/-!
A high residual degree is incompatible with a minimum-score matching in the pentad case.

An exchange forces each matched pentad neighbor to use a mate outside the residual
neighborhood. Large blocks covering a pentad neighbor use at least two outside points.
The six outside points other than the high-degree vertex give a bound in each free color.
When the high-degree vertex has a match into the pentad, a color change preserves
the score and gives the same bound in its original color.
-/

namespace E19PentadHigh

open Finset
open scoped Classical

private abbrev L3 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun e => e.card = 2

private abbrev deg2 (L : Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev colBlocks {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Finset (Fin 12)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  (colBlocks L c3 c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  Finset.univ \ supp L c3 c

private lemma mem_colBlocks_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (b : Finset (Fin 12)) :
    b ∈ colBlocks L c3 c ↔ ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c := by
  simp only [colBlocks, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨hb, hc⟩ => ⟨hb, hb, hc⟩⟩

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 12) :
    v ∈ supp L c3 c ↔ ∃ (b : Finset (Fin 12)) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, mem_colBlocks_iff, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hc⟩, hvb⟩

private lemma deg2_le_9 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12) (v : Fin 12) : deg2 L v ≤ 9 :=
  E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v

private lemma deg2_add_S3 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    deg2 L v + ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hfilt : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
    ext b; simp only [L3, Finset.mem_filter]; tauto
  rwa [hfilt] at h

private lemma deg2_le_7_of_mem_five (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Finset (Fin 12)} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    {v : Fin 12} (hvB : v ∈ B5) : deg2 L v ≤ 7 := by
  have hsum := deg2_add_S3 L hsize hlin hcov v
  have hmem : B5 ∈ (L3 L).filter (fun b => v ∈ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB5L, by omega⟩, hvB⟩
  have hle : B5.card - 1 ≤ ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) :=
    Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
      (fun a _ => Nat.zero_le (a.card - 1)) hmem
  omega

private structure Pre5Match (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → Finset (Finset (Fin 12))) : Prop where
  sub : ∀ c, N c ⊆ L2 L
  match_ : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂
  disj_supp : ∀ c, ∀ e ∈ N c, Disjoint (supp L c3 c) e
  disj_col : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)

private abbrev hits (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card

private abbrev hitsOther (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e).card

private abbrev remDeg (L : Finset (Finset (Fin 12))) (N : Fin 5 → Finset (Finset (Fin 12)))
    (v : Fin 12) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card

private lemma remDeg_add_hits {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (v : Fin 12) :
    remDeg L N v + hits N v = deg2 L v := by
  set E_v := L.filter fun e => e.card = 2 ∧ v ∈ e
  set U := Finset.univ.biUnion N
  have hEU : (E_v ∩ U).card + (E_v \ U).card = E_v.card := Finset.card_inter_add_card_sdiff E_v U
  have hinter_eq : (E_v ∩ U).card = hits N v := by
    let f : Fin 5 → Finset (Finset (Fin 12)) := fun c => (N c).filter (fun e => v ∈ e)
    have hdisj : ∀ c₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ c₂ ∈ (Finset.univ : Finset (Fin 5)),
        c₁ ≠ c₂ → Disjoint (f c₁) (f c₂) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
        Finset.disjoint_left.mp (hN.disj_col c₁ c₂ hne)
          (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
    have hunion : E_v ∩ U = Finset.univ.biUnion f := by
      ext e
      simp only [E_v, U, f, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨heL, he2, hve⟩, c, hec⟩; exact ⟨c, hec, hve⟩
      · rintro ⟨c, hec, hve⟩
        have heL2 := (Finset.mem_filter.mp (hN.sub c hec))
        exact ⟨⟨heL2.1, heL2.2, hve⟩, c, hec⟩
    have hsum : (E_v ∩ U).card = ∑ c : Fin 5, (f c).card := by
      rw [hunion]; exact Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)
    have hpt : ∀ c : Fin 5, (f c).card =
        if (∃ e ∈ N c, v ∈ e) then 1 else 0 := by
      intro c
      split_ifs with hex
      · obtain ⟨e, hec, hve⟩ := hex
        have heq : f c = {e} := by
          ext e'; simp only [f, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he'c, hve'⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hN.match_ c e' he'c e hec hne) hve' hve
          · rintro rfl; exact ⟨hec, hve⟩
        rw [heq, Finset.card_singleton]
      · have hemp : f c = ∅ := by
          ext e'; simp only [f, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he'c, hve'⟩; exact hex ⟨e', he'c, hve'⟩
        rw [hemp, Finset.card_empty]
    rw [hsum]
    simp only [hpt, Finset.sum_boole, Nat.cast_id, hits]
  rw [hinter_eq] at hEU
  exact (Nat.add_comm _ _).trans hEU

private lemma hits_eq_hitsOther_add {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (v : Fin 12) :
    hits N v = hitsOther N c v + (if ∃ e ∈ N c, v ∈ e then 1 else 0) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e) (p := fun c' => c' ≠ c)
  have h1 : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => c' ≠ c) =
      Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h2 : ((Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c)).card =
      if ∃ e ∈ N c, v ∈ e then 1 else 0 := by
    split_ifs with hex
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = {c} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, Finset.mem_singleton]
        exact ⟨fun ⟨_, hxc⟩ => hxc, fun hxc => ⟨hxc ▸ hex, hxc⟩⟩
      rw [heq, Finset.card_singleton]
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not,
          Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact hex hx
      rw [heq, Finset.card_empty]
  rw [h1, h2] at hpart
  exact hpart.symm

private abbrev req6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12)) (v : Fin 12) : ℕ :=
  if v ∈ W then deg2 L v - 6 else 0

private abbrev remNeed (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  req6W L W v - hits N v

private abbrev needOther (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  req6W L W v - hitsOther N c v

private abbrev deficit6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, remNeed L W N v

private def weightFn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 20
  | _ => 400

private abbrev psiVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, weightFn (remNeed L W N v)

private abbrev totEdges (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ c : Fin 5, (N c).card

private abbrev scoreVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  1000000 * deficit6W L W N + 100 * psiVal L W N + totEdges N

private lemma totEdges_lt_40 (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) :
    totEdges N ≤ 30 := by
  have h1 : ∀ c : Fin 5, (N c).card ≤ 6 := by
    intro c
    have hsum : ∑ e ∈ N c, e.card = 2 * (N c).card := by
      calc ∑ e ∈ N c, e.card = ∑ _e ∈ N c, 2 := Finset.sum_congr rfl fun e he =>
            (Finset.mem_filter.mp (hN.sub c he)).2
        _ = 2 * (N c).card := by simp [mul_comm]
    have hbi : ∑ e ∈ N c, e.card = ((N c).biUnion id).card := by
      symm
      exact Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hN.match_ c e₁ he₁ e₂ he₂ hne)
    have hle12 : ((N c).biUnion id).card ≤ 12 := by
      calc ((N c).biUnion id).card ≤ (Finset.univ : Finset (Fin 12)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 12 := by simp
    omega
  calc totEdges N = ∑ c : Fin 5, (N c).card := rfl
    _ ≤ ∑ _c : Fin 5, 6 := Finset.sum_le_sum fun c _ => h1 c
    _ = 30 := by decide

private lemma psiVal_le_4800 (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) :
    psiVal L W N ≤ 4800 := by
  have hw : ∀ n, weightFn n ≤ 400 := by
    intro n; rcases n with _ | _ | _ | _ <;> simp [weightFn]
  calc psiVal L W N = ∑ v : Fin 12, weightFn (remNeed L W N v) := rfl
    _ ≤ ∑ _v : Fin 12, 400 := Finset.sum_le_sum fun v _ => hw _
    _ = 4800 := by decide

private lemma pre5Match_replace {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (c : Fin 5)
    (M : Finset (Finset (Fin 12)))
    (hMsub : M ⊆ L2 L)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e)
    (hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c')) :
    Pre5Match L c3 (Function.update N c M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsub
    · simpa [h] using hN.sub c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMmatch
    · simpa [h] using hN.match_ c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsupp
    · simpa [h] using hN.disj_supp c'
  · intro c₁ c₂ h12
    by_cases h1 : c₁ = c
    · subst h1; simpa [h12.symm] using hMdisj c₂ h12.symm
    · by_cases h2 : c₂ = c
      · subst h2; simpa [h1] using (hMdisj c₁ h1).symm
      · simpa [h1, h2] using hN.disj_col c₁ c₂ h12

private lemma hitsOther_update {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    hitsOther (Function.update N c M) c v = hitsOther N c v := by
  dsimp only [hitsOther]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, he, hve⟩; rw [Function.update_of_ne hne] at he; exact ⟨hne, e, he, hve⟩
  · rintro ⟨hne, e, he, hve⟩; exact ⟨hne, e, by rw [Function.update_of_ne hne]; exact he, hve⟩

private lemma remNeed_update_eq {L : Finset (Finset (Fin 12))} {W : Finset (Fin 12)}
    {N : Fin 5 → Finset (Finset (Fin 12))} (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    remNeed L W (Function.update N c M) v =
      needOther L W N c v - (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
  have h1 := hits_eq_hitsOther_add (N := Function.update N c M) c v
  simp only [hitsOther_update, Function.update_self] at h1
  dsimp only [remNeed, needOther]
  rw [h1, Nat.sub_sub]

private abbrev Residual (L : Finset (Finset (Fin 12)))
    (N : Fin 5 → Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L2 L \ Finset.univ.biUnion N

private lemma score_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N N' : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) (hN' : Pre5Match L c3 N')
    (hmin : ∀ N'', Pre5Match L c3 N'' → scoreVal L W N ≤ scoreVal L W N'')
    (hlt : deficit6W L W N' < deficit6W L W N) : False := by
  have hsc := hmin N' hN'
  have hpsi := psiVal_le_4800 L W N'
  have htot := totEdges_lt_40 L c3 hN'
  dsimp only [scoreVal] at hsc
  omega
private lemma insert_Ec_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N)
    (hmin : ∀ N', Pre5Match L c3 N' → scoreVal L W N ≤ scoreVal L W N')
    (c : Fin 5) {x y : Fin 12} (hxy : x ≠ y)
    (heL2 : ({x, y} : Finset (Fin 12)) ∈ L2 L)
    (hxfree : x ∈ freeSet L c3 c) (hyfree : y ∈ freeSet L c3 c)
    (hnotOther : ∀ c' : Fin 5, c' ≠ c → ({x, y} : Finset (Fin 12)) ∉ N c')
    (hxun : ¬ ∃ e ∈ N c, x ∈ e) (hyun : ¬ ∃ e ∈ N c, y ∈ e)
    (hxneed : 1 ≤ needOther L W N c x) : False := by
  let M := insert ({x, y} : Finset (Fin 12)) (N c)
  have hMsub : M ⊆ L2 L := Finset.insert_subset_iff.mpr ⟨heL2, hN.sub c⟩
  have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    have hdisj_xy : ∀ e ∈ N c, Disjoint ({x, y} : Finset (Fin 12)) e := fun e he => by
      rw [Finset.disjoint_left]; intro z hz hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxun ⟨e, he, hze⟩
      · exact hyun ⟨e, he, hze⟩
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact absurd rfl hne
    · exact hdisj_xy e₂ h2
    · exact (hdisj_xy e₁ h1).symm
    · exact hN.match_ c e₁ h1 e₂ h2 hne
  have hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heNc
    · rw [Finset.disjoint_right]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp hxfree).2
      · exact (Finset.mem_sdiff.mp hyfree).2
    · exact hN.disj_supp c e heNc
  have hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c') := by
    intro c' hc'
    rw [Finset.disjoint_left]; intro e he he'
    rcases Finset.mem_insert.mp he with rfl | heNc
    · exact hnotOther c' hc' he'
    · exact Finset.disjoint_left.mp (hN.disj_col c c' hc'.symm) heNc he'
  let N' := Function.update N c M
  have hN' := pre5Match_replace hN c M hMsub hMmatch hMsupp hMdisj
  have hle_all : ∀ v : Fin 12, remNeed L W N' v ≤ remNeed L W N v := by
    intro v
    have h1 := hits_eq_hitsOther_add (N := N) c v
    have h2 := hits_eq_hitsOther_add (N := N') c v
    dsimp only [N'] at h2
    simp only [hitsOther_update, Function.update_self] at h2
    have hsub : (if ∃ e ∈ N c, v ∈ e then 1 else 0) ≤ (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
      split_ifs with h1' h2'
      · exact le_rfl
      · exfalso; obtain ⟨e, he, hve⟩ := h1'; exact h2' ⟨e, Finset.mem_insert_of_mem he, hve⟩
      · exact Nat.zero_le 1
      · exact le_rfl
    dsimp only [remNeed, N']
    omega
  have hx_lt : remNeed L W N' x < remNeed L W N x := by
    have h1 := remNeed_update_eq (L := L) (W := W) (N := N) c M x
    have h2 := hits_eq_hitsOther_add (N := N) c x
    have hxrem : remNeed L W N x = needOther L W N c x := by
      dsimp only [remNeed, needOther]
      rw [h2, if_neg hxun, Nat.add_zero]
    rw [h1, if_pos ⟨{x, y}, Finset.mem_insert_self _ _, by simp⟩, hxrem]
    omega
  have hdef_lt : deficit6W L W N' < deficit6W L W N :=
    Finset.sum_lt_sum (fun v _ => hle_all v) ⟨x, Finset.mem_univ x, hx_lt⟩
  exact score_drop_absurd hN hN' hmin hdef_lt


private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev Matchings := Fin 5 → Space
private abbrev Free {L : Space} (c3 : ↑(L3 L) → Fin 5) (N : Matchings)
    (i : Fin 5) (v : Point) := v ∉ supp L c3 i ∧ ¬ ∃ e ∈ N i, v ∈ e

private abbrev MinScore (L : Space) (W : Block) (c3 : ↑(L3 L) → Fin 5) (N : Matchings) :=
  ∀ N', Pre5Match L c3 N' → scoreVal L W N ≤ scoreVal L W N'

private lemma pair_subset {α : Type*} [DecidableEq α] {x y : α} {b : Finset α}
    (hx : x ∈ b) (hy : y ∈ b) : ({x,y} : Finset α) ⊆ b := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact hx
  · rw [mem_singleton.mp hz]
    exact hy

private lemma pair_eq {b : Block} (hb : b.card = 2) {x : Point} (hx : x ∈ b) :
    ∃ y, x ≠ y ∧ b = {x,y} := by
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (b.erase x).card by
    rw [card_erase_of_mem hx, hb]; decide)
  have hne := (mem_erase.mp hy).1.symm
  exact ⟨y, hne, (eq_of_subset_of_card_le (pair_subset hx (mem_of_mem_erase hy))
    (by rw [hb, card_pair hne])).symm⟩

private lemma pair_disj {x y : Point} {b : Block} (hx : x ∉ b) (hy : y ∉ b) :
    Disjoint b ({x,y} : Block) := disjoint_right.mpr fun v hv => by
  rcases mem_insert.mp hv with rfl | hv
  · exact hx
  · rw [mem_singleton.mp hv]
    exact hy

private lemma one_color_pair {L : Space} {c3 : ↑(L3 L) → Fin 5} {N : Matchings}
    (hN : Pre5Match L c3 N) {i : Fin 5} {e : Block} (he : e ∈ N i)
    {v : Point} (hv : v ∈ e) {f : Block} (hf : f ∈ N i) (hvf : v ∈ f) : f = e := by
  by_contra hne
  exact disjoint_left.mp (hN.match_ i f hf e he hne) hvf hv

private lemma hit_lower {N : Matchings} {T : Finset (Fin 5)} {v : Point}
    (h : ∀ i ∈ T, ∃ e ∈ N i, v ∈ e) : T.card ≤ hits N v :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩

private lemma hit_positive {N : Matchings} {i : Fin 5} {v : Point}
    (h : ∃ e ∈ N i, v ∈ e) : 1 ≤ hits N v := by
  simpa using hit_lower (T := {i}) (by simpa using h)

private lemma residual_mem {L : Space} {N : Matchings} {e : Block} :
    e ∈ Residual L N ↔ e ∈ L2 L ∧ ∀ i, e ∉ N i := by
  simp [Residual]

set_option maxHeartbeats 600000 in
private lemma score_change {L : Space} {W : Block} {N : Matchings} {x y : Point}
    (hxy : x ≠ y) {N' : Matchings} (ha : remNeed L W N' x + 1 = remNeed L W N x)
    (hb : remNeed L W N' y ≤ remNeed L W N y + 1)
    (help : ∀ v, v ≠ x → v ≠ y → remNeed L W N' v ≤ remNeed L W N v)
    (hgap : remNeed L W N y + 1 < remNeed L W N x)
    (hmax : remNeed L W N x ≤ 3) (hs : totEdges N' = totEdges N) :
    scoreVal L W N' < scoreVal L W N := by
  have hpart (f : Point → ℕ) : (∑ v, f v) =
      (∑ v ∈ (univ.erase x).erase y, f v) + f y + f x := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩), sum_erase_add _ _ (mem_univ x)]
  have hother : (∑ v ∈ (univ.erase x).erase y, remNeed L W N' v) ≤
      ∑ v ∈ (univ.erase x).erase y, remNeed L W N v :=
    sum_le_sum fun v hv => help v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
  have hmono : Monotone weightFn := by
    intro a b h
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp [weightFn] at * <;> omega
  have hotherW : (∑ v ∈ (univ.erase x).erase y, weightFn (remNeed L W N' v)) ≤
      ∑ v ∈ (univ.erase x).erase y, weightFn (remNeed L W N v) :=
    sum_le_sum fun v hv => hmono (help v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1)
  have hdiff : weightFn (remNeed L W N' x) + weightFn (remNeed L W N' y) <
      weightFn (remNeed L W N x) + weightFn (remNeed L W N y) := by
    have hs' (a b c d : ℕ) (ha : a + 1 = c) (hb : b ≤ d + 1)
        (hgap : d + 1 < c) (hmax : c ≤ 3) :
        weightFn a + weightFn b < weightFn c + weightFn d := by
      have hd1 : d ≤ 1 := by omega
      have hc2 : c = 2 ∨ c = 3 := by omega
      rcases hc2 with rfl | rfl
      · have ha1 : a = 1 := by omega
        have hd0 : d = 0 := by omega
        have hb1 : b ≤ 1 := by omega
        subst a; subst d
        interval_cases b <;> decide
      · have ha2 : a = 2 := by omega
        have hb2 : b ≤ 2 := by omega
        subst a
        interval_cases d <;> interval_cases b <;> decide
    exact hs' _ _ _ _ ha hb hgap hmax
  dsimp only [scoreVal, deficit6W, psiVal]
  rw [hpart (fun v => remNeed L W N' v), hpart (fun v => remNeed L W N v),
    hpart (fun v => weightFn (remNeed L W N' v)), hpart (fun v => weightFn (remNeed L W N v)), hs]
  omega

private lemma swap_bound {L : Space} {W : Block} {c3 : ↑(L3 L) → Fin 5}
    {N : Matchings} (hN : Pre5Match L c3 N) (hmin : MinScore L W c3 N)
    {i : Fin 5} {x y z : Point} (hx : Free c3 N i x) (hxy : x ≠ y)
    (hres : ({x,y} : Block) ∈ Residual L N) (hyz : y ≠ z)
    (hedge : ({y,z} : Block) ∈ N i) (hneed : 1 ≤ remNeed L W N x)
    (hmax : remNeed L W N x ≤ 3) :
    remNeed L W N x ≤ remNeed L W N z + 1 := by
  by_contra! hgap
  let e : Block := {x,y}
  let f : Block := {y,z}
  let M := insert e ((N i).erase f)
  have hrest := residual_mem.mp hres
  have hxz : x ≠ z := fun h => hx.2 ⟨f, hedge, by simp [f, h]⟩
  have hfresh : e ∉ N i := hrest.2 i
  have hyS : y ∉ supp L c3 i :=
    fun hy => disjoint_left.mp (hN.disj_supp i f hedge) hy (by simp [f])
  have hdis (g : Block) (hg : g ∈ (N i).erase f) : Disjoint e g := by
    apply (pair_disj (fun h => hx.2 ⟨g, mem_of_mem_erase hg, h⟩) ?_).symm
    intro hy
    exact (mem_erase.mp hg).1 (one_color_pair hN hedge (by simp [f]) (mem_of_mem_erase hg) hy)
  let N' := Function.update N i M
  have hN' : Pre5Match L c3 N' := by
    apply pre5Match_replace hN i M
    · exact insert_subset_iff.mpr ⟨hrest.1, fun g hg => hN.sub i (mem_of_mem_erase hg)⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact hdis _ hb
      · exact (hdis _ ha).symm
      · exact hN.match_ i _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) hab
    · intro g hg
      rcases mem_insert.mp hg with rfl | hg
      · exact pair_disj hx.1 hyS
      · exact hN.disj_supp i _ (mem_of_mem_erase hg)
    · intro j hj
      apply disjoint_left.mpr
      intro g hg hgj
      rcases mem_insert.mp hg with rfl | hg
      · exact hrest.2 j hgj
      · exact disjoint_left.mp (hN.disj_col i j hj.symm) (mem_of_mem_erase hg) hgj
  have hbefore (v : Point) : remNeed L W N v =
      needOther L W N i v - (if ∃ e ∈ N i, v ∈ e then 1 else 0) := by
    dsimp only [remNeed, needOther]
    rw [hits_eq_hitsOther_add i v, Nat.sub_sub]
  have hafter (v : Point) : remNeed L W N' v =
      needOther L W N i v - (if ∃ e ∈ M, v ∈ e then 1 else 0) :=
    remNeed_update_eq i M v
  have hxdeal : remNeed L W N' x + 1 = remNeed L W N x := by
    rw [hbefore, if_neg hx.2] at hneed
    rw [hbefore, if_neg hx.2, hafter, if_pos ⟨e, mem_insert_self _ _, by simp [e]⟩]
    omega
  have hzdeal : remNeed L W N' z ≤ remNeed L W N z + 1 := by
    rw [hbefore, if_pos ⟨f, hedge, by simp [f]⟩, hafter]
    split_ifs <;> omega
  have hrest_need (v : Point) (hvx : v ≠ x) (hvz : v ≠ z) :
      remNeed L W N' v ≤ remNeed L W N v := by
    rw [hbefore, hafter]
    by_cases h2 : ∃ g ∈ N i, v ∈ g
    · obtain ⟨g, hg, hv⟩ := h2
      have h1 : ∃ g ∈ M, v ∈ g := by
        by_cases hgf : g = f
        · subst g
          have hvy : v = y := by simpa [f, hvz] using hv
          exact ⟨e, mem_insert_self _ _, by simp [e, hvy]⟩
        · exact ⟨g, mem_insert_of_mem (mem_erase.mpr ⟨hgf, hg⟩), hv⟩
      simp only [if_pos h1, if_pos (show ∃ g ∈ N i, v ∈ g from ⟨g, hg, hv⟩), le_rfl]
    · simp only [if_neg h2, Nat.sub_zero]
      exact Nat.sub_le _ _
  have hMc : M.card = (N i).card := by
    rw [card_insert_of_notMem (fun h => hfresh (mem_of_mem_erase h)), card_erase_add_one hedge]
  have htot : totEdges N' = totEdges N := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simpa [N'] using hMc
    · simp [N', Function.update_of_ne hj]
  exact (not_lt_of_ge (hmin N' hN')) (score_change hxz hxdeal hzdeal hrest_need hgap hmax htot)

private lemma hit_or_support {L : Space} {W : Block} {c3 : ↑(L3 L) → Fin 5}
    {N : Matchings} (hN : Pre5Match L c3 N) (hmin : MinScore L W c3 N)
    {i : Fin 5} {x y : Point} (hx : Free c3 N i x) (hxy : x ≠ y)
    (he : ({x,y} : Block) ∈ Residual L N) (hd : 1 ≤ remNeed L W N x) :
    y ∈ supp L c3 i ∨ ∃ e ∈ N i, y ∈ e := by
  by_contra! h
  apply insert_Ec_drop_absurd hN hmin i hxy (residual_mem.mp he).1
      (mem_sdiff.mpr ⟨mem_univ _, hx.1⟩) (mem_sdiff.mpr ⟨mem_univ _, h.1⟩)
      (fun j _ => (residual_mem.mp he).2 j) hx.2 (fun ⟨e, he, hy⟩ => h.2 e he hy)
  have hhit := hits_eq_hitsOther_add (N := N) i x
  rw [if_neg hx.2, Nat.add_zero] at hhit
  simpa only [remNeed, needOther, hhit] using hd

private lemma pair_outside {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {x y : Point} (hne : x ≠ y) {A : Block} (hAL : A ∈ L) (hA : 3 ≤ A.card)
    (hx : x ∈ A) (he : ({x,y} : Block) ∈ L2 L) : y ∉ A := by
  intro hy
  obtain ⟨heL, he2⟩ := mem_filter.mp he
  have hne' : ({x,y} : Block) ≠ A := by intro h; rw [h] at he2; omega
  have hinter := hlin {x,y} heL A hAL hne'
  have hc := card_le_card (subset_inter (Subset.rfl : ({x,y} : Block) ⊆ _) (pair_subset hx hy))
  rw [card_pair hne] at hc
  omega

private abbrev neighbors (L : Space) (N : Matchings) (x : Point) : Block :=
  univ.filter fun y => x ≠ y ∧ ({x,y} : Block) ∈ Residual L N

private lemma neighbors_card (L : Space) (N : Matchings) (x : Point) :
    (neighbors L N x).card = remDeg L N x := by
  refine card_bij (fun y _ => ({x,y} : Block)) ?_ ?_ ?_
  · intro y hy
    have h := (mem_filter.mp hy).2.2
    obtain ⟨⟨he, h2⟩, hn⟩ := mem_sdiff.mp h |>.imp_left mem_filter.mp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, h2, by simp⟩, hn⟩
  · intro y hy z hz heq
    have hyx := (mem_filter.mp hy).2.1
    have hzx := (mem_filter.mp hz).2.1
    have hm : y ∈ ({x,z} : Block) := heq ▸ (by simp : y ∈ ({x,y} : Block))
    simpa [hyx.symm] using hm
  · intro e he
    obtain ⟨⟨heL, he2, hx⟩, hN⟩ := mem_sdiff.mp he |>.imp_left mem_filter.mp
    obtain ⟨y, hxy, rfl⟩ := pair_eq he2 hx
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hxy,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, hN⟩⟩, rfl⟩

private lemma need_at_outside {L : Space} {B : Block} {N : Matchings} {v : Point}
    (hv : v ∉ B) : remNeed L (univ \ B) N v = deg2 L v - 6 - hits N v := by
  simp only [remNeed, req6W, mem_sdiff, mem_univ, true_and, hv, not_false_eq_true, if_true]

private lemma need_at_inside {L : Space} {B : Block} {N : Matchings} {v : Point}
    (hv : v ∈ B) : remNeed L (univ \ B) N v = 0 := by
  simp [remNeed, req6W, hv]

private lemma block_support {L : Space} {c3 : ↑(L3 L) → Fin 5}
    (a : L3 L) : a.val ⊆ supp L c3 (c3 a) :=
  fun v hv => (mem_supp_iff L c3 (c3 a) v).mpr ⟨a.val, a.property, hv, rfl⟩

private lemma same_color_disj {L : Space} {c3 : ↑(L3 L) → Fin 5}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {a b : L3 L} (hne : a ≠ b) (hab : c3 a = c3 b) : Disjoint a.val b.val := by
  apply disjoint_left.mpr
  intro v hv1 hv2
  exact hc _ _ hne ⟨v, mem_inter.mpr ⟨hv1, hv2⟩⟩ hab

private structure Frame (L : Space) (B : Block) : Prop where
  size : ∀ a ∈ L, 2 ≤ a.card
  lin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  cov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  full : ((L3 L).biUnion id).card = 12
  bigCard : (L3 L).card ≤ 11
  pent : B ∈ L3 L
  pentCard : B.card = 5

private lemma low_of_two {L : Space} {B : Block} (h : Frame L B) {a b : L3 L}
    (hne : a ≠ b) {v : Point} (ha : v ∈ a.val) (hb : v ∈ b.val) : deg2 L v ≤ 7 := by
  by_contra! hn
  have h1 := (E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L h.size h.lin h.cov h.full v hn).1
  let T := (L3 L).filter (fun b => v ∈ b)
  have hsub : ({a.val,b.val} : Space) ⊆ T :=
    pair_subset (mem_filter.mpr ⟨a.property, ha⟩) (mem_filter.mpr ⟨b.property, hb⟩)
  have hc := card_le_card hsub
  rw [card_pair (fun he => hne (Subtype.ext he))] at hc
  change T.card = 1 at h1
  omega

private lemma two_hit_limit {L : Space} {B : Block} (h : Frame L B) {N : Matchings}
    {x z : Point} (hx : 2 ≤ remNeed L (univ \ B) N x)
    (hz : remNeed L (univ \ B) N x ≤ remNeed L (univ \ B) N z + 1)
    (hh : 1 ≤ hits N z) :
    z ∉ B ∧ 8 ≤ deg2 L z ∧ hits N z ≤ 2 := by
  have hzB : z ∉ B := fun hzB => by rw [need_at_inside hzB] at hz; omega
  rw [need_at_outside hzB] at hz
  have h9 := deg2_le_9 L h.size h.lin h.cov h.full z
  exact ⟨hzB, by omega, by omega⟩

private abbrev outside (B R : Block) (x : Point) : Block := (univ \ B).erase x \ R

private abbrev blockers (L : Space) (B R : Block) (N : Matchings) (x : Point) (i : Fin 5) :
    Block := (outside B R x).filter fun z => 8 ≤ deg2 L z ∧ hits N z ≤ 2 ∧ ∃ e ∈ N i, z ∈ e

private lemma across_match_outside {L : Space} {B : Block} (h : Frame L B)
    {c3 : ↑(L3 L) → Fin 5} {N : Matchings} (hN : Pre5Match L c3 N)
    (hmin : MinScore L (univ \ B) c3 N)
    {i : Fin 5} {x y z : Point} (hfx : Free c3 N i x) (hy : y ∈ B)
    (hyz : y ≠ z) (he : ({y,z} : Block) ∈ N i)
    (hneed : 2 ≤ remNeed L (univ \ B) N x) (hmax : remNeed L (univ \ B) N x ≤ 3) :
    z ∈ outside B (neighbors L N x) x := by
  have hzB := pair_outside h.lin hyz (mem_filter.mp h.pent).1
    (by rw [h.pentCard]; decide) hy (hN.sub _ he)
  have hzx : z ≠ x := fun heq => hfx.2 ⟨_, he, by simp [heq]⟩
  refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨mem_univ _, hzB⟩⟩, ?_⟩
  intro hr
  obtain ⟨hxz, hres⟩ := (mem_filter.mp hr).2
  have hes : ({z,y} : Block) ∈ N i := by rw [pair_comm]; exact he
  have hbound := swap_bound hN hmin hfx hxz hres hyz.symm hes (by omega) hmax
  rw [need_at_inside hy] at hbound
  omega

private lemma across_cover {L : Space} {B : Block} (h : Frame L B)
    {c3 : ↑(L3 L) → Fin 5} {N : Matchings} (hN : Pre5Match L c3 N)
    (hmin : MinScore L (univ \ B) c3 N)
    {i : Fin 5} {x : Point} (hfx : Free c3 N i x)
    (hx : 2 ≤ remNeed L (univ \ B) N x) (hxmax : remNeed L (univ \ B) N x ≤ 3)
    {y : Point} (hy : y ∈ B ∩ neighbors L N x) :
    y ∈ supp L c3 i ∨ ∃ z ∈ blockers L B (neighbors L N x) N x i, ({y,z} : Block) ∈ N i := by
  obtain ⟨hyB, hyr⟩ := mem_inter.mp hy
  obtain ⟨hxy, hres⟩ := (mem_filter.mp hyr).2
  rcases hit_or_support hN hmin hfx hxy hres (by omega) with hs | ⟨e, he, hye⟩
  · exact Or.inl hs
  · obtain ⟨z, hyz, rfl⟩ := pair_eq (mem_filter.mp (hN.sub _ he)).2 hye
    have ho := across_match_outside h hN hmin hfx hyB hyz he hx hxmax
    have hb := swap_bound hN hmin hfx hxy hres hyz he (by omega) hxmax
    obtain ⟨_, hz8, hzhit⟩ := two_hit_limit h hx hb (hit_positive ⟨_, he, by simp⟩)
    exact Or.inr ⟨z, mem_filter.mpr ⟨ho, hz8, hzhit, _, he, by simp⟩, he⟩

/-- Count the outside points occupied by blocks covering distinct pentad points. -/
private lemma packing {L : Space} {B : Block} (h : Frame L B)
    {c3 : ↑(L3 L) → Fin 5}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {N : Matchings} (hN : Pre5Match L c3 N)
    {i : Fin 5} (hi : i ≠ c3 ⟨B, h.pent⟩) {x : Point} (hfx : Free c3 N i x) (hxB : x ∉ B)
    {T K : Block} (hTB : T ⊆ B) (hKB : Disjoint K B)
    (hcov : ∀ y ∈ T, y ∈ supp L c3 i ∨ ∃ z ∈ K, ({y,z} : Block) ∈ N i) :
    2 * T.card ≤ 6 + K.card ∧
    (T.card = 3 → K.card = 0 → (univ \ B).erase x ⊆ supp L c3 i) := by
  classical
  let C := colBlocks L c3 i ∪ N i
  have hdC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · obtain ⟨ha, hia⟩ := (mem_colBlocks_iff L c3 i a).mp ha
      obtain ⟨hb, hib⟩ := (mem_colBlocks_iff L c3 i b).mp hb
      exact same_color_disj hc (fun he => hab (congrArg Subtype.val he)) (hia.trans hib.symm)
    · exact disjoint_left.mpr fun v hva hvb =>
        disjoint_left.mp (hN.disj_supp _ _ hb) (mem_biUnion.mpr ⟨a, ha, hva⟩) hvb
    · exact (disjoint_left.mpr fun v hvb hva =>
        disjoint_left.mp (hN.disj_supp _ _ ha) (mem_biUnion.mpr ⟨b, hb, hvb⟩) hva).symm
    · exact hN.match_ i a ha b hb hab
  have hCnot (a : Block) (ha : a ∈ C) : x ∉ a := by
    rcases mem_union.mp ha with ha | ha
    · exact fun hx => hfx.1 (mem_biUnion.mpr ⟨a, ha, hx⟩)
    · exact fun hx => hfx.2 ⟨a, ha, hx⟩
  have hchoose (y : T) : ∃ a ∈ C, y.val ∈ a ∧
      (3 ≤ a.card ∨ ∃ z ∈ K, a = {y.val,z}) := by
    rcases hcov y y.property with hs | ⟨z, hz, he⟩
    · obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hs
      have ha3 := (mem_filter.mp ((mem_colBlocks_iff L c3 i a).mp ha).choose).2
      exact ⟨a, mem_union_left _ ha, hya, Or.inl ha3⟩
    · exact ⟨{y.val,z}, mem_union_right _ he, by simp, Or.inr ⟨z, hz, rfl⟩⟩
  choose f hfC hfy hfshape using hchoose
  have hint (a : Block) (ha : a ∈ C) : (a ∩ B).card ≤ 1 := by
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨haL, haC⟩ := (mem_colBlocks_iff L c3 i a).mp ha
      exact h.lin a (mem_filter.mp haL).1 B (mem_filter.mp h.pent).1 (by
        intro he; subst a; exact hi haC.symm)
    · obtain ⟨haL, ha2⟩ := mem_filter.mp (hN.sub _ ha)
      exact h.lin a haL B (mem_filter.mp h.pent).1 (by
        intro he; subst a; have := h.pentCard; omega)
  have huniq : Function.Injective f := by
    intro y z he
    by_contra hne
    have hv : y.val ≠ z.val := fun hc => hne (Subtype.ext hc)
    have hh := card_le_card (pair_subset (mem_inter.mpr ⟨hfy y, hTB y.property⟩)
      (mem_inter.mpr ⟨he.symm ▸ hfy z, hTB z.property⟩))
    rw [card_pair hv] at hh
    have := hint _ (hfC y)
    omega
  let D := T.attach.image f
  have hDcard : D.card = T.card := by simp [D, card_image_of_injective, huniq]
  have hDC : D ⊆ C := fun a ha => by
    obtain ⟨y, _, rfl⟩ := mem_image.mp ha
    exact hfC y
  let P := D.filter (fun a => a.card < 3)
  have hpf (a : P) : ∃ z ∈ K, z ∈ a.val := by
    have haD := (mem_filter.mp a.property).1
    obtain ⟨y, _, he⟩ := mem_image.mp haD
    rcases hfshape y with h3 | ⟨z, hz, h⟩
    · have hlt := (mem_filter.mp a.property).2
      rw [← he] at hlt
      omega
    · exact ⟨z, hz, by rw [← he, h]; simp⟩
  choose g hgK hga using hpf
  have hP : P.card ≤ K.card := by
    rw [← card_attach]
    apply card_le_card_of_injOn g (fun a _ => hgK a)
    intro a _ b _ he
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hdC _ (hDC (mem_filter.mp a.property).1)
      _ (hDC (mem_filter.mp b.property).1) hne) (hga a) (he ▸ hga b)
  let V := D.biUnion (fun a => a \ B)
  have hVsub : V ⊆ (univ \ B).erase x := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
    obtain ⟨hv, hvB⟩ := mem_sdiff.mp hva
    exact mem_erase.mpr ⟨fun he => hCnot a (hDC ha) (he ▸ hv),
      mem_sdiff.mpr ⟨mem_univ _, hvB⟩⟩
  have hUcard : ((univ \ B).erase x : Block).card = 6 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hxB⟩),
      card_sdiff_of_subset (subset_univ _), card_fin, h.pentCard]
  have hVcard : V.card = ∑ a ∈ D, (a \ B).card := by
    apply card_biUnion
    intro a ha b hb hne
    exact (hdC _ (hDC ha) _ (hDC hb) hne).mono sdiff_subset sdiff_subset
  have hVle := card_le_card hVsub
  rw [hUcard] at hVle
  have hsum : 2 * D.card ≤ V.card + P.card := by
    have hle : ∑ a ∈ D, 2 ≤ ∑ a ∈ D, ((a \ B).card + if a.card < 3 then 1 else 0) := by
      apply sum_le_sum
      intro a ha
      have hi' := hint _ (hDC ha)
      have hh := card_sdiff_add_card_inter a B
      have hs : 2 ≤ a.card := by
        rcases mem_union.mp (hDC ha) with ha | ha
        · have ht := (mem_filter.mp ((mem_colBlocks_iff L c3 i a).mp ha).choose).2
          omega
        · rw [(mem_filter.mp (hN.sub _ ha)).2]
      split_ifs <;> omega
    simpa [hVcard, P, sum_add_distrib, sum_boole, mul_comm] using hle
  refine ⟨by omega, fun hT hK => ?_⟩
  have hVeq : V = (univ \ B).erase x := eq_of_subset_of_card_le hVsub (by omega)
  intro z hz
  obtain ⟨a, ha, hza⟩ := mem_biUnion.mp (hVeq ▸ hz)
  have ha3 : ¬ a.card < 3 := fun hlt => by
    have hp : P.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hlt⟩⟩
    have := card_pos.mpr hp
    omega
  have haC : a ∈ colBlocks L c3 i := by
    rcases mem_union.mp (hDC ha) with hc | hn
    · exact hc
    · exact (ha3 (by rw [(mem_filter.mp (hN.sub _ hn)).2]; decide)).elim
  exact mem_biUnion.mpr ⟨a, haC, (mem_sdiff.mp hza).1⟩

/-- Reassign one matching edge while preserving the residual graph and the score. -/
private lemma move_edge {L : Space} {B : Block} {c3 : ↑(L3 L) → Fin 5} {N : Matchings}
    (hN : Pre5Match L c3 N) (hmin : MinScore L (univ \ B) c3 N)
    {i j : Fin 5} (hij : i ≠ j) {x p : Point}
    (he : ({x,p} : Block) ∈ N i) (hfx : Free c3 N j x) (hfp : Free c3 N j p)
    (hxs : x ∉ supp L c3 i) :
    ∃ N', Pre5Match L c3 N' ∧ MinScore L (univ \ B) c3 N' ∧
      neighbors L N' x = neighbors L N x ∧ hits N' = hits N ∧ Free c3 N' i x ∧
      ∀ k z, z ≠ x → z ≠ p → ((∃ a ∈ N' k, z ∈ a) ↔ ∃ a ∈ N k, z ∈ a) := by
  let e : Block := {x,p}
  let N₀ := Function.update N i ((N i).erase e)
  let N' := Function.update N₀ j (insert e (N j))
  have hi₀ : N₀ i = (N i).erase e := by simp [N₀]
  have hall₀ (k : Fin 5) (hk : k ≠ i) : N₀ k = N k := Function.update_of_ne hk _ _
  have hj' : N' j = insert e (N j) := by simp [N']
  have hi' : N' i = (N i).erase e := (Function.update_of_ne hij _ _).trans hi₀
  have hk' (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) : N' k = N k :=
    (Function.update_of_ne hkj _ _).trans (hall₀ k hki)
  have h₀ : Pre5Match L c3 N₀ := by
    apply pre5Match_replace hN i
    · exact fun a ha => hN.sub _ (mem_of_mem_erase ha)
    · exact fun a ha b hb hab => hN.match_ _ a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
    · exact fun a ha => hN.disj_supp _ a (mem_of_mem_erase ha)
    · exact fun k hk => (hN.disj_col i k hk.symm).mono (erase_subset _ _) Subset.rfl
  have hnew : Pre5Match L c3 N' := by
    apply pre5Match_replace h₀ j
    · exact insert_subset_iff.mpr ⟨hN.sub _ he, hN.sub _⟩
    · have hd (b : Block) (hb : b ∈ N j) : Disjoint e b :=
        (pair_disj (fun h => hfx.2 ⟨b, hb, h⟩) (fun h => hfp.2 ⟨b, hb, h⟩)).symm
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · exact hd b hb
      · exact (hd a ha).symm
      · exact hN.match_ _ a ha b hb hab
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact pair_disj hfx.1 hfp.1
      · exact hN.disj_supp _ _ ha
    · intro k hk
      apply disjoint_left.mpr
      intro a ha hak
      rcases mem_insert.mp ha with rfl | ha
      · by_cases hki : k = i
        · subst k; rw [hi₀] at hak; exact (mem_erase.mp hak).1 rfl
        · rw [hall₀ _ hki] at hak
          exact disjoint_left.mp (hN.disj_col i k (fun h => hki h.symm)) he hak
      · exact disjoint_left.mp (h₀.disj_col j k hk.symm) (by rwa [hall₀ _ hij.symm]) hak
  have hUnion : (univ : Finset (Fin 5)).biUnion N' = univ.biUnion N := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst k; rw [hi'] at hk; exact ⟨i, mem_of_mem_erase hk⟩
      · by_cases hkj : k = j
        · subst k; rw [hj'] at hk
          rcases mem_insert.mp hk with rfl | hk
          · exact ⟨i, he⟩
          · exact ⟨j, hk⟩
        · exact ⟨k, hk' _ hki hkj ▸ hk⟩
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst k
        by_cases hae : a = e
        · subst a; exact ⟨j, hj'.symm ▸ mem_insert_self _ _⟩
        · exact ⟨i, hi'.symm ▸ mem_erase.mpr ⟨hae, hk⟩⟩
      · by_cases hkj : k = j
        · subst k; exact ⟨j, hj'.symm ▸ mem_insert_of_mem hk⟩
        · exact ⟨k, (hk' _ hki hkj).symm ▸ hk⟩
  have hrem (z : Point) : remDeg L N' z = remDeg L N z := by simp only [remDeg, hUnion]
  have hhit : hits N' = hits N := by
    funext z
    have h1 := remDeg_add_hits hnew z
    have h2 := remDeg_add_hits hN z
    rw [hrem] at h1
    omega
  have htot : totEdges N' = totEdges N := by
    have hc (M : Matchings) (hM : Pre5Match L c3 M) :
        ((univ : Finset (Fin 5)).biUnion M).card = totEdges M :=
      card_biUnion fun a _ b _ hab => hM.disj_col a b hab
    rw [← hc _ hnew, ← hc _ hN, hUnion]
  have hScore : scoreVal L (univ \ B) N' = scoreVal L (univ \ B) N := by
    have hh (z : Point) := congrFun hhit z
    simp only [scoreVal, deficit6W, psiVal, remNeed, hh, htot]
  refine ⟨N', hnew, fun M hM => hScore.trans_le (hmin M hM), ?_, hhit, ⟨hxs, ?_⟩, ?_⟩
  · simp only [neighbors, Residual, hUnion]
  · rintro ⟨a, ha, hxa⟩
    rw [hi'] at ha
    exact (mem_erase.mp ha).1 (one_color_pair hN he (by simp) (mem_of_mem_erase ha) hxa)
  · intro k z hzx hzp
    have hze : z ∉ e := by simp [e, hzx, hzp]
    by_cases hki : k = i
    · subst k
      rw [hi']
      exact ⟨fun ⟨a, ha, hz⟩ => ⟨a, mem_of_mem_erase ha, hz⟩,
        fun ⟨a, ha, hz⟩ => ⟨a, mem_erase.mpr ⟨fun he => hze (he ▸ hz), ha⟩, hz⟩⟩
    · by_cases hkj : k = j
      · subst k
        rw [hj']
        constructor
        · rintro ⟨a, ha, hza⟩
          rcases mem_insert.mp ha with rfl | ha
          · exact (hze hza).elim
          · exact ⟨a, ha, hza⟩
        · exact fun ⟨a, ha, hz⟩ => ⟨a, mem_insert_of_mem ha, hz⟩
      · rw [hk' k hki hkj]

/-- Three saturated colors exhaust the large blocks other than the two fixed blocks. -/
private lemma full_lanes_finish {L : Space} {B : Block} (h : Frame L B)
    {c3 : ↑(L3 L) → Fin 5}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {N : Matchings} (hN : Pre5Match L c3 N) (hmin : MinScore L (univ \ B) c3 N)
    (A : L3 L) (hAB : c3 A ≠ c3 ⟨B, h.pent⟩) {x : Point}
    (hfx : Free c3 N (c3 ⟨B, h.pent⟩) x)
    (hx : 2 ≤ remNeed L (univ \ B) N x) (hxmax : remNeed L (univ \ B) N x ≤ 3)
    (hr : 8 ≤ (neighbors L N x).card)
    (J : Finset (Fin 5)) (hJ : J.card = 3)
    (hj : ∀ i ∈ J, i ≠ c3 A ∧ i ≠ c3 ⟨B, h.pent⟩)
    (Q : Block) (hQ : Q.card = 3) (hQB : Q ⊆ B)
    (hS : ∀ i ∈ J, Q ⊆ supp L c3 i ∧ (univ \ B).erase x ⊆ supp L c3 i) :
    False := by
  classical
  let T := J.biUnion (colBlocks L c3)
  have hlim (i : Fin 5) (hi : i ∈ J) : 3 ≤ (colBlocks L c3 i).card := by
    have hcov (y : Q) : ∃ a ∈ colBlocks L c3 i, y.val ∈ a :=
      mem_biUnion.mp ((hS i hi).1 y.property)
    choose f hf hfY using hcov
    rw [← hQ, ← card_attach]
    apply card_le_card_of_injOn f (fun y _ => hf y)
    intro y _ z _ he
    apply Subtype.ext
    by_contra hne
    have ha := ((mem_colBlocks_iff L c3 i (f y)).mp (hf y)).choose_spec
    have haL := (mem_filter.mp ((mem_colBlocks_iff L c3 i (f y)).mp (hf y)).choose).1
    have hab : f y ≠ B := by
      intro heq
      have he' : (⟨f y, ((mem_colBlocks_iff L c3 i (f y)).mp (hf y)).choose⟩ : L3 L) =
          ⟨B, h.pent⟩ := Subtype.ext heq
      exact (hj i hi).2 (ha.symm.trans (congrArg c3 he'))
    have hc := h.lin (f y) haL B (mem_filter.mp h.pent).1 hab
    have h2 := card_le_card (pair_subset (mem_inter.mpr ⟨hfY y, hQB y.property⟩)
      (mem_inter.mpr ⟨he.symm ▸ hfY z, hQB z.property⟩))
    rw [card_pair hne] at h2
    omega
  have hTcard : 9 ≤ T.card := by
    have heq : T.card = ∑ i ∈ J, (colBlocks L c3 i).card := by
      apply card_biUnion
      intro i _ j _ hne
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨ha, hai⟩ := (mem_colBlocks_iff L c3 i a).mp ha
      obtain ⟨hb, haj⟩ := (mem_colBlocks_iff L c3 j a).mp hb
      exact hne (hai.symm.trans haj)
    rw [heq]
    have hle : ∑ _i ∈ J, 3 ≤ ∑ i ∈ J, (colBlocks L c3 i).card :=
      sum_le_sum fun i hi => hlim i hi
    simpa [hJ] using hle
  have hsub : T ⊆ ((L3 L).erase B).erase A.val := by
    intro a ha
    obtain ⟨i, hi, ha⟩ := mem_biUnion.mp ha
    obtain ⟨ha, hai⟩ := (mem_colBlocks_iff L c3 i a).mp ha
    exact mem_erase.mpr ⟨fun he => (hj i hi).1
      (hai.symm.trans (congrArg c3 (Subtype.ext he : (⟨a, ha⟩ : L3 L) = A))),
      mem_erase.mpr ⟨fun he => (hj i hi).2
        (hai.symm.trans (congrArg c3 (Subtype.ext he : (⟨a, ha⟩ : L3 L) = ⟨B, h.pent⟩))), ha⟩⟩
  have hAne : A.val ≠ B := fun he => hAB (congrArg c3 (Subtype.ext he))
  have hcap : (((L3 L).erase B).erase A.val).card ≤ 9 := by
    have h1 := card_erase_add_one h.pent
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hAne, A.property⟩)
    have := h.bigCard
    omega
  have hTall := eq_of_subset_of_card_le hsub (by omega)
  have hSlim : supp L c3 (c3 ⟨B, h.pent⟩) ⊆ B := by
    intro y hy
    obtain ⟨b, hb, hy, hcol⟩ := (mem_supp_iff L c3 _ y).mp hy
    by_contra hyB
    have hbB : b ≠ B := fun he => hyB (he ▸ hy)
    have hbA : b ≠ A.val := fun he => hAB
      ((congrArg c3 (Subtype.ext he : (⟨b, hb⟩ : L3 L) = A)).symm.trans hcol)
    have hbT : b ∈ T := hTall.symm ▸ (mem_erase.mpr ⟨hbA, mem_erase.mpr ⟨hbB, hb⟩⟩)
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.mp hbT
    obtain ⟨hb', hbi'⟩ := (mem_colBlocks_iff L c3 i b).mp hbi
    exact (hj i hi).2 (hbi'.symm.trans hcol)
  have hlo (z : Point) (hz : z ∈ (univ \ B).erase x) : deg2 L z ≤ 7 := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < J.card by omega)
    obtain ⟨j, hj'⟩ := card_pos.mp (show 0 < (J.erase i).card by rw [card_erase_of_mem hi, hJ]; decide)
    obtain ⟨a, ha, hza, hai⟩ := (mem_supp_iff L c3 i z).mp ((hS i hi).2 hz)
    obtain ⟨b, hb, hzb, hbj⟩ := (mem_supp_iff L c3 j z).mp
      ((hS j (mem_of_mem_erase hj')).2 hz)
    exact low_of_two h (fun he => (mem_erase.mp hj').1
      (hbj.symm.trans ((congrArg c3 he).symm.trans hai))) hza hzb
  obtain ⟨y, hyv, hyB⟩ : ∃ y ∈ neighbors L N x, y ∉ B := by
    by_contra! hn
    have hle := card_le_card hn
    have := h.pentCard
    omega
  obtain ⟨hxy, hyres⟩ := (mem_filter.mp hyv).2
  rcases hit_or_support hN hmin hfx hxy hyres (by omega) with hs | ⟨e, he, hye⟩
  · exact hyB (hSlim hs)
  · obtain ⟨z, hyz, rfl⟩ := pair_eq (mem_filter.mp (hN.sub _ he)).2 hye
    have hzB : z ∉ B := fun hz => disjoint_left.mp (hN.disj_supp _ _ he)
      (block_support ⟨B, h.pent⟩ hz) (by simp)
    have hzx : z ≠ x := fun heq => hfx.2 ⟨_, he, by simp [heq]⟩
    have hlow := hlo z (mem_erase.mpr ⟨hzx, mem_sdiff.mpr ⟨mem_univ _, hzB⟩⟩)
    have hn := swap_bound hN hmin hfx hxy hyres hyz he (by omega) hxmax
    have hz8 := (two_hit_limit h hx hn (hit_positive ⟨_, he, by simp⟩)).2.1
    omega

private lemma erase_two_card {α : Type*} [DecidableEq α] (T : Finset α) (i j : α) :
    T.card ≤ ((T.erase i).erase j).card + 2 := by
  have h (S : Finset α) (a : α) : S.card ≤ (S.erase a).card + 1 := by
    by_cases ha : a ∈ S
    · rw [card_erase_add_one ha]
    · simp [erase_eq_of_notMem ha]
  have := h T i
  have := h (T.erase i) j
  omega

set_option maxHeartbeats 1600000 in
private theorem high_impossible {L : Space} {B : Block} (h : Frame L B)
    {c3 : ↑(L3 L) → Fin 5}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {N : Matchings} (hN : Pre5Match L c3 N) (hmin : MinScore L (univ \ B) c3 N)
    {x : Point} (hx : 8 ≤ remDeg L N x) : False := by
  classical
  let R := neighbors L N x
  let Q := B ∩ R
  let O := outside B R x
  have hsum := remDeg_add_hits hN x
  have hx9 := deg2_le_9 L h.size h.lin h.cov h.full x
  have hx8 : 8 ≤ deg2 L x := by omega
  have hxB : x ∉ B := fun he => by
    have := deg2_le_7_of_mem_five L h.size h.lin h.cov (mem_filter.mp h.pent).1 h.pentCard he
    omega
  obtain ⟨a, ha, hxa⟩ := E19H3R1Analytic.mem_support_of_full_support_12 L h.full x
  let A : L3 L := ⟨a, ha⟩
  have ha3 := (mem_filter.mp ha).2
  obtain ⟨hcard1, hdegE⟩ :=
    E19H3R1Analytic.unique_block_of_deg_L2_ge_8 L h.size h.lin h.cov h.full x hx8
  have hAC : a.card + deg2 L x = 12 := hdegE a ha hxa
  have hu (b : Block) (hb : b ∈ L3 L) (hxb : x ∈ b) : b = a := by
    by_contra hne
    have hs : ({b,a} : Space) ⊆ (L3 L).filter (fun b => x ∈ b) :=
      pair_subset (mem_filter.mpr ⟨hb, hxb⟩) (mem_filter.mpr ⟨ha, hxa⟩)
    have hh := card_le_card hs
    rw [card_pair hne, hcard1] at hh
    omega
  let iA := c3 A
  let iB := c3 ⟨B, h.pent⟩
  let J := ((univ : Finset (Fin 5)).erase iA).erase iB
  have hJ : 3 ≤ J.card := by
    have hc := erase_two_card (univ : Finset (Fin 5)) iA iB
    rw [card_fin] at hc
    exact (by omega : 3 ≤ (((univ : Finset (Fin 5)).erase iA).erase iB).card)
  have hJmem (i : Fin 5) (hi : i ∈ J) : i ≠ iA ∧ i ≠ iB :=
    ⟨(mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1⟩
  have hxS (i : Fin 5) (hi : i ≠ iA) : x ∉ supp L c3 i := by
    intro hs
    obtain ⟨b, hb, hxb, hbi⟩ := (mem_supp_iff L c3 i x).mp hs
    have he := hu b hb hxb
    subst b
    exact hi hbi.symm
  have haB : a ≠ B := fun he => hxB (he ▸ hxa)
  have hABint : (B ∩ a).card ≤ 1 :=
    h.lin B (mem_filter.mp h.pent).1 a (mem_filter.mp ha).1 haB.symm
  have hxneed : 2 ≤ remNeed L (univ \ B) N x := by rw [need_at_outside hxB]; omega
  have hxmax : remNeed L (univ \ B) N x ≤ 3 := by rw [need_at_outside hxB]; omega
  have hR : R.card = remDeg L N x := neighbors_card L N x
  have hRn (v : Point) (hv : v ∈ R) : x ≠ v ∧ ({x,v} : Block) ∈ Residual L N :=
    (mem_filter.mp hv).2
  have hRa : Disjoint R a := disjoint_left.mpr fun v hv hva =>
    pair_outside h.lin (hRn v hv).1 (mem_filter.mp ha).1 ha3 hxa
      (residual_mem.mp (hRn v hv).2).1 hva
  let P := (univ \ a) \ R
  have hP : P.card = hits N x := by
    have h1 := card_sdiff_add_card_inter (univ \ a) R
    have h2 := inter_eq_right.mpr (show R ⊆ univ \ a from fun v hv =>
      mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hRa hv⟩)
    rw [h2, card_sdiff_of_subset (subset_univ _), card_fin] at h1
    change P.card + R.card = 12 - a.card at h1
    omega
  have hQO : O.card + R.card = Q.card + 6 := by
    have h1 := card_sdiff_add_card_inter ((univ \ B).erase x) R
    have h2 : (univ \ B).erase x ∩ R = R \ B := by
      ext v
      simp only [mem_inter, mem_erase, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hvB⟩, hr⟩ => ⟨hr, hvB⟩,
        fun ⟨hr, hvB⟩ => ⟨⟨(hRn _ hr).1.symm, hvB⟩, hr⟩⟩
    rw [h2, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hxB⟩),
      card_sdiff_of_subset (subset_univ _), card_fin, h.pentCard] at h1
    have h3 := card_sdiff_add_card_inter R B
    rw [inter_comm] at h3
    change (R \ B).card + Q.card = R.card at h3
    change O.card + (R \ B).card = 12 - 5 - 1 at h1
    omega
  have hQB : Q ⊆ B := inter_subset_left
  have hOB : Disjoint O B := disjoint_left.mpr fun v hv hvB =>
    (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp hv).1)).2 hvB
  have hBQ : (B \ R).card + Q.card = 5 := by
    simpa only [Q, h.pentCard] using card_sdiff_add_card_inter B R
  have hQlower : 4 ≤ Q.card + hits N x := by
    have hs : B \ R ⊆ (B ∩ a) ∪ P := by
      intro v hv
      obtain ⟨hvB, hvr⟩ := mem_sdiff.mp hv
      by_cases hva : v ∈ a
      · exact mem_union_left _ (mem_inter.mpr ⟨hvB, hva⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hva⟩, hvr⟩)
    have hle := (card_le_card hs).trans (card_union_le _ _)
    omega
  have hQ3 : 3 ≤ Q.card := by omega
  let K (i : Fin 5) := blockers L B R N x i
  have hKsub (i : Fin 5) : K i ⊆ O := filter_subset _ _
  have hlane {M : Matchings} (hM : Pre5Match L c3 M)
      (hminM : MinScore L (univ \ B) c3 M)
      (hRM : neighbors L M x = R) (hMH : hits M = hits N)
      {i : Fin 5} (hi : i ∈ J) (hxf : Free c3 M i x)
      (hEq : blockers L B R M x i = K i) :
      2 * Q.card ≤ 6 + (K i).card ∧
      ((K i).card = 0 → Q ⊆ supp L c3 i ∧ (univ \ B).erase x ⊆ supp L c3 i) := by
    have hneed_eq : remNeed L (univ \ B) M x = remNeed L (univ \ B) N x := by
      simp only [remNeed, congrFun hMH x]
    have hcov (y : Point) (hy : y ∈ Q) :
        y ∈ supp L c3 i ∨ ∃ z ∈ K i, ({y,z} : Block) ∈ M i := by
      have hy' : y ∈ B ∩ neighbors L M x := hRM.symm ▸ hy
      have h := across_cover h hM hminM hxf (hneed_eq.symm ▸ hxneed) (hneed_eq.symm ▸ hxmax) hy'
      rwa [hRM, hEq] at h
    have hp := packing h hc hM (hJmem _ hi).2 hxf hxB hQB
      (hOB.mono_left (hKsub i)) hcov
    refine ⟨hp.1, fun hk => ⟨?_, hp.2 (by omega) hk⟩⟩
    intro y hy
    rcases hcov y hy with hy | ⟨z, hz, _⟩
    · exact hy
    · have hp := card_pos.mpr (show (K i).Nonempty from ⟨z, hz⟩)
      omega
  have hbase (i : Fin 5) (hi : i ∈ J) (hn : ¬ ∃ e ∈ N i, x ∈ e) :
      2 * Q.card ≤ 6 + (K i).card ∧
      ((K i).card = 0 → Q ⊆ supp L c3 i ∧ (univ \ B).erase x ⊆ supp L c3 i) :=
    hlane hN hmin rfl rfl hi ⟨hxS i (hJmem i hi).1, hn⟩ rfl
  have hforce (T : Finset (Fin 5)) (hT : 3 ≤ T.card)
      (hcov : ∀ i ∈ T, 2 * Q.card ≤ 6 + (K i).card) (hq : 4 ≤ Q.card) : False := by
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have hl := hcov i hi
    have hk := card_le_card (hKsub i)
    have hoc : O.card ≤ 2 := by omega
    have hex : O.Nonempty := card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hex
    have hmem (j : Fin 5) (hj : j ∈ T) : z ∈ K j := by
      have hm := hcov j hj
      exact (eq_of_subset_of_card_le (hKsub j) (by omega)).symm ▸ hz
    have hupper := (mem_filter.mp (hmem i hi)).2.2.1
    have hlower := hit_lower (T := T) (N := N) (v := z)
      (fun j hj => (mem_filter.mp (hmem j hj)).2.2.2)
    omega
  by_cases hz0 : hits N x = 0
  · apply hforce J hJ _ (by omega)
    intro i hi
    exact (hbase i hi (fun hn => by have := hit_positive hn; omega)).1
  have hz1 : hits N x = 1 := by omega
  let U := (univ : Finset (Fin 5)).filter fun i => ∃ e ∈ N i, x ∈ e
  have hU : U.card = 1 := hz1
  obtain ⟨i, hiU⟩ := card_eq_one.mp hU
  have hiHit : ∃ e ∈ N i, x ∈ e := by
    have : i ∈ U := hiU.symm ▸ mem_singleton_self i
    exact (mem_filter.mp this).2
  obtain ⟨e, he, hxe⟩ := hiHit
  obtain ⟨p, hxp, rfl⟩ := pair_eq (mem_filter.mp (hN.sub _ he)).2 hxe
  have hpA : p ∉ a := pair_outside h.lin hxp (mem_filter.mp ha).1 ha3 hxa (hN.sub _ he)
  have hpR : p ∉ R := fun hr => (residual_mem.mp (hRn _ hr).2).2 i he
  have hpP : p ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hpA⟩, hpR⟩
  have hPs : P = {p} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hpP) (by
    rw [card_singleton, hP, hz1])).symm
  have hfree (j : Fin 5) (hj : j ∈ J.erase i) : Free c3 N j x := by
    refine ⟨hxS j (hJmem j (mem_of_mem_erase hj)).1, fun hn => ?_⟩
    exact (mem_erase.mp hj).1 (mem_singleton.mp (hiU ▸ mem_filter.mpr ⟨mem_univ _, hn⟩))
  have hRest : 2 ≤ (J.erase i).card := by
    by_cases hi : i ∈ J
    · rw [card_erase_of_mem hi]; omega
    · rw [erase_eq_of_notMem hi]; omega
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (J.erase i).card by omega)
  have hj' := mem_of_mem_erase hj
  have hjPack := (hbase j hj' (hfree j hj).2).1
  have hoLe := card_le_card (hKsub j)
  have hR8 : R.card = 8 := by omega
  have hqHi : Q.card ≤ 4 := by omega
  by_cases hpB : p ∈ B
  · have hfreeP (j : Fin 5) (hj : j ∈ J.erase i) : Free c3 N j p := by
      have hpNo : ¬ (p ∈ supp L c3 j ∨ ∃ e ∈ N j, p ∈ e) := by
        intro hocc
        have hT (y : Point) (hy : y ∈ insert p Q) :
            y ∈ supp L c3 j ∨ ∃ z ∈ O, ({y,z} : Block) ∈ N j := by
          rcases mem_insert.mp hy with rfl | hy
          · rcases hocc with hs | ⟨e, he', hpe⟩
            · exact Or.inl hs
            · obtain ⟨z, hpz, rfl⟩ := pair_eq (mem_filter.mp (hN.sub _ he')).2 hpe
              exact Or.inr ⟨z, across_match_outside h hN hmin (hfree j hj) hpB hpz he'
                hxneed hxmax, he'⟩
          · rcases across_cover h hN hmin (hfree j hj) hxneed hxmax hy with hs | ⟨z, hz, hn⟩
            · exact Or.inl hs
            · exact Or.inr ⟨z, hKsub j hz, hn⟩
        have hpacking := (packing h hc hN (hJmem j (mem_of_mem_erase hj)).2 (hfree j hj) hxB
          (insert_subset_iff.mpr ⟨hpB, hQB⟩) hOB hT).1
        have hpq : p ∉ Q := fun hp => hpR (mem_inter.mp hp).2
        rw [card_insert_of_notMem hpq] at hpacking
        change 2 * (Q.card + 1) ≤ 6 + O.card at hpacking
        omega
      exact ⟨fun hs => hpNo (Or.inl hs), fun hm => hpNo (Or.inr hm)⟩
    have hiA : i ≠ iA := by
      intro heq
      have hs : x ∈ supp L c3 iA := block_support A hxa
      exact disjoint_left.mp (hN.disj_supp i {x,p} he) (heq.symm ▸ hs) (by simp)
    have hiB : i ≠ iB := by
      intro heq
      have hs : p ∈ supp L c3 iB := block_support ⟨B, h.pent⟩ hpB
      exact disjoint_left.mp (hN.disj_supp i {x,p} he) (heq.symm ▸ hs) (by simp)
    have hiJ : i ∈ J := mem_erase.mpr ⟨hiB, mem_erase.mpr ⟨hiA, mem_univ _⟩⟩
    obtain ⟨M, hM, hMmin, hMR, hMH, hxfi, hsame⟩ :=
      move_edge hN hmin (mem_erase.mp hj).1.symm he (hfree j hj) (hfreeP j hj) (hxS i hiA)
    have hKeq : blockers L B R M x i = K i := by
      ext z
      simp only [blockers, K, mem_filter, congrFun hMH z]
      constructor <;> rintro ⟨ho, h8, hh, hex⟩
      · have hzx := (mem_erase.mp (mem_sdiff.mp ho).1).1
        have hzp : z ≠ p := fun he => disjoint_left.mp hOB ho (he.symm ▸ hpB)
        exact ⟨ho, h8, hh, (hsame i z hzx hzp).mp hex⟩
      · have hzx := (mem_erase.mp (mem_sdiff.mp ho).1).1
        have hzp : z ≠ p := fun he => disjoint_left.mp hOB ho (he.symm ▸ hpB)
        exact ⟨ho, h8, hh, (hsame i z hzx hzp).mpr hex⟩
    have hall (k : Fin 5) (hk : k ∈ J) :
        2 * Q.card ≤ 6 + (K k).card ∧
        ((K k).card = 0 → Q ⊆ supp L c3 k ∧ (univ \ B).erase x ⊆ supp L c3 k) := by
      by_cases hki : k = i
      · subst k
        exact hlane hM hMmin hMR hMH hiJ hxfi hKeq
      · exact hbase k hk (hfree k (mem_erase.mpr ⟨hki, hk⟩)).2
    by_cases hq4 : 4 ≤ Q.card
    · exact hforce J hJ (fun k hk => (hall k hk).1) hq4
    have hQeq : Q.card = 3 := by omega
    have hoc : O.card = 1 := by omega
    have hOa : O ⊆ a := by
      intro z hz
      by_contra hza
      have hzP : z ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hza⟩,
        (mem_sdiff.mp hz).2⟩
      exact disjoint_left.mp hOB hz ((mem_singleton.mp (hPs ▸ hzP)).symm ▸ hpB)
    have hEmpty (k : Fin 5) (hk : k ∈ J) : (K k).card = 0 := by
      by_contra! hn
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (K k).card by omega)
      have hzO := hKsub k hz
      have hzA := hOa hzO
      have hz8 := (mem_filter.mp hz).2.1
      have hmem (r : Fin 5) (hr : r ∈ J) : z ∈ K r := by
        by_cases he : (K r).card = 0
        · have hSz := ((hall r hr).2 he).2 (mem_sdiff.mp hzO).1
          obtain ⟨b, hb, hzb, hbc⟩ := (mem_supp_iff L c3 r z).mp hSz
          have hne : A ≠ (⟨b, hb⟩ : L3 L) := fun hEq => (hJmem _ hr).1
            (hbc.symm.trans (congrArg c3 hEq).symm)
          have := low_of_two h hne hzA hzb
          omega
        · exact (eq_of_subset_of_card_le (hKsub r) (by omega)).symm ▸ hzO
      have hlower := hit_lower (T := J) (N := N) (v := z)
        (fun r hr => (mem_filter.mp (hmem r hr)).2.2.2)
      have hupper := (mem_filter.mp hz).2.2.1
      omega
    have hab : iA ≠ iB := by
      by_contra he
      have hd : Disjoint (A.val) B := same_color_disj hc
        (fun hEq => haB (congrArg Subtype.val hEq)) he
      have hs : B \ R ⊆ P := by
        intro z hz
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
          fun hza => disjoint_left.mp hd hza (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
      have := card_le_card hs
      omega
    have hJ3 : J.card = 3 := by
      have hbi : iB ∈ (univ : Finset (Fin 5)).erase iA := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
      simp only [J, card_erase_of_mem hbi, card_erase_of_mem (mem_univ iA), card_fin]
    have hxBfree : Free c3 N iB x := ⟨hxS iB hab.symm, fun hn =>
      hiB (mem_singleton.mp (hiU ▸ mem_filter.mpr ⟨mem_univ _, hn⟩)).symm⟩
    exact full_lanes_finish h hc hN hmin A hab hxBfree hxneed hxmax (show 8 ≤ R.card from hR8.ge)
      J hJ3 hJmem Q hQeq hQB (fun k hk => (hall k hk).2 (hEmpty k hk))
  · have hq4 : 4 ≤ Q.card := by
      have hs : B \ R ⊆ B ∩ a := by
        intro z hz
        obtain ⟨hzB, hzR⟩ := mem_sdiff.mp hz
        refine mem_inter.mpr ⟨hzB, ?_⟩
        by_contra! hza
        have hzP : z ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hza⟩, hzR⟩
        exact hpB (mem_singleton.mp (hPs ▸ hzP) ▸ hzB)
      have := card_le_card hs
      omega
    have hpO : p ∈ O := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxp.symm,
      mem_sdiff.mpr ⟨mem_univ _, hpB⟩⟩, hpR⟩
    have hoc : O.card = 2 := by omega
    have hpK (k : Fin 5) (hk : k ∈ J.erase i) : p ∈ K k := by
      have hkl := (hbase k (mem_of_mem_erase hk) (hfree k hk).2).1
      exact (eq_of_subset_of_card_le (hKsub k) (by omega)).symm ▸ hpO
    have huh := (mem_filter.mp (hpK j hj)).2.2.1
    have htot := hit_lower (T := insert i (J.erase i)) (N := N) (v := p) (by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨_, he, by simp⟩
      · exact (mem_filter.mp (hpK k hk)).2.2.2)
    rw [card_insert_of_notMem (notMem_erase i J)] at htot
    omega

end E19PentadHigh

open E19PentadHigh in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro L hsize hlin hcov _ _ _ _ hbig hfull _ B hBL hBc c3 hc N hN hmin hhigh
  obtain ⟨x, hx⟩ := hhigh
  have hB : B ∈ L3 L := Finset.mem_filter.mpr ⟨hBL, by omega⟩
  obtain ⟨hsub, hmatch, hsupp, hdisj⟩ := hN
  have hN : Pre5Match L c3 N := ⟨hsub, hmatch, hsupp, hdisj⟩
  have hmin' : MinScore L (Finset.univ \ B) c3 N := by
    intro M hM
    apply hmin M
    constructor
    · exact hM.sub
    · exact hM.match_
    · exact hM.disj_supp
    · exact hM.disj_col
  exact (high_impossible ⟨hsize, hlin, hcov, hfull, hbig, hB, hBc⟩ hc hN hmin' hx).elim
