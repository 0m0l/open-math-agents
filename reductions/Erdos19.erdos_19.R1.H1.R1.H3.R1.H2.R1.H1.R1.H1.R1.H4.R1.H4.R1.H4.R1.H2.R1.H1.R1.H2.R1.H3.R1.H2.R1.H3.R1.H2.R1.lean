import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open Finset Function E19BatchAEngine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
open scoped Classical

/-- Context for a star-5 6-coloring (`T2` or `T3`) of a 13-block `Δ_3 = 5` linear space. -/
private structure Star5K6Ctx where
  L : Finset (Finset (Fin 13))
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb3 : ∀ b ∈ L, b.card ≤ 3
  hL13 : (L.filter fun b => 3 ≤ b.card).card = 13
  hd5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5
  v0 : Fin 13
  sOf : Fin 5 → Finset (Fin 13)
  hsOf_mem : ∀ c, sOf c ∈ L.filter fun b => 3 ≤ b.card
  hsOf_v0 : ∀ c, v0 ∈ sOf c
  hsOf_inj : Function.Injective sOf
  hStar_eq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v0 ∈ b) = univ.image sOf
  c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6
  hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  S : Fin 6 → Finset (Fin 13)
  hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A)
  hv0_in : ∀ c : Fin 5, v0 ∈ S c.castSucc
  hv0_not5 : v0 ∉ S (Fin.last 5)
  hsOf_c3 : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ = c.castSucc

namespace Star5K6Ctx

private def L3 (ctx : Star5K6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card
private def L2 (ctx : Star5K6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun e => e.card = 2
private def d3 (ctx : Star5K6Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card
private def Act (ctx : Star5K6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2
private def Vstar (ctx : Star5K6Ctx) : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0
private def Out (ctx : Star5K6Ctx) : Finset (Fin 13) := (univ.erase ctx.v0) \ ctx.Vstar
private def W (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Fin 13) := univ \ ctx.S c
private def K (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  ctx.L2.filter fun e => Disjoint e (ctx.S c)

private lemma hcard3 (ctx : Star5K6Ctx) : ∀ t ∈ ctx.L3, t.card = 3 := fun t ht => by
  have h1 := (mem_filter.mp ht).1; have h2 := (mem_filter.mp ht).2
  have h3 := ctx.hb3 t h1; omega

private lemma hlin3 (ctx : Star5K6Ctx) : ∀ a ∈ ctx.L3, ∀ b ∈ ctx.L3, a ≠ b → (a ∩ b).card ≤ 1 :=
  fun a ha b hb hne => ctx.hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne

/-- Close `hMcore` from a `k = 6` precover `N : Fin 6 → Matching` with `tight2.card ≤ 2`. -/
private lemma close_of_k6_precover_tight2 (ctx : Star5K6Ctx)
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {tight2 : Finset (Fin 13)} (ht2_le2 : tight2.card ≤ 2)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ B : ↑ctx.L3, ∀ e ∈ N (ctx.c3 B), Disjoint B.1 e)
    (hcov_act : ∀ v ∈ ctx.Act,
      6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N).card) :
    False := by
  have hs12 : ∃ s1 s2 : Fin 13, ∀ v ∈ tight2, v = s1 ∨ v = s2 := by
    by_cases h0 : tight2.card = 0
    · rw [card_eq_zero] at h0; exact ⟨0, 0, fun v hv => absurd (h0 ▸ hv) (notMem_empty _)⟩
    · by_cases h1 : tight2.card = 1
      · obtain ⟨a, ha⟩ := card_eq_one.mp h1
        exact ⟨a, a, fun v hv => Or.inl (mem_singleton.mp (ha ▸ hv))⟩
      · have h2 : tight2.card = 2 := by omega
        obtain ⟨a, b, _, hab⟩ := card_eq_two.mp h2
        exact ⟨a, b, fun v hv => by rw [hab] at hv; simpa using hv⟩
  obtain ⟨s1, s2, hs12_cov⟩ := hs12
  have hrem : ∀ v : Fin 13,
      ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) \ (univ : Finset (Fin 6)).biUnion N).card ≤
        6 + (if v ∈ tight2 then 1 else 0) := by
    intro v
    have h12 := deg_eq_12_n4_zero ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb3 v
    have hsplit := card_sdiff_add_card_inter
      (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ((univ : Finset (Fin 6)).biUnion N)
    change (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * ctx.d3 v = 12 at h12
    by_cases hvA : v ∈ ctx.Act
    · have hc := hcov_act v hvA
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      split_ifs at hc ⊢ <;> omega
    · have hd3 : 3 ≤ ctx.d3 v := by
        have : ¬ ctx.d3 v ≤ 2 := fun h => hvA (mem_filter.mpr ⟨mem_univ _, h⟩); omega
      omega
  exact close_of_k6_precover ctx.L hMcore ctx.c3 ctx.hc3 N hN_match hN_disjB s1 s2
    (fun v => (hrem v).trans (by split_ifs <;> omega))
    (fun v hv1 hv2 => by
      have hnt : v ∉ tight2 := fun h => by rcases hs12_cov v h with rfl | rfl <;> contradiction
      have h := hrem v; rw [if_neg hnt] at h; exact h)

/-- Lower bound on `deg_{K c}(v)` for ANY small color `c : Fin 5` (`|S c.castSucc| ≤ 6`):
    if `Out ∩ Act ⊆ tight2` and `v ∈ Act` and `v ∉ S c.castSucc`, then
    `(6 - 2 * d3 v - tight2(v)) + 1 ≤ deg_{K c.castSucc}(v)`. -/
private lemma deg_K_small_ge_need0_add_one (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c : Fin 5) (hSc6 : (ctx.S c.castSucc).card ≤ 6)
    (v : Fin 13) (hvA : v ∈ ctx.Act) (hvnc : v ∉ ctx.S c.castSucc) :
    (6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0)) + 1 ≤
      ((ctx.K c.castSucc).filter fun e => v ∈ e).card := by
  have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
  have hvv0 : v ≠ ctx.v0 := fun h => hvnc (h ▸ ctx.hv0_in c)
  have h12 := deg_eq_12_n4_zero ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb3 v
  change (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * ctx.d3 v = 12 at h12
  have hkeq : (ctx.K c.castSucc).filter (fun e => v ∈ e) =
      (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter (fun e => Disjoint e (ctx.S c.castSucc)) := by
    ext e; simp only [K, L2, mem_filter]; tauto
  rw [hkeq]
  by_cases hvV : v ∈ ctx.Vstar
  · -- v ∈ Vstar: v lies in some star triple sOf cv containing v0, so {v, v0} is NOT in L2!
    obtain ⟨cv, _, hvcv⟩ := mem_biUnion.mp hvV
    have hv_scv : v ∈ ctx.sOf cv := (mem_erase.mp hvcv).2
    have hhit_le5 : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ¬ Disjoint e (ctx.S c.castSucc)).card ≤ 5 := by
      have hsub : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ¬ Disjoint e (ctx.S c.castSucc)) ⊆
          ((ctx.S c.castSucc).erase ctx.v0).image (fun u => ({v, u} : Finset (Fin 13))) := by
        intro e he
        have he1 := (mem_filter.mp he).1; have hnd := (mem_filter.mp he).2
        have heL := (mem_filter.mp he1).1; have he2 := (mem_filter.mp he1).2.1; have hve := (mem_filter.mp he1).2.2
        obtain ⟨u, hue, huS⟩ := not_disjoint_iff.mp hnd
        have huv : u ≠ v := fun h => hvnc (h ▸ huS)
        have he_eq : e = {v, u} := (eq_of_subset_of_card_le
          (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [he2, card_pair huv.symm])).symm
        have huv0 : u ≠ ctx.v0 := fun h => by
          subst h
          have hne : e ≠ ctx.sOf cv := fun heq => by
            have := ctx.hcard3 _ (ctx.hsOf_mem cv); rw [← heq, he2] at this; omega
          have hsub2 : ({v, ctx.v0} : Finset (Fin 13)) ⊆ e ∩ ctx.sOf cv :=
            insert_subset (mem_inter.mpr ⟨hve, hv_scv⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hue, ctx.hsOf_v0 cv⟩))
          have := (card_le_card hsub2).trans (ctx.hlin e heL (ctx.sOf cv) (mem_filter.mp (ctx.hsOf_mem cv)).1 hne)
          rw [card_pair hvv0] at this; omega
        exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huv0, huS⟩, he_eq.symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem (ctx.hv0_in c)]; omega))
    have hsp := card_filter_add_card_filter_not (s := ctx.L.filter fun e => e.card = 2 ∧ v ∈ e)
      (p := fun e => Disjoint e (ctx.S c.castSucc))
    split_ifs <;> omega
  · -- v ∉ Vstar: v ∈ Out ∩ Act ⊆ tight2!
    have hvt2 : v ∈ tight2 := hOA (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvv0, mem_univ _⟩, hvV⟩, hvA⟩)
    have hhit_le6 : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ¬ Disjoint e (ctx.S c.castSucc)).card ≤ 6 := by
      have hsub : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => ¬ Disjoint e (ctx.S c.castSucc)) ⊆
          (ctx.S c.castSucc).image (fun u => ({v, u} : Finset (Fin 13))) := by
        intro e he
        have he1 := (mem_filter.mp he).1; have hnd := (mem_filter.mp he).2
        have he2 := (mem_filter.mp he1).2.1; have hve := (mem_filter.mp he1).2.2
        obtain ⟨u, hue, huS⟩ := not_disjoint_iff.mp hnd
        have huv : u ≠ v := fun h => hvnc (h ▸ huS)
        have he_eq : e = {v, u} := (eq_of_subset_of_card_le
          (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [he2, card_pair huv.symm])).symm
        exact mem_image.mpr ⟨u, huS, he_eq.symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans hSc6)
    have hsp := card_filter_add_card_filter_not (s := ctx.L.filter fun e => e.card = 2 ∧ v ∈ e)
      (p := fun e => Disjoint e (ctx.S c.castSucc))
    rw [if_pos hvt2]; omega

/-- Dynamic degree bound after removing any set `C_used` of pairwise edge-disjoint matchings:
    if `need_cur v = need0 v - |{c' ∈ C_used : v ∈ V(M c')}|`, then for every small color `c`
    and every `v ∈ Act \ S c.castSucc` with `1 ≤ need_cur v`,
    `need_cur v + 1 ≤ deg_{K c \ biUnion C_used M}(v)`. -/
private lemma deg_K_small_after_used (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c : Fin 5) (hSc6 : (ctx.S c.castSucc).card ≤ 6)
    (C_used : Finset (Fin 6)) (M : Fin 6 → Finset (Finset (Fin 13)))
    (hMm : ∀ c' ∈ C_used, ∀ e₁ ∈ M c', ∀ e₂ ∈ M c', e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMdisj : ∀ c₁ ∈ C_used, ∀ c₂ ∈ C_used, c₁ ≠ c₂ → Disjoint (M c₁) (M c₂))
    (v : Fin 13) (hvA : v ∈ ctx.Act) (hvnc : v ∉ ctx.S c.castSucc)
    (hpos : 1 ≤ 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) -
      (C_used.filter fun c' => v ∈ (M c').biUnion id).card) :
    (6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) -
      (C_used.filter fun c' => v ∈ (M c').biUnion id).card) + 1 ≤
      (((ctx.K c.castSucc) \ C_used.biUnion M).filter fun e => v ∈ e).card := by
  have hbase := ctx.deg_K_small_ge_need0_add_one hOA c hSc6 v hvA hvnc
  let E0 := (ctx.K c.castSucc).filter fun e => v ∈ e
  let U := C_used.biUnion M
  have hfilt : ((ctx.K c.castSucc) \ U).filter (fun e => v ∈ e) = E0 \ U := by
    ext e; simp only [E0, mem_filter, mem_sdiff]; tauto
  rw [hfilt]
  have hsp := card_sdiff_add_card_inter E0 U
  have hinter_le : (E0 ∩ U).card ≤ (C_used.filter fun c' => v ∈ (M c').biUnion id).card := by
    have hbi : E0 ∩ U = C_used.biUnion fun c' => E0 ∩ M c' := by
      ext e; simp only [U, mem_inter, mem_biUnion]
      exact ⟨fun ⟨h1, c', hc', h2⟩ => ⟨c', hc', h1, h2⟩, fun ⟨c', hc', h1, h2⟩ => ⟨h1, c', hc', h2⟩⟩
    rw [hbi, card_biUnion (fun c1 hc1 c2 hc2 hne =>
      (hMdisj c1 hc1 c2 hc2 hne).mono inter_subset_right inter_subset_right)]
    calc ∑ c' ∈ C_used, (E0 ∩ M c').card
        ≤ ∑ c' ∈ C_used, (if v ∈ (M c').biUnion id then 1 else 0) := by
          refine sum_le_sum fun c' hc' => ?_
          by_cases hvm : v ∈ (M c').biUnion id
          · rw [if_pos hvm]
            refine card_le_one.mpr fun e1 h1 e2 h2 => by
              by_contra hne
              exact disjoint_left.mp (hMm c' hc' e1 (mem_inter.mp h1).2 e2 (mem_inter.mp h2).2 hne)
                (mem_filter.mp (mem_inter.mp h1).1).2 (mem_filter.mp (mem_inter.mp h2).1).2
          · rw [if_neg hvm]
            apply le_of_eq; rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro e he
            exact hvm (mem_biUnion.mpr ⟨e, (mem_inter.mp he).2, (mem_filter.mp (mem_inter.mp he).1).2⟩)
      _ = (C_used.filter fun c' => v ∈ (M c').biUnion id).card := by rw [← card_filter]
  change (6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0)) + 1 ≤ E0.card at hbase
  omega

/-- Standard degree lower bound in `K c` for ANY color `c : Fin 6` (`|S c|` arbitrary):
    every `v ∈ W c` has `deg_{K c}(v) ≥ (W c).card - 1 - 2 * d3 v`. -/
private lemma deg_K_ge_W_sub (ctx : Star5K6Ctx) (c : Fin 6) (v : Fin 13) (hvW : v ∈ ctx.W c) :
    (ctx.W c).card - 1 - 2 * ctx.d3 v ≤ ((ctx.K c).filter fun e => v ∈ e).card := by
  have hvnc : v ∉ ctx.S c := (mem_sdiff.mp hvW).2
  -- Every u ∈ (W c).erase v either has {v, u} ∈ K c or lies in some triple t ∈ L3 with v ∈ t!
  let Bad := (ctx.L3.filter fun t => v ∈ t).biUnion fun t => t.erase v
  have hBad_le : Bad.card ≤ 2 * ctx.d3 v := by
    calc Bad.card ≤ ∑ t ∈ ctx.L3.filter fun t => v ∈ t, (t.erase v).card := card_biUnion_le
      _ = ∑ _t ∈ ctx.L3.filter fun t => v ∈ t, 2 :=
          sum_congr rfl fun t ht => by
            rw [card_erase_of_mem (mem_filter.mp ht).2, ctx.hcard3 t (mem_filter.mp ht).1]
      _ = 2 * ctx.d3 v := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have hsub : ((ctx.W c).erase v) \ Bad ⊆ ((ctx.K c).filter fun e => v ∈ e).biUnion fun e => e.erase v := by
    intro u hu
    have huer := (mem_sdiff.mp hu).1; have hunB := (mem_sdiff.mp hu).2
    have huv : u ≠ v := (mem_erase.mp huer).1
    have huW : u ∈ ctx.W c := (mem_erase.mp huer).2
    have hunc : u ∉ ctx.S c := (mem_sdiff.mp huW).2
    obtain ⟨e, heL, hve, hue⟩ := ctx.hcov v u huv.symm
    have he2 : e.card = 2 := by
      have hge := ctx.hsize e heL; have hle := ctx.hb3 e heL
      by_contra hne
      have he3 : 3 ≤ e.card := by omega
      exact hunB (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hve⟩, mem_erase.mpr ⟨huv, hue⟩⟩)
    have he_eq : e = {v, u} := (eq_of_subset_of_card_le
      (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [he2, card_pair huv.symm])).symm
    have heK : e ∈ ctx.K c := mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, disjoint_left.mpr fun z hze hzS => by
      rw [he_eq] at hze; rcases mem_insert.mp hze with rfl | hzu
      · exact hvnc hzS
      · exact hunc (mem_singleton.mp hzu ▸ hzS)⟩
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heK, hve⟩, mem_erase.mpr ⟨huv, hue⟩⟩
  have hbi_le : (((ctx.K c).filter fun e => v ∈ e).biUnion fun e => e.erase v).card ≤
      ((ctx.K c).filter fun e => v ∈ e).card := by
    calc _ ≤ ∑ e ∈ (ctx.K c).filter fun e => v ∈ e, (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ (ctx.K c).filter fun e => v ∈ e, 1 :=
          sum_congr rfl fun e he => by
            rw [card_erase_of_mem (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2]
      _ = ((ctx.K c).filter fun e => v ∈ e).card := by simp
  have h1 := card_le_card hsub |>.trans hbi_le
  have h2 := card_sdiff_add_card_inter ((ctx.W c).erase v) Bad
  have h3 : (((ctx.W c).erase v) ∩ Bad).card ≤ Bad.card := card_le_card inter_subset_right
  rw [card_erase_of_mem hvW] at h2
  omega
end Star5K6Ctx

namespace Star5K6Ctx

/-- 5-line proof: no 4-element subset `A ⊆ Act` is an independent set of `L2`. -/
private lemma no_4_indep_in_Act (ctx : Star5K6Ctx) (A : Finset (Fin 13)) (hA : A ⊆ ctx.Act) (hA4 : A.card = 4) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ({x, y} : Finset (Fin 13)) ∈ ctx.L2 := by
  by_contra hno; push Not at hno
  have hpair_L3 : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ t ∈ ctx.L3, x ∈ t ∧ y ∈ t := fun x hx y hy hxy => by
    obtain ⟨e, heL, hxe, hye⟩ := ctx.hcov x y hxy
    have hge := ctx.hsize e heL; have hle := ctx.hb3 e heL
    by_cases he2 : e.card = 2
    · exfalso
      have he_eq : e = {x, y} := (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hxy])).symm
      exact hno x hx y hy hxy (he_eq ▸ mem_filter.mpr ⟨heL, he2⟩)
    · exact ⟨e, mem_filter.mpr ⟨heL, by omega⟩, hxe, hye⟩
  by_cases htri : ∃ t ∈ ctx.L3, t ⊆ A
  · obtain ⟨t, htL, htA⟩ := htri
    have ht3 := ctx.hcard3 t htL
    obtain ⟨d, hd⟩ := card_pos.mp (by rw [card_sdiff_of_subset htA, hA4, ht3]; omega : 0 < (A \ t).card)
    have hdA := (mem_sdiff.mp hd).1; have hdnt := (mem_sdiff.mp hd).2
    have hd2 : ctx.d3 d ≤ 2 := (mem_filter.mp (hA hdA)).2
    have hmap : ∀ x ∈ t, ∃ t' ∈ ctx.L3.filter (fun b => d ∈ b), x ∈ t' := fun x hx => by
      have hxd : x ≠ d := fun h => hdnt (h ▸ hx)
      obtain ⟨t', ht'L, hxt', hdt'⟩ := hpair_L3 x (htA hx) d hdA hxd
      exact ⟨t', mem_filter.mpr ⟨ht'L, hdt'⟩, hxt'⟩
    have hinj : Set.InjOn (fun x : Fin 13 => if h : x ∈ t then (hmap x h).choose else ∅) (t : Set (Fin 13)) := by
      intro x1 h1 x2 h2 heq
      have h1' : x1 ∈ t := mem_coe.mp h1; have h2' : x2 ∈ t := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      let t1 := (hmap x1 h1').choose
      have ht1 := (hmap x1 h1').choose_spec
      have hx2_t1 : x2 ∈ t1 := by show x2 ∈ (hmap x1 h1').choose; rw [heq]; exact (hmap x2 h2').choose_spec.2
      have ht1_ne_t : t1 ≠ t := fun h => hdnt (h ▸ (mem_filter.mp ht1.1).2)
      have hsub : ({x1, x2} : Finset (Fin 13)) ⊆ t1 ∩ t :=
        insert_subset (mem_inter.mpr ⟨ht1.2, h1'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx2_t1, h2'⟩))
      have := (card_le_card hsub).trans (ctx.hlin3 t1 (mem_filter.mp ht1.1).1 t htL ht1_ne_t)
      rw [card_pair hne] at this; omega
    have h3le : t.card ≤ (ctx.L3.filter fun b => d ∈ b).card := by
      calc t.card = (t.image fun x => if h : x ∈ t then (hmap x h).choose else ∅).card := (card_image_of_injOn hinj).symm
        _ ≤ (ctx.L3.filter fun b => d ∈ b).card := card_le_card fun b hb => by
            obtain ⟨x, hxt, rfl⟩ := mem_image.mp hb; rw [dif_pos hxt]; exact (hmap x hxt).choose_spec.1
    change (ctx.L3.filter fun b => d ∈ b).card ≤ 2 at hd2; omega
  · push Not at htri
    obtain ⟨d, hdA⟩ := card_pos.mp (by omega : 0 < A.card)
    have hd2 : ctx.d3 d ≤ 2 := (mem_filter.mp (hA hdA)).2
    have hmap : ∀ x ∈ A.erase d, ∃ t' ∈ ctx.L3.filter (fun b => d ∈ b), x ∈ t' := fun x hx => by
      obtain ⟨t', ht'L, hxt', hdt'⟩ := hpair_L3 x (mem_erase.mp hx).2 d hdA (mem_erase.mp hx).1
      exact ⟨t', mem_filter.mpr ⟨ht'L, hdt'⟩, hxt'⟩
    have hinj : Set.InjOn (fun x : Fin 13 => if h : x ∈ A.erase d then (hmap x h).choose else ∅) ((A.erase d) : Set (Fin 13)) := by
      intro x1 h1 x2 h2 heq
      have h1' : x1 ∈ A.erase d := mem_coe.mp h1; have h2' : x2 ∈ A.erase d := mem_coe.mp h2
      dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      let t1 := (hmap x1 h1').choose
      have ht1 := (hmap x1 h1').choose_spec
      have hx2_t1 : x2 ∈ t1 := by show x2 ∈ (hmap x1 h1').choose; rw [heq]; exact (hmap x2 h2').choose_spec.2
      have hsub : ({d, x1, x2} : Finset (Fin 13)) ⊆ t1 :=
        insert_subset (mem_filter.mp ht1.1).2 (insert_subset ht1.2 (singleton_subset_iff.mpr hx2_t1))
      have ht1_eq : t1 = {d, x1, x2} := (eq_of_subset_of_card_le hsub (by
        rw [ctx.hcard3 t1 (mem_filter.mp ht1.1).1, card_insert_of_notMem (by simp [(mem_erase.mp h1').1.symm, (mem_erase.mp h2').1.symm]), card_pair hne])).symm
      exact htri t1 (mem_filter.mp ht1.1).1 (ht1_eq ▸ insert_subset hdA (insert_subset (mem_erase.mp h1').2 (singleton_subset_iff.mpr (mem_erase.mp h2').2)))
    have h3le : (A.erase d).card ≤ (ctx.L3.filter fun b => d ∈ b).card := by
      calc (A.erase d).card = ((A.erase d).image fun x => if h : x ∈ A.erase d then (hmap x h).choose else ∅).card := (card_image_of_injOn hinj).symm
        _ ≤ (ctx.L3.filter fun b => d ∈ b).card := card_le_card fun b hb => by
            obtain ⟨x, hxt, rfl⟩ := mem_image.mp hb; rw [dif_pos hxt]; exact (hmap x hxt).choose_spec.1
    rw [card_erase_of_mem hdA, hA4] at h3le
    change (ctx.L3.filter fun b => d ∈ b).card ≤ 2 at hd2; omega

/-- Helper: `|Act| ≤ 8` in any `Star5K6Ctx`. -/
private lemma act_card_le8 (ctx : Star5K6Ctx) : ctx.Act.card ≤ 8 := by
  by_contra h9; push_neg at h9
  have hdv0 : ctx.d3 ctx.v0 = 5 := by
    change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
    rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
  have hsum_all : ∑ v : Fin 13, ctx.d3 v = 39 := by
    have h1 : ∑ v : Fin 13, ctx.d3 v = ∑ b ∈ ctx.L3, b.card := by
      simp only [d3, card_eq_sum_ones]
      trans ∑ v : Fin 13, ∑ b ∈ ctx.L3, if v ∈ b then 1 else 0
      · refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
      · rw [sum_comm]; refine sum_congr rfl fun b _ => ?_; rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, sum_congr rfl fun b hb => ctx.hcard3 b hb, sum_const, smul_eq_mul]
    change ctx.L3.card * 3 = 39; have h13 : ctx.L3.card = 13 := ctx.hL13; omega
  let H := (univ.erase ctx.v0).filter fun v => 3 ≤ ctx.d3 v
  have hact_eq : ctx.Act = (univ.erase ctx.v0).filter fun v => ¬ (3 ≤ ctx.d3 v) := by
    ext v; simp only [Act, mem_filter, mem_univ, true_and, mem_erase, not_le]
    exact ⟨fun h => ⟨⟨fun hv0 => by rw [hv0, hdv0] at h; omega, trivial⟩, by omega⟩, fun h => by omega⟩
  have hsp_c := card_filter_add_card_filter_not (s := univ.erase ctx.v0) (p := fun v => 3 ≤ ctx.d3 v)
  rw [← hact_eq, card_erase_of_mem (mem_univ ctx.v0), card_univ, Fintype.card_fin] at hsp_c
  have hsp_s := sum_filter_add_sum_filter_not (univ.erase ctx.v0) (fun v => 3 ≤ ctx.d3 v) ctx.d3
  have hsum_no0 := add_sum_erase (univ : Finset (Fin 13)) ctx.d3 (mem_univ ctx.v0)
  rw [hsum_all, hdv0] at hsum_no0
  rw [← hact_eq] at hsp_s
  have hH_le : ∑ v ∈ H, ctx.d3 v ≤ 5 * H.card := by
    calc ∑ v ∈ H, ctx.d3 v ≤ ∑ _v ∈ H, 5 := sum_le_sum fun v _ => ctx.hd5 v
      _ = 5 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hA_le : ∑ v ∈ ctx.Act, ctx.d3 v ≤ 2 * ctx.Act.card := by
    calc ∑ v ∈ ctx.Act, ctx.d3 v ≤ ∑ _v ∈ ctx.Act, 2 := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = 2 * ctx.Act.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change H.card + ctx.Act.card = 12 at hsp_c
  change (∑ v ∈ H, ctx.d3 v) + ∑ v ∈ ctx.Act, ctx.d3 v = ∑ v ∈ univ.erase ctx.v0, ctx.d3 v at hsp_s
  omega

/-- Helper: `H` pair-counting bound with `k0 = |{t ∈ T | t ⊆ Act}|`:
    `∑_{v ∈ H} d3 v ≤ |H ∩ Vstar| + (8 - k0) + |H|.choose 2`.
    Corollary: when `|Act| = 8`, every `v ∈ Act` has `d3 v = 2` AND `k0 = 0`! -/
private lemma H_pair_count_k0 (ctx : Star5K6Ctx) :
    let H := (univ.erase ctx.v0).filter fun v => 3 ≤ ctx.d3 v
    let T := ctx.L3.filter fun b => ctx.v0 ∉ b
    let k0 := (T.filter fun t => t ⊆ ctx.Act).card
    ∑ v ∈ H, ctx.d3 v ≤ (H ∩ ctx.Vstar).card + (8 - k0) + H.card.choose 2 := by
  intro H T k0
  have hdv0 : ctx.d3 ctx.v0 = 5 := by
    change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
    rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
  have hT8 : T.card = 8 := by
    have hsp := card_filter_add_card_filter_not (s := ctx.L3) (p := fun b => ctx.v0 ∈ b)
    have h13 : ctx.L3.card = 13 := ctx.hL13
    change ctx.d3 ctx.v0 + T.card = ctx.L3.card at hsp; omega
  have hpw_star : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint (fun c => (ctx.sOf c).erase ctx.v0) :=
    fun c1 _ c2 _ hne => disjoint_left.mpr fun x h1 h2 => by
      have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
      have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h)))
      rw [card_pair (mem_erase.mp h1).1.symm] at this; omega
  have hsum_split : ∑ v ∈ H, ctx.d3 v = (H ∩ ctx.Vstar).card + ∑ t ∈ T, (t ∩ H).card := by
    have h1 : ∀ v ∈ H, ctx.d3 v = (if v ∈ ctx.Vstar then 1 else 0) + (T.filter fun t => v ∈ t).card := by
      intro v hv
      have hvv0 : v ≠ ctx.v0 := (mem_erase.mp (mem_filter.mp hv).1).1
      have hsp := card_filter_add_card_filter_not (s := ctx.L3.filter fun b => v ∈ b) (p := fun b => ctx.v0 ∈ b)
      have hfilt1 : (ctx.L3.filter fun b => v ∈ b).filter (fun b => ctx.v0 ∈ b) =
          (univ.image ctx.sOf).filter (fun b => v ∈ b) := by
        have hst : ctx.L3.filter (fun b => ctx.v0 ∈ b) = univ.image ctx.sOf := ctx.hStar_eq
        rw [← hst]; ext b; simp only [mem_filter]; tauto
      have hfilt2 : (ctx.L3.filter fun b => v ∈ b).filter (fun b => ctx.v0 ∉ b) = T.filter (fun b => v ∈ b) := by
        ext b; simp only [T, mem_filter]; tauto
      rw [hfilt1, hfilt2] at hsp
      have hstar_v : ((univ.image ctx.sOf).filter fun b => v ∈ b).card = if v ∈ ctx.Vstar then 1 else 0 := by
        split_ifs with hvV
        · obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hvV
          refine card_eq_one.mpr ⟨ctx.sOf c, ?_⟩
          ext b; simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨⟨c', rfl⟩, hvb⟩
            by_contra hne
            have hcc' : c' ≠ c := fun h => hne (by rw [h])
            exact disjoint_left.mp (hpw_star (mem_univ c') (mem_univ c) hcc')
              (mem_erase.mpr ⟨hvv0, hvb⟩) hvc
          · rintro rfl; exact ⟨⟨c, rfl⟩, (mem_erase.mp hvc).2⟩
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro b hb
          have h1 := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
          obtain ⟨c, _, rfl⟩ := mem_image.mp h1
          exact hvV (mem_biUnion.mpr ⟨c, mem_univ c, mem_erase.mpr ⟨hvv0, hvb⟩⟩)
      rw [hstar_v] at hsp; exact hsp.symm
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1
    · rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]
    · simp only [card_eq_sum_ones]
      trans ∑ v ∈ H, ∑ t ∈ T, if v ∈ t then 1 else 0
      · refine sum_congr rfl fun v _ => ?_; rw [sum_filter]
      · rw [sum_comm]; refine sum_congr rfl fun t _ => ?_; rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  have hT_pairs : ∑ t ∈ T, (t ∩ H).card.choose 2 ≤ H.card.choose 2 := by
    have hpw : (T : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => (t ∩ H).powersetCard 2) := by
      intro t1 h1 t2 h2 hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      have hp1' := mem_powersetCard.mp hp1; have hp2' := mem_powersetCard.mp hp2
      have hsub : p ⊆ t1 ∩ t2 := subset_inter (hp1'.1.trans inter_subset_left) (hp2'.1.trans inter_subset_left)
      have := (card_le_card hsub).trans (ctx.hlin3 t1 (mem_filter.mp (mem_coe.mp h1)).1 t2 (mem_filter.mp (mem_coe.mp h2)).1 hne)
      omega
    have hbi_sub : T.biUnion (fun t => (t ∩ H).powersetCard 2) ⊆ H.powersetCard 2 := by
      intro p hp; obtain ⟨t, _, hpt⟩ := mem_biUnion.mp hp
      exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hpt).1.trans inter_subset_right, (mem_powersetCard.mp hpt).2⟩
    have hc := card_le_card hbi_sub
    rw [card_biUnion hpw, card_powersetCard] at hc
    calc ∑ t ∈ T, (t ∩ H).card.choose 2 = ∑ t ∈ T, ((t ∩ H).powersetCard 2).card :=
          sum_congr rfl fun t _ => (card_powersetCard 2 (t ∩ H)).symm
      _ ≤ H.card.choose 2 := hc
  have hT_le : ∑ t ∈ T, (t ∩ H).card ≤ (8 - k0) + ∑ t ∈ T, (t ∩ H).card.choose 2 := by
    have hper : ∀ t ∈ T, (t ∩ H).card ≤ (if t ⊆ ctx.Act then 0 else 1) + (t ∩ H).card.choose 2 := by
      intro t ht
      have ht3 : (t ∩ H).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [ctx.hcard3 t (mem_filter.mp ht).1])
      split_ifs with htA
      · have hem : t ∩ H = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
          have h1 := (mem_filter.mp (htA (mem_inter.mp hx).1)).2
          have h2 := (mem_filter.mp (mem_inter.mp hx).2).2; omega
        rw [hem, card_empty]; omega
      · interval_cases h : (t ∩ H).card <;> simp [Nat.choose]
    have hsum1 := sum_le_sum hper
    rw [sum_add_distrib] at hsum1
    have h01 : ∑ t ∈ T, (if t ⊆ ctx.Act then 0 else 1) = 8 - k0 := by
      have hsp := card_filter_add_card_filter_not (s := T) (p := fun t => t ⊆ ctx.Act)
      change k0 + (T.filter fun t => ¬ t ⊆ ctx.Act).card = T.card at hsp
      have heq : ∑ t ∈ T, (if t ⊆ ctx.Act then 0 else 1) = (T.filter fun t => ¬ t ⊆ ctx.Act).card := by
        rw [card_filter]; refine sum_congr rfl fun t _ => by split_ifs <;> rfl
      rw [heq]; omega
    rw [h01] at hsum1; exact hsum1
  omega

/-- Exact color-class partition property of `Star5K6Ctx`:
    when `∑ c, (S c).card = 39`, every `S c` is the EXACT disjoint union of blocks of color `c`,
    and every `v ≠ v0` belongs to `S c` iff `∃ t ∈ L3, v ∈ t ∧ c3 t = c`, so `|{c | v ∈ S c}| = d3 v`. -/
private lemma S_eq_biUnion_color_class (ctx : Star5K6Ctx) (hSsum : ∑ c : Fin 6, (ctx.S c).card = 39) :
    (∀ c : Fin 6, ctx.S c = ((ctx.L.filter fun b => 3 ≤ b.card).attach.filter fun A => ctx.c3 A = c).biUnion fun A => A.1) ∧
    (∀ v : Fin 13, v ≠ ctx.v0 → (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card = ctx.d3 v) := by
  let L3 := ctx.L.filter fun b => 3 ≤ b.card
  let Cc : Fin 6 → Finset ↑L3 := fun c => L3.attach.filter fun A => ctx.c3 A = c
  have hsub : ∀ c : Fin 6, (Cc c).biUnion (fun A => A.1) ⊆ ctx.S c := fun c x hx => by
    obtain ⟨A, hAc, hxA⟩ := mem_biUnion.mp hx
    rw [← (mem_filter.mp hAc).2]; exact ctx.hS_cov A hxA
  have hpw : ∀ c : Fin 6, ((Cc c) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := fun c A hA B hB hne => by
    dsimp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]; by_contra hne'
    have hc := ctx.hc3 A B hne (nonempty_iff_ne_empty.mpr hne')
    rw [(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2] at hc
    exact hc rfl
  have hcard_bi : ∀ c : Fin 6, ((Cc c).biUnion fun A => A.1).card = 3 * (Cc c).card := fun c => by
    rw [card_biUnion (hpw c)]
    calc ∑ A ∈ Cc c, A.1.card = ∑ _A ∈ Cc c, 3 := sum_congr rfl fun A _ => ctx.hcard3 A.1 A.2
      _ = 3 * (Cc c).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_bi : ∑ c : Fin 6, ((Cc c).biUnion fun A => A.1).card = 39 := by
    have hpart : ∑ c : Fin 6, (Cc c).card = L3.attach.card := by
      rw [← card_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun A h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      congr 1; ext A; simp [Cc]
    calc ∑ c : Fin 6, ((Cc c).biUnion fun A => A.1).card
        = ∑ c : Fin 6, 3 * (Cc c).card := sum_congr rfl fun c _ => hcard_bi c
      _ = 3 * ∑ c : Fin 6, (Cc c).card := by rw [← mul_sum]
      _ = 3 * L3.attach.card := by rw [hpart]
      _ = 39 := by rw [card_attach, ctx.hL13]
  have heq_card : ∀ c : Fin 6, ((Cc c).biUnion fun A => A.1).card = (ctx.S c).card := fun c => by
    have hle : ∀ c' : Fin 6, ((Cc c').biUnion fun A => A.1).card ≤ (ctx.S c').card := fun c' => card_le_card (hsub c')
    by_contra hne
    have hlt : ((Cc c).biUnion fun A => A.1).card < (ctx.S c).card := lt_of_le_of_ne (hle c) hne
    have hsum_lt : ∑ c' : Fin 6, ((Cc c').biUnion fun A => A.1).card < ∑ c' : Fin 6, (ctx.S c').card :=
      sum_lt_sum (fun c' _ => hle c') ⟨c, mem_univ c, hlt⟩
    omega
  have hSeq : ∀ c : Fin 6, ctx.S c = (Cc c).biUnion fun A => A.1 := fun c =>
    (eq_of_subset_of_card_le (hsub c) (le_of_eq (heq_card c).symm)).symm
  refine ⟨hSeq, fun v _ => ?_⟩
  have hbij : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) =
      (L3.attach.filter fun A => v ∈ A.1).image ctx.c3 := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_image, hSeq c, mem_biUnion, Cc]
    constructor
    · rintro ⟨A, ⟨_, hAc⟩, hvA⟩; exact ⟨A, ⟨mem_attach _ _, hvA⟩, hAc⟩
    · rintro ⟨A, ⟨_, hvA⟩, rfl⟩; exact ⟨A, ⟨mem_attach _ _, rfl⟩, hvA⟩
  rw [hbij, card_image_of_injOn]
  · have h2 : (L3.attach.filter fun A => v ∈ A.1).image Subtype.val = L3.filter fun b => v ∈ b := by
      ext b; simp only [mem_image, mem_filter, mem_attach, true_and]
      exact ⟨fun ⟨A, hvA, hAb⟩ => ⟨hAb ▸ A.2, hAb ▸ hvA⟩, fun ⟨hbL, hvb⟩ => ⟨⟨b, hbL⟩, hvb, rfl⟩⟩
    change (L3.attach.filter fun A => v ∈ A.1).card = (L3.filter fun b => v ∈ b).card
    rw [← h2, card_image_of_injective _ Subtype.val_injective]
  · intro A hA B hB heq
    by_contra hne
    exact ctx.hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ heq

/-- For any two distinct small star colors `c1 ≠ c2` (`|S c1| = |S c2| = 6`),
    at most 2 vertices of `Act \ tight2` have `d3 v = 2` and lie in `S c1 ∩ S c2`! -/
private lemma inter_two_small_d2_le2 (ctx : Star5K6Ctx)
    (hSsum : ∑ c : Fin 6, (ctx.S c).card = 39)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c1 c2 : Fin 5) (hc12 : c1 ≠ c2)
    (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6) :
    ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc).card ≤ 2 := by
  have ⟨hSeq, _⟩ := ctx.S_eq_biUnion_color_class hSsum
  let L3 := ctx.L.filter fun b => 3 ≤ b.card
  -- Extract the unique non-star triple t1 of color c1 and t2 of color c2
  have hex_t : ∀ c : Fin 5, (ctx.S c.castSucc).card = 6 →
      ∃ t : Finset (Fin 13), ∃ ht : t ∈ L3, ctx.c3 ⟨t, ht⟩ = c.castSucc ∧ Disjoint t (ctx.sOf c) ∧ ctx.S c.castSucc = ctx.sOf c ∪ t := by
    intro c hSc6
    let Cc : Finset ↑L3 := L3.attach.filter fun A => ctx.c3 A = c.castSucc
    have hs_in : (⟨ctx.sOf c, ctx.hsOf_mem c⟩ : ↑L3) ∈ Cc := by
      simp only [Cc, mem_filter, mem_attach, true_and]; exact ctx.hsOf_c3 c
    have hpw : (Cc : Set ↑L3).PairwiseDisjoint (fun A => A.1) := fun A hA B hB hne => by
      dsimp only [Function.onFun]
      rw [disjoint_iff_inter_eq_empty]; by_contra hne'
      have hc := ctx.hc3 A B hne (nonempty_iff_ne_empty.mpr hne')
      rw [(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2] at hc; exact hc rfl
    have hCc2 : Cc.card = 2 := by
      have h1 := hSeq c.castSucc; have h2 := congrArg Finset.card h1
      change (ctx.S c.castSucc).card = ((Cc).biUnion fun A => A.1).card at h2
      rw [hSc6, card_biUnion hpw] at h2
      have h3 : ∑ A ∈ Cc, A.1.card = 3 * Cc.card := by
        calc ∑ A ∈ Cc, A.1.card = ∑ _A ∈ Cc, 3 := sum_congr rfl fun A _ => ctx.hcard3 A.1 A.2
          _ = 3 * Cc.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    obtain ⟨B, hB⟩ := card_pos.mp (by rw [card_erase_of_mem hs_in, hCc2]; omega : 0 < (Cc.erase ⟨ctx.sOf c, ctx.hsOf_mem c⟩).card)
    have hBne := (mem_erase.mp hB).1; have hBC := (mem_erase.mp hB).2
    have hCc_eq : Cc = {⟨ctx.sOf c, ctx.hsOf_mem c⟩, B} := (eq_of_subset_of_card_le
      (insert_subset hs_in (singleton_subset_iff.mpr hBC)) (by rw [card_pair hBne.symm, hCc2])).symm
    refine ⟨B.1, B.2, (mem_filter.mp hBC).2, hpw (mem_coe.mpr hBC) (mem_coe.mpr hs_in) hBne, ?_⟩
    change ctx.S c.castSucc = ctx.sOf c ∪ B.1
    have hS1 : ctx.S c.castSucc = Cc.biUnion fun A => A.1 := hSeq c.castSucc
    rw [hS1, hCc_eq, biUnion_insert, singleton_biUnion]
  obtain ⟨t1, ht1L, ht1c, ht1d, hS1eq⟩ := hex_t c1 hSc1
  obtain ⟨t2, ht2L, ht2c, ht2d, hS2eq⟩ := hex_t c2 hSc2
  have hsub : ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.S c1.castSucc ∧ v ∈ ctx.S c2.castSucc) ⊆
      (ctx.sOf c1 ∩ t2) ∪ (t1 ∩ ctx.sOf c2) := by
    intro v hv
    have hvAt := (mem_filter.mp hv).1
    have hvA := (mem_sdiff.mp hvAt).1; have hvnt2 := (mem_sdiff.mp hvAt).2
    have hdv2 := (mem_filter.mp hv).2.1
    have hv1 := (mem_filter.mp hv).2.2.1; have hv2 := (mem_filter.mp hv).2.2.2
    have hvv0 : v ≠ ctx.v0 := fun h => by
      have hd5 : ctx.d3 ctx.v0 = 5 := by
        change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
        rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
      rw [h, hd5] at hdv2; omega
    have hvV : v ∈ ctx.Vstar := by
      by_contra hnv
      exact hvnt2 (hOA (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvv0, mem_univ _⟩, hnv⟩, hvA⟩))
    obtain ⟨cv, _, hvcv⟩ := mem_biUnion.mp hvV
    have hv_scv : v ∈ ctx.sOf cv := (mem_erase.mp hvcv).2
    rw [hS1eq] at hv1; rw [hS2eq] at hv2
    rcases mem_union.mp hv1 with h1s | h1t <;> rcases mem_union.mp hv2 with h2s | h2t
    · exfalso
      have hsub2 : ({ctx.v0, v} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h1s, h2s⟩))
      have := (card_le_card hsub2).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hc12 (ctx.hsOf_inj h)))
      rw [card_pair hvv0.symm] at this; omega
    · exact mem_union_left _ (mem_inter.mpr ⟨h1s, h2t⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h1t, h2s⟩)
    · exfalso
      -- v ∈ t1 ∩ t2 ∩ sOf cv: 3 distinct triples containing v -> d3 v ≥ 3!
      have ht1_ne_t2 : t1 ≠ t2 := fun h => by
        have hsub : (⟨t1, ht1L⟩ : ↑L3) = ⟨t2, ht2L⟩ := Subtype.ext h
        have hc := congrArg ctx.c3 hsub; rw [ht1c, ht2c] at hc
        exact hc12 (Fin.castSucc_injective _ hc)
      have hscv_ne_t1 : ctx.sOf cv ≠ t1 := fun h => by
        have hv0_t1 : ctx.v0 ∈ t1 := h ▸ ctx.hsOf_v0 cv
        exact disjoint_left.mp ht1d hv0_t1 (ctx.hsOf_v0 c1)
      have hscv_ne_t2 : ctx.sOf cv ≠ t2 := fun h => by
        have hv0_t2 : ctx.v0 ∈ t2 := h ▸ ctx.hsOf_v0 cv
        exact disjoint_left.mp ht2d hv0_t2 (ctx.hsOf_v0 c2)
      have h3sub : ({ctx.sOf cv, t1, t2} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter (fun b => v ∈ b) :=
        insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem cv, hv_scv⟩)
          (insert_subset (mem_filter.mpr ⟨ht1L, h1t⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht2L, h2t⟩)))
      have hc3 := card_le_card h3sub
      rw [card_insert_of_notMem (by simp [hscv_ne_t1, hscv_ne_t2]), card_pair ht1_ne_t2] at hc3
      change (ctx.L3.filter fun b => v ∈ b).card = 2 at hdv2; omega
  have h1le : (ctx.sOf c1 ∩ t2).card ≤ 1 := ctx.hlin3 _ (ctx.hsOf_mem c1) t2 ht2L (fun h =>
    disjoint_left.mp ht2d (h ▸ ctx.hsOf_v0 c1) (ctx.hsOf_v0 c2))
  have h2le : (t1 ∩ ctx.sOf c2).card ≤ 1 := ctx.hlin3 t1 ht1L _ (ctx.hsOf_mem c2) (fun h =>
    disjoint_left.mp ht1d (h ▸ ctx.hsOf_v0 c2) (ctx.hsOf_v0 c1))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

end Star5K6Ctx

/-- On a 7-vertex set `W`, if `U ⊆ W` has `|U| = 4`, every vertex of `U` has `deg_E ≥ 2`,
    at least 2 distinct vertices of `U` have `deg_E ≥ 3`, and `E` has an edge inside `U`,
    then `U` is coverable by a matching `M ⊆ E`. -/
private lemma matching_cover_4_deg3322_edge
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (U : Finset (Fin 13)) (hUW : U ⊆ W) (hU4 : U.card = 4)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hdeg3_2 : 2 ≤ (U.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card)
    (hedge : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ E) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
  obtain ⟨u, huU, v, hvU, huv, huvE⟩ := hedge
  have hZ3 : (W \ U).card = 3 := by rw [card_sdiff_of_subset hUW, hW7, hU4]
  have hpq2 : (U \ {u, v}).card = 2 := by
    rw [card_sdiff_of_subset (insert_subset huU (singleton_subset_iff.mpr hvU)), hU4, card_pair huv]
  obtain ⟨p, q, hpq, hUpq⟩ := card_eq_two.mp hpq2
  have hpU : p ∈ U := (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).1
  have hqU : q ∈ U := (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).1
  have hpu : p ≠ u := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).2 (by rw [h]; simp)
  have hpv : p ≠ v := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_self p {q})).2 (by rw [h]; simp)
  have hqu : q ≠ u := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).2 (by rw [h]; simp)
  have hqv : q ≠ v := fun h => (mem_sdiff.mp (hUpq ▸ mem_insert_of_mem (mem_singleton_self q))).2 (by rw [h]; simp)
  have hUeq : U = {u, v, p, q} := by
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hxU
      by_cases h1 : x = u; · exact Or.inl h1
      by_cases h2 : x = v; · exact Or.inr (Or.inl h2)
      have hx' : x ∈ U \ {u, v} := mem_sdiff.mpr ⟨hxU, by simp [h1, h2]⟩
      rw [hUpq] at hx'; simp only [mem_insert, mem_singleton] at hx'
      exact Or.inr (Or.inr hx')
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hM2 : ∀ (a b c d : Fin 13), ({a, b} : Finset (Fin 13)) ∈ E → ({c, d} : Finset (Fin 13)) ∈ E →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → U ⊆ ({a, b, c, d} : Finset (Fin 13)) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id :=
    fun a b c d hab hcd hac had hbc hbd hsub => by
      refine ⟨({({a, b} : Finset (Fin 13)), {c, d}} : Finset (Finset (Fin 13))),
        insert_subset hab (singleton_subset_iff.mpr hcd), ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hne
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact disjoint_left.mpr fun x hx1 hx2 => by
            simp only [mem_insert, mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact disjoint_left.mpr fun x hx1 hx2 => by
            simp only [mem_insert, mem_singleton] at hx1 hx2; rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> contradiction
        · exact absurd rfl hne
      · intro x hx
        have h' := hsub hx; simp only [mem_insert, mem_singleton] at h'
        rcases h' with hxa | hxb | hxc | hxd
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxa ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxb ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_singleton_self _), hxc ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_singleton_self _), hxd ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hM3 : ∀ (a b c d f g : Fin 13), ({a, b} : Finset (Fin 13)) ∈ E → ({c, d} : Finset (Fin 13)) ∈ E →
      ({f, g} : Finset (Fin 13)) ∈ E →
      Disjoint ({a, b} : Finset (Fin 13)) {c, d} → Disjoint ({a, b} : Finset (Fin 13)) {f, g} →
      Disjoint ({c, d} : Finset (Fin 13)) {f, g} → U ⊆ ({a, b, c, d, f, g} : Finset (Fin 13)) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id :=
    fun a b c d f g hab hcd hfg h12 h13 h23 hsub => by
      refine ⟨({({a, b} : Finset (Fin 13)), {c, d}, {f, g}} : Finset (Finset (Fin 13))),
        insert_subset hab (insert_subset hcd (singleton_subset_iff.mpr hfg)), ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hne
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h12
        · exact h13
        · exact h12.symm
        · exact absurd rfl hne
        · exact h23
        · exact h13.symm
        · exact h23.symm
        · exact absurd rfl hne
      · intro x hx
        have h' := hsub hx; simp only [mem_insert, mem_singleton] at h'
        rcases h' with hxa | hxb | hxc | hxd | hxf | hxg
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxa ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({a, b} : Finset (Fin 13)), mem_insert_self _ _, hxb ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_self _ _), hxc ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({c, d} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_self _ _), hxd ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        · exact Finset.mem_biUnion.mpr ⟨({f, g} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hxf ▸ mem_insert_self _ _⟩
        · exact Finset.mem_biUnion.mpr ⟨({f, g} : Finset (Fin 13)), mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hxg ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  -- Helper: nbr set of x in E has card = deg_E(x), and every nbr is in W \ {x}
  have hnbr_card : ∀ x : Fin 13, (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).card =
      (E.filter fun e => x ∈ e).card := fun x => by
    refine card_bij (fun y _ => ({x, y} : Finset (Fin 13))) ?_ ?_ ?_
    · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2.2, mem_insert_self _ _⟩
    · intro y1 hy1 y2 hy2 heq
      have h1 := (mem_filter.mp hy1).2.1
      have hmem : y1 ∈ ({x, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left h1
    · intro e he
      have heE := (mem_filter.mp he).1; have hxe := (mem_filter.mp he).2
      have h1 : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, hE2 e heE]
      obtain ⟨y, hy⟩ := card_eq_one.mp h1
      have hye : y ∈ e := mem_of_mem_erase (hy ▸ mem_singleton_self y)
      have hyx : y ≠ x := ne_of_mem_erase (hy ▸ mem_singleton_self y)
      have heq : ({x, y} : Finset (Fin 13)) = e := by
        refine eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hye)) ?_
        rw [card_pair hyx.symm, hE2 e heE]
      exact ⟨y, mem_filter.mpr ⟨hEW e heE hye, hyx, heq.symm ▸ heE⟩, heq⟩
  by_cases hpqE : ({p, q} : Finset (Fin 13)) ∈ E
  · exact hM2 u v p q huvE hpqE hpu.symm hqu.symm hpv.symm hqv.symm (by rw [hUeq])
  let Z := W \ U
  let Np := Z.filter fun z => ({p, z} : Finset (Fin 13)) ∈ E
  let Nq := Z.filter fun z => ({q, z} : Finset (Fin 13)) ∈ E
  by_cases hdisjZ : ∃ z1 ∈ Np, ∃ z2 ∈ Nq, z1 ≠ z2
  · obtain ⟨z1, hz1, z2, hz2, hz12⟩ := hdisjZ
    have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_filter.mp hz1).1).2
    have hz2U : z2 ∉ U := (mem_sdiff.mp (mem_filter.mp hz2).1).2
    refine hM3 u v p z1 q z2 huvE (mem_filter.mp hz1).2 (mem_filter.mp hz2).2 ?_ ?_ ?_ ?_
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hpu.symm rfl
        · exact hz1U huU
        · exact hpv.symm rfl
        · exact hz1U hvU
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hqu.symm rfl
        · exact hz2U huU
        · exact hqv.symm rfl
        · exact hz2U hvU
    · exact disjoint_left.mpr fun x hx1 hx2 => by
        simp only [mem_insert, mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
        · exact hpq rfl
        · exact hz2U hpU
        · exact hz1U hqU
        · exact hz12 rfl
    · intro x hx; rw [hUeq] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  push Not at hdisjZ
  -- Helper: if {p, a} ∈ E and {q, b} ∈ E for {a, b} = {u, v}, DONE!
  by_cases hcross1 : ({p, u} : Finset (Fin 13)) ∈ E ∧ ({q, v} : Finset (Fin 13)) ∈ E
  · exact hM2 p u q v hcross1.1 hcross1.2 hpq hpv hqu.symm huv (by rw [hUeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  by_cases hcross2 : ({p, v} : Finset (Fin 13)) ∈ E ∧ ({q, u} : Finset (Fin 13)) ∈ E
  · exact hM2 p v q u hcross2.1 hcross2.2 hpq hpu hqv.symm huv.symm (by rw [hUeq]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  -- Helper: bound deg_E(p) via Np and {u, v}
  have hNp_sub : W.filter (fun y => y ≠ p ∧ ({p, y} : Finset (Fin 13)) ∈ E) ⊆
      Np ∪ ({u, v} : Finset (Fin 13)).filter (fun y => ({p, y} : Finset (Fin 13)) ∈ E) := by
    intro y hy
    have hyW := (mem_filter.mp hy).1; have hyp := (mem_filter.mp hy).2.1; have hpyE := (mem_filter.mp hy).2.2
    by_cases hyU : y ∈ U
    · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU
      rcases hyU with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hpyE⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hpyE⟩)
      · exact absurd rfl hyp
      · exact absurd hpyE hpqE
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hpyE⟩)
  have hNq_sub : W.filter (fun y => y ≠ q ∧ ({q, y} : Finset (Fin 13)) ∈ E) ⊆
      Nq ∪ ({u, v} : Finset (Fin 13)).filter (fun y => ({q, y} : Finset (Fin 13)) ∈ E) := by
    intro y hy
    have hyW := (mem_filter.mp hy).1; have hyq := (mem_filter.mp hy).2.1; have hqyE := (mem_filter.mp hy).2.2
    by_cases hyU : y ∈ U
    · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU
      rcases hyU with rfl | rfl | rfl | rfl
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hqyE⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨by simp, hqyE⟩)
      · exact absurd (by simpa [pair_comm] using hqyE) hpqE
      · exact absurd rfl hyq
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hqyE⟩)
  have hp_deg_le : (E.filter fun e => p ∈ e).card ≤ Np.card +
      (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card := by
    rw [← hnbr_card p]; exact (card_le_card hNp_sub).trans (card_union_le _ _)
  have hq_deg_le : (E.filter fun e => q ∈ e).card ≤ Nq.card +
      (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card := by
    rw [← hnbr_card q]; exact (card_le_card hNq_sub).trans (card_union_le _ _)
  -- Helper: if {p, u}, {p, v}, {q, z} ∈ E (z ∈ Z), and deg_E(p) = 2, then close!
  have hclose_one_empty : ∀ (p0 q0 : Fin 13) (hp0U : p0 ∈ U) (hq0U : q0 ∈ U) (hpq0 : p0 ≠ q0)
      (hp0u : p0 ≠ u) (hp0v : p0 ≠ v) (hq0u : q0 ≠ u) (hq0v : q0 ≠ v)
      (hU0 : U = {u, v, p0, q0})
      (hpu0 : ({p0, u} : Finset (Fin 13)) ∈ E) (hpv0 : ({p0, v} : Finset (Fin 13)) ∈ E)
      (hqu0 : ({q0, u} : Finset (Fin 13)) ∉ E) (hqv0 : ({q0, v} : Finset (Fin 13)) ∉ E)
      (hp0_deg2 : (E.filter fun e => p0 ∈ e).card = 2)
      (hpq0E : ({p0, q0} : Finset (Fin 13)) ∉ E),
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
    intro p0 q0 hp0U hq0U hpq0 hp0u hp0v hq0u hq0v hU0 hpu0 hpv0 hqu0 hqv0 hp0_deg2 hpq0E
    -- q0 has ALL ≥ 2 neighbors in Z (since q0 not adj to u, v, p0)!
    have hNq0_ge2 : 2 ≤ (Z.filter fun z => ({q0, z} : Finset (Fin 13)) ∈ E).card := by
      have hsub : W.filter (fun y => y ≠ q0 ∧ ({q0, y} : Finset (Fin 13)) ∈ E) ⊆
          Z.filter (fun z => ({q0, z} : Finset (Fin 13)) ∈ E) := by
        intro y hy
        have hyW := (mem_filter.mp hy).1; have hyq := (mem_filter.mp hy).2.1; have hqyE := (mem_filter.mp hy).2.2
        by_cases hyU : y ∈ U
        · exfalso; rw [hU0] at hyU; simp only [mem_insert, mem_singleton] at hyU
          rcases hyU with rfl | rfl | rfl | rfl
          · exact hqu0 hqyE
          · exact hqv0 hqyE
          · exact hpq0E (by simpa [pair_comm] using hqyE)
          · exact hyq rfl
        · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW, hyU⟩, hqyE⟩
      have hd := hdeg2 q0 hq0U; rw [← hnbr_card q0] at hd
      exact hd.trans (card_le_card hsub)
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.mp (by omega : 1 < (Z.filter fun z => ({q0, z} : Finset (Fin 13)) ∈ E).card)
    have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_filter.mp hz1).1).2
    have hz2U : z2 ∉ U := (mem_sdiff.mp (mem_filter.mp hz2).1).2
    -- Since p0 has deg = 2, at least ONE of {u, v} has deg ≥ 3!
    have huv_deg3 : 3 ≤ (E.filter fun e => u ∈ e).card ∨ 3 ≤ (E.filter fun e => v ∈ e).card := by
      by_contra hno; push Not at hno
      have hsub : U.filter (fun x => 3 ≤ (E.filter fun e => x ∈ e).card) ⊆ {q0} := by
        intro x hx; have hxU := (mem_filter.mp hx).1; have hx3 := (mem_filter.mp hx).2
        rw [hU0] at hxU; simp only [mem_insert, mem_singleton] at hxU ⊢
        rcases hxU with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · rfl
      have := (card_le_card hsub).trans (by simp : ({q0} : Finset (Fin 13)).card ≤ 1); omega
    -- Any vertex w ∈ {u, v} with deg_E(w) ≥ 3 has a neighbor z ∈ Z (since w not adj to q0, only {u,v,p0}\{w} has 2 verts!)
    have hZ_of_deg3 : ∀ (w w' : Fin 13), w ∈ ({u, v} : Finset (Fin 13)) → w' ∈ ({u, v} : Finset (Fin 13)) →
        w ≠ w' → ({q0, w} : Finset (Fin 13)) ∉ E → 3 ≤ (E.filter fun e => w ∈ e).card →
        ∃ z ∈ Z, ({w, z} : Finset (Fin 13)) ∈ E := fun w w' hw hw' hww' hqwE hw3 => by
      by_contra hno; push Not at hno
      have hsub : W.filter (fun y => y ≠ w ∧ ({w, y} : Finset (Fin 13)) ∈ E) ⊆ {w', p0} := by
        intro y hy
        have hyW := (mem_filter.mp hy).1; have hyw := (mem_filter.mp hy).2.1; have hwyE := (mem_filter.mp hy).2.2
        by_cases hyU : y ∈ U
        · rw [hU0] at hyU; simp only [mem_insert, mem_singleton] at hyU hw hw' ⊢
          rcases hyU with rfl | rfl | rfl | rfl
          · rcases hw with rfl | rfl
            · exact absurd rfl hyw
            · rcases hw' with rfl | rfl; exact Or.inl rfl; exact absurd rfl hww'
          · rcases hw with rfl | rfl
            · rcases hw' with rfl | rfl; exact absurd rfl hww'; exact Or.inl rfl
            · exact absurd rfl hyw
          · exact Or.inr rfl
          · exact absurd (by simpa [pair_comm] using hwyE) hqwE
        · exact absurd hwyE (hno y (mem_sdiff.mpr ⟨hyW, hyU⟩))
      rw [← hnbr_card w] at hw3
      have hle := (card_le_card hsub).trans (card_le_two)
      omega
    rcases huv_deg3 with hu3 | hv3
    · obtain ⟨z, hzZ, huzE⟩ := hZ_of_deg3 u v (by simp) (by simp) huv hqu0 hu3
      have hzU : z ∉ U := (mem_sdiff.mp hzZ).2
      have ⟨zq, hzqE, hzqU, hzzq⟩ : ∃ zq : Fin 13, ({q0, zq} : Finset (Fin 13)) ∈ E ∧ zq ∉ U ∧ z ≠ zq := by
        by_cases h1 : z = z1
        · exact ⟨z2, (mem_filter.mp hz2).2, hz2U, h1 ▸ hz12⟩
        · exact ⟨z1, (mem_filter.mp hz1).2, hz1U, h1⟩
      refine hM3 p0 v u z q0 zq hpv0 huzE hzqE ?_ ?_ ?_ ?_
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hp0u rfl
          · exact hzU hp0U
          · exact huv.symm rfl
          · exact hzU hvU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hpq0 rfl
          · exact hzqU hp0U
          · exact hq0v.symm rfl
          · exact hzqU hvU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hq0u.symm rfl
          · exact hzqU huU
          · exact hzU hq0U
          · exact hzzq rfl
      · intro x hx; rw [hU0] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨z, hzZ, hvzE⟩ := hZ_of_deg3 v u (by simp) (by simp) huv.symm hqv0 hv3
      have hzU : z ∉ U := (mem_sdiff.mp hzZ).2
      have ⟨zq, hzqE, hzqU, hzzq⟩ : ∃ zq : Fin 13, ({q0, zq} : Finset (Fin 13)) ∈ E ∧ zq ∉ U ∧ z ≠ zq := by
        by_cases h1 : z = z1
        · exact ⟨z2, (mem_filter.mp hz2).2, hz2U, h1 ▸ hz12⟩
        · exact ⟨z1, (mem_filter.mp hz1).2, hz1U, h1⟩
      refine hM3 p0 u v z q0 zq hpu0 hvzE hzqE ?_ ?_ ?_ ?_
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hp0v rfl
          · exact hzU hp0U
          · exact huv rfl
          · exact hzU huU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hpq0 rfl
          · exact hzqU hp0U
          · exact hq0u.symm rfl
          · exact hzqU huU
      · exact disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hq0v.symm rfl
          · exact hzqU hvU
          · exact hzU hq0U
          · exact hzzq rfl
      · intro x hx; rw [hU0] at hx; simp only [mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp
  -- Now split on Np = ∅, Nq = ∅, or both nonempty (hence Np = Nq = {z0})!
  by_cases hNp_em : Np = ∅
  · have hp_deg := hdeg2 p hpU
    have hle_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans card_le_two
    have heq_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) = {u, v} :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair huv]; rw [hNp_em, card_empty] at hp_deg_le; omega)
    have hu_in : u ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) :=
      heq_uv.symm ▸ mem_insert_self u {v}
    have hv_in : v ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) :=
      heq_uv.symm ▸ mem_insert_of_mem (mem_singleton_self v)
    have hpuE : ({p, u} : Finset (Fin 13)) ∈ E := (mem_filter.mp hu_in).2
    have hpvE : ({p, v} : Finset (Fin 13)) ∈ E := (mem_filter.mp hv_in).2
    have hquE : ({q, u} : Finset (Fin 13)) ∉ E := fun h => hcross2 ⟨hpvE, h⟩
    have hqvE : ({q, v} : Finset (Fin 13)) ∉ E := fun h => hcross1 ⟨hpuE, h⟩
    have hp_d2 : (E.filter fun e => p ∈ e).card = 2 := by rw [hNp_em, card_empty] at hp_deg_le; omega
    exact hclose_one_empty p q hpU hqU hpq hpu hpv hqu hqv hUeq hpuE hpvE hquE hqvE hp_d2 hpqE
  · by_cases hNq_em : Nq = ∅
    · have hq_deg := hdeg2 q hqU
      have hle_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
        (card_le_card (filter_subset _ _)).trans card_le_two
      have heq_uv : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) = {u, v} :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_pair huv]; rw [hNq_em, card_empty] at hq_deg_le; omega)
      have hu_in : u ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) :=
        heq_uv.symm ▸ mem_insert_self u {v}
      have hv_in : v ∈ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) :=
        heq_uv.symm ▸ mem_insert_of_mem (mem_singleton_self v)
      have hquE : ({q, u} : Finset (Fin 13)) ∈ E := (mem_filter.mp hu_in).2
      have hqvE : ({q, v} : Finset (Fin 13)) ∈ E := (mem_filter.mp hv_in).2
      have hpuE : ({p, u} : Finset (Fin 13)) ∉ E := fun h => hcross1 ⟨h, hqvE⟩
      have hpvE : ({p, v} : Finset (Fin 13)) ∉ E := fun h => hcross2 ⟨h, hquE⟩
      have hq_d2 : (E.filter fun e => q ∈ e).card = 2 := by rw [hNq_em, card_empty] at hq_deg_le; omega
      have hUeq' : U = {u, v, q, p} := by rw [hUeq]; ext x; simp only [mem_insert, mem_singleton]; tauto
      exact hclose_one_empty q p hqU hpU hpq.symm hqu hqv hpu hpv hUeq' hquE hqvE hpuE hpvE hq_d2 (by simpa [pair_comm] using hpqE)
    · -- Both Np and Nq are nonempty, so Np = Nq = {z0}!
      obtain ⟨z0, hz0p⟩ := nonempty_iff_ne_empty.mpr hNp_em
      obtain ⟨z0', hz0q⟩ := nonempty_iff_ne_empty.mpr hNq_em
      have hz0_eq : z0 = z0' := hdisjZ z0 hz0p z0' hz0q
      subst hz0_eq
      have hNp_eq : Np = {z0} := eq_singleton_iff_unique_mem.mpr ⟨hz0p, fun z hz => hdisjZ z hz z0 hz0q⟩
      have hNq_eq : Nq = {z0} := eq_singleton_iff_unique_mem.mpr ⟨hz0q, fun z hz => (hdisjZ z0 hz0p z hz).symm⟩
      have hz0U : z0 ∉ U := (mem_sdiff.mp (mem_filter.mp hz0p).1).2
      have hp_uv : 1 ≤ (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card := by
        have := hdeg2 p hpU; rw [hNp_eq, card_singleton] at hp_deg_le; omega
      have hq_uv : 1 ≤ (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card := by
        have := hdeg2 q hqU; rw [hNq_eq, card_singleton] at hq_deg_le; omega
      obtain ⟨yp, hyp⟩ := card_pos.mp hp_uv
      obtain ⟨yq, hyq⟩ := card_pos.mp hq_uv
      have hyp_mem := (mem_filter.mp hyp).1; have hypE := (mem_filter.mp hyp).2
      have hyq_mem := (mem_filter.mp hyq).1; have hyqE := (mem_filter.mp hyq).2
      simp only [mem_insert, mem_singleton] at hyp_mem hyq_mem
      -- Must have yp = yq (else hcross1 or hcross2!), and deg(p) = deg(q) = 2, so deg(u) ≥ 3 AND deg(v) ≥ 3!
      have hclose_same : ∀ (w w' : Fin 13), w ∈ ({u, v} : Finset (Fin 13)) → w' ∈ ({u, v} : Finset (Fin 13)) →
          w ≠ w' → ({p, w} : Finset (Fin 13)) ∈ E → ({q, w} : Finset (Fin 13)) ∈ E →
          ({p, w'} : Finset (Fin 13)) ∉ E → ({q, w'} : Finset (Fin 13)) ∉ E →
          ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
        intro w w' hw hw' hww' hpwE hqwE hpw' hqw'
        have hp_d2 : (E.filter fun e => p ∈ e).card = 2 := by
          have hle : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            have hsub : (({u, v} : Finset (Fin 13)).filter fun y => ({p, y} : Finset (Fin 13)) ∈ E) ⊆ {w} := by
              intro y hy; have h1 := (mem_filter.mp hy).1; have h2 := (mem_filter.mp hy).2
              simp only [mem_insert, mem_singleton] at h1 hw hw' ⊢
              rcases hw with rfl | rfl
              · rcases hw' with rfl | rfl; exact absurd rfl hww'
                rcases h1 with rfl | rfl; rfl; exact absurd h2 hpw'
              · rcases hw' with rfl | rfl
                · rcases h1 with rfl | rfl; exact absurd h2 hpw'; rfl
                · exact absurd rfl hww'
            exact (card_le_card hsub).trans (by simp)
          have := hdeg2 p hpU; rw [hNp_eq, card_singleton] at hp_deg_le; omega
        have hq_d2 : (E.filter fun e => q ∈ e).card = 2 := by
          have hle : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            have hsub : (({u, v} : Finset (Fin 13)).filter fun y => ({q, y} : Finset (Fin 13)) ∈ E) ⊆ {w} := by
              intro y hy; have h1 := (mem_filter.mp hy).1; have h2 := (mem_filter.mp hy).2
              simp only [mem_insert, mem_singleton] at h1 hw hw' ⊢
              rcases hw with rfl | rfl
              · rcases hw' with rfl | rfl; exact absurd rfl hww'
                rcases h1 with rfl | rfl; rfl; exact absurd h2 hqw'
              · rcases hw' with rfl | rfl
                · rcases h1 with rfl | rfl; exact absurd h2 hqw'; rfl
                · exact absurd rfl hww'
            exact (card_le_card hsub).trans (by simp)
          have := hdeg2 q hqU; rw [hNq_eq, card_singleton] at hq_deg_le; omega
        -- Therefore deg(w') ≥ 3!
        have hw'_deg3 : 3 ≤ (E.filter fun e => w' ∈ e).card := by
          by_contra hlt; push Not at hlt
          have hsub : U.filter (fun x => 3 ≤ (E.filter fun e => x ∈ e).card) ⊆ {w} := by
            intro x hx; have hxU := (mem_filter.mp hx).1; have hx3 := (mem_filter.mp hx).2
            rw [hUeq] at hxU; simp only [mem_insert, mem_singleton] at hxU hw hw' ⊢
            rcases hxU with rfl | rfl | rfl | rfl
            · rcases hw with rfl | rfl; rfl; rcases hw' with rfl | rfl; omega; exact absurd rfl hww'
            · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; omega; rfl
            · omega
            · omega
          have := (card_le_card hsub).trans (by simp : ({w} : Finset (Fin 13)).card ≤ 1); omega
        -- w' has a neighbor z1 ∈ Z \ {z0} (since w' not adj to p, q, so only {w, z0} has 2 verts < 3!)
        have hex_z1 : ∃ z1 ∈ Z.erase z0, ({w', z1} : Finset (Fin 13)) ∈ E := by
          by_contra hno; push Not at hno
          have hsub : W.filter (fun y => y ≠ w' ∧ ({w', y} : Finset (Fin 13)) ∈ E) ⊆ {w, z0} := by
            intro y hy
            have hyW := (mem_filter.mp hy).1; have hyw' := (mem_filter.mp hy).2.1; have hwyE := (mem_filter.mp hy).2.2
            by_cases hyU : y ∈ U
            · rw [hUeq] at hyU; simp only [mem_insert, mem_singleton] at hyU hw hw' ⊢
              rcases hyU with rfl | rfl | rfl | rfl
              · rcases hw with rfl | rfl; exact Or.inl rfl; rcases hw' with rfl | rfl; exact absurd rfl hyw'; exact absurd rfl hww'
              · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; exact absurd rfl hyw'; exact Or.inl rfl
              · exact absurd (by simpa [pair_comm] using hwyE) hpw'
              · exact absurd (by simpa [pair_comm] using hwyE) hqw'
            · by_cases hyz0 : y = z0
              · exact mem_insert_of_mem (mem_singleton.mpr hyz0)
              · exact absurd hwyE (hno y (mem_erase.mpr ⟨hyz0, mem_sdiff.mpr ⟨hyW, hyU⟩⟩))
          rw [← hnbr_card w'] at hw'_deg3
          have := (card_le_card hsub).trans card_le_two; omega
        obtain ⟨z1, hz1, hw'z1E⟩ := hex_z1
        have hz10 : z1 ≠ z0 := ne_of_mem_erase hz1
        have hz1U : z1 ∉ U := (mem_sdiff.mp (mem_of_mem_erase hz1)).2
        have hwU : w ∈ U := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hw'U : w' ∈ U := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        have hpw_ne : p ≠ w := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hqw_ne : q ≠ w := by simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
        have hpw'_ne : p ≠ w' := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        have hqw'_ne : q ≠ w' := by simp only [mem_insert, mem_singleton] at hw'; rcases hw' with rfl | rfl <;> assumption
        refine hM3 p w q z0 w' z1 hpwE (mem_filter.mp hz0q).2 hw'z1E ?_ ?_ ?_ ?_
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hpq rfl
            · exact hz0U hpU
            · exact hqw_ne.symm rfl
            · exact hz0U hwU
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hpw'_ne rfl
            · exact hz1U hpU
            · exact hww' rfl
            · exact hz1U hwU
        · exact disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hqw'_ne rfl
            · exact hz1U hqU
            · exact hz0U hw'U
            · exact hz10.symm rfl
        · intro x hx; rw [hUeq] at hx; simp only [mem_insert, mem_singleton] at hx hw hw' ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · rcases hw with rfl | rfl; simp; rcases hw' with rfl | rfl; simp; exact absurd rfl hww'
          · rcases hw with rfl | rfl; rcases hw' with rfl | rfl; exact absurd rfl hww'; simp; simp
          · simp
          · simp
      rcases hyp_mem with h1 | h1 <;> rcases hyq_mem with h2 | h2
      · rw [h1] at hypE; rw [h2] at hyqE
        exact hclose_same u v (by simp) (by simp) huv hypE hyqE (fun h => hcross2 ⟨h, hyqE⟩) (fun h => hcross1 ⟨hypE, h⟩)
      · rw [h1] at hypE; rw [h2] at hyqE; exact absurd ⟨hypE, hyqE⟩ hcross1
      · rw [h1] at hypE; rw [h2] at hyqE; exact absurd ⟨hypE, hyqE⟩ hcross2
      · rw [h1] at hypE; rw [h2] at hyqE
        exact hclose_same v u (by simp) (by simp) huv.symm hypE hyqE (fun h => hcross1 ⟨h, hyqE⟩) (fun h => hcross2 ⟨hypE, h⟩)

/-- Corollary: on a 7-vertex set `W`, if `|U| = 4` with degrees `≥ (4, 3, 2, 2)`,
    then `U` is 100% coverable by a matching in `E`. -/
private lemma matching_cover_4_deg4322
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (U : Finset (Fin 13)) (hUW : U ⊆ W) (hU4 : U.card = 4)
    (hdeg2 : ∀ x ∈ U, 2 ≤ (E.filter fun e => x ∈ e).card)
    (hdeg3_2 : 2 ≤ (U.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card)
    (hdeg4_1 : ∃ u ∈ U, 4 ≤ (E.filter fun e => u ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
  obtain ⟨u, huU, hu4⟩ := hdeg4_1
  have hedge : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ ({a, b} : Finset (Fin 13)) ∈ E := by
    by_contra hno; push Not at hno
    have hsub : (E.filter fun e => u ∈ e) ⊆ (W \ U).image fun z => ({u, z} : Finset (Fin 13)) := by
      intro e he
      have heE := (mem_filter.mp he).1; have hue := (mem_filter.mp he).2
      have h1 : (e.erase u).card = 1 := by rw [card_erase_of_mem hue, hE2 e heE]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hze : z ∈ e := mem_of_mem_erase (hz ▸ mem_singleton_self z)
      have hzu : z ≠ u := ne_of_mem_erase (hz ▸ mem_singleton_self z)
      have heq : ({u, z} : Finset (Fin 13)) = e :=
        eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hze)) (by rw [card_pair hzu.symm, hE2 e heE])
      have hznotU : z ∉ U := fun hzU => hno u huU z hzU hzu.symm (heq.symm ▸ heE)
      exact mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hEW e heE hze, hznotU⟩, heq⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_sdiff_of_subset hUW, hW7, hU4] at hle; omega
  exact matching_cover_4_deg3322_edge W hW7 E hE2 hEW U hUW hU4 hdeg2 hdeg3_2 hedge

/-- Generalized coverability predicate for a set `S ⊆ W` (`|W| = 7`) under `deg_E(v) ≥ rem v + 1`:
    `S` is provably coverable if `|S| ≤ 2`, or (`|S| = 3 ∧ ∃ v ∈ S, 2 ≤ rem v`),
    or (`|S| = 4 ∧ (∃ v ∈ S, 3 ≤ rem v) ∧ 2 ≤ |{v ∈ S | 2 ≤ rem v}|`). -/
private lemma matching_cover_of_rem_tiers
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (rem : Fin 13 → ℕ) (S : Finset (Fin 13)) (hSW : S ⊆ W)
    (hrem1 : ∀ x ∈ S, 1 ≤ rem x)
    (hdeg : ∀ x ∈ S, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (hcov_cond : S.card ≤ 2 ∨
      (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
      (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ S ⊆ M.biUnion id := by
  have hdeg2 : ∀ x ∈ S, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
    have := hrem1 x hx; have := hdeg x hx; omega
  rcases hcov_cond with hle2 | ⟨h3, b, hbS, hb2⟩ | ⟨h4, ⟨u, huS, hu3⟩, hge2⟩
  · exact matching_cover_2_deg2 E hE2 S hle2 hdeg2
  · let wt : Fin 13 → ℕ := fun x => if x ∈ S then 1 else 0
    obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
    have hSdef : S = univ.filter fun x => 1 ≤ wt x := by
      ext x; simp only [wt, mem_filter, mem_univ, true_and]; split_ifs with h <;> simp [h]
    have hdb3 : 3 ≤ (E.filter fun e => b ∈ e).card := by have := hdeg b hbS; omega
    exact ⟨M, hME, hMm, matching_cover_3_with_deg3 E hE2 wt 1 le_rfl M hME hMm hMmax S hSdef h3 hdeg2 ⟨b, hbS, hdb3⟩⟩
  · have hdeg3_2 : 2 ≤ (S.filter fun x => 3 ≤ (E.filter fun e => x ∈ e).card).card :=
      hge2.trans (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have := (mem_filter.mp hx).2; have := hdeg x (mem_filter.mp hx).1; omega⟩)
    have hdu4 : 4 ≤ (E.filter fun e => u ∈ e).card := by have := hdeg u huS; omega
    exact matching_cover_4_deg4322 W hW7 E hE2 hEW S hSW h4 hdeg2 hdeg3_2 ⟨u, huS, hdu4⟩

/-- Prefix-tier property for ANY max-weight matching `M` on `|W| = 7` with separated tier weights:
    if `S = {x ∈ W | W0 ≤ wt x}` satisfies `∑_{x ∈ W \ S} wt x < W0` (or `S` is a prefix tier with
    `∀ x ∈ W \ S, 7 * wt x < W0`), then:
    1) If `S` is coverable by some matching `M0 ⊆ E`, then `S ⊆ V(M)`.
    2) If `|S \ V(M)| ≥ 2`, then `M.card = 2`, every `x ∈ S \ V(M)` has `rem x = 1`,
       `|S \ V(M)| + 2 ≤ |{x ∈ S | rem x = 1}|`, `|{x ∈ U | 2 ≤ rem x}| ≤ 2`, and `|S \ V(M)| ≤ 3`. -/
private lemma prefix_tier_step_bounds
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (wt : Fin 13 → ℕ) (W0 : ℕ) (hW0 : 1 ≤ W0)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (rem : Fin 13 → ℕ) (U : Finset (Fin 13)) (hUW : U ⊆ W)
    (hwt_U : ∀ x ∈ U, 1 ≤ wt x)
    (hrem1 : ∀ x ∈ U, 1 ≤ rem x)
    (hdeg : ∀ x ∈ U, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (S : Finset (Fin 13)) (hSU : S ⊆ U) (hSdef : S = W.filter fun x => W0 ≤ wt x)
    (hW_sep : ∑ x ∈ W \ S, wt x < W0) :
    ((∃ M0 ⊆ E, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ S ⊆ M0.biUnion id) →
      S ⊆ M.biUnion id) ∧
    (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
    (2 ≤ (S \ M.biUnion id).card →
      M.card = 2 ∧
      (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
      (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
      (S \ M.biUnion id).card ≤ 3 ∧
      (U.filter fun x => 2 ≤ rem x).card ≤ 2) := by
  have hSW : S ⊆ W := hSU.trans hUW
  have hVM_W : M.biUnion id ⊆ W := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME he) hxe
  have hdeg2S : ∀ x ∈ S, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
    have := hrem1 x (hSU hx); have := hdeg x (hSU hx); omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M0, hM0E, hM0m, hM0S⟩
    by_contra hnot
    obtain ⟨z, hzS, hzM⟩ := not_subset.mp hnot
    have hM0_ge : ∑ x ∈ S, wt x ≤ ∑ x ∈ M0.biUnion id, wt x := sum_le_sum_of_subset hM0S
    have hM_le : ∑ x ∈ M.biUnion id, wt x ≤ (∑ x ∈ S.erase z, wt x) + ∑ x ∈ W \ S, wt x := by
      have hsub : M.biUnion id ⊆ S.erase z ∪ (W \ S) := fun x hx => by
        by_cases hxS : x ∈ S
        · exact mem_union_left _ (mem_erase.mpr ⟨fun hxz => hzM (hxz ▸ hx), hxS⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hVM_W hx, hxS⟩)
      have hdj : Disjoint (S.erase z) (W \ S) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
      calc ∑ x ∈ M.biUnion id, wt x ≤ ∑ x ∈ S.erase z ∪ (W \ S), wt x := sum_le_sum_of_subset hsub
        _ = (∑ x ∈ S.erase z, wt x) + ∑ x ∈ W \ S, wt x := sum_union hdj
    have hS_split := add_sum_erase S wt hzS
    have hzS' : z ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hzS
    have hwtz : W0 ≤ wt z := (mem_filter.mp hzS').2
    have hmax := hMmax M0 hM0E hM0m
    omega
  · intro x hx
    have hxS := (mem_sdiff.mp hx).1; have hxM := (mem_sdiff.mp hx).2
    have hxS' : x ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hxS
    have hwx : W0 ≤ wt x := (mem_filter.mp hxS').2
    have h1 := matching_cover_ge_min_deg_weighted E hE2 wt M hME hMm hMmax x hxM (by omega)
    have hsub : (M.biUnion id).filter (fun y => wt x ≤ wt y) ⊆ S ∩ M.biUnion id := fun y hy => by
      have hyM := (mem_filter.mp hy).1; have hwy := (mem_filter.mp hy).2
      exact mem_inter.mpr ⟨hSdef ▸ mem_filter.mpr ⟨hVM_W hyM, hwx.trans hwy⟩, hyM⟩
    have hdx := hdeg x (hSU hxS)
    exact hdx.trans (h1.trans (card_le_card hsub))
  · intro hmiss2
    have ⟨hM2, hmiss_d2, hcard_d2, _⟩ :=
      matching_cover_7_miss_ge2 W hW7 E hE2 hEW wt W0 hW0 M hME hMm hMmax S hSW hSdef hdeg2S hmiss2
    have hVM_card : (M.biUnion id).card = 4 := by
      rw [card_biUnion (t := id) (fun e₁ h1 e₂ h2 hne => hMm e₁ h1 e₂ h2 hne)]
      have hsum : ∑ e ∈ M, (id e).card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => hE2 e (hME he)
      rw [hsum, sum_const, smul_eq_mul, hM2]
    have hmiss_le3 : (S \ M.biUnion id).card ≤ 3 := by
      have hsub : S \ M.biUnion id ⊆ W \ M.biUnion id := sdiff_subset_sdiff hSW Subset.rfl
      have hc := card_le_card hsub
      rw [card_sdiff_of_subset hVM_W, hW7, hVM_card] at hc; exact hc
    have hmiss_r1 : ∀ x ∈ S \ M.biUnion id, rem x = 1 := fun x hx => by
      have hd := hmiss_d2 x hx; have hr := hrem1 x (hSU (mem_sdiff.mp hx).1); have hdg := hdeg x (hSU (mem_sdiff.mp hx).1); omega
    have hS_r1 : (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card :=
      hcard_d2.trans (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, by
        have hd := (mem_filter.mp hx).2; have hr := hrem1 x (hSU (mem_filter.mp hx).1)
        have hdg := hdeg x (hSU (mem_filter.mp hx).1); omega⟩)
    -- Every v ∈ U with 2 ≤ rem v lies in V(M) (by matching_miss_two_deg_sum),
    -- and (S ∩ V(M)) has ≥ 2 vertices of deg_E = 2 (from hcard_d2), disjoint from U_ge2, so |U_ge2| ≤ 4 - 2 = 2!
    have hUge2_le2 : (U.filter fun x => 2 ≤ rem x).card ≤ 2 := by
      obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (S \ M.biUnion id).card)
      have hx1S := (mem_sdiff.mp hx1).1; have hx1M := (mem_sdiff.mp hx1).2
      have hx1S' : x1 ∈ W.filter fun x => W0 ≤ wt x := hSdef ▸ hx1S
      have hx1w : 1 ≤ wt x1 := by have := (mem_filter.mp hx1S').2; omega
      have hge2_in_VM : U.filter (fun x => 2 ≤ rem x) ⊆ M.biUnion id := fun v hv => by
        have hvU := (mem_filter.mp hv).1; have hv2 := (mem_filter.mp hv).2
        by_contra hvM
        have hvnx1 : v ≠ x1 := fun h => by have := hmiss_r1 x1 hx1; rw [← h] at this; omega
        have hsum := matching_miss_two_deg_sum E hE2 wt M hME hMm hMmax v x1 hvnx1 hvM hx1M (hwt_U v hvU) hx1w
        have hdv := hdeg v hvU; have hdx := hdeg x1 (hSU hx1S); have hr1 := hrem1 x1 (hSU hx1S)
        rw [hM2] at hsum; omega
      let D2M := (S ∩ M.biUnion id).filter fun x => (E.filter fun e => x ∈ e).card = 2
      have hD2M_ge2 : 2 ≤ D2M.card := by
        have hsub : S.filter (fun x => (E.filter fun e => x ∈ e).card = 2) ⊆ (S \ M.biUnion id) ∪ D2M := by
          intro x hx
          by_cases hxM : x ∈ M.biUnion id
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hx).1, hxM⟩, (mem_filter.mp hx).2⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxM⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _); omega
      have hdj : Disjoint (U.filter fun x => 2 ≤ rem x) D2M := disjoint_left.mpr fun v h1 h2 => by
        have hvU := (mem_filter.mp h1).1; have hv2 := (mem_filter.mp h1).2
        have hdv2 := (mem_filter.mp h2).2; have hdg := hdeg v hvU; omega
      have hun_sub : (U.filter fun x => 2 ≤ rem x) ∪ D2M ⊆ M.biUnion id :=
        union_subset hge2_in_VM (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2)
      have hc := card_le_card hun_sub
      rw [card_union_of_disjoint hdj, hVM_card] at hc; omega
    exact ⟨hM2, hmiss_r1, hS_r1, hmiss_le3, hUge2_le2⟩

/-- 5-tier weighted matching step on a 7-vertex color `W` (`|W| = 7`) for Type 2 small stars.
    Tiers (exponentially separated):
      T0   (rem = av):          10^8
      U3   (rem ≥ 3):           10^7
      T1_1 (rem = 1 ∧ av = 2):  10^6
      U1   (rem = 1):           10^5
      T1_2 (rem = 2 ∧ av = 3):  10^3
      U    (rest):              10
    Given that `T0` is provably coverable, returns `M ⊆ E` covering `T0` and satisfying
    all prefix-tier bounds on `tier0b = T0 ∪ U3`, `tier1 = tier0b ∪ T1_1`,
    `tier2 = tier1 ∪ U1`, `tier3 = tier2 ∪ T1_2`, and `U`. -/
private lemma T2_small_step
    (W : Finset (Fin 13)) (hW7 : W.card = 7)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (rem av : Fin 13 → ℕ) (U : Finset (Fin 13)) (hUW : U ⊆ W)
    (hrem1 : ∀ x ∈ U, 1 ≤ rem x)
    (hrem_le_av : ∀ x ∈ U, rem x ≤ av x)
    (hdeg : ∀ x ∈ U, rem x + 1 ≤ (E.filter fun e => x ∈ e).card)
    (hT0_cov : let T0 := U.filter fun x => rem x = av x
      T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
      (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card)) :
    let T0 := U.filter fun x => rem x = av x
    let U3 := U.filter fun x => 3 ≤ rem x
    let T1_1 := U.filter fun x => rem x = 1 ∧ av x = 2
    let U1 := U.filter fun x => rem x = 1
    let T1_2 := U.filter fun x => rem x = 2 ∧ av x = 3
    let tier0b := T0 ∪ U3
    let tier1 := tier0b ∪ T1_1
    let tier2 := tier1 ∪ U1
    let tier3 := tier2 ∪ T1_2
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      T0 ⊆ M.biUnion id ∧
      (∀ S ∈ ({tier0b, tier1, tier2, tier3, U} : Finset (Finset (Fin 13))),
        ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
          (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
          S ⊆ M.biUnion id) ∧
        (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
        (2 ≤ (S \ M.biUnion id).card →
          M.card = 2 ∧
          (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
          (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
          (S \ M.biUnion id).card ≤ 3 ∧
          (U.filter fun x => 2 ≤ rem x).card ≤ 2)) := by
  intro T0 U3 T1_1 U1 T1_2 tier0b tier1 tier2 tier3
  let wt : Fin 13 → ℕ := fun x =>
    if x ∈ T0 then 100000000
    else if x ∈ U3 then 10000000
    else if x ∈ T1_1 then 1000000
    else if x ∈ U1 then 100000
    else if x ∈ T1_2 then 1000
    else if x ∈ U then 10
    else 0
  obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
  have hsep : ∀ (S : Finset (Fin 13)) (W0 B : ℕ), 1 ≤ W0 → 7 * B < W0 →
      S ⊆ U → S = W.filter (fun x => W0 ≤ wt x) → (∀ x ∈ W \ S, wt x ≤ B) →
      ((S.card ≤ 2 ∨ (S.card = 3 ∧ ∃ x ∈ S, 2 ≤ rem x) ∨
        (S.card = 4 ∧ (∃ x ∈ S, 3 ≤ rem x) ∧ 2 ≤ (S.filter fun x => 2 ≤ rem x).card)) →
        S ⊆ M.biUnion id) ∧
      (∀ x ∈ S \ M.biUnion id, rem x + 1 ≤ (S ∩ M.biUnion id).card) ∧
      (2 ≤ (S \ M.biUnion id).card →
        M.card = 2 ∧ (∀ x ∈ S \ M.biUnion id, rem x = 1) ∧
        (S \ M.biUnion id).card + 2 ≤ (S.filter fun x => rem x = 1).card ∧
        (S \ M.biUnion id).card ≤ 3 ∧ (U.filter fun x => 2 ≤ rem x).card ≤ 2) := by
    intro S W0 B hW0 h7B hSU hSdef hB
    have hsum_lt : ∑ x ∈ W \ S, wt x < W0 := by
      have h1 : ∑ x ∈ W \ S, wt x ≤ ∑ _x ∈ W \ S, B := sum_le_sum hB
      rw [sum_const, smul_eq_mul] at h1
      have h2 : (W \ S).card ≤ 7 := (card_le_card sdiff_subset).trans (le_of_eq hW7)
      have h3 : (W \ S).card * B ≤ 7 * B := Nat.mul_le_mul_right B h2
      omega
    have hpt := prefix_tier_step_bounds W hW7 E hE2 hEW wt W0 hW0 M hME hMm hMmax rem U hUW
      (fun x hx => by dsimp only [wt]; split_ifs <;> omega) hrem1 hdeg S hSU hSdef hsum_lt
    exact ⟨fun hc => hpt.1 (matching_cover_of_rem_tiers W hW7 E hE2 hEW rem S (hSU.trans hUW)
      (fun x hx => hrem1 x (hSU hx)) (fun x hx => hdeg x (hSU hx)) hc), hpt.2.1, hpt.2.2⟩
  have hT0_sub : T0 ⊆ U := filter_subset _ _
  have ht0b_sub : tier0b ⊆ U := union_subset hT0_sub (filter_subset _ _)
  have ht1_sub : tier1 ⊆ U := union_subset ht0b_sub (filter_subset _ _)
  have ht2_sub : tier2 ⊆ U := union_subset ht1_sub (filter_subset _ _)
  have ht3_sub : tier3 ⊆ U := union_subset ht2_sub (filter_subset _ _)
  have hT0_def : T0 = W.filter fun x => 100000000 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW (hT0_sub hx), by rw [if_pos hx]⟩
    · rintro ⟨_, hw⟩; by_contra h; rw [if_neg h] at hw; split_ifs at hw <;> omega
  have ht0b_def : tier0b = W.filter fun x => 10000000 ≤ wt x := by
    ext x; simp only [wt, tier0b, mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩; by_cases h1 : x ∈ T0; exact Or.inl h1
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inr h2
      rw [if_neg h2] at hw; split_ifs at hw <;> omega
  have ht1_def : tier1 = W.filter fun x => 1000000 ≤ wt x := by
    ext x; simp only [wt, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl h1)
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inr h2)
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inr h3
      rw [if_neg h3] at hw; split_ifs at hw <;> omega
  have ht2_def : tier2 = W.filter fun x => 100000 ≤ wt x := by
    ext x; simp only [wt, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl h1))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inr h2))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inr h3)
      rw [if_neg h3] at hw; by_cases h4 : x ∈ U1; exact Or.inr h4
      rw [if_neg h4] at hw; split_ifs at hw <;> omega
  have ht3_def : tier3 = W.filter fun x => 1000 ≤ wt x := by
    ext x; simp only [wt, tier3, tier2, tier1, tier0b, mem_union, mem_filter]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact ⟨hUW (hT0_sub h), by rw [if_pos h]; omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
      · exact ⟨hUW (filter_subset _ _ h), by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      rw [if_neg h1] at hw; by_cases h2 : x ∈ U3; exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      rw [if_neg h2] at hw; by_cases h3 : x ∈ T1_1; exact Or.inl (Or.inl (Or.inr h3))
      rw [if_neg h3] at hw; by_cases h4 : x ∈ U1; exact Or.inl (Or.inr h4)
      rw [if_neg h4] at hw; by_cases h5 : x ∈ T1_2; exact Or.inr h5
      rw [if_neg h5] at hw; split_ifs at hw <;> omega
  have hU_def : U = W.filter fun x => 10 ≤ wt x := by
    ext x; simp only [wt, mem_filter]
    constructor
    · intro hx; exact ⟨hUW hx, by split_ifs <;> omega⟩
    · rintro ⟨_, hw⟩
      by_cases h1 : x ∈ T0; exact hT0_sub h1
      by_cases h2 : x ∈ U3; exact filter_subset _ _ h2
      by_cases h3 : x ∈ T1_1; exact filter_subset _ _ h3
      by_cases h4 : x ∈ U1; exact filter_subset _ _ h4
      by_cases h5 : x ∈ T1_2; exact filter_subset _ _ h5
      by_cases h6 : x ∈ U; exact h6
      simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte] at hw; omega
  have hT0_res := (hsep T0 100000000 10000000 (by omega) (by omega) hT0_sub hT0_def fun x hx => by
    dsimp only [wt]; rw [if_neg (mem_sdiff.mp hx).2]; split_ifs <;> omega).1 hT0_cov
  refine ⟨M, hME, hMm, hT0_res, fun S hS => ?_⟩
  simp only [mem_insert, mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  · exact hsep tier0b 10000000 1000000 (by omega) (by omega) ht0b_sub ht0b_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ h)
      have h2 : x ∉ U3 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2]; split_ifs <;> omega
  · exact hsep tier1 1000000 100000 (by omega) (by omega) ht1_sub ht1_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ h))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3]; split_ifs <;> omega
  · exact hsep tier2 100000 1000 (by omega) (by omega) ht2_sub ht2_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h4 : x ∉ U1 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; split_ifs <;> omega
  · exact hsep tier3 1000 10 (by omega) (by omega) ht3_sub ht3_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      have h2 : x ∉ U3 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ h))))
      have h3 : x ∉ T1_1 := fun h => hn (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
      have h4 : x ∉ U1 := fun h => hn (mem_union_left _ (mem_union_right _ h))
      have h5 : x ∉ T1_2 := fun h => hn (mem_union_right _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]; split_ifs <;> omega
  · exact hsep S 10 0 (by omega) (by omega) Subset.rfl hU_def fun x hx => by
      have hn := (mem_sdiff.mp hx).2
      have h1 : x ∉ T0 := fun h => hn (hT0_sub h)
      have h2 : x ∉ U3 := fun h => hn (filter_subset _ _ h)
      have h3 : x ∉ T1_1 := fun h => hn (filter_subset _ _ h)
      have h4 : x ∉ U1 := fun h => hn (filter_subset _ _ h)
      have h5 : x ∉ T1_2 := fun h => hn (filter_subset _ _ h)
      dsimp only [wt]; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg hn]

namespace Star5K6Ctx

/-- Close the last 2 small stars `c1, c2` whenever `Inv_2` holds:
    `sum_rem ≤ 5 ∧ |Act_pos| ≤ 4 ∧ |Act_pos ∩ S c1| ≤ 2 ∧ |Act_pos ∩ S c2| ≤ 2`
    and `∀ v ∈ Act_pos, rem v ≤ av2 v`. -/
private lemma T2_close_m2 (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c1 c2 : Fin 5) (hc12 : c1 ≠ c2)
    (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (Used : Finset (Finset (Fin 13)))
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0))
    (hrem_le_av : ∀ v ∈ ctx.Act,
      rem v ≤ (if v ∈ ctx.W c1.castSucc then 1 else 0) + (if v ∈ ctx.W c2.castSucc then 1 else 0))
    (hsum5 : ∑ v ∈ ctx.Act.filter (fun v => 1 ≤ rem v), rem v ≤ 5)
    (hpos4 : (ctx.Act.filter fun v => 1 ≤ rem v).card ≤ 4)
    (hS1_le2 : ((ctx.Act.filter fun v => 1 ≤ rem v) ∩ ctx.S c1.castSucc).card ≤ 2)
    (hS2_le2 : ((ctx.Act.filter fun v => 1 ≤ rem v) ∩ ctx.S c2.castSucc).card ≤ 2) :
    ∃ M1 ⊆ ctx.K c1.castSucc \ Used, ∃ M2 ⊆ ctx.K c2.castSucc \ (Used ∪ M1),
      (∀ e₁ ∈ M1, ∀ e₂ ∈ M1, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ M2, ∀ e₂ ∈ M2, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ ctx.Act, rem v ≤ (if v ∈ M1.biUnion id then 1 else 0) + (if v ∈ M2.biUnion id then 1 else 0) := by
  let ActP := ctx.Act.filter fun v => 1 ≤ rem v
  have hsum5' : ∑ v ∈ ActP, rem v ≤ 5 := hsum5
  have hpos4' : ActP.card ≤ 4 := hpos4
  -- Helper: assuming |ActP ∩ S a| ≤ |ActP ∩ S b|, run `a` first and `b` second!
  have hrun_ord : ∀ (a b : Fin 5), a ≠ b → (ctx.S a.castSucc).card = 6 → (ctx.S b.castSucc).card = 6 →
      (ActP ∩ ctx.S a.castSucc).card ≤ 2 → (ActP ∩ ctx.S b.castSucc).card ≤ 2 →
      (ActP ∩ ctx.S a.castSucc).card ≤ (ActP ∩ ctx.S b.castSucc).card →
      (∀ v ∈ ctx.Act, rem v ≤ (if v ∈ ctx.W a.castSucc then 1 else 0) + (if v ∈ ctx.W b.castSucc then 1 else 0)) →
      ∃ Ma ⊆ ctx.K a.castSucc \ Used, ∃ Mb ⊆ ctx.K b.castSucc \ (Used ∪ Ma),
        (∀ e₁ ∈ Ma, ∀ e₂ ∈ Ma, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ e₁ ∈ Mb, ∀ e₂ ∈ Mb, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ v ∈ ctx.Act, rem v ≤ (if v ∈ Ma.biUnion id then 1 else 0) + (if v ∈ Mb.biUnion id then 1 else 0) := by
    intro a b _hab hSa hSb hSa2 hSb2 hle_ab hrav
    have hWa7 : (ctx.W a.castSucc).card = 7 := by
      rw [Star5K6Ctx.W, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSa]
    have hWb7 : (ctx.W b.castSucc).card = 7 := by
      rw [Star5K6Ctx.W, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSb]
    let av : Fin 13 → ℕ := fun v => (if v ∈ ctx.W a.castSucc then 1 else 0) + (if v ∈ ctx.W b.castSucc then 1 else 0)
    let Ua := ActP ∩ ctx.W a.castSucc
    let R2 := ActP.filter fun v => 2 ≤ rem v
    let Oa := ActP ∩ ctx.S b.castSucc
    let Ob := ActP ∩ ctx.S a.castSucc
    have hrem_le2 : ∀ v ∈ ActP, rem v ≤ 2 := fun v hv => by
      have := hrav v (mem_filter.mp hv).1; split_ifs at this <;> omega
    have hR2_eq_sum : ActP.card + R2.card = ∑ v ∈ ActP, rem v := by
      have hsp := sum_filter_add_sum_filter_not ActP (fun v => 2 ≤ rem v) rem
      have h1 : ∑ v ∈ R2, rem v = 2 * R2.card := by
        calc ∑ v ∈ R2, rem v = ∑ _v ∈ R2, 2 := sum_congr rfl fun v hv => by
              have hle := hrem_le2 v (mem_filter.mp hv).1; have hge := (mem_filter.mp hv).2; omega
          _ = 2 * R2.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v = (ActP.filter fun v => ¬ 2 ≤ rem v).card := by
        calc ∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v = ∑ _v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), 1 :=
              sum_congr rfl fun v hv => by have h1 := (mem_filter.mp (mem_filter.mp hv).1).2; have h2 := (mem_filter.mp hv).2; omega
          _ = (ActP.filter fun v => ¬ 2 ≤ rem v).card := by simp
      have hc := card_filter_add_card_filter_not (s := ActP) (fun v => 2 ≤ rem v)
      change R2.card + (ActP.filter fun v => ¬ 2 ≤ rem v).card = ActP.card at hc
      change (∑ v ∈ R2, rem v) + (∑ v ∈ ActP.filter (fun v => ¬ 2 ≤ rem v), rem v) = ∑ v ∈ ActP, rem v at hsp
      omega
    have hR2_le2 : R2.card ≤ 2 := by
      have : R2.card ≤ ActP.card := card_le_card (filter_subset _ _); omega
    have hR2_sub_Wa : R2 ⊆ ctx.W a.castSucc := fun v hv => by
      have h1 := hrav v (mem_filter.mp (mem_filter.mp hv).1).1; have h2 := (mem_filter.mp hv).2
      by_contra hn; rw [if_neg hn] at h1; split_ifs at h1 <;> omega
    have hR2_sub_Wb : R2 ⊆ ctx.W b.castSucc := fun v hv => by
      have h1 := hrav v (mem_filter.mp (mem_filter.mp hv).1).1; have h2 := (mem_filter.mp hv).2
      by_contra hn; rw [if_neg hn] at h1; split_ifs at h1 <;> omega
    have hOa_sub_Wa : Oa ⊆ ctx.W a.castSucc := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvSb := (mem_inter.mp hv).2
      have h1 := hrav v (mem_filter.mp hvA).1; have h2 := (mem_filter.mp hvA).2
      have hnb : v ∉ ctx.W b.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSb
      rw [if_neg hnb] at h1; by_contra hna; rw [if_neg hna] at h1; omega
    have hOb_sub_Wb : Ob ⊆ ctx.W b.castSucc := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvSa := (mem_inter.mp hv).2
      have h1 := hrav v (mem_filter.mp hvA).1; have h2 := (mem_filter.mp hvA).2
      have hna : v ∉ ctx.W a.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSa
      rw [if_neg hna] at h1; by_contra hnb; rw [if_neg hnb] at h1; omega
    have hOa_disj_Ob : Disjoint Oa Ob := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hOa_sub_Wa h1)).2 (mem_inter.mp h2).2
    have hR2_disj_Oa : Disjoint R2 Oa := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hR2_sub_Wb h1)).2 (mem_inter.mp h2).2
    have hR2_disj_Ob : Disjoint R2 Ob := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (hR2_sub_Wa h1)).2 (mem_inter.mp h2).2
    have hT0a_eq : Ua.filter (fun v => rem v = av v) = R2 ∪ Oa := by
      ext v; simp only [Ua, R2, Oa, av, mem_filter, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hvP, hvWa⟩, hreq⟩
        by_cases hvWb : v ∈ ctx.W b.castSucc
        · rw [if_pos hvWa, if_pos hvWb] at hreq; exact Or.inl ⟨hvP, by omega⟩
        · have hvSb : v ∈ ctx.S b.castSucc := by
            by_contra h; exact hvWb (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          exact Or.inr ⟨hvP, hvSb⟩
      · rintro (⟨hvP, hr2⟩ | ⟨hvP, hvSb⟩)
        · have hvWa := hR2_sub_Wa (mem_filter.mpr ⟨hvP, hr2⟩)
          have hvWb := hR2_sub_Wb (mem_filter.mpr ⟨hvP, hr2⟩)
          have hle := hrem_le2 v hvP
          rw [if_pos hvWa, if_pos hvWb]; exact ⟨⟨hvP, hvWa⟩, by omega⟩
        · have hvWa := hOa_sub_Wa (mem_inter.mpr ⟨hvP, hvSb⟩)
          have hnb : v ∉ ctx.W b.castSucc := fun hw => (mem_sdiff.mp hw).2 hvSb
          have h1 := (mem_filter.mp hvP).2; have hle := hrav v (mem_filter.mp hvP).1
          rw [if_pos hvWa, if_neg hnb] at hle ⊢; exact ⟨⟨hvP, hvWa⟩, by omega⟩
    have hR2_Oa_Ob : R2.card + Oa.card + Ob.card ≤ ActP.card := by
      have hsub : R2 ∪ Oa ∪ Ob ⊆ ActP := union_subset (union_subset (filter_subset _ _) inter_subset_left) inter_subset_left
      have hc := card_le_card hsub
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hR2_disj_Ob, hOa_disj_Ob⟩),
          card_union_of_disjoint hR2_disj_Oa] at hc; exact hc
    have hUa_card : Ua.card + Ob.card = ActP.card := by
      have hdj : Disjoint Ua Ob := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hun : Ua ∪ Ob = ActP := by
        ext v; simp only [Ua, Ob, mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hs : v ∈ ctx.S a.castSucc
          · exact Or.inr ⟨h, hs⟩
          · exact Or.inl ⟨h, mem_sdiff.mpr ⟨mem_univ _, hs⟩⟩
      rw [← card_union_of_disjoint hdj, hun]
    have hT0a_card : (Ua.filter fun v => rem v = av v).card = R2.card + Oa.card := by
      rw [hT0a_eq, card_union_of_disjoint hR2_disj_Oa]
    -- Verify T0a is provably coverable!
    -- Since R2.card + Oa.card + Ob.card ≤ ActP.card ≤ 4, and ActP.card + R2.card ≤ 5, and Oa.card ≤ 2:
    -- If R2.card = 0: R2 + Oa ≤ 2. If R2.card ≥ 1: R2 + Oa ≤ ActP.card - Ob.card ≤ 5 - R2.card - Ob.card,
    -- wait: if R2.card = 2, ActP.card ≤ 3 => R2 + Oa ≤ 3! If R2.card = 1, Oa ≤ 2 => R2 + Oa ≤ 3!
    have hT0a_cov : let T0 := Ua.filter fun v => rem v = av v
        T0.card ≤ 2 ∨ (T0.card = 3 ∧ ∃ x ∈ T0, 2 ≤ rem x) ∨
        (T0.card = 4 ∧ (∃ x ∈ T0, 3 ≤ rem x) ∧ 2 ≤ (T0.filter fun x => 2 ≤ rem x).card) := by
      dsimp only
      have hSb2' : Oa.card ≤ 2 := hSb2
      by_cases hle2 : (Ua.filter fun v => rem v = av v).card ≤ 2
      · exact Or.inl hle2
      · right; left
        have hR2_pos : 1 ≤ R2.card := by omega
        have h3 : (Ua.filter fun v => rem v = av v).card = 3 := by omega
        obtain ⟨x, hxR2⟩ := card_pos.mp hR2_pos
        exact ⟨h3, x, hT0a_eq ▸ mem_union_left _ hxR2, (mem_filter.mp hxR2).2⟩
    have hdeg_a : ∀ x ∈ Ua, rem x + 1 ≤ ((ctx.K a.castSucc \ Used).filter fun e => x ∈ e).card := fun x hx => by
      have hvA := (mem_filter.mp (mem_inter.mp hx).1).1
      have hv1 := (mem_filter.mp (mem_inter.mp hx).1).2
      have hvW := (mem_inter.mp hx).2
      have hK := ctx.deg_K_small_ge_need0_add_one hOA a (le_of_eq hSa) x hvA (mem_sdiff.mp hvW).2
      have hsp : ((ctx.K a.castSucc).filter fun e => x ∈ e) ⊆
          ((ctx.K a.castSucc \ Used).filter fun e => x ∈ e) ∪ (Used.filter fun e => x ∈ e) := fun e he => by
        by_cases hu : e ∈ Used
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
      have hc := (card_le_card hsp).trans (card_union_le _ _)
      have heq := hrem_eq x hvA hv1; omega
    obtain ⟨Ma, hMaE, hMam, hMa_T0, hMa_tiers⟩ :=
      T2_small_step (ctx.W a.castSucc) hWa7 (ctx.K a.castSucc \ Used)
        (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2)
        (fun e he x hxe => mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩)
        rem av Ua inter_subset_right
        (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).2)
        (fun x hx => hrav x (mem_filter.mp (mem_inter.mp hx).1).1)
        hdeg_a hT0a_cov
    -- Bound Ub = remaining active vertices for b: Ub ⊆ R2 ∪ Ob ∪ (Ua \ V(Ma))!
    let Ub := ActP.filter fun v => 1 ≤ rem v - (if v ∈ Ma.biUnion id then 1 else 0)
    have hUb_sub : Ub ⊆ R2 ∪ Ob ∪ (Ua \ Ma.biUnion id) := by
      intro v hv
      have hvP := (mem_filter.mp hv).1; have hrem' := (mem_filter.mp hv).2
      by_cases hvR2 : 2 ≤ rem v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvP, hvR2⟩))
      · by_cases hvWa : v ∈ ctx.W a.castSucc
        · by_cases hvM : v ∈ Ma.biUnion id
          · rw [if_pos hvM] at hrem'; omega
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvP, hvWa⟩, hvM⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hvP, by by_contra h; exact hvWa (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩))
    have hUb_Wb : Ub ⊆ ctx.W b.castSucc := fun v hv => by
      have hvP := (mem_filter.mp hv).1; have hrem' := (mem_filter.mp hv).2
      by_contra hnWb
      have hvSb : v ∈ ctx.S b.castSucc := by by_contra h; exact hnWb (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hvOa : v ∈ Oa := mem_inter.mpr ⟨hvP, hvSb⟩
      have hvMa : v ∈ Ma.biUnion id := hMa_T0 (hT0a_eq ▸ mem_union_right _ hvOa)
      have h1 := hrav v (mem_filter.mp hvP).1; rw [if_neg hnWb] at h1
      rw [if_pos hvMa] at hrem'; split_ifs at h1 <;> omega
    -- Prove Ub.card ≤ 2!
    have hMa_U := hMa_tiers Ua (by simp)
    have hmiss_eq : R2.card + Ob.card + (Ua \ Ma.biUnion id).card ≤ 2 := by
      have hSa2' : Ob.card ≤ 2 := hSa2
      have hSb2' : Oa.card ≤ 2 := hSb2
      have hle_ab' : Ob.card ≤ Oa.card := hle_ab
      by_cases hm0 : (Ua \ Ma.biUnion id).card = 0
      · omega
      · by_cases hm1 : (Ua \ Ma.biUnion id).card = 1
        · -- Cannot have Ua covered! So Ua.card ≥ 3, and if Ua.card = 3 then R2.card = 0!
          have hUa_not_cov : ¬ (Ua.card ≤ 2 ∨ (Ua.card = 3 ∧ ∃ x ∈ Ua, 2 ≤ rem x)) := fun hc => by
            have hsub := hMa_U.1 (by rcases hc with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2))
            have : Ua \ Ma.biUnion id = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
            rw [this, card_empty] at hm1; omega
          by_cases hR2_0 : R2.card = 0
          · -- Ob.card + Ua.card = ActP.card ≤ 4, Ua.card ≥ 3 ⇒ Ob.card ≤ 1 ⇒ 0 + Ob + 1 ≤ 2!
            have : 3 ≤ Ua.card := by by_contra h; exact hUa_not_cov (Or.inl (by omega))
            omega
          · -- R2.card ≥ 1: so if Ua.card = 3, ∃ x ∈ R2 ⊆ Ua with rem x ≥ 2, contradiction! Thus Ua.card ≥ 4!
            -- Since ActP.card ≤ 4 and Ua.card + Ob.card = ActP.card, Ob.card = 0 and ActP.card = 4 ⇒ R2.card = 1!
            have hUa4 : 4 ≤ Ua.card := by
              by_contra hlt
              have hle3 : Ua.card ≤ 3 := by omega
              by_cases hle2 : Ua.card ≤ 2
              · exact hUa_not_cov (Or.inl hle2)
              · obtain ⟨x, hxR2⟩ := card_pos.mp (by omega : 0 < R2.card)
                exact hUa_not_cov (Or.inr ⟨by omega, x, mem_inter.mpr ⟨(mem_filter.mp hxR2).1, hR2_sub_Wa hxR2⟩, (mem_filter.mp hxR2).2⟩)
            omega
        · -- (Ua \ V(Ma)).card ≥ 2! By hMa_U.2.2, (Ua \ V(Ma)).card + 2 ≤ (Ua.filter (rem = 1)).card ≤ Ua.card - R2.card!
          have hm2 : 2 ≤ (Ua \ Ma.biUnion id).card := by omega
          have hres := hMa_U.2.2 hm2
          have hR2_sub_Ua : R2 ⊆ Ua := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, hR2_sub_Wa hv⟩
          have hdj_R2_U1 : Disjoint R2 (Ua.filter fun x => rem x = 1) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hun_Ua : R2 ∪ (Ua.filter fun x => rem x = 1) ⊆ Ua := union_subset hR2_sub_Ua (filter_subset _ _)
          have hc_Ua := card_le_card hun_Ua
          rw [card_union_of_disjoint hdj_R2_U1] at hc_Ua
          have hcard_miss := hres.2.2.1
          omega
    have hUb_le2 : Ub.card ≤ 2 :=
      (card_le_card hUb_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _ |>.trans hmiss_eq))
    have hUsed_disj_Ma : Disjoint Used Ma := disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hMaE h2)).2 h1
    have hdeg_b : ∀ x ∈ Ub, 2 ≤ ((ctx.K b.castSucc \ (Used ∪ Ma)).filter fun e => x ∈ e).card := fun x hx => by
      have hvP := (mem_filter.mp hx).1; have hvA := (mem_filter.mp hvP).1; have hv1 := (mem_filter.mp hvP).2
      have hrem' := (mem_filter.mp hx).2; have hvWb := hUb_Wb hx
      have hK := ctx.deg_K_small_ge_need0_add_one hOA b (le_of_eq hSb) x hvA (mem_sdiff.mp hvWb).2
      have hsp : ((ctx.K b.castSucc).filter fun e => x ∈ e) ⊆
          ((ctx.K b.castSucc \ (Used ∪ Ma)).filter fun e => x ∈ e) ∪ ((Used ∪ Ma).filter fun e => x ∈ e) := fun e he => by
        by_cases hu : e ∈ Used ∪ Ma
        · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
      have hc := (card_le_card hsp).trans (card_union_le _ _)
      have hUa_cnt : ((Used ∪ Ma).filter fun e => x ∈ e).card =
          (Used.filter fun e => x ∈ e).card + (if x ∈ Ma.biUnion id then 1 else 0) := by
        rw [filter_union, card_union_of_disjoint (hUsed_disj_Ma.mono (filter_subset _ _) (filter_subset _ _))]
        congr 1
        by_cases hxM : x ∈ Ma.biUnion id
        · rw [if_pos hxM]; obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxM
          have hsing : Ma.filter (fun e' => x ∈ e') = {e} := by
            ext e'; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨he'M, hxe'⟩ => by by_contra hne; exact disjoint_left.mp (hMam e' he'M e heM hne) hxe' hxe,
                   fun h => h ▸ ⟨heM, hxe⟩⟩
          rw [hsing, card_singleton]
        · rw [if_neg hxM, card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he; exact hxM (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
      have heq := hrem_eq x hvA hv1; omega
    obtain ⟨Mb, hMbE, hMbm, hMb_Ub⟩ := matching_cover_2_deg2 (ctx.K b.castSucc \ (Used ∪ Ma))
      (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2) Ub hUb_le2 hdeg_b
    refine ⟨Ma, hMaE, Mb, hMbE, hMam, hMbm, fun v hvA => ?_⟩
    by_cases hv1 : 1 ≤ rem v
    · have hvP : v ∈ ActP := mem_filter.mpr ⟨hvA, hv1⟩
      have hr2 := hrem_le2 v hvP
      by_cases hvrem' : 1 ≤ rem v - (if v ∈ Ma.biUnion id then 1 else 0)
      · have hvMb : v ∈ Mb.biUnion id := hMb_Ub (mem_filter.mpr ⟨hvP, hvrem'⟩)
        rw [if_pos hvMb]
        by_cases hvR2 : 2 ≤ rem v
        · have hvMa : v ∈ Ma.biUnion id := hMa_T0 (hT0a_eq ▸ mem_union_left _ (mem_filter.mpr ⟨hvP, hvR2⟩))
          rw [if_pos hvMa]; omega
        · omega
      · omega
    · omega
  by_cases hle : (ActP ∩ ctx.S c1.castSucc).card ≤ (ActP ∩ ctx.S c2.castSucc).card
  · exact hrun_ord c1 c2 hc12 hSc1 hSc2 hS1_le2 hS2_le2 hle hrem_le_av
  · obtain ⟨M2, hM2E, M1, hM1E, hM2m, hM1m, hcov⟩ :=
      hrun_ord c2 c1 hc12.symm hSc2 hSc1 hS2_le2 hS1_le2 (by omega) (fun v hv => by have := hrem_le_av v hv; omega)
    have hM1_sub : M1 ⊆ ctx.K c1.castSucc \ Used := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hM1E he)).1, fun hu => (mem_sdiff.mp (hM1E he)).2 (mem_union_left _ hu)⟩
    have hM2_sub : M2 ⊆ ctx.K c2.castSucc \ (Used ∪ M1) := fun e he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp (hM2E he)).1, fun h => by
        rcases mem_union.mp h with hu | hm1
        · exact (mem_sdiff.mp (hM2E he)).2 hu
        · exact (mem_sdiff.mp (hM1E hm1)).2 (mem_union_right _ he)⟩
    exact ⟨M1, hM1_sub, M2, hM2_sub, hM1m, hM2m, fun v hv => by have := hcov v hv; omega⟩

end Star5K6Ctx

namespace Star5K6Ctx

private lemma sum_split_inter (A B : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    ∑ x ∈ A, f x = (∑ x ∈ A ∩ B, f x) + ∑ x ∈ A \ B, f x := by
  rw [← sum_union disjoint_inf_sdiff, union_comm, sdiff_union_inter]

/-- Helper: in any `Star5K6Ctx`, `(ctx.Out).card = 2`. -/
private lemma T2_out_card_eq_two (ctx : Star5K6Ctx) : ctx.Out.card = 2 := by
  have hpw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint fun c => (ctx.sOf c).erase ctx.v0 := by
    intro c1 _ c2 _ hne
    dsimp only [Function.onFun]
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have hxne : x ≠ ctx.v0 := (mem_erase.mp h1).1
    have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
      insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp h1).2, (mem_erase.mp h2).2⟩))
    have hlin := ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h))
    have := (card_le_card hsub).trans hlin; rw [card_pair hxne.symm] at this; omega
  have hVcard : ctx.Vstar.card = 10 := by
    change (univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0).card = 10
    rw [card_biUnion hpw]
    calc ∑ c : Fin 5, ((ctx.sOf c).erase ctx.v0).card
        = ∑ _c : Fin 5, 2 := sum_congr rfl fun c _ => by
            rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.hcard3 _ (ctx.hsOf_mem c)]
      _ = 10 := by simp
  have hVsub : ctx.Vstar ⊆ univ.erase ctx.v0 := fun x hx => by
    obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, mem_univ _⟩
  change ((univ.erase ctx.v0) \ ctx.Vstar).card = 2
  rw [card_sdiff_of_subset hVsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hVcard]

/-- Helper: `ctx.v0 ∉ ctx.Act` (since `d3 v0 = 5`). -/
private lemma T2_v0_not_mem_Act (ctx : Star5K6Ctx) : ctx.v0 ∉ ctx.Act := fun h => by
  have hd2 : ctx.d3 ctx.v0 ≤ 2 := (mem_filter.mp h).2
  have hd5 : ctx.d3 ctx.v0 = 5 := by
    change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
    rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
  omega

/-- Helper: if `x` has `d3 x = 0`, or `d3 x = 1 ∧ x ∈ Vstar`, then every triple containing `x` contains `v0`. -/
private lemma T2_only_star_triples (ctx : Star5K6Ctx) (x : Fin 13)
    (hx : ctx.d3 x = 0 ∨ (ctx.d3 x = 1 ∧ x ∈ ctx.Vstar)) :
    ∀ t ∈ ctx.L3, x ∈ t → ctx.v0 ∈ t := by
  intro t htL hxt
  rcases hx with h0 | ⟨h1, hxV⟩
  · exfalso; have hpos : 0 < ctx.d3 x := card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, hxt⟩⟩; omega
  · obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
    have hmem_s : ctx.sOf cx ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩
    have hmem_t : t ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htL, hxt⟩
    have hsing : ctx.L3.filter (fun b => x ∈ b) = {ctx.sOf cx} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem_s) (by rw [card_singleton]; exact le_of_eq h1)).symm
    exact (mem_singleton.mp (hsing ▸ hmem_t)) ▸ ctx.hsOf_v0 cx

/-- Helper: star-partner relation `F1` on `W ⊆ univ.erase v0` has degree ≤ 1 and is symmetric. -/
private lemma T2_star_forb_matching (ctx : Star5K6Ctx) (W : Finset (Fin 13)) (hv0W : ctx.v0 ∉ W) :
    let F1 : Fin 13 → Finset (Fin 13) := fun x => W.filter fun y => y ≠ x ∧ ∃ c : Fin 5, x ∈ ctx.sOf c ∧ y ∈ ctx.sOf c
    (∀ x ∈ W, (F1 x).card ≤ 1) ∧ (∀ x ∈ W, ∀ y ∈ W, y ∈ F1 x → x ∈ F1 y) := by
  intro F1
  refine ⟨fun x hxW => ?_, fun x hxW y _ hy => ?_⟩
  · have hxv0 : x ≠ ctx.v0 := fun h => hv0W (h ▸ hxW)
    by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (F1 x).card)
    obtain ⟨c1, hx1, hy1c⟩ := (mem_filter.mp hy1).2.2
    obtain ⟨c2, hx2, hy2c⟩ := (mem_filter.mp hy2).2.2
    have hc12 : c1 = c2 := by
      by_contra hne
      have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1, hx2⟩))
      have hlin := ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h))
      have := (card_le_card hsub).trans hlin; rw [card_pair hxv0.symm] at this; omega
    subst hc12
    have hy1v0 : y1 ≠ ctx.v0 := fun h => hv0W (h ▸ (mem_filter.mp hy1).1)
    have hy2v0 : y2 ≠ ctx.v0 := fun h => hv0W (h ▸ (mem_filter.mp hy2).1)
    have hsub4 : ({ctx.v0, x, y1, y2} : Finset (Fin 13)) ⊆ ctx.sOf c1 :=
      insert_subset (ctx.hsOf_v0 c1) (insert_subset hx1 (insert_subset hy1c (singleton_subset_iff.mpr hy2c)))
    have hc4 : ({ctx.v0, x, y1, y2} : Finset (Fin 13)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hxv0.symm, hy1v0.symm, hy2v0.symm]),
          card_insert_of_notMem (by simp [(mem_filter.mp hy1).2.1.symm, (mem_filter.mp hy2).2.1.symm]),
          card_pair hy12]
    have := (card_le_card hsub4).trans (le_of_eq (ctx.hcard3 _ (ctx.hsOf_mem c1))); omega
  · obtain ⟨c, hxc, hyc⟩ := (mem_filter.mp hy).2.2
    exact mem_filter.mpr ⟨hxW, (mem_filter.mp hy).2.1.symm, c, hyc, hxc⟩

/-- Big-color matching cover helper for a color `r : Fin 5` with `|S r| = 9` (`|W r| = 4`). -/
private lemma T2_big_color_cover_single_matching (ctx : Star5K6Ctx)
    (r : Fin 5) (hSr9 : (ctx.S r.castSucc).card = 9)
    (Used : Finset (Finset (Fin 13)))
    (hUsed_m : ∀ e1 ∈ Used, ∀ e2 ∈ Used, e1 ≠ e2 → Disjoint e1 e2)
    (X : Finset (Fin 13)) (hXW : X ⊆ ctx.W r.castSucc)
    (hX_star : ∀ x ∈ X, ∀ t ∈ ctx.L3, x ∈ t → ctx.v0 ∈ t) :
    ∃ M ⊆ ctx.K r.castSucc \ Used, (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧ X ⊆ M.biUnion id := by
  have hW4 : (ctx.W r.castSucc).card = 4 := by
    change (univ \ ctx.S r.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr9]
  have hv0_notW : ctx.v0 ∉ ctx.W r.castSucc := fun h =>
    (mem_sdiff.mp h).2 (by have := ctx.hS_cov ⟨ctx.sOf r, ctx.hsOf_mem r⟩ (ctx.hsOf_v0 r); rwa [ctx.hsOf_c3 r] at this)
  have ⟨hF1_le1, hF1_symm⟩ := ctx.T2_star_forb_matching (ctx.W r.castSucc) hv0_notW
  let F1 : Fin 13 → Finset (Fin 13) := fun x =>
    (ctx.W r.castSucc).filter fun y => y ≠ x ∧ ∃ c : Fin 5, x ∈ ctx.sOf c ∧ y ∈ ctx.sOf c
  let F2 : Fin 13 → Finset (Fin 13) := fun x =>
    (ctx.W r.castSucc).filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ Used
  have hF2_le1 : ∀ x ∈ ctx.W r.castSucc, (F2 x).card ≤ 1 := fun x _ => by
    by_contra hgt
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp (by omega : 1 < (F2 x).card)
    have h1 := (mem_filter.mp hy1).2.2; have h2 := (mem_filter.mp hy2).2.2
    have hne : ({x, y1} : Finset (Fin 13)) ≠ {x, y2} := fun heq => by
      have hin : y1 ∈ ({x, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hin with h | h; exact (mem_filter.mp hy1).2.1 h; exact hy12 (mem_singleton.mp h)
    exact disjoint_left.mp (hUsed_m _ h1 _ h2 hne) (mem_insert_self _ _) (mem_insert_self _ _)
  have hF2_symm : ∀ x ∈ ctx.W r.castSucc, ∀ y ∈ ctx.W r.castSucc, y ∈ F2 x → x ∈ F2 y := fun x hxW y _ hy =>
    mem_filter.mpr ⟨hxW, (mem_filter.mp hy).2.1.symm, by rw [pair_comm]; exact (mem_filter.mp hy).2.2⟩
  refine matching_cover_of_two_forb_matchings (ctx.W r.castSucc) X hXW (le_of_eq hW4.symm)
    ((card_le_card hXW).trans (le_of_eq hW4)) (ctx.K r.castSucc \ Used) F1 F2 hF1_le1 hF2_le1 hF1_symm hF2_symm ?_
  intro x hxX y hyW hxy hyn1 hyn2
  have hxW := hXW hxX
  obtain ⟨e, heL, hxe, hye⟩ := ctx.hcov x y hxy
  have he2 : e.card = 2 := by
    by_contra hne
    have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
    have hv0e := hX_star x hxX e (mem_filter.mpr ⟨heL, he3⟩) hxe
    have he_in : e ∈ (ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
    rw [ctx.hStar_eq] at he_in
    obtain ⟨c, _, rfl⟩ := mem_image.mp he_in
    exact hyn1 (mem_filter.mpr ⟨hyW, hxy.symm, c, hxe, hye⟩)
  have heq : e = {x, y} := (eq_of_subset_of_card_le
    (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hxy])).symm
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hxy⟩, ?_⟩, ?_⟩
  · refine disjoint_left.mpr fun z hze hzS => ?_
    rcases mem_insert.mp hze with rfl | hzy
    · exact (mem_sdiff.mp hxW).2 hzS
    · exact (mem_sdiff.mp hyW).2 (mem_singleton.mp hzy ▸ hzS)
  · intro hU; exact hyn2 (mem_filter.mpr ⟨hyW, hxy.symm, hU⟩)

/-- Extract the two disjoint non-star triples `a, b` forming `ctx.S 5` in Type 2. -/
private lemma T2_extract_ab (ctx : Star5K6Ctx)
    (r c0 c1 c2 c3 : Fin 5)
    (hpart : ({r, c0, c1, c2, c3} : Finset (Fin 5)) = univ)
    (hSr : (ctx.S r.castSucc).card = 9)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6)
    (hSc2 : (ctx.S c2.castSucc).card = 6) (hSc3 : (ctx.S c3.castSucc).card = 6)
    (hS5 : (ctx.S 5).card = 6) :
    (∑ c : Fin 6, (ctx.S c).card = 39) ∧
    (∃ a b : Finset (Fin 13), a ∈ ctx.L3 ∧ b ∈ ctx.L3 ∧ a ≠ b ∧ Disjoint a b ∧
      ctx.S 5 = a ∪ b ∧ ctx.v0 ∉ a ∧ ctx.v0 ∉ b ∧ a.card = 3 ∧ b.card = 3) ∧
    (ctx.W 5).card = 7 ∧ ctx.v0 ∈ ctx.W 5 := by
  have h5_card : ({r, c0, c1, c2, c3} : Finset (Fin 5)).card = 5 := by rw [hpart, card_univ, Fintype.card_fin]
  have h_distinct : r ∉ ({c0, c1, c2, c3} : Finset (Fin 5)) ∧ c0 ∉ ({c1, c2, c3} : Finset (Fin 5)) ∧
      c1 ∉ ({c2, c3} : Finset (Fin 5)) ∧ c2 ≠ c3 := by
    have hle4 : ({c0, c1, c2, c3} : Finset (Fin 5)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)
    have hr_not : r ∉ ({c0, c1, c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h5_card; omega
    have h4 : ({c0, c1, c2, c3} : Finset (Fin 5)).card = 4 := by rw [card_insert_of_notMem hr_not] at h5_card; omega
    have hle3 : ({c1, c2, c3} : Finset (Fin 5)).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
    have hc0_not : c0 ∉ ({c1, c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h4; omega
    have h3 : ({c1, c2, c3} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem hc0_not] at h4; omega
    have hc1_not : c1 ∉ ({c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h3; have := card_le_two (a := c2) (b := c3); omega
    have h2 : ({c2, c3} : Finset (Fin 5)).card = 2 := by rw [card_insert_of_notMem hc1_not] at h3; omega
    exact ⟨hr_not, hc0_not, hc1_not, fun h => by subst h; simp at h2⟩
  have hSsum : ∑ c : Fin 6, (ctx.S c).card = 39 := by
    rw [Fin.sum_univ_castSucc]
    have hsum5 : ∑ c : Fin 5, (ctx.S c.castSucc).card = 33 := by
      rw [← hpart, sum_insert h_distinct.1, sum_insert h_distinct.2.1, sum_insert h_distinct.2.2.1,
          sum_pair h_distinct.2.2.2, hSr, hSc0, hSc1, hSc2, hSc3]; rfl
    have h5 : (Fin.last 5 : Fin 6) = 5 := rfl
    rw [hsum5, h5, hS5]
  have ⟨hSbi, _⟩ := ctx.S_eq_biUnion_color_class hSsum
  let C5 := (ctx.L.filter fun b => 3 ≤ b.card).attach.filter fun A => ctx.c3 A = 5
  have hC5_pw : (C5 : Set ↑(ctx.L.filter fun b => 3 ≤ b.card)).PairwiseDisjoint fun A => A.1 := by
    intro A hA B hB hne
    have hA5 := (mem_filter.mp hA).2
    have hB5 := (mem_filter.mp hB).2
    dsimp only [Function.onFun]
    by_contra hndj
    rw [not_disjoint_iff] at hndj
    obtain ⟨x, hxA, hxB⟩ := hndj
    exact ctx.hc3 A B hne ⟨x, mem_inter.mpr ⟨hxA, hxB⟩⟩ (hA5.trans hB5.symm)
  have hS5_bi : ctx.S 5 = C5.biUnion fun A => A.1 := hSbi 5
  have hC5_card : C5.card = 2 := by
    have h1 := congrArg Finset.card hS5_bi
    rw [hS5, card_biUnion hC5_pw] at h1
    have h2 : ∑ A ∈ C5, A.1.card = 3 * C5.card := by
      calc ∑ A ∈ C5, A.1.card = ∑ _A ∈ C5, 3 := sum_congr rfl fun A _ => ctx.hcard3 A.1 A.2
        _ = 3 * C5.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨A, B, hAB, hC5_eq⟩ := card_eq_two.mp hC5_card
  have hAM : A ∈ C5 := hC5_eq ▸ mem_insert_self _ _
  have hBM : B ∈ C5 := hC5_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hAB_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  have hAB_disj : Disjoint A.1 B.1 := hC5_pw hAM hBM hAB
  have hS5_eq : ctx.S 5 = A.1 ∪ B.1 := by rw [hS5_bi, hC5_eq, biUnion_insert, singleton_biUnion]
  have hv0_not5 : ctx.v0 ∉ ctx.S 5 := ctx.hv0_not5
  have hW5_7 : (ctx.W 5).card = 7 := by
    change (univ \ ctx.S 5).card = 7
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS5]
  have hv0_W5 : ctx.v0 ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hv0_not5⟩
  exact ⟨hSsum, ⟨A.1, B.1, A.2, B.2, hAB_val, hAB_disj, hS5_eq,
    fun h => hv0_not5 (hS5_eq ▸ mem_union_left _ h),
    fun h => hv0_not5 (hS5_eq ▸ mem_union_right _ h),
    ctx.hcard3 A.1 A.2, ctx.hcard3 B.1 B.2⟩, hW5_7, hv0_W5⟩

/-- Existence of `tight2 ⊆ Act` with `Out ∩ Act ⊆ tight2` and `tight2.card = min 2 Act.card`. -/
private lemma T2_exists_tight2 (ctx : Star5K6Ctx) :
    ∃ tight2 : Finset (Fin 13), tight2 ⊆ ctx.Act ∧ ctx.Out ∩ ctx.Act ⊆ tight2 ∧
      tight2.card = min 2 ctx.Act.card := by
  by_cases hle2 : ctx.Act.card ≤ 2
  · exact ⟨ctx.Act, Subset.rfl, inter_subset_right, by omega⟩
  · have hOA_le : (ctx.Out ∩ ctx.Act).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (le_of_eq ctx.T2_out_card_eq_two)
    have hrem : 2 - (ctx.Out ∩ ctx.Act).card ≤ (ctx.Act \ (ctx.Out ∩ ctx.Act)).card := by
      rw [card_sdiff_of_subset inter_subset_right]; omega
    obtain ⟨extra, hex_sub, hex_card⟩ := exists_subset_card_eq hrem
    refine ⟨(ctx.Out ∩ ctx.Act) ∪ extra, union_subset inter_subset_right (hex_sub.trans sdiff_subset),
      subset_union_left, ?_⟩
    have hdj : Disjoint (ctx.Out ∩ ctx.Act) extra :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hex_sub h2)).2 h1
    rw [card_union_of_disjoint hdj, hex_card]; omega

/-- Helper: `4 * Act.card + raw ≤ 52` (from `∑_{v ≠ v0} d3 v = 34` and `d3 v ≤ 5`). -/
private lemma T2_act_raw_bound (ctx : Star5K6Ctx) :
    4 * ctx.Act.card + ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) ≤ 52 := by
  have hsum_all : ∑ v : Fin 13, ctx.d3 v = 39 := by
    have h1 : ∑ v : Fin 13, ctx.d3 v = ∑ t ∈ ctx.L3, t.card := by
      simp only [Star5K6Ctx.d3, card_filter]; rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_; simp
    rw [h1, sum_congr rfl fun t ht => ctx.hcard3 t ht, sum_const, smul_eq_mul]
    change (ctx.L.filter fun b => 3 ≤ b.card).card * 3 = 39
    rw [ctx.hL13]
  have hd5_v0 : ctx.d3 ctx.v0 = 5 := by
    change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
    rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
  have hsum34 : ∑ v ∈ univ.erase ctx.v0, ctx.d3 v = 34 := by
    have hsp := add_sum_erase (univ : Finset (Fin 13)) ctx.d3 (mem_univ ctx.v0); omega
  let B := (univ.erase ctx.v0) \ ctx.Act
  have hAct_sub : ctx.Act ⊆ univ.erase ctx.v0 := fun v hv =>
    mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ hv), mem_univ _⟩
  have hsplit : (∑ v ∈ ctx.Act, ctx.d3 v) + (∑ v ∈ B, ctx.d3 v) = 34 := by
    have hdj : Disjoint ctx.Act B := disjoint_left.mpr fun x hx hB => (mem_sdiff.mp hB).2 hx
    rw [← sum_union hdj, union_sdiff_of_subset hAct_sub, hsum34]
  have hB_card : B.card = 12 - ctx.Act.card := by
    rw [card_sdiff_of_subset hAct_sub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hB_le : ∑ v ∈ B, ctx.d3 v ≤ 5 * B.card := by
    calc ∑ v ∈ B, ctx.d3 v ≤ ∑ _v ∈ B, 5 := sum_le_sum fun v _ => ctx.hd5 v
      _ = 5 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hAct_le12 : ctx.Act.card ≤ 12 :=
    (card_le_card hAct_sub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  have hraw_id : (∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)) + 2 * (∑ v ∈ ctx.Act, ctx.d3 v) = 6 * ctx.Act.card := by
    rw [mul_sum, ← sum_add_distrib]
    calc ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v + 2 * ctx.d3 v) = ∑ _v ∈ ctx.Act, 6 :=
          sum_congr rfl fun v hv => by have : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; omega
      _ = 6 * ctx.Act.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

private lemma T2_act_card_le_eight (ctx : Star5K6Ctx) : ctx.Act.card ≤ 8 := by
  have h1 := ctx.T2_act_raw_bound
  have h2 : 2 * ctx.Act.card ≤ ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) := by
    calc 2 * ctx.Act.card = ∑ _v ∈ ctx.Act, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v) := sum_le_sum fun v hv => by have : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; omega
  omega

/-- Helper: build max-weight `M5 ⊆ K 5` covering all `D01 ∩ W 5`, all `|Act ∩ W 5| ≤ 2`,
    and `miss5 ≤ 1 ∨ (miss5 = 2 ∧ |Act ∩ W 5| = 6 ∧ all d3 = 2 ∧ hits5 = 4)`. -/
private lemma T2_build_M5 (ctx : Star5K6Ctx) (hS5 : (ctx.S 5).card = 6) :
    ∃ M5 ⊆ ctx.K 5, (∀ e₁ ∈ M5, ∀ e₂ ∈ M5, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ v ∈ ctx.Act ∩ ctx.W 5, ctx.d3 v ≤ 1 → v ∈ M5.biUnion id) ∧
      ((ctx.Act ∩ ctx.W 5).card ≤ 2 → ctx.Act ∩ ctx.W 5 ⊆ M5.biUnion id) ∧
      (((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card ≤ 1 ∨
        (((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card = 2 ∧ (ctx.Act ∩ ctx.W 5).card = 6 ∧
          (∀ v ∈ ctx.Act ∩ ctx.W 5, ctx.d3 v = 2) ∧ (ctx.Act ∩ M5.biUnion id).card = 4)) := by
  have hW5_7 : (ctx.W 5).card = 7 := by
    change (univ \ ctx.S 5).card = 7
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS5]
  have hK5_2 : ∀ e ∈ ctx.K 5, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hK5_W : ∀ e ∈ ctx.K 5, e ⊆ ctx.W 5 := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp he).2 hxe hS⟩
  have hM5_deg : ∀ v ∈ ctx.Act ∩ ctx.W 5, 6 - 2 * ctx.d3 v ≤ ((ctx.K 5).filter fun e => v ∈ e).card := fun v hv => by
    have h1 := ctx.deg_K_ge_W_sub 5 v (mem_inter.mp hv).2; rw [hW5_7] at h1; exact h1
  have hconv := convexity_d01_and_need_bound ctx.L3 ctx.hcard3 ctx.hlin3 ctx.hL13 ctx.v0 ctx.sOf
    ctx.hsOf_mem ctx.hsOf_v0 ctx.hsOf_inj ctx.hStar_eq ctx.hd5
  let wt5 : Fin 13 → ℕ := fun v =>
    if v ∈ ctx.Act ∩ ctx.W 5 then (if ctx.d3 v ≤ 1 then 100 else 10) else 0
  obtain ⟨M5, hM5K, hM5m, hM5max⟩ := exists_max_weight_matching (ctx.K 5) wt5
  have hM5_D01 : ∀ v ∈ ctx.Act ∩ ctx.W 5, ctx.d3 v ≤ 1 → v ∈ M5.biUnion id := fun v hv hd1 => by
    by_contra hvM
    have h1 := matching_cover_ge_min_deg_weighted (ctx.K 5) hK5_2 wt5 M5 hM5K hM5m hM5max v hvM
      (by dsimp only [wt5]; rw [if_pos hv, if_pos hd1]; omega)
    have hsub : (M5.biUnion id).filter (fun y => wt5 v ≤ wt5 y) ⊆ (ctx.Act.filter fun y => ctx.d3 y ≤ 1).erase v := by
      intro y hy
      have hyM := (mem_filter.mp hy).1; have hwy := (mem_filter.mp hy).2
      have hyv : y ≠ v := fun h => hvM (h ▸ hyM)
      have hy1 : y ∈ ctx.Act ∩ ctx.W 5 ∧ ctx.d3 y ≤ 1 := by
        dsimp only [wt5] at hwy; rw [if_pos hv, if_pos hd1] at hwy
        by_cases ha : y ∈ ctx.Act ∩ ctx.W 5
        · rw [if_pos ha] at hwy; by_cases hb : ctx.d3 y ≤ 1; exact ⟨ha, hb⟩; rw [if_neg hb] at hwy; omega
        · rw [if_neg ha] at hwy; omega
      exact mem_erase.mpr ⟨hyv, mem_filter.mpr ⟨(mem_inter.mp hy1.1).1, hy1.2⟩⟩
    have hD01_le4 : (ctx.Act.filter fun y => ctx.d3 y ≤ 1).card ≤ 4 :=
      (card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩).trans hconv.1
    have hdeg4 : 4 ≤ ((ctx.K 5).filter fun e => v ∈ e).card := by have := hM5_deg v hv; omega
    have hv_in : v ∈ ctx.Act.filter fun y => ctx.d3 y ≤ 1 := mem_filter.mpr ⟨(mem_inter.mp hv).1, hd1⟩
    have hle3 : ((ctx.Act.filter fun y => ctx.d3 y ≤ 1).erase v).card ≤ 3 := by rw [card_erase_of_mem hv_in]; omega
    have := hdeg4.trans (h1.trans ((card_le_card hsub).trans hle3)); omega
  have hdeg2_all : ∀ x ∈ ctx.Act ∩ ctx.W 5, 2 ≤ ((ctx.K 5).filter fun e => x ∈ e).card := fun x hx => by
    have h1 := hM5_deg x hx; have h2 : ctx.d3 x ≤ 2 := (mem_filter.mp (mem_inter.mp hx).1).2; omega
  have hM5_le2 : (ctx.Act ∩ ctx.W 5).card ≤ 2 → ctx.Act ∩ ctx.W 5 ⊆ M5.biUnion id := fun hle2 => by
    obtain ⟨M0, hM0E, hM0m, hM0_cov⟩ := matching_cover_2_deg2 (ctx.K 5) hK5_2 (ctx.Act ∩ ctx.W 5) hle2 hdeg2_all
    by_contra hnot
    obtain ⟨z, hzU, hzM⟩ := not_subset.mp hnot
    have hM0_ge : ∑ x ∈ ctx.Act ∩ ctx.W 5, wt5 x ≤ ∑ x ∈ M0.biUnion id, wt5 x := sum_le_sum_of_subset hM0_cov
    have hM5_le : ∑ x ∈ M5.biUnion id, wt5 x ≤ ∑ x ∈ (ctx.Act ∩ ctx.W 5).erase z, wt5 x := by
      have hsp : ∑ x ∈ M5.biUnion id, wt5 x = (∑ x ∈ (M5.biUnion id) ∩ (ctx.Act ∩ ctx.W 5), wt5 x) +
          ∑ x ∈ M5.biUnion id \ (ctx.Act ∩ ctx.W 5), wt5 x :=
        sum_split_inter (M5.biUnion id) (ctx.Act ∩ ctx.W 5) wt5
      have h0 : ∑ x ∈ M5.biUnion id \ (ctx.Act ∩ ctx.W 5), wt5 x = 0 :=
        sum_eq_zero fun x hx => if_neg (mem_sdiff.mp hx).2
      rw [hsp, h0, add_zero]
      exact sum_le_sum_of_subset fun x hx => mem_erase.mpr ⟨fun h => hzM (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hsp := add_sum_erase (ctx.Act ∩ ctx.W 5) wt5 hzU
    have hwz : 10 ≤ wt5 z := by dsimp only [wt5]; rw [if_pos hzU]; split_ifs <;> omega
    have hmax := hM5max M0 hM0E hM0m; omega
  have hM5_miss : ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card ≤ 1 ∨
      (((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card = 2 ∧ (ctx.Act ∩ ctx.W 5).card = 6 ∧
        (∀ v ∈ ctx.Act ∩ ctx.W 5, ctx.d3 v = 2) ∧ (ctx.Act ∩ M5.biUnion id).card = 4) := by
    by_cases hle1 : ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card ≤ 1
    · exact Or.inl hle1
    · right
      have hge2 : 2 ≤ ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card := by omega
      have hU5_def : ctx.Act ∩ ctx.W 5 = (ctx.W 5).filter fun x => 10 ≤ wt5 x := by
        ext x; simp only [mem_inter, mem_filter]
        constructor
        · rintro ⟨hA, hW⟩; exact ⟨hW, by dsimp only [wt5]; rw [if_pos (mem_inter.mpr ⟨hA, hW⟩)]; split_ifs <;> omega⟩
        · rintro ⟨hW, hw⟩; by_cases h : x ∈ ctx.Act ∩ ctx.W 5; exact mem_inter.mp h
          dsimp only [wt5] at hw; rw [if_neg h] at hw; omega
      have ⟨_, _, _, hor⟩ := matching_cover_7_miss_ge2 (ctx.W 5) hW5_7 (ctx.K 5) hK5_2 hK5_W wt5 10 (by omega)
        M5 hM5K hM5m hM5max (ctx.Act ∩ ctx.W 5) inter_subset_right hU5_def hdeg2_all hge2
      rcases hor with ⟨A, hAU, hA4, hAind⟩ | ⟨hU6, hm2, hall_d2⟩
      · exfalso
        obtain ⟨x, hxA, y, hyA, hxy, hxyL2⟩ := ctx.no_4_indep_in_Act A (hAU.trans inter_subset_left) hA4
        have hxyK : ({x, y} : Finset (Fin 13)) ∈ ctx.K 5 :=
          mem_filter.mpr ⟨hxyL2, disjoint_left.mpr fun z hz hzS => by
            rcases mem_insert.mp hz with rfl | hzy
            · exact (mem_sdiff.mp (mem_inter.mp (hAU hxA)).2).2 hzS
            · exact (mem_sdiff.mp (mem_inter.mp (hAU hyA)).2).2 (mem_singleton.mp hzy ▸ hzS)⟩
        exact hAind x hxA y hyA hxy hxyK
      · have hall2 : ∀ v ∈ ctx.Act ∩ ctx.W 5, ctx.d3 v = 2 := fun v hv => by
          have h1 := hM5_deg v hv; have h2 := hall_d2 v hv; have h3 : ctx.d3 v ≤ 2 := (mem_filter.mp (mem_inter.mp hv).1).2; omega
        have hhits4 : (ctx.Act ∩ M5.biUnion id).card = 4 := by
          have heq : ctx.Act ∩ M5.biUnion id = (ctx.Act ∩ ctx.W 5) ∩ M5.biUnion id := by
            ext x; simp only [mem_inter]
            exact ⟨fun ⟨hA, hM⟩ => ⟨⟨hA, by obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hM; exact hK5_W e (hM5K he) hxe⟩, hM⟩,
                   fun ⟨⟨hA, _⟩, hM⟩ => ⟨hA, hM⟩⟩
          rw [heq]; have hsp := card_sdiff_add_card_inter (ctx.Act ∩ ctx.W 5) (M5.biUnion id); omega
        exact ⟨hm2, hU6, hall2, hhits4⟩
  exact ⟨M5, hM5K, hM5m, hM5_D01, hM5_le2, hM5_miss⟩

set_option maxHeartbeats 800000 in
/-- Helper: build `Mr ⊆ K r \ M5` maximizing `wtr` (`Fr` 10000 > `D1oS5` 500 > `Act1 ∩ W r` 10),
    and prove the 7 minimal `Mr` bounds needed for `raw ≤ 18` + `raw = 20`. -/
private lemma T2_build_Mr (ctx : Star5K6Ctx)
    (r : Fin 5) (hSr : (ctx.S r.castSucc).card = 9)
    (hSdeg : ∀ v : Fin 13, v ≠ ctx.v0 → (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card = ctx.d3 v)
    (a b : Finset (Fin 13)) (haL : a ∈ ctx.L3) (hbL : b ∈ ctx.L3) (hab_disj : Disjoint a b)
    (hS5_eq : ctx.S 5 = a ∪ b) (hv0_na : ctx.v0 ∉ a) (hv0_nb : ctx.v0 ∉ b) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (M5 : Finset (Finset (Fin 13))) (hM5K : M5 ⊆ ctx.K 5)
    (hM5m : ∀ e₁ ∈ M5, ∀ e₂ ∈ M5, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (Act1 : Finset (Fin 13))
    (hFr_sub_A1 : ((ctx.Act ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar)) ⊆ Act1)
    (hS5_sub_A1 : ((ctx.Act ∩ ctx.S 5) ∩ ctx.W r.castSucc).filter
      (fun v => (ctx.d3 v = 1 ∧ v ∈ ctx.Out) ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ⊆ Act1) :
    let Fr := (ctx.Act ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar)
    let D1oS5 := (ctx.Act ∩ ctx.S 5).filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out
    let S5_Wr := ((ctx.Act ∩ ctx.S 5) ∩ ctx.W r.castSucc).filter fun v =>
      (ctx.d3 v = 1 ∧ v ∈ ctx.Out) ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)
    let D0 := ctx.Act.filter fun v => ctx.d3 v = 0
    ∃ Mr ⊆ ctx.K r.castSucc \ M5, (∀ e₁ ∈ Mr, ∀ e₂ ∈ Mr, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      Fr ⊆ Mr.biUnion id ∧
      (D1oS5.Nonempty → 1 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (D1oS5.Nonempty → D0.card + D1oS5.card = 2 → (D1oS5 ∩ Mr.biUnion id).Nonempty) ∧
      (Fr.Nonempty → 2 ≤ S5_Wr.card → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (D0.Nonempty → S5_Wr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr.Nonempty → D1oS5.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (4 ≤ S5_Wr.card → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr = ∅ → 2 ≤ S5_Wr.card → 1 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr.card = 3 → (Act1 ∩ ctx.W r.castSucc).card = 4 → 4 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr.card = 2 → S5_Wr.card = 2 → 4 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (∀ D1oW : Finset (Fin 13), D1oW ⊆ Act1 →
        D1oW ⊆ (ctx.Act ∩ ctx.W 5 ∩ ctx.W r.castSucc).filter (fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out) →
        (D1oW.Nonempty → S5_Wr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
        (2 ≤ D1oW.card → Fr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
        (Fr.card = 2 → S5_Wr.Nonempty → D1oW.Nonempty → 4 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
        (Fr.card = 2 → D1oW.card = 2 → 4 ≤ (Act1 ∩ Mr.biUnion id).card)) := by
  intro Fr D1oS5 S5_Wr D0
  have h5_last : (5 : Fin 6) = Fin.last 5 := rfl
  have hr_ne5 : r.castSucc ≠ (5 : Fin 6) := h5_last ▸ Fin.castSucc_ne_last r
  have hWr4 : (ctx.W r.castSucc).card = 4 := by
    change (univ \ ctx.S r.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr]
  have hv0_notWr : ctx.v0 ∉ ctx.W r.castSucc := fun h =>
    (mem_sdiff.mp h).2 (by have := ctx.hS_cov ⟨ctx.sOf r, ctx.hsOf_mem r⟩ (ctx.hsOf_v0 r); rwa [ctx.hsOf_c3 r] at this)
  have hK5_W : ∀ e ∈ ctx.K 5, e ⊆ ctx.W 5 := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp he).2 hxe hS⟩
  have hKr_2 : ∀ e ∈ ctx.K r.castSucc \ M5, e.card = 2 := fun e he =>
    (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2
  have hKr_W : ∀ e ∈ ctx.K r.castSucc \ M5, e ⊆ ctx.W r.castSucc := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩
  have hD1oS5_Wr : D1oS5 ⊆ S5_Wr := fun v hv => by
    have hvAS5 := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2.1; have hvO := (mem_filter.mp hv).2.2
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp hvAS5).1)
    have hWr : v ∈ ctx.W r.castSucc := by
      by_contra hnWr
      have hSrv : v ∈ ctx.S r.castSucc := by by_contra h; exact hnWr (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hsub : ({r.castSucc, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hSrv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvAS5).2⟩))
      have hc := card_le_card hsub; rw [card_pair hr_ne5, hSdeg v hvv0, hd1] at hc; omega
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvAS5, hWr⟩, Or.inl ⟨hd1, hvO⟩⟩
  have hD0_sub_Fr : D0 ⊆ Fr := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
    have hWr : v ∈ ctx.W r.castSucc := mem_sdiff.mpr ⟨mem_univ _, fun hS => by
      have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := card_pos.mpr ⟨r.castSucc, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
      rw [hSdeg v hvv0, hd0] at this; omega⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hWr⟩, Or.inl hd0⟩
  have hS5_Wr_notM5 : ∀ x ∈ S5_Wr, x ∉ M5.biUnion id := fun x hx hm => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hm
    exact (mem_sdiff.mp (hK5_W e (hM5K he) hxe)).2 (mem_inter.mp (mem_inter.mp (mem_filter.mp hx).1).1).2
  have hS5_Wr_disj_Fr : Disjoint S5_Wr Fr := disjoint_left.mpr fun x hx hF => by
    have hxS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hx).1).1).2
    have h01 := (mem_filter.mp hF).2
    rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with hxa | hxb
    · exact hv0_na (ctx.T2_only_star_triples x h01 a haL hxa)
    · exact hv0_nb (ctx.T2_only_star_triples x h01 b hbL hxb)
  let wtr : Fin 13 → ℕ := fun v =>
    if v ∈ Fr then 10000 else if v ∈ D1oS5 then 500 else if v ∈ Act1 ∩ ctx.W r.castSucc then 10 else 0
  obtain ⟨Mr, hMrE, hMrm, hMrmax⟩ := exists_max_weight_matching (ctx.K r.castSucc \ M5) wtr
  have hMr_W : Mr.biUnion id ⊆ ctx.W r.castSucc := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx; exact hKr_W e (hMrE he) hxe
  -- 1. Fr ⊆ V(Mr)
  have hMr_Fr : Fr ⊆ Mr.biUnion id := by
    obtain ⟨M0, hM0E, hM0m, hM0_cov⟩ := ctx.T2_big_color_cover_single_matching r hSr M5 hM5m Fr
      (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2)
      (fun x hx => ctx.T2_only_star_triples x (mem_filter.mp hx).2)
    by_contra hnot
    obtain ⟨z, hzFr, hzM⟩ := not_subset.mp hnot
    have hM0_ge : ∑ x ∈ Fr, wtr x ≤ ∑ x ∈ M0.biUnion id, wtr x := sum_le_sum_of_subset hM0_cov
    have hMr_le : ∑ x ∈ Mr.biUnion id, wtr x ≤ (∑ x ∈ Fr.erase z, wtr x) + ∑ x ∈ ctx.W r.castSucc \ Fr, wtr x := by
      have hsub : Mr.biUnion id ⊆ Fr.erase z ∪ (ctx.W r.castSucc \ Fr) := fun x hx => by
        by_cases hxF : x ∈ Fr
        · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hzM (h ▸ hx), hxF⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hMr_W hx, hxF⟩)
      have hdj : Disjoint (Fr.erase z) (ctx.W r.castSucc \ Fr) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_of_mem_erase h1)
      calc ∑ x ∈ Mr.biUnion id, wtr x ≤ ∑ x ∈ Fr.erase z ∪ (ctx.W r.castSucc \ Fr), wtr x := sum_le_sum_of_subset hsub
        _ = (∑ x ∈ Fr.erase z, wtr x) + ∑ x ∈ ctx.W r.castSucc \ Fr, wtr x := sum_union hdj
    have hrem_le : ∑ x ∈ ctx.W r.castSucc \ Fr, wtr x ≤ 2000 := by
      have h1 : ∑ x ∈ ctx.W r.castSucc \ Fr, wtr x ≤ ∑ _x ∈ ctx.W r.castSucc \ Fr, 500 :=
        sum_le_sum fun x hx => by dsimp only [wtr]; rw [if_neg (mem_sdiff.mp hx).2]; split_ifs <;> omega
      rw [sum_const, smul_eq_mul] at h1
      have h2 : (ctx.W r.castSucc \ Fr).card ≤ 4 := (card_le_card sdiff_subset).trans (le_of_eq hWr4); omega
    have hsp := add_sum_erase Fr wtr hzFr
    have hwz : wtr z = 10000 := if_pos hzFr
    have hmax := hMrmax M0 hM0E hM0m; omega
  have hD1oS5_has_edge : ∀ x ∈ D1oS5, ∃ z ∈ ctx.W r.castSucc, z ≠ x ∧ ({x, z} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
    intro x hx
    have hxS5 := (mem_inter.mp (mem_filter.mp hx).1).2
    have hd1 := (mem_filter.mp hx).2.1
    have hxWr : x ∈ ctx.W r.castSucc := (mem_inter.mp (mem_filter.mp (hD1oS5_Wr hx)).1).2
    have ⟨t, htL, hxt, ht3⟩ : ∃ t ∈ ctx.L3, x ∈ t ∧ t.card = 3 := by
      rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with h | h; exact ⟨a, haL, h, ha3⟩; exact ⟨b, hbL, h, hb3⟩
    have hne : 1 ≤ (ctx.W r.castSucc \ t).card := by
      have hsp := card_sdiff_add_card_inter (ctx.W r.castSucc) t
      have hi : (ctx.W r.castSucc ∩ t).card ≤ t.card := card_le_card inter_subset_right; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (ctx.W r.castSucc \ t).card)
    have hzW := (mem_sdiff.mp hz).1; have hznt := (mem_sdiff.mp hz).2
    have hzx : z ≠ x := fun h => hznt (h ▸ hxt)
    obtain ⟨e, heL, hxe, hze⟩ := ctx.hcov x z hzx.symm
    have he2 : e.card = 2 := by
      by_contra hne2
      have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
      have hsing : ctx.L3.filter (fun p => x ∈ p) = {t} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨htL, hxt⟩)) (by rw [card_singleton]; exact le_of_eq hd1)).symm
      exact hznt ((mem_singleton.mp (hsing ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hxe⟩)) ▸ hze)
    have heq : e = {x, z} := (eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hze)) (by rw [he2, card_pair hzx.symm])).symm
    refine ⟨z, hzW, hzx, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hzx.symm⟩, ?_⟩, ?_⟩⟩
    · refine disjoint_left.mpr fun u hu huS => ?_
      rcases mem_insert.mp hu with rfl | huz
      · exact (mem_sdiff.mp hxWr).2 huS
      · exact (mem_sdiff.mp hzW).2 (mem_singleton.mp huz ▸ huS)
    · intro hM5; exact hS5_Wr_notM5 x (hD1oS5_Wr hx) (mem_biUnion.mpr ⟨{x, z}, hM5, by simp⟩)
  have hFr_S5_edge : ∀ v ∈ Fr, ∀ x ∈ S5_Wr, (¬ ∃ c : Fin 5, v ∈ ctx.sOf c ∧ x ∈ ctx.sOf c) →
      ({v, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
    intro v hvFr x hxS5 hno_star
    have hxv : x ≠ v := fun h => disjoint_left.mp hS5_Wr_disj_Fr hxS5 (h ▸ hvFr)
    have hvWr := (mem_inter.mp (mem_filter.mp hvFr).1).2
    have hxWr := (mem_inter.mp (mem_filter.mp hxS5).1).2
    obtain ⟨e, heL, hve, hxe⟩ := ctx.hcov v x hxv.symm
    have he2 : e.card = 2 := by
      by_contra hne2
      have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
      have hv0e := ctx.T2_only_star_triples v (mem_filter.mp hvFr).2 e (mem_filter.mpr ⟨heL, he3⟩) hve
      have he_in : e ∈ (ctx.L.filter fun p => 3 ≤ p.card).filter fun p => ctx.v0 ∈ p := mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
      rw [ctx.hStar_eq] at he_in; obtain ⟨c, _, rfl⟩ := mem_image.mp he_in; exact hno_star ⟨c, hve, hxe⟩
    have heq : e = {v, x} := (eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hxe)) (by rw [he2, card_pair hxv.symm])).symm
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hxv.symm⟩, ?_⟩, ?_⟩
    · refine disjoint_left.mpr fun u hu huS => ?_
      rcases mem_insert.mp hu with rfl | hux
      · exact (mem_sdiff.mp hvWr).2 huS
      · exact (mem_sdiff.mp hxWr).2 (mem_singleton.mp hux ▸ huS)
    · intro hM5; exact hS5_Wr_notM5 x hxS5 (mem_biUnion.mpr ⟨{v, x}, hM5, by simp⟩)
  have h2_of_Fr_S5_edge : ∀ v ∈ Fr, ∀ x ∈ S5_Wr, ({v, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 →
      2 ≤ (Act1 ∩ Mr.biUnion id).card := fun v hvFr x hxS5 hvxE => by
    have hvMr : v ∈ Mr.biUnion id := hMr_Fr hvFr
    have hxv : x ≠ v := fun h => disjoint_left.mp hS5_Wr_disj_Fr hxS5 (h ▸ hvFr)
    by_cases hxMr : x ∈ Mr.biUnion id
    · have hsub : ({v, x} : Finset (Fin 13)) ⊆ Act1 ∩ Mr.biUnion id :=
        insert_subset (mem_inter.mpr ⟨hFr_sub_A1 hvFr, hvMr⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hS5_sub_A1 hxS5, hxMr⟩))
      exact (by rw [card_pair hxv.symm] : 2 = ({v, x} : Finset (Fin 13)).card).le.trans (card_le_card hsub)
    · obtain ⟨e0, he0M, y, hyv, he0_eq⟩ := matching_partner (ctx.K r.castSucc \ M5) hKr_2 Mr hMrE v hvMr
      by_cases hyA1 : y ∈ Act1
      · have hsub : ({v, y} : Finset (Fin 13)) ⊆ Act1 ∩ Mr.biUnion id :=
          insert_subset (mem_inter.mpr ⟨hFr_sub_A1 hvFr, hvMr⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyA1, mem_biUnion.mpr ⟨e0, he0M, he0_eq ▸ by simp⟩⟩))
        exact (by rw [card_pair hyv.symm] : 2 = ({v, y} : Finset (Fin 13)).card).le.trans (card_le_card hsub)
      · exfalso
        have hwt_y : wtr y = 0 := by
          dsimp only [wtr]
          rw [if_neg (fun h => hyA1 (hFr_sub_A1 h)), if_neg (fun h => hyA1 (hS5_sub_A1 (hD1oS5_Wr h))),
            if_neg (fun h => hyA1 (mem_inter.mp h).1)]
        have hwt_x : 10 ≤ wtr x := by
          dsimp only [wtr]; rw [if_neg (fun h => disjoint_left.mp hS5_Wr_disj_Fr hxS5 h)]
          split_ifs with h1 h2; omega; omega
          exact absurd (mem_inter.mpr ⟨hS5_sub_A1 hxS5, (mem_inter.mp (mem_filter.mp hxS5).1).2⟩) h2
        have hge := matching_weight_partner_ge (ctx.K r.castSucc \ M5) wtr Mr hMrE hMrm hMrmax
          x v y hyv.symm hxMr (he0_eq ▸ he0M) (by simpa [pair_comm] using hvxE)
        omega
  have hMr_D1o_1 : D1oS5.Nonempty → 1 ≤ (Act1 ∩ Mr.biUnion id).card := fun ⟨x, hx⟩ => by
    by_contra h0
    have hem : Act1 ∩ Mr.biUnion id = ∅ := card_eq_zero.mp (by omega)
    have hwt0 : ∑ u ∈ Mr.biUnion id, wtr u = 0 := sum_eq_zero fun u hu => by
      have hunA : u ∉ Act1 := fun h => notMem_empty u (hem ▸ mem_inter.mpr ⟨h, hu⟩)
      dsimp only [wtr]; rw [if_neg (fun h => hunA (hFr_sub_A1 h)),
        if_neg (fun h => hunA (hS5_sub_A1 (hD1oS5_Wr h))), if_neg (fun h => hunA (mem_inter.mp h).1)]
    obtain ⟨z, _, hzx, hxzE⟩ := hD1oS5_has_edge x hx
    have hmax := hMrmax {{x, z}} (singleton_subset_iff.mpr hxzE) (fun _ h1 _ h2 hne =>
      absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
    have hwx : wtr x = 500 := by
      dsimp only [wtr]; rw [if_neg (fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) h), if_pos hx]
    rw [singleton_biUnion, id_eq, sum_pair hzx.symm, hwt0] at hmax; omega
  have hMr_D1o_hit : D1oS5.Nonempty → D0.card + D1oS5.card = 2 → (D1oS5 ∩ Mr.biUnion id).Nonempty := fun ⟨x, hx⟩ _ => by
    by_contra hnone
    have hnot_in : ∀ u ∈ D1oS5, u ∉ Mr.biUnion id := fun u hu hm => hnone ⟨u, mem_inter.mpr ⟨hu, hm⟩⟩
    have hxM : x ∉ Mr.biUnion id := hnot_in x hx
    have hwx : wtr x = 500 := by
      dsimp only [wtr]; rw [if_neg (fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) h), if_pos hx]
    obtain ⟨z, _, hzx, hxzE⟩ := hD1oS5_has_edge x hx
    by_cases hzM : z ∈ Mr.biUnion id
    · obtain ⟨e0, he0M, y, hyz, he0_eq⟩ := matching_partner (ctx.K r.castSucc \ M5) hKr_2 Mr hMrE z hzM
      have hge := matching_weight_partner_ge (ctx.K r.castSucc \ M5) wtr Mr hMrE hMrm hMrmax
        x z y hyz.symm hxM (he0_eq ▸ he0M) hxzE
      have hy_Fr_or_D1 : y ∈ Fr ∨ y ∈ D1oS5 := by
        dsimp only [wtr] at hge; by_cases h1 : y ∈ Fr; exact Or.inl h1
        rw [if_neg h1] at hge; by_cases h2 : y ∈ D1oS5; exact Or.inr h2
        rw [if_neg h2] at hge; split_ifs at hge <;> omega
      rcases hy_Fr_or_D1 with hyFr | hyD1
      · have hno_star : ¬ ∃ c : Fin 5, y ∈ ctx.sOf c ∧ x ∈ ctx.sOf c := by
          rintro ⟨c, _, hxc⟩
          exact (mem_sdiff.mp (mem_filter.mp hx).2.2).2 (mem_biUnion.mpr ⟨c, mem_univ _,
            mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_filter.mp hx).1).1), hxc⟩⟩)
        have hyxE : ({y, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := hFr_S5_edge y hyFr x (hD1oS5_Wr hx) hno_star
        have he0_yz : e0 = {y, z} := he0_eq.trans (pair_comm z y)
        have hge2 := matching_weight_partner_ge (ctx.K r.castSucc \ M5) wtr Mr hMrE hMrm hMrmax
          x y z hyz hxM (he0_yz ▸ he0M) (by simpa [pair_comm] using hyxE)
        have hz_Fr : z ∈ Fr := by
          dsimp only [wtr] at hge2; by_cases h1 : z ∈ Fr; exact h1
          rw [if_neg h1] at hge2; rw [if_neg (fun hd => hnot_in z hd hzM)] at hge2; split_ifs at hge2 <;> omega
        have h4_eq : ctx.W r.castSucc \ {x, y, z} ≠ ∅ := fun hem => by
          have hsub : ctx.W r.castSucc ⊆ {x, y, z} := sdiff_eq_empty_iff_subset.mp hem
          have hle3 : ({x, y, z} : Finset (Fin 13)).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
          have := (card_le_card hsub).trans hle3; omega
        obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr h4_eq
        have hwWr := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
        have hwx_ne : w ≠ x := fun h => hwn (h ▸ mem_insert_self _ _)
        have hwy_ne : w ≠ y := fun h => hwn (h ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hwz_ne : w ≠ z := fun h => hwn (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have hwM : w ∉ Mr.biUnion id := fun hwm => by
          obtain ⟨ew, hewM, u, huw, hew_eq⟩ := matching_partner (ctx.K r.castSucc \ M5) hKr_2 Mr hMrE w hwm
          have huWr : u ∈ ctx.W r.castSucc := hMr_W (mem_biUnion.mpr ⟨ew, hewM, hew_eq ▸ by simp⟩)
          have hdj_ew : Disjoint ew e0 := hMrm ew hewM e0 he0M (fun h => hwn (by
            have : w ∈ ({z, y} : Finset (Fin 13)) := he0_eq ▸ h ▸ (hew_eq ▸ mem_insert_self _ _)
            rcases mem_insert.mp this with h1 | h2
            · exact h1 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · exact (mem_singleton.mp h2) ▸ mem_insert_of_mem (mem_insert_self _ _)))
          have huz : u ≠ z := fun h => disjoint_left.mp hdj_ew (hew_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (he0_eq ▸ h ▸ mem_insert_self _ _)
          have huy : u ≠ y := fun h => disjoint_left.mp hdj_ew (hew_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (he0_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
          have hux : u ≠ x := fun h => hxM (h ▸ mem_biUnion.mpr ⟨ew, hewM, hew_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
          have hsub5 : ({x, y, z, w, u} : Finset (Fin 13)) ⊆ ctx.W r.castSucc :=
            insert_subset (mem_inter.mp (mem_filter.mp (hD1oS5_Wr hx)).1).2
              (insert_subset (mem_inter.mp (mem_filter.mp hyFr).1).2
                (insert_subset (mem_inter.mp (mem_filter.mp hz_Fr).1).2 (insert_subset hwWr (singleton_subset_iff.mpr huWr))))
          have hxy_ne : x ≠ y := fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) (h ▸ hyFr)
          have hxz_ne : x ≠ z := fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) (h ▸ hz_Fr)
          have hc5 : ({x, y, z, w, u} : Finset (Fin 13)).card = 5 := by
            rw [card_insert_of_notMem (by simp [hxy_ne, hxz_ne, hwx_ne.symm, hux.symm]),
                card_insert_of_notMem (by simp [hyz, hwy_ne.symm, huy.symm]),
                card_insert_of_notMem (by simp [hwz_ne.symm, huz.symm]), card_pair huw.symm]
          have := (card_le_card hsub5).trans (le_of_eq hWr4); omega
        have hswap_false : ∀ p q : Fin 13, p ∈ Fr → q ∈ Fr → ({p, q} : Finset (Fin 13)) = e0 →
            ({q, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 → ({p, w} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 → False := by
          intro p q hpFr hqFr hpq hqxE hpwE
          have hne_pq : p ≠ q := fun h => by subst h; have h2 := hKr_2 e0 (hMrE he0M); rw [← hpq, pair_eq_singleton, card_singleton] at h2; omega
          have hxp : x ≠ p := fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) (h ▸ hpFr)
          have hxq : x ≠ q := fun h => disjoint_left.mp hS5_Wr_disj_Fr (hD1oS5_Wr hx) (h ▸ hqFr)
          have hwp : w ≠ p := fun h => by subst h; exact hwM (mem_biUnion.mpr ⟨e0, he0M, hpq ▸ mem_insert_self _ _⟩)
          have hwq : w ≠ q := fun h => by subst h; exact hwM (mem_biUnion.mpr ⟨e0, he0M, hpq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
          let M' := insert ({p, w} : Finset (Fin 13)) (insert ({q, x} : Finset (Fin 13)) (Mr.erase e0))
          have hM'E : M' ⊆ ctx.K r.castSucc \ M5 := insert_subset hpwE (insert_subset hqxE ((erase_subset _ _).trans hMrE))
          have hdj_pw_qx : Disjoint ({p, w} : Finset (Fin 13)) {q, x} := disjoint_left.mpr fun u h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> contradiction
          have hdj_e_rest : ∀ e ∈ Mr.erase e0, Disjoint ({p, w} : Finset (Fin 13)) e ∧ Disjoint ({q, x} : Finset (Fin 13)) e := fun e he => by
            have heM := mem_of_mem_erase he; have hene := (mem_erase.mp he).1; have hdj0 := hMrm e0 he0M e heM hene.symm
            refine ⟨disjoint_left.mpr fun u h1 h2 => ?_, disjoint_left.mpr fun u h1 h2 => ?_⟩
            · rcases mem_insert.mp h1 with rfl | h1'
              · exact disjoint_left.mp hdj0 (hpq ▸ mem_insert_self _ _) h2
              · exact hwM (mem_biUnion.mpr ⟨e, heM, mem_singleton.mp h1' ▸ h2⟩)
            · rcases mem_insert.mp h1 with rfl | h1'
              · exact disjoint_left.mp hdj0 (hpq ▸ mem_insert_of_mem (mem_singleton_self _)) h2
              · exact hxM (mem_biUnion.mpr ⟨e, heM, mem_singleton.mp h1' ▸ h2⟩)
          have hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
            simp only [M', mem_insert] at h1 h2
            rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
            · exact absurd rfl hne
            · exact hdj_pw_qx
            · exact (hdj_e_rest e₂ h2).1
            · exact hdj_pw_qx.symm
            · exact absurd rfl hne
            · exact (hdj_e_rest e₂ h2).2
            · exact (hdj_e_rest e₁ h1).1.symm
            · exact (hdj_e_rest e₁ h1).2.symm
            · exact hMrm e₁ (mem_of_mem_erase h1) e₂ (mem_of_mem_erase h2) hne
          have hsub_V : insert x (Mr.biUnion id) ⊆ M'.biUnion id := fun u hu => by
            rcases mem_insert.mp hu with hux | huM
            · exact mem_biUnion.mpr ⟨{q, x}, mem_insert_of_mem (mem_insert_self _ _), hux ▸ mem_insert_of_mem (mem_singleton_self _)⟩
            · obtain ⟨e, heM, hue⟩ := mem_biUnion.mp huM
              by_cases hee0 : e = e0
              · rw [hee0, ← hpq] at hue; rcases mem_insert.mp hue with hup | huq
                · exact mem_biUnion.mpr ⟨{p, w}, mem_insert_self _ _, hup ▸ mem_insert_self _ _⟩
                · exact mem_biUnion.mpr ⟨{q, x}, mem_insert_of_mem (mem_insert_self _ _), (mem_singleton.mp huq) ▸ mem_insert_self _ _⟩
              · exact mem_biUnion.mpr ⟨e, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hee0, heM⟩)), hue⟩
          have hge_M' : ∑ u ∈ insert x (Mr.biUnion id), wtr u ≤ ∑ u ∈ M'.biUnion id, wtr u := sum_le_sum_of_subset hsub_V
          rw [sum_insert hxM] at hge_M'; have hmax := hMrmax M' hM'E hM'm; omega
        have hzxE : ({z, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := hFr_S5_edge z hz_Fr x (hD1oS5_Wr hx) (by
          rintro ⟨c, _, hxc⟩
          exact (mem_sdiff.mp (mem_filter.mp hx).2.2).2 (mem_biUnion.mpr ⟨c, mem_univ _,
            mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_filter.mp hx).1).1), hxc⟩⟩))
        by_cases hywE : ({y, w} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5
        · exact hswap_false y z hyFr hz_Fr (by rw [pair_comm]; exact he0_eq.symm) hzxE hywE
        · by_cases hzwE : ({z, w} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5
          · exact hswap_false z y hz_Fr hyFr he0_eq.symm hyxE hzwE
          · have hstar_or_M5 : ∀ p ∈ Fr, p ≠ w → ({p, w} : Finset (Fin 13)) ∉ ctx.K r.castSucc \ M5 →
                (∃ c : Fin 5, p ∈ ctx.sOf c ∧ w ∈ ctx.sOf c) ∨ ({p, w} : Finset (Fin 13)) ∈ M5 := fun p hpFr hpw hnot => by
              by_cases hM : ({p, w} : Finset (Fin 13)) ∈ M5; exact Or.inr hM
              left; by_contra hns
              obtain ⟨e, heL, hpe, hwe⟩ := ctx.hcov p w hpw
              have he2 : e.card = 2 := by
                by_contra hne2
                have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
                have hv0e := ctx.T2_only_star_triples p (mem_filter.mp hpFr).2 e (mem_filter.mpr ⟨heL, he3⟩) hpe
                have he_in : e ∈ (ctx.L.filter fun q => 3 ≤ q.card).filter fun q => ctx.v0 ∈ q := mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
                rw [ctx.hStar_eq] at he_in; obtain ⟨c, _, rfl⟩ := mem_image.mp he_in; exact hns ⟨c, hpe, hwe⟩
              have heq : e = {p, w} := (eq_of_subset_of_card_le (insert_subset hpe (singleton_subset_iff.mpr hwe)) (by rw [he2, card_pair hpw])).symm
              apply hnot; refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hpw⟩, ?_⟩, hM⟩
              refine disjoint_left.mpr fun u hu huS => ?_
              rcases mem_insert.mp hu with rfl | huw
              · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hpFr).1).2).2 huS
              · exact (mem_sdiff.mp hwWr).2 (mem_singleton.mp huw ▸ huS)
            have hwW5 : w ∈ ctx.W 5 := by
              rcases hstar_or_M5 y hyFr hwy_ne.symm hywE with ⟨cy, hyc, hwc⟩ | hywM5
              · rcases hstar_or_M5 z hz_Fr hwz_ne.symm hzwE with ⟨cz, hzc, hwc2⟩ | hzwM5
                · exfalso
                  have hwv0 : w ≠ ctx.v0 := fun h => hv0_notWr (h ▸ hwWr)
                  have hcc : cy = cz := by
                    by_contra hne
                    have hsub : ({ctx.v0, w} : Finset (Fin 13)) ⊆ ctx.sOf cy ∩ ctx.sOf cz :=
                      insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cy, ctx.hsOf_v0 cz⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwc, hwc2⟩))
                    have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem cy) _ (ctx.hsOf_mem cz) (fun h => hne (ctx.hsOf_inj h)))
                    rw [card_pair hwv0.symm] at this; omega
                  subst hcc
                  have hyv0 : y ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hyFr).1).2)
                  have hzv0 : z ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hz_Fr).1).2)
                  have hsub4 : ({ctx.v0, w, y, z} : Finset (Fin 13)) ⊆ ctx.sOf cy :=
                    insert_subset (ctx.hsOf_v0 cy) (insert_subset hwc (insert_subset hyc (singleton_subset_iff.mpr hzc)))
                  have hc4 : ({ctx.v0, w, y, z} : Finset (Fin 13)).card = 4 := by
                    rw [card_insert_of_notMem (by simp [hwv0.symm, hyv0.symm, hzv0.symm]),
                        card_insert_of_notMem (by simp [hwy_ne, hwz_ne]), card_pair hyz]
                  have := (card_le_card hsub4).trans (le_of_eq (ctx.hcard3 _ (ctx.hsOf_mem cy))); omega
                · exact hK5_W _ (hM5K hzwM5) (mem_insert_of_mem (mem_singleton_self _))
              · exact hK5_W _ (hM5K hywM5) (mem_insert_of_mem (mem_singleton_self _))
            have hxwE : ({x, w} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
              have hxS5 := (mem_inter.mp (mem_filter.mp hx).1).2; have hd1 := (mem_filter.mp hx).2.1
              have ⟨t, htL, hxt, htS5⟩ : ∃ t ∈ ctx.L3, x ∈ t ∧ t ⊆ ctx.S 5 := by
                rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with h | h
                · exact ⟨a, haL, h, by rw [hS5_eq]; exact subset_union_left⟩
                · exact ⟨b, hbL, h, by rw [hS5_eq]; exact subset_union_right⟩
              obtain ⟨e, heL, hxe, hwe⟩ := ctx.hcov x w hwx_ne.symm
              have he2 : e.card = 2 := by
                by_contra hne2
                have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
                have hsing : ctx.L3.filter (fun p => x ∈ p) = {t} :=
                  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨htL, hxt⟩)) (by rw [card_singleton]; exact le_of_eq hd1)).symm
                exact (mem_sdiff.mp hwW5).2 (htS5 ((mem_singleton.mp (hsing ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hxe⟩)) ▸ hwe))
              have heq : e = {x, w} := (eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hwe)) (by rw [he2, card_pair hwx_ne.symm])).symm
              refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hwx_ne.symm⟩, ?_⟩, ?_⟩
              · refine disjoint_left.mpr fun u hu huS => ?_
                rcases mem_insert.mp hu with rfl | huw
                · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (hD1oS5_Wr hx)).1).2).2 huS
                · exact (mem_sdiff.mp hwWr).2 (mem_singleton.mp huw ▸ huS)
              · intro hM5; exact hS5_Wr_notM5 x (hD1oS5_Wr hx) (mem_biUnion.mpr ⟨{x, w}, hM5, by simp⟩)
            exact matching_not_edge_of_both_missed (ctx.K r.castSucc \ M5) hKr_2 wtr Mr hMrE hMrm hMrmax x w hwx_ne.symm hxM hwM (Or.inl (by omega)) hxwE
      · exact hnot_in y hyD1 (mem_biUnion.mpr ⟨e0, he0M, he0_eq ▸ by simp⟩)
    · exact matching_not_edge_of_both_missed (ctx.K r.castSucc \ M5) hKr_2 wtr Mr hMrE hMrm hMrmax x z hzx.symm hxM hzM (Or.inl (by omega)) hxzE
  have hMr_Fr_S5_2 : Fr.Nonempty → 2 ≤ S5_Wr.card → 2 ≤ (Act1 ∩ Mr.biUnion id).card := fun ⟨v, hvFr⟩ h2 => by
    have ⟨hF1_le1, _⟩ := ctx.T2_star_forb_matching (ctx.W r.castSucc) hv0_notWr
    let F1v := (ctx.W r.castSucc).filter fun x => x ≠ v ∧ ∃ c : Fin 5, v ∈ ctx.sOf c ∧ x ∈ ctx.sOf c
    have hF1v_le1 : F1v.card ≤ 1 := hF1_le1 v (mem_inter.mp (mem_filter.mp hvFr).1).2
    have hpos : 0 < (S5_Wr \ F1v).card := by
      have hsp := card_sdiff_add_card_inter S5_Wr F1v
      have hi : (S5_Wr ∩ F1v).card ≤ F1v.card := card_le_card inter_subset_right; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hxS5 := (mem_sdiff.mp hx).1; have hxnF1 := (mem_sdiff.mp hx).2
    have hxv : x ≠ v := fun h => disjoint_left.mp hS5_Wr_disj_Fr hxS5 (h ▸ hvFr)
    have hno : ¬ ∃ c : Fin 5, v ∈ ctx.sOf c ∧ x ∈ ctx.sOf c := fun h =>
      hxnF1 (mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hxS5).1).2, hxv, h⟩)
    exact h2_of_Fr_S5_edge v hvFr x hxS5 (hFr_S5_edge v hvFr x hxS5 hno)
  have hMr_D0_S5 : D0.Nonempty → S5_Wr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card := fun ⟨v, hvD0⟩ ⟨x, hxS5⟩ => by
    have hvFr : v ∈ Fr := hD0_sub_Fr hvD0; have hd0 : ctx.d3 v = 0 := (mem_filter.mp hvD0).2
    have hno : ¬ ∃ c : Fin 5, v ∈ ctx.sOf c ∧ x ∈ ctx.sOf c := by
      rintro ⟨c, hvc, _⟩; have : 0 < ctx.d3 v := card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, hvc⟩⟩; omega
    exact h2_of_Fr_S5_edge v hvFr x hxS5 (hFr_S5_edge v hvFr x hxS5 hno)
  have hMr_Fr_D1o : Fr.Nonempty → D1oS5.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card := fun ⟨v, hvFr⟩ ⟨x, hxD1⟩ => by
    have hno : ¬ ∃ c : Fin 5, v ∈ ctx.sOf c ∧ x ∈ ctx.sOf c := by
      rintro ⟨c, _, hxc⟩
      exact (mem_sdiff.mp (mem_filter.mp hxD1).2.2).2 (mem_biUnion.mpr ⟨c, mem_univ _,
        mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_filter.mp hxD1).1).1), hxc⟩⟩)
    exact h2_of_Fr_S5_edge v hvFr x (hD1oS5_Wr hxD1) (hFr_S5_edge v hvFr x (hD1oS5_Wr hxD1) hno)
  have hMr_S5_4 : 4 ≤ S5_Wr.card → 2 ≤ (Act1 ∩ Mr.biUnion id).card := fun h4 => by
    have hS5_eq_Wr : S5_Wr = ctx.W r.castSucc :=
      eq_of_subset_of_card_le (fun u hu => (mem_inter.mp (mem_filter.mp hu).1).2) (by rw [hWr4]; exact h4)
    have hFr_em : Fr = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      disjoint_left.mp hS5_Wr_disj_Fr (hS5_eq_Wr ▸ (mem_inter.mp (mem_filter.mp hz).1).2) hz
    by_cases hD1 : D1oS5.Nonempty
    · obtain ⟨x, hxD⟩ := hD1
      obtain ⟨z, hzW, hzx, hxzE⟩ := hD1oS5_has_edge x hxD
      have hzS5 : z ∈ S5_Wr := hS5_eq_Wr.symm ▸ hzW
      by_contra hlt
      have hle1 : (Act1 ∩ Mr.biUnion id).card ≤ 1 := by omega
      have hMr_le : ∑ u ∈ Mr.biUnion id, wtr u ≤ 500 := by
        have hsp : ∑ u ∈ Mr.biUnion id, wtr u = (∑ u ∈ Mr.biUnion id ∩ Act1, wtr u) + ∑ u ∈ Mr.biUnion id \ Act1, wtr u :=
          sum_split_inter (Mr.biUnion id) Act1 wtr
        have h0 : ∑ u ∈ Mr.biUnion id \ Act1, wtr u = 0 := sum_eq_zero fun u hu => by
          dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _),
            if_neg (fun h => (mem_sdiff.mp hu).2 (hS5_sub_A1 (hD1oS5_Wr h))),
            if_neg (fun h => (mem_sdiff.mp hu).2 (mem_inter.mp h).1)]
        rw [hsp, h0, add_zero, inter_comm]
        calc ∑ u ∈ Act1 ∩ Mr.biUnion id, wtr u ≤ ∑ _u ∈ Act1 ∩ Mr.biUnion id, 500 := sum_le_sum fun u _ => by
              dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _)]; split_ifs <;> omega
          _ = 500 * (Act1 ∩ Mr.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 500 := by omega
      have hwx : wtr x = 500 := by dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _), if_pos hxD]
      have hwz : 10 ≤ wtr z := by
        dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _)]
        split_ifs with h1 h2; omega; omega
        exact absurd (mem_inter.mpr ⟨hS5_sub_A1 hzS5, hzW⟩) h2
      have hmax := hMrmax {{x, z}} (singleton_subset_iff.mpr hxzE) (fun _ h1 _ h2 hne =>
        absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
      rw [singleton_biUnion, id_eq, sum_pair hzx.symm] at hmax; omega
    · have hD1_em : D1oS5 = ∅ := not_nonempty_iff_eq_empty.mp hD1
      obtain ⟨x, hx, y, hy, hxy, hxyL2⟩ := ctx.no_4_indep_in_Act S5_Wr
        (fun z hz => (mem_inter.mp (mem_inter.mp (mem_filter.mp hz).1).1).1) (by rw [hS5_eq_Wr, hWr4])
      have hxyE : ({x, y} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxyL2, disjoint_left.mpr fun z hzx hzS => ?_⟩,
          fun hM5 => hS5_Wr_notM5 x hx (mem_biUnion.mpr ⟨{x, y}, hM5, by simp⟩)⟩
        rcases mem_insert.mp hzx with rfl | hzy
        · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).2).2 hzS
        · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hy).1).2).2 (mem_singleton.mp hzy ▸ hzS)
      have hmax := hMrmax {{x, y}} (singleton_subset_iff.mpr hxyE) (fun _ h1 _ h2 hne =>
        absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
      have hsum_Mr : ∑ z ∈ Mr.biUnion id, wtr z ≤ 10 * (Act1 ∩ Mr.biUnion id).card := by
        have hsp : ∑ z ∈ Mr.biUnion id, wtr z = (∑ z ∈ Mr.biUnion id ∩ Act1, wtr z) + ∑ z ∈ Mr.biUnion id \ Act1, wtr z :=
          sum_split_inter (Mr.biUnion id) Act1 wtr
        have h0 : ∑ z ∈ Mr.biUnion id \ Act1, wtr z = 0 := sum_eq_zero fun z hz => by
          dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _),
            if_neg (by rw [hD1_em]; exact notMem_empty _), if_neg (fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).1)]
        rw [hsp, h0, add_zero, inter_comm]
        calc ∑ z ∈ Act1 ∩ Mr.biUnion id, wtr z ≤ ∑ _z ∈ Act1 ∩ Mr.biUnion id, 10 := sum_le_sum fun z _ => by
              dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _), if_neg (by rw [hD1_em]; exact notMem_empty _)]
              split_ifs <;> omega
          _ = 10 * (Act1 ∩ Mr.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hwx : 10 ≤ wtr x := by dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _), if_neg (by rw [hD1_em]; exact notMem_empty _), if_pos (mem_inter.mpr ⟨hS5_sub_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩)]
      have hwy : 10 ≤ wtr y := by dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _), if_neg (by rw [hD1_em]; exact notMem_empty _), if_pos (mem_inter.mpr ⟨hS5_sub_A1 hy, (mem_inter.mp (mem_filter.mp hy).1).2⟩)]
      rw [singleton_biUnion, id_eq, sum_pair hxy] at hmax; omega
  have hMr_S5_2 : Fr = ∅ → 2 ≤ S5_Wr.card → 1 ≤ (Act1 ∩ Mr.biUnion id).card := fun hFr_em h2 => by
    by_contra h0
    have hem : Act1 ∩ Mr.biUnion id = ∅ := card_eq_zero.mp (by omega)
    have hwt0 : ∑ z ∈ Mr.biUnion id, wtr z = 0 := sum_eq_zero fun z hz => by
      have hznA : z ∉ Act1 := fun h => notMem_empty z (hem ▸ mem_inter.mpr ⟨h, hz⟩)
      dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _),
        if_neg (fun h => hznA (hS5_sub_A1 (hD1oS5_Wr h))), if_neg (fun h => hznA (mem_inter.mp h).1)]
    have hno_Kr : ∀ x ∈ S5_Wr, ∀ z ∈ ctx.W r.castSucc, z ≠ x → ∃ t ∈ ctx.L3, x ∈ t ∧ z ∈ t := fun x hx z hzW hzx => by
      obtain ⟨e, heL, hxe, hze⟩ := ctx.hcov x z hzx.symm
      by_cases he3 : 3 ≤ e.card
      · exact ⟨e, mem_filter.mpr ⟨heL, he3⟩, hxe, hze⟩
      · exfalso
        have he2 : e.card = 2 := by have := ctx.hsize e heL; omega
        have heq : e = {x, z} := (eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hze)) (by rw [he2, card_pair hzx.symm])).symm
        have hxzE : ({x, z} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hzx.symm⟩, disjoint_left.mpr fun t ht htS => ?_⟩,
            fun hM5 => hS5_Wr_notM5 x hx (mem_biUnion.mpr ⟨{x, z}, hM5, by simp⟩)⟩
          rcases mem_insert.mp ht with rfl | htz
          · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).2).2 htS
          · exact (mem_sdiff.mp hzW).2 (mem_singleton.mp htz ▸ htS)
        have hmax := hMrmax {{x, z}} (singleton_subset_iff.mpr hxzE) (fun _ h1 _ h2 hne =>
          absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
        have hwx : 10 ≤ wtr x := by dsimp only [wtr]; rw [if_neg (by rw [hFr_em]; exact notMem_empty _)]; split_ifs with h1 h2; omega; omega; exact absurd (mem_inter.mpr ⟨hS5_sub_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩) h2
        rw [singleton_biUnion, id_eq, sum_pair hzx.symm, hwt0] at hmax; omega
    have hforce : ∀ u ∈ S5_Wr, ∃ t ∈ ({a, b} : Finset (Finset (Fin 13))), u ∈ t ∧ t ⊆ ctx.W r.castSucc ∧
        ∃ cu : Fin 5, u ∈ ctx.sOf cu ∧ ∀ w ∈ ctx.W r.castSucc \ t, w ∈ ctx.sOf cu := fun u hu => by
      have huS5 : u ∈ ctx.S 5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hu).1).1).2
      have ⟨t, ht_ab, hut, htL, hv0nt⟩ : ∃ t ∈ ({a, b} : Finset (Finset (Fin 13))), u ∈ t ∧ t ∈ ctx.L3 ∧ ctx.v0 ∉ t := by
        rw [hS5_eq] at huS5; rcases mem_union.mp huS5 with h | h; exact ⟨a, by simp, h, haL, hv0_na⟩; exact ⟨b, by simp, h, hbL, hv0_nb⟩
      have ht3 : t.card = 3 := ctx.hcard3 t htL
      have hne_Wrt : 1 ≤ (ctx.W r.castSucc \ t).card := by
        have hsp := card_sdiff_add_card_inter (ctx.W r.castSucc) t
        have hi : (ctx.W r.castSucc ∩ t).card ≤ t.card := card_le_card inter_subset_right; omega
      rcases (mem_filter.mp hu).2 with ⟨hd1, _⟩ | ⟨hd2, huV⟩
      · exfalso; obtain ⟨w, hw⟩ := card_pos.mp hne_Wrt
        have hwW := (mem_sdiff.mp hw).1; have hwnt := (mem_sdiff.mp hw).2
        obtain ⟨q, hqL, huq, hwq⟩ := hno_Kr u hu w hwW (fun h => hwnt (h ▸ hut))
        have hsing : ctx.L3.filter (fun p => u ∈ p) = {t} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨htL, hut⟩)) (by rw [card_singleton]; exact le_of_eq hd1)).symm
        exact hwnt ((mem_singleton.mp (hsing ▸ mem_filter.mpr ⟨hqL, huq⟩)) ▸ hwq)
      · obtain ⟨cu, _, hucu⟩ := mem_biUnion.mp huV
        have hscu_ne : ctx.sOf cu ≠ t := fun h => hv0nt (h ▸ ctx.hsOf_v0 cu)
        have hpair_u : ctx.L3.filter (fun p => u ∈ p) = {t, ctx.sOf cu} :=
          (eq_of_subset_of_card_le
            (insert_subset (mem_filter.mpr ⟨htL, hut⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem cu, (mem_erase.mp hucu).2⟩)))
            (by rw [card_pair hscu_ne.symm]; exact le_of_eq hd2)).symm
        have hsub_s : ctx.W r.castSucc \ t ⊆ ((ctx.sOf cu).erase ctx.v0).erase u := fun w hw => by
          have hwW := (mem_sdiff.mp hw).1; have hwnt := (mem_sdiff.mp hw).2
          have hwu : w ≠ u := fun h => hwnt (h ▸ hut)
          obtain ⟨q, hqL, huq, hwq⟩ := hno_Kr u hu w hwW hwu
          have hqin : q ∈ ({t, ctx.sOf cu} : Finset (Finset (Fin 13))) := hpair_u ▸ mem_filter.mpr ⟨hqL, huq⟩
          rcases mem_insert.mp hqin with rfl | hqs
          · exact absurd hwq hwnt
          · exact mem_erase.mpr ⟨hwu, mem_erase.mpr ⟨fun h => hv0_notWr (h ▸ hwW), (mem_singleton.mp hqs) ▸ hwq⟩⟩
        have hcard_s : (((ctx.sOf cu).erase ctx.v0).erase u).card = 1 := by
          rw [card_erase_of_mem hucu, card_erase_of_mem (ctx.hsOf_v0 cu), ctx.hcard3 _ (ctx.hsOf_mem cu)]
        have hWrt_le1 : (ctx.W r.castSucc \ t).card ≤ 1 := (card_le_card hsub_s).trans (le_of_eq hcard_s)
        have ht_sub_Wr : t ⊆ ctx.W r.castSucc := by
          have hsp := card_sdiff_add_card_inter (ctx.W r.castSucc) t
          have hi : (ctx.W r.castSucc ∩ t).card = t.card := by
            have := card_le_card (inter_subset_right (s₁ := ctx.W r.castSucc) (s₂ := t)); omega
          exact (eq_of_subset_of_card_le inter_subset_right (le_of_eq hi.symm)) ▸ inter_subset_left
        exact ⟨t, ht_ab, hut, ht_sub_Wr, cu, (mem_erase.mp hucu).2,
          fun w hw => mem_of_mem_erase (mem_of_mem_erase (hsub_s hw))⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < S5_Wr.card)
    obtain ⟨tx, htx_ab, hxtx, htxWr, cx, hxcx, hcx_w⟩ := hforce x hx
    obtain ⟨ty, hty_ab, hyty, htyWr, cy, hycy, hcy_w⟩ := hforce y hy
    have htxy : tx = ty := by
      simp only [mem_insert, mem_singleton] at htx_ab hty_ab
      rcases htx_ab with rfl | rfl <;> rcases hty_ab with rfl | rfl
      · rfl
      · exfalso; have hc := card_le_card (union_subset htxWr htyWr); rw [card_union_of_disjoint hab_disj, ha3, hb3, hWr4] at hc; omega
      · exfalso; have hc := card_le_card (union_subset htyWr htxWr); rw [card_union_of_disjoint hab_disj, ha3, hb3, hWr4] at hc; omega
      · rfl
    subst htxy
    have htx3 : tx.card = 3 := by simp only [mem_insert, mem_singleton] at htx_ab; rcases htx_ab with rfl | rfl; exact ha3; exact hb3
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_sdiff_of_subset htxWr, hWr4, htx3]; omega : 0 < (ctx.W r.castSucc \ tx).card)
    have hw_v0 : w ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_sdiff.mp hw).1)
    have hcxcy : cx = cy := by
      by_contra hne
      have hsub : ({ctx.v0, w} : Finset (Fin 13)) ⊆ ctx.sOf cx ∩ ctx.sOf cy :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cx, ctx.hsOf_v0 cy⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcx_w w hw, hcy_w w hw⟩))
      have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem cx) _ (ctx.hsOf_mem cy) (fun h => hne (ctx.hsOf_inj h)))
      rw [card_pair hw_v0.symm] at this; omega
    subst hcxcy
    have htxL : tx ∈ ctx.L3 := by simp only [mem_insert, mem_singleton] at htx_ab; rcases htx_ab with rfl | rfl; exact haL; exact hbL
    have hv0_ntx : ctx.v0 ∉ tx := by simp only [mem_insert, mem_singleton] at htx_ab; rcases htx_ab with rfl | rfl; exact hv0_na; exact hv0_nb
    have hsub2 : ({x, y} : Finset (Fin 13)) ⊆ tx ∩ ctx.sOf cx :=
      insert_subset (mem_inter.mpr ⟨hxtx, hxcx⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyty, hycy⟩))
    have := (card_le_card hsub2).trans (ctx.hlin3 tx htxL (ctx.sOf cx) (ctx.hsOf_mem cx) (fun h => hv0_ntx (h ▸ ctx.hsOf_v0 cx)))
    rw [card_pair hxy] at this; omega
  have hMr_fr3_4 : Fr.card = 3 → (Act1 ∩ ctx.W r.castSucc).card = 4 → 4 ≤ (Act1 ∩ Mr.biUnion id).card := fun hFr3 hA4 => by
    have hVM_card : (Mr.biUnion id).card = 2 * Mr.card := by
      rw [card_biUnion (s := Mr) (t := id) (fun e1 h1 e2 h2 hne => hMrm e1 h1 e2 h2 hne)]
      calc ∑ e ∈ Mr, (id e).card = ∑ _e ∈ Mr, 2 := sum_congr rfl fun e he => hKr_2 e (hMrE he)
        _ = 2 * Mr.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hFr_le := card_le_card hMr_Fr
    have hVM_le := card_le_card hMr_W
    have hVM4 : (Mr.biUnion id).card = 4 := by omega
    have hVM_eq : Mr.biUnion id = ctx.W r.castSucc := eq_of_subset_of_card_le hMr_W (by rw [hWr4, hVM4])
    rw [hVM_eq]; omega
  have hMr_fr2_s2 : Fr.card = 2 → S5_Wr.card = 2 → 4 ≤ (Act1 ∩ Mr.biUnion id).card := fun hFr2 hS2 => by
    obtain ⟨v1, v2, hv12, hFr_eq⟩ := card_eq_two.mp hFr2
    obtain ⟨x1, x2, hx12, hS_eq⟩ := card_eq_two.mp hS2
    have hv1 : v1 ∈ Fr := hFr_eq ▸ by simp
    have hv2 : v2 ∈ Fr := hFr_eq ▸ by simp
    have hx1 : x1 ∈ S5_Wr := hS_eq ▸ by simp
    have hx2 : x2 ∈ S5_Wr := hS_eq ▸ by simp
    have hdisj_vx : ∀ v ∈ Fr, ∀ x ∈ S5_Wr, v ≠ x := fun v hv x hx h => disjoint_left.mp hS5_Wr_disj_Fr hx (h ▸ hv)
    have hno_both_star : ∀ x ∈ S5_Wr, ¬ ((∃ c : Fin 5, v1 ∈ ctx.sOf c ∧ x ∈ ctx.sOf c) ∧ (∃ c : Fin 5, v2 ∈ ctx.sOf c ∧ x ∈ ctx.sOf c)) := by
      rintro x hx ⟨⟨c1, hv1c1, hxc1⟩, ⟨c2, hv2c2, hxc2⟩⟩
      have hxv0 : x ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hx).1).2)
      have hc12 : c1 = c2 := by
        by_contra hne
        have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
          insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxc1, hxc2⟩))
        have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h)))
        rw [card_pair hxv0.symm] at this; omega
      subst hc12
      have hsub : ({ctx.v0, v1, v2, x} : Finset (Fin 13)) ⊆ ctx.sOf c1 :=
        insert_subset (ctx.hsOf_v0 c1) (insert_subset hv1c1 (insert_subset hv2c2 (singleton_subset_iff.mpr hxc1)))
      have hv1v0 : v1 ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hv1).1).2)
      have hv2v0 : v2 ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hv2).1).2)
      have hc4 : ({ctx.v0, v1, v2, x} : Finset (Fin 13)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hv1v0.symm, hv2v0.symm, hxv0.symm]),
            card_insert_of_notMem (by simp [hv12, hdisj_vx v1 hv1 x hx]),
            card_pair (hdisj_vx v2 hv2 x hx)]
      have := (card_le_card hsub).trans (le_of_eq (ctx.hcard3 _ (ctx.hsOf_mem c1))); omega
    have hno_both_x : ∀ v ∈ Fr, ¬ ((∃ c : Fin 5, v ∈ ctx.sOf c ∧ x1 ∈ ctx.sOf c) ∧ (∃ c : Fin 5, v ∈ ctx.sOf c ∧ x2 ∈ ctx.sOf c)) := by
      rintro v hv ⟨⟨c1, hvc1, hx1c1⟩, ⟨c2, hvc2, hx2c2⟩⟩
      have hvv0 : v ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hv).1).2)
      have hc12 : c1 = c2 := by
        by_contra hne
        have hsub : ({ctx.v0, v} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
          insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvc1, hvc2⟩))
        have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h)))
        rw [card_pair hvv0.symm] at this; omega
      subst hc12
      have hsub : ({ctx.v0, v, x1, x2} : Finset (Fin 13)) ⊆ ctx.sOf c1 :=
        insert_subset (ctx.hsOf_v0 c1) (insert_subset hvc1 (insert_subset hx1c1 (singleton_subset_iff.mpr hx2c2)))
      have hx1v0 : x1 ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hx1).1).2)
      have hx2v0 : x2 ≠ ctx.v0 := fun h => hv0_notWr (h ▸ (mem_inter.mp (mem_filter.mp hx2).1).2)
      have hc4 : ({ctx.v0, v, x1, x2} : Finset (Fin 13)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hvv0.symm, hx1v0.symm, hx2v0.symm]),
            card_insert_of_notMem (by simp [hdisj_vx v hv x1 hx1, hdisj_vx v hv x2 hx2]),
            card_pair hx12]
      have := (card_le_card hsub).trans (le_of_eq (ctx.hcard3 _ (ctx.hsOf_mem c1))); omega
    have hex_pm : ∃ M0 ⊆ ctx.K r.castSucc \ M5, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ M0.biUnion id = ctx.W r.castSucc := by
      have hWr_eq : ({v1, v2, x1, x2} : Finset (Fin 13)) = ctx.W r.castSucc := by
        refine eq_of_subset_of_card_le ?_ ?_
        · exact insert_subset (mem_inter.mp (mem_filter.mp hv1).1).2
            (insert_subset (mem_inter.mp (mem_filter.mp hv2).1).2
              (insert_subset (mem_inter.mp (mem_filter.mp hx1).1).2
                (singleton_subset_iff.mpr (mem_inter.mp (mem_filter.mp hx2).1).2)))
        · rw [hWr4, card_insert_of_notMem (by simp [hv12, hdisj_vx v1 hv1 x1 hx1, hdisj_vx v1 hv1 x2 hx2]),
              card_insert_of_notMem (by simp [hdisj_vx v2 hv2 x1 hx1, hdisj_vx v2 hv2 x2 hx2]), card_pair hx12]
      have hmk_pm : ∀ (p1 p2 : Fin 13), p1 ∈ S5_Wr → p2 ∈ S5_Wr → p1 ≠ p2 →
          ({v1, p1} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 →
          ({v2, p2} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 →
          ∃ M0 ⊆ ctx.K r.castSucc \ M5, (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ M0.biUnion id = ctx.W r.castSucc := by
        intro p1 p2 hp1 hp2 hp12 he1 he2
        have hdj : Disjoint ({v1, p1} : Finset (Fin 13)) {v2, p2} := disjoint_left.mpr fun z h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact hv12 (h1.symm.trans h2)
          · exact hdisj_vx v1 hv1 p2 hp2 (h1.symm.trans h2)
          · exact hdisj_vx v2 hv2 p1 hp1 (h2.symm.trans h1)
          · exact hp12 (h1.symm.trans h2)
        refine ⟨{{v1, p1}, {v2, p2}}, ?_, ?_, ?_⟩
        · intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl; exact he1; exact he2
        · intro e1 h1 e2 h2 hne; simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hne
          · exact hdj
          · exact hdj.symm
          · exact absurd rfl hne
        · have hp_set : ({p1, p2} : Finset (Fin 13)) = {x1, x2} :=
            eq_of_subset_of_card_le (insert_subset (hS_eq ▸ hp1) (singleton_subset_iff.mpr (hS_eq ▸ hp2)))
              (by rw [card_pair hx12, card_pair hp12])
          have hbi : ({{v1, p1}, {v2, p2}} : Finset (Finset (Fin 13))).biUnion id = {v1, v2} ∪ {p1, p2} := by
            rw [biUnion_insert, singleton_biUnion, id_eq, id_eq]
            ext z; simp only [mem_union, mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                   fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
          rw [hbi, hp_set, ← hWr_eq]
          ext z; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨by rintro ((rfl | rfl) | (rfl | rfl)) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      by_cases h11 : ¬ ∃ c : Fin 5, v1 ∈ ctx.sOf c ∧ x1 ∈ ctx.sOf c
      · by_cases h22 : ¬ ∃ c : Fin 5, v2 ∈ ctx.sOf c ∧ x2 ∈ ctx.sOf c
        · exact hmk_pm x1 x2 hx1 hx2 hx12 (hFr_S5_edge v1 hv1 x1 hx1 h11) (hFr_S5_edge v2 hv2 x2 hx2 h22)
        · push Not at h22
          exact hmk_pm x2 x1 hx2 hx1 hx12.symm
            (hFr_S5_edge v1 hv1 x2 hx2 fun h => hno_both_star x2 hx2 ⟨h, h22⟩)
            (hFr_S5_edge v2 hv2 x1 hx1 fun h => hno_both_x v2 hv2 ⟨h, h22⟩)
      · push Not at h11
        exact hmk_pm x2 x1 hx2 hx1 hx12.symm
          (hFr_S5_edge v1 hv1 x2 hx2 fun h => hno_both_x v1 hv1 ⟨h11, h⟩)
          (hFr_S5_edge v2 hv2 x1 hx1 fun h => hno_both_star x1 hx1 ⟨h11, h⟩)
    obtain ⟨M0, hM0E, hM0m, hM0_eq⟩ := hex_pm
    have hmax := hMrmax M0 hM0E hM0m
    rw [hM0_eq] at hmax
    have hWr_sub_A1 : ctx.W r.castSucc ⊆ Act1 := by
      have hWr_u : Fr ∪ S5_Wr = ctx.W r.castSucc :=
        eq_of_subset_of_card_le (union_subset (fun u hu => (mem_inter.mp (mem_filter.mp hu).1).2) (fun u hu => (mem_inter.mp (mem_filter.mp hu).1).2))
          (by rw [card_union_of_disjoint hS5_Wr_disj_Fr.symm, hFr2, hS2, hWr4])
      rw [← hWr_u]; exact union_subset hFr_sub_A1 hS5_sub_A1
    have hVM_eq_Wr : Mr.biUnion id = ctx.W r.castSucc := by
      by_contra hne
      obtain ⟨z, hzW, hzM⟩ := not_subset.mp (fun hsub => hne (Subset.antisymm hMr_W hsub))
      have hsp := add_sum_erase (ctx.W r.castSucc) wtr hzW
      have hle : ∑ u ∈ Mr.biUnion id, wtr u ≤ ∑ u ∈ (ctx.W r.castSucc).erase z, wtr u :=
        sum_le_sum_of_subset fun u hu => mem_erase.mpr ⟨fun h => hzM (h ▸ hu), hMr_W hu⟩
      have hwz : 10 ≤ wtr z := by dsimp only [wtr]; split_ifs with h1 h2 h3; omega; omega; omega; exact absurd (mem_inter.mpr ⟨hWr_sub_A1 hzW, hzW⟩) h3
      omega
    have hsub : ctx.W r.castSucc ⊆ Act1 ∩ Mr.biUnion id := fun u hu => mem_inter.mpr ⟨hWr_sub_A1 hu, hVM_eq_Wr ▸ hu⟩
    exact (le_of_eq hWr4.symm).trans (card_le_card hsub)
  have hMr_d1o_wr : ∀ D1oW : Finset (Fin 13), D1oW ⊆ Act1 →
      D1oW ⊆ (ctx.Act ∩ ctx.W 5 ∩ ctx.W r.castSucc).filter (fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out) →
      (D1oW.Nonempty → S5_Wr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (2 ≤ D1oW.card → Fr.Nonempty → 2 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr.card = 2 → S5_Wr.Nonempty → D1oW.Nonempty → 4 ≤ (Act1 ∩ Mr.biUnion id).card) ∧
      (Fr.card = 2 → D1oW.card = 2 → 4 ≤ (Act1 ∩ Mr.biUnion id).card) := fun D1oW hDW_A1 hDW_sub => by
    have hdisj_D1o_Fr : Disjoint D1oW Fr := disjoint_left.mpr fun z h1 h2 => by
      have hz := hDW_sub h1; have hd1 := (mem_filter.mp hz).2.1; have hzO := (mem_filter.mp hz).2.2
      rcases (mem_filter.mp h2).2 with h0 | ⟨_, hV⟩; omega; exact (mem_sdiff.mp hzO).2 hV
    have hdisj_D1o_S5 : Disjoint D1oW S5_Wr := disjoint_left.mpr fun z h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp (hDW_sub h1)).1).1).2).2 (mem_inter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2
    have h2_of_edge : ∀ u ∈ D1oW, ∀ y ∈ Act1 ∩ ctx.W r.castSucc, y ≠ u → ({u, y} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 →
        2 ≤ (Act1 ∩ Mr.biUnion id).card := fun u hu y hy hyu huyE => by
      by_contra hlt
      have hle1 : (Act1 ∩ Mr.biUnion id).card ≤ 1 := by omega
      by_cases hFr0 : Fr = ∅
      · by_cases hD1 : D1oS5 = ∅
        · have hMr_le : ∑ z ∈ Mr.biUnion id, wtr z ≤ 10 := by
            have hsp := sum_split_inter (Mr.biUnion id) Act1 wtr
            have h0 : ∑ z ∈ Mr.biUnion id \ Act1, wtr z = 0 := sum_eq_zero fun z hz => by
              dsimp only [wtr]; rw [if_neg (by rw [hFr0]; exact notMem_empty _), if_neg (by rw [hD1]; exact notMem_empty _),
                if_neg (fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).1)]
            rw [hsp, h0, add_zero, inter_comm]
            calc ∑ z ∈ Act1 ∩ Mr.biUnion id, wtr z ≤ ∑ _z ∈ Act1 ∩ Mr.biUnion id, 10 := sum_le_sum fun z _ => by
                  dsimp only [wtr]; rw [if_neg (by rw [hFr0]; exact notMem_empty _), if_neg (by rw [hD1]; exact notMem_empty _)]; split_ifs <;> omega
              _ = 10 * (Act1 ∩ Mr.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 10 := by omega
          have hwu : 10 ≤ wtr u := by
            dsimp only [wtr]; split_ifs with h1 h2 h3; omega; omega; omega
            exact absurd (mem_inter.mpr ⟨hDW_A1 hu, (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2⟩) h3
          have hwy : 10 ≤ wtr y := by
            dsimp only [wtr]
            by_cases h1 : y ∈ Fr
            · rw [if_pos h1]; omega
            · rw [if_neg h1]
              by_cases h2 : y ∈ D1oS5
              · rw [if_pos h2]; omega
              · rw [if_neg h2, if_pos hy]
          have hmax := hMrmax {{u, y}} (singleton_subset_iff.mpr huyE) (fun _ h1 _ h2 hne =>
            absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
          rw [singleton_biUnion, id_eq, sum_pair hyu.symm] at hmax; omega
        · obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr hD1
          have hMr_le : ∑ z ∈ Mr.biUnion id, wtr z ≤ 500 := by
            have hsp := sum_split_inter (Mr.biUnion id) Act1 wtr
            have h0 : ∑ z ∈ Mr.biUnion id \ Act1, wtr z = 0 := sum_eq_zero fun z hz => by
              dsimp only [wtr]; rw [if_neg (by rw [hFr0]; exact notMem_empty _),
                if_neg (fun h => (mem_sdiff.mp hz).2 (hS5_sub_A1 (hD1oS5_Wr h))),
                if_neg (fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).1)]
            rw [hsp, h0, add_zero, inter_comm]
            calc ∑ z ∈ Act1 ∩ Mr.biUnion id, wtr z ≤ ∑ _z ∈ Act1 ∩ Mr.biUnion id, 500 := sum_le_sum fun z _ => by
                  dsimp only [wtr]; rw [if_neg (by rw [hFr0]; exact notMem_empty _)]; split_ifs <;> omega
              _ = 500 * (Act1 ∩ Mr.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 500 := by omega
          have hx0_ne_u : x0 ≠ u := fun h => disjoint_left.mp hdisj_D1o_S5 hu (h ▸ hD1oS5_Wr hx0)
          obtain ⟨e, heL, hxe, hue⟩ := ctx.hcov x0 u hx0_ne_u
          have he2 : e.card = 2 := by
            by_contra hne2
            have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
            have hS5x := (mem_inter.mp (mem_filter.mp hx0).1).2
            have ⟨t5, ht5L, hx0t5, ht5S5⟩ : ∃ t5 ∈ ctx.L3, x0 ∈ t5 ∧ t5 ⊆ ctx.S 5 := by
              rw [hS5_eq] at hS5x; rcases mem_union.mp hS5x with ha | hb
              · exact ⟨a, haL, ha, by rw [hS5_eq]; exact subset_union_left⟩
              · exact ⟨b, hbL, hb, by rw [hS5_eq]; exact subset_union_right⟩
            have hsing : ctx.L3.filter (fun p => x0 ∈ p) = {t5} :=
              (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5L, hx0t5⟩)) (by rw [card_singleton]; exact le_of_eq (mem_filter.mp hx0).2.1)).symm
            exact (mem_sdiff.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).1).2).2
              (ht5S5 ((mem_singleton.mp (hsing ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hxe⟩)) ▸ hue))
          have heq : e = {x0, u} := (eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hue)) (by rw [he2, card_pair hx0_ne_u])).symm
          have hx0uE : ({x0, u} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
            refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hx0_ne_u⟩, disjoint_left.mpr fun z hz hzS => ?_⟩,
              fun hM5 => hS5_Wr_notM5 x0 (hD1oS5_Wr hx0) (mem_biUnion.mpr ⟨{x0, u}, hM5, by simp⟩)⟩
            rcases mem_insert.mp hz with rfl | hzu
            · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (hD1oS5_Wr hx0)).1).2).2 hzS
            · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2).2 (mem_singleton.mp hzu ▸ hzS)
          have hwx0 : wtr x0 = 500 := by dsimp only [wtr]; rw [if_neg (by rw [hFr0]; exact notMem_empty _), if_pos hx0]
          have hwu : 10 ≤ wtr u := by
            dsimp only [wtr]; split_ifs with h1 h2 h3; omega; omega; omega
            exact absurd (mem_inter.mpr ⟨hDW_A1 hu, (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2⟩) h3
          have hmax := hMrmax {{x0, u}} (singleton_subset_iff.mpr hx0uE) (fun _ h1 _ h2 hne =>
            absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
          rw [singleton_biUnion, id_eq, sum_pair hx0_ne_u] at hmax; omega
      · obtain ⟨v, hvFr⟩ := nonempty_iff_ne_empty.mpr hFr0
        have hvM := hMr_Fr hvFr
        obtain ⟨e0, he0M, hve0'⟩ := mem_biUnion.mp hvM
        have hve0 : v ∈ e0 := hve0'
        obtain ⟨w, hwe0, hwv, he0_eq⟩ : ∃ w ∈ e0, w ≠ v ∧ e0 = {v, w} := by
          have h1 : (e0.erase v).card = 1 := by rw [card_erase_of_mem hve0, hKr_2 e0 (hMrE he0M)]
          obtain ⟨w, hw⟩ := card_eq_one.mp h1
          have hwe : w ∈ e0 := mem_of_mem_erase (hw ▸ mem_singleton_self w)
          have hwv : w ≠ v := ne_of_mem_erase (hw ▸ mem_singleton_self w)
          exact ⟨w, hwe, hwv, (eq_of_subset_of_card_le (insert_subset hve0 (singleton_subset_iff.mpr hwe)) (by rw [card_pair hwv.symm, hKr_2 e0 (hMrE he0M)])).symm⟩
        have hw_nA1 : w ∉ Act1 := fun hwA => by
          have hsub : ({v, w} : Finset (Fin 13)) ⊆ Act1 ∩ Mr.biUnion id :=
            insert_subset (mem_inter.mpr ⟨hFr_sub_A1 hvFr, hvM⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwA, mem_biUnion.mpr ⟨e0, he0M, hwe0⟩⟩))
          have := card_le_card hsub; rw [card_pair hwv.symm] at this; omega
        have hMr_le : ∑ z ∈ Mr.biUnion id, wtr z ≤ 10000 := by
          have hsp := sum_split_inter (Mr.biUnion id) Act1 wtr
          have h0 : ∑ z ∈ Mr.biUnion id \ Act1, wtr z = 0 := sum_eq_zero fun z hz => by
            dsimp only [wtr]; rw [if_neg (fun h => (mem_sdiff.mp hz).2 (hFr_sub_A1 h)),
              if_neg (fun h => (mem_sdiff.mp hz).2 (hS5_sub_A1 (hD1oS5_Wr h))),
              if_neg (fun h => (mem_sdiff.mp hz).2 (mem_inter.mp h).1)]
          rw [hsp, h0, add_zero, inter_comm]
          calc ∑ z ∈ Act1 ∩ Mr.biUnion id, wtr z ≤ ∑ _z ∈ Act1 ∩ Mr.biUnion id, 10000 := sum_le_sum fun z _ => by
                dsimp only [wtr]; split_ifs <;> omega
            _ = 10000 * (Act1 ∩ Mr.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 10000 := by omega
        by_cases hyv : y = v
        · subst hyv
          have hwu : 10 ≤ wtr u := by
            dsimp only [wtr]; split_ifs with h1 h2 h3; omega; omega; omega
            exact absurd (mem_inter.mpr ⟨hDW_A1 hu, (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2⟩) h3
          have hwv' : wtr y = 10000 := by dsimp only [wtr]; rw [if_pos hvFr]
          have hmax := hMrmax {{u, y}} (singleton_subset_iff.mpr huyE) (fun _ h1 _ h2 hne =>
            absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
          rw [singleton_biUnion, id_eq, sum_pair hyu.symm] at hmax; omega
        · have huv : u ≠ v := fun h => disjoint_left.mp hdisj_D1o_Fr hu (h ▸ hvFr)
          have huw : u ≠ w := fun h => hw_nA1 (h ▸ hDW_A1 hu)
          have hyw : y ≠ w := fun h => hw_nA1 (h ▸ (mem_inter.mp hy).1)
          have hdj : Disjoint ({v, w} : Finset (Fin 13)) {u, y} := disjoint_left.mpr fun z h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> first | exact huv h.symm | exact hyv h.symm | exact huw h.symm | exact hyw h.symm
          have hmax := hMrmax {{v, w}, {u, y}}
            (insert_subset (he0_eq ▸ hMrE he0M) (singleton_subset_iff.mpr huyE))
            (fun e1 h1 e2 h2 hne => by
              simp only [mem_insert, mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact absurd rfl hne
              · exact hdj
              · exact hdj.symm
              · exact absurd rfl hne)
          have hbi : ({{v, w}, {u, y}} : Finset (Finset (Fin 13))).biUnion id = {v, w} ∪ {u, y} := by simp
          rw [hbi, sum_union hdj, sum_pair hwv.symm, sum_pair hyu.symm] at hmax
          have hwv' : wtr v = 10000 := by dsimp only [wtr]; rw [if_pos hvFr]
          have hwu : 10 ≤ wtr u := by
            dsimp only [wtr]; split_ifs with h1 h2 h3; omega; omega; omega
            exact absurd (mem_inter.mpr ⟨hDW_A1 hu, (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2⟩) h3
          omega
    have hDW_S5_edge : ∀ u ∈ D1oW, ∀ x ∈ S5_Wr, ({u, x} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 := by
      intro u hu x hx
      have hxu : x ≠ u := fun h => disjoint_left.mp hdisj_D1o_S5 hu (h ▸ hx)
      obtain ⟨e, heL, hue, hxe⟩ := ctx.hcov u x hxu.symm
      have he2 : e.card = 2 := by
        by_contra hne2
        have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
        have hxS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hx).1).1).2
        have ⟨t5, ht5L, hxt5, ht5S5⟩ : ∃ t5 ∈ ctx.L3, x ∈ t5 ∧ t5 ⊆ ctx.S 5 := by
          rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with ha | hb
          · exact ⟨a, haL, ha, by rw [hS5_eq]; exact subset_union_left⟩
          · exact ⟨b, hbL, hb, by rw [hS5_eq]; exact subset_union_right⟩
        have hu_notS5 : u ∉ ctx.S 5 := (mem_sdiff.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).1).2).2
        rcases (mem_filter.mp hx).2 with ⟨hd1, _⟩ | ⟨hd2, hxV⟩
        · have hsing : ctx.L3.filter (fun p => x ∈ p) = {t5} :=
            (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5L, hxt5⟩)) (by rw [card_singleton]; exact le_of_eq hd1)).symm
          exact hu_notS5 (ht5S5 ((mem_singleton.mp (hsing ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hxe⟩)) ▸ hue))
        · obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
          have hv0_nt5 : ctx.v0 ∉ t5 := by
            by_contra hv0t; have := ht5S5 hv0t
            rw [hS5_eq] at this; rcases mem_union.mp this with ha | hb; exact hv0_na ha; exact hv0_nb hb
          have hne_s : ctx.sOf cx ≠ t5 := fun h => hv0_nt5 (h ▸ ctx.hsOf_v0 cx)
          have hpair : ctx.L3.filter (fun p => x ∈ p) = {t5, ctx.sOf cx} :=
            (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mpr ⟨ht5L, hxt5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩)))
              (by rw [card_pair hne_s.symm]; exact le_of_eq hd2)).symm
          have hein : e ∈ ({t5, ctx.sOf cx} : Finset (Finset (Fin 13))) := hpair ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hxe⟩
          rcases mem_insert.mp hein with rfl | hesc
          · exact hu_notS5 (ht5S5 hue)
          · have huO := (mem_filter.mp (hDW_sub hu)).2.2
            exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨cx, mem_univ _,
              mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).1).1),
                (mem_singleton.mp hesc) ▸ hue⟩⟩)
      have heq : e = {u, x} := (eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hxe)) (by rw [he2, card_pair hxu.symm])).symm
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hxu.symm⟩, disjoint_left.mpr fun z hz hzS => ?_⟩,
        fun hM5 => hS5_Wr_notM5 x hx (mem_biUnion.mpr ⟨{u, x}, hM5, by simp⟩)⟩
      rcases mem_insert.mp hz with rfl | hzx
      · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2).2 hzS
      · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hx).1).2).2 (mem_singleton.mp hzx ▸ hzS)
    have hDW_Fr_Kr : ∀ u ∈ D1oW, ∀ v ∈ Fr, ({u, v} : Finset (Fin 13)) ∈ ctx.K r.castSucc := by
      intro u hu v hvFr
      have hvu : v ≠ u := fun h => disjoint_left.mp hdisj_D1o_Fr hu (h ▸ hvFr)
      obtain ⟨e, heL, hue, hve⟩ := ctx.hcov u v hvu.symm
      have he2 : e.card = 2 := by
        by_contra hne2
        have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
        have hv0e := ctx.T2_only_star_triples v (mem_filter.mp hvFr).2 e (mem_filter.mpr ⟨heL, he3⟩) hve
        have he_in : e ∈ (ctx.L.filter fun p => 3 ≤ p.card).filter fun p => ctx.v0 ∈ p := mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
        rw [ctx.hStar_eq] at he_in; obtain ⟨c, _, hce⟩ := mem_image.mp he_in
        have huO := (mem_filter.mp (hDW_sub hu)).2.2
        exact (mem_sdiff.mp huO).2 (mem_biUnion.mpr ⟨c, mem_univ _,
          mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).1).1), hce ▸ hue⟩⟩)
      have heq : e = {u, v} := (eq_of_subset_of_card_le (insert_subset hue (singleton_subset_iff.mpr hve)) (by rw [he2, card_pair hvu.symm])).symm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hvu.symm⟩, disjoint_left.mpr fun z hz hzS => ?_⟩
      rcases mem_insert.mp hz with rfl | hzv
      · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2).2 hzS
      · exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hvFr).1).2).2 (mem_singleton.mp hzv ▸ hzS)
    have h4_of_pm : ∀ (M0 : Finset (Finset (Fin 13))), M0 ⊆ ctx.K r.castSucc \ M5 →
        (∀ e₁ ∈ M0, ∀ e₂ ∈ M0, e₁ ≠ e₂ → Disjoint e₁ e₂) → M0.biUnion id = ctx.W r.castSucc →
        (Act1 ∩ ctx.W r.castSucc).card = 4 → 4 ≤ (Act1 ∩ Mr.biUnion id).card := by
      intro M0 hM0E hM0m hM0_eq hA4
      have hmax := hMrmax M0 hM0E hM0m
      rw [hM0_eq] at hmax
      have hWr_eq_A1 : ctx.W r.castSucc ⊆ Act1 := by
        have hEq : Act1 ∩ ctx.W r.castSucc = ctx.W r.castSucc := eq_of_subset_of_card_le inter_subset_right (by rw [hA4, hWr4])
        intro z hz; exact (mem_inter.mp (hEq ▸ hz)).1
      have hpos : ∀ z ∈ ctx.W r.castSucc, 10 ≤ wtr z := fun z hz => by
        dsimp only [wtr]; split_ifs with h1 h2 h3 <;> first | omega | exact absurd (mem_inter.mpr ⟨hWr_eq_A1 hz, hz⟩) h3
      have hsub_W : Mr.biUnion id ⊆ ctx.W r.castSucc := hMr_W
      by_contra hlt
      have hne_W : Mr.biUnion id ≠ ctx.W r.castSucc := fun heq => hlt (by rw [heq, inter_eq_right.mpr (fun z hz => hWr_eq_A1 hz), hWr4])
      have hne_sdiff : (ctx.W r.castSucc \ Mr.biUnion id).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro he; exact hne_W (Subset.antisymm hsub_W (sdiff_eq_empty_iff_subset.mp he))
      obtain ⟨z0, hz0⟩ := hne_sdiff
      have hsp := sum_split_inter (ctx.W r.castSucc) (Mr.biUnion id) wtr
      rw [inter_eq_right.mpr hsub_W] at hsp
      have hge10 : 10 ≤ ∑ z ∈ ctx.W r.castSucc \ Mr.biUnion id, wtr z :=
        (hpos z0 (mem_sdiff.mp hz0).1).trans (single_le_sum (fun _ _ => Nat.zero_le _) hz0)
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨u, hu⟩ ⟨x, hx⟩
      exact h2_of_edge u hu x (mem_inter.mpr ⟨hS5_sub_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩)
        (fun h => disjoint_left.mp hdisj_D1o_S5 hu (h ▸ hx)) (hDW_S5_edge u hu x hx)
    · rintro h2 ⟨v, hvFr⟩
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < D1oW.card)
      by_cases hm1 : ({u1, v} : Finset (Fin 13)) ∉ M5
      · exact h2_of_edge u1 hu1 v (mem_inter.mpr ⟨hFr_sub_A1 hvFr, (mem_inter.mp (mem_filter.mp hvFr).1).2⟩)
          (fun h => disjoint_left.mp hdisj_D1o_Fr hu1 (h ▸ hvFr)) (mem_sdiff.mpr ⟨hDW_Fr_Kr u1 hu1 v hvFr, hm1⟩)
      · push Not at hm1
        have hm2 : ({u2, v} : Finset (Fin 13)) ∉ M5 := fun h2M => by
          have hne : ({u1, v} : Finset (Fin 13)) ≠ {u2, v} := fun heq => by
            have : u1 ∈ ({u2, v} : Finset (Fin 13)) := heq ▸ by simp
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h; exact hu12 h; exact disjoint_left.mp hdisj_D1o_Fr hu1 (h ▸ hvFr)
          exact disjoint_left.mp (hM5m _ hm1 _ h2M hne)
            (mem_insert_of_mem (mem_singleton_self v)) (mem_insert_of_mem (mem_singleton_self v))
        exact h2_of_edge u2 hu2 v (mem_inter.mpr ⟨hFr_sub_A1 hvFr, (mem_inter.mp (mem_filter.mp hvFr).1).2⟩)
          (fun h => disjoint_left.mp hdisj_D1o_Fr hu2 (h ▸ hvFr)) (mem_sdiff.mpr ⟨hDW_Fr_Kr u2 hu2 v hvFr, hm2⟩)
    · rintro hFr2 ⟨x, hx⟩ ⟨u, hu⟩
      obtain ⟨v1, v2, hv12, hFr_eq⟩ := card_eq_two.mp hFr2
      have hv1 : v1 ∈ Fr := hFr_eq ▸ by simp
      have hv2 : v2 ∈ Fr := hFr_eq ▸ by simp
      have hux : u ≠ x := fun h => disjoint_left.mp hdisj_D1o_S5 hu (h ▸ hx)
      have hv1u : v1 ≠ u := fun h => disjoint_left.mp hdisj_D1o_Fr hu (h ▸ hv1)
      have hv2u : v2 ≠ u := fun h => disjoint_left.mp hdisj_D1o_Fr hu (h ▸ hv2)
      have hv1x : v1 ≠ x := fun h => disjoint_left.mp hS5_Wr_disj_Fr hx (h ▸ hv1)
      have hv2x : v2 ≠ x := fun h => disjoint_left.mp hS5_Wr_disj_Fr hx (h ▸ hv2)
      have hWr_eq : ({v1, v2, u, x} : Finset (Fin 13)) = ctx.W r.castSucc :=
        eq_of_subset_of_card_le
          (insert_subset (mem_inter.mp (mem_filter.mp hv1).1).2
            (insert_subset (mem_inter.mp (mem_filter.mp hv2).1).2
              (insert_subset (mem_inter.mp (mem_filter.mp (hDW_sub hu)).1).2
                (singleton_subset_iff.mpr (mem_inter.mp (mem_filter.mp hx).1).2))))
          (by rw [hWr4, card_insert_of_notMem (by simp [hv12, hv1u, hv1x]),
                card_insert_of_notMem (by simp [hv2u, hv2x]), card_pair hux])
      have hA4 : (Act1 ∩ ctx.W r.castSucc).card = 4 := by
        have hsub : ctx.W r.castSucc ⊆ Act1 := by
          rw [← hWr_eq]; exact insert_subset (hFr_sub_A1 hv1) (insert_subset (hFr_sub_A1 hv2)
            (insert_subset (hDW_A1 hu) (singleton_subset_iff.mpr (hS5_sub_A1 hx))))
        rw [inter_eq_right.mpr hsub, hWr4]
      by_cases h2e : 2 ≤ Mr.card
      · have hVM_card : (Mr.biUnion id).card = 2 * Mr.card := by
          rw [card_biUnion (s := Mr) (t := id) (fun e1 h1 e2 h2 hne => hMrm e1 h1 e2 h2 hne)]
          calc ∑ e ∈ Mr, (id e).card = ∑ _e ∈ Mr, 2 := sum_congr rfl fun e he => hKr_2 e (hMrE he)
            _ = 2 * Mr.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hVM_le := card_le_card hMr_W
        have hVM_eq : Mr.biUnion id = ctx.W r.castSucc := eq_of_subset_of_card_le hMr_W (by omega)
        rw [hVM_eq, hA4]
      · -- Mr.card ≤ 1, yet Fr = {v1, v2} ⊆ Mr.biUnion id, so Mr = {{v1, v2}}, and {u, x} is disjoint!
        obtain ⟨e1, he1M, hv1e1'⟩ := mem_biUnion.mp (hMr_Fr hv1)
        obtain ⟨e2, he2M, hv2e2'⟩ := mem_biUnion.mp (hMr_Fr hv2)
        have hv1e1 : v1 ∈ e1 := hv1e1'
        have hv2e2 : v2 ∈ e2 := hv2e2'
        have he12 : e1 = e2 := by
          by_contra hne
          have hsub : ({e1, e2} : Finset (Finset (Fin 13))) ⊆ Mr := insert_subset he1M (singleton_subset_iff.mpr he2M)
          have := card_le_card hsub; rw [card_pair hne] at this; omega
        have he1_eq : e1 = {v1, v2} := (eq_of_subset_of_card_le
          (insert_subset hv1e1 (singleton_subset_iff.mpr (he12 ▸ hv2e2))) (by rw [card_pair hv12, hKr_2 e1 (hMrE he1M)])).symm
        have hdj : Disjoint ({v1, v2} : Finset (Fin 13)) {u, x} := disjoint_left.mpr fun z h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hv1u rfl
          · exact hv1x rfl
          · exact hv2u rfl
          · exact hv2x rfl
        exact h4_of_pm {{v1, v2}, {u, x}}
          (insert_subset (he1_eq ▸ hMrE he1M) (singleton_subset_iff.mpr (hDW_S5_edge u hu x hx)))
          (fun a ha b hb hne => by
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne
            · exact hdj
            · exact hdj.symm
            · exact absurd rfl hne)
          (by rw [biUnion_insert, singleton_biUnion, id_eq, id_eq, ← hWr_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
          hA4
    · intro hFr2 hDW2
      obtain ⟨v1, v2, hv12, hFr_eq⟩ := card_eq_two.mp hFr2
      obtain ⟨u1, u2, hu12, hDW_eq⟩ := card_eq_two.mp hDW2
      have hv1 : v1 ∈ Fr := hFr_eq ▸ by simp
      have hv2 : v2 ∈ Fr := hFr_eq ▸ by simp
      have hu1 : u1 ∈ D1oW := hDW_eq ▸ by simp
      have hu2 : u2 ∈ D1oW := hDW_eq ▸ by simp
      have hv1u1 : v1 ≠ u1 := fun h => disjoint_left.mp hdisj_D1o_Fr hu1 (h ▸ hv1)
      have hv1u2 : v1 ≠ u2 := fun h => disjoint_left.mp hdisj_D1o_Fr hu2 (h ▸ hv1)
      have hv2u1 : v2 ≠ u1 := fun h => disjoint_left.mp hdisj_D1o_Fr hu1 (h ▸ hv2)
      have hv2u2 : v2 ≠ u2 := fun h => disjoint_left.mp hdisj_D1o_Fr hu2 (h ▸ hv2)
      have hWr_eq : ({v1, v2, u1, u2} : Finset (Fin 13)) = ctx.W r.castSucc :=
        eq_of_subset_of_card_le
          (insert_subset (mem_inter.mp (mem_filter.mp hv1).1).2
            (insert_subset (mem_inter.mp (mem_filter.mp hv2).1).2
              (insert_subset (mem_inter.mp (mem_filter.mp (hDW_sub hu1)).1).2
                (singleton_subset_iff.mpr (mem_inter.mp (mem_filter.mp (hDW_sub hu2)).1).2))))
          (by rw [hWr4, card_insert_of_notMem (by simp [hv12, hv1u1, hv1u2]),
                card_insert_of_notMem (by simp [hv2u1, hv2u2]), card_pair hu12])
      have hA4 : (Act1 ∩ ctx.W r.castSucc).card = 4 := by
        have hsub : ctx.W r.castSucc ⊆ Act1 := by
          rw [← hWr_eq]; exact insert_subset (hFr_sub_A1 hv1) (insert_subset (hFr_sub_A1 hv2)
            (insert_subset (hDW_A1 hu1) (singleton_subset_iff.mpr (hDW_A1 hu2))))
        rw [inter_eq_right.mpr hsub, hWr4]
      have hmk : ∀ (p1 p2 : Fin 13), ({p1, v1} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 →
          ({p2, v2} : Finset (Fin 13)) ∈ ctx.K r.castSucc \ M5 → ({p1, p2} : Finset (Fin 13)) = {u1, u2} →
          p1 ≠ p2 → p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 →
          4 ≤ (Act1 ∩ Mr.biUnion id).card := by
        intro p1 p2 he1 he2 hp_eq hp12 hp1v1 hp1v2 hp2v1 hp2v2
        have hdj : Disjoint ({p1, v1} : Finset (Fin 13)) {p2, v2} := disjoint_left.mpr fun z h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hp12 rfl
          · exact hp1v2 rfl
          · exact hp2v1.symm rfl
          · exact hv12 rfl
        exact h4_of_pm {{p1, v1}, {p2, v2}}
          (insert_subset he1 (singleton_subset_iff.mpr he2))
          (fun a ha b hb hne => by
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne
            · exact hdj
            · exact hdj.symm
            · exact absurd rfl hne)
          (by rw [biUnion_insert, singleton_biUnion, id_eq, id_eq, ← hWr_eq]
              have h1 : ({p1, v1} : Finset (Fin 13)) ∪ {p2, v2} = {v1, v2} ∪ {p1, p2} := by
                ext z; simp only [mem_union, mem_insert, mem_singleton]
                exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                       fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp⟩
              rw [h1, hp_eq]; ext z; simp only [mem_union, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
          hA4
      -- K_{2,2} \ M5 always has a perfect matching ({{u1,v1},{u2,v2}} or {{u1,v2},{u2,v1}})
      by_cases h1 : ({u1, v1} : Finset (Fin 13)) ∉ M5 ∧ ({u2, v2} : Finset (Fin 13)) ∉ M5
      · exact hmk u1 u2 (mem_sdiff.mpr ⟨hDW_Fr_Kr u1 hu1 v1 hv1, h1.1⟩)
          (mem_sdiff.mpr ⟨hDW_Fr_Kr u2 hu2 v2 hv2, h1.2⟩) rfl hu12 hv1u1.symm hv2u1.symm hv1u2.symm hv2u2.symm
      · have h1' : ({u1, v1} : Finset (Fin 13)) ∈ M5 ∨ ({u2, v2} : Finset (Fin 13)) ∈ M5 := by
          by_cases ha : ({u1, v1} : Finset (Fin 13)) ∈ M5; exact Or.inl ha
          right; by_contra hb; exact h1 ⟨ha, hb⟩
        have h2a : ({u2, v1} : Finset (Fin 13)) ∉ M5 := fun hM => by
          rcases h1' with hm | hm
          · have hne : ({u2, v1} : Finset (Fin 13)) ≠ {u1, v1} := fun heq => by
              have : u2 ∈ ({u1, v1} : Finset (Fin 13)) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu12 h.symm; exact hv1u2 h.symm
            exact disjoint_left.mp (hM5m _ hM _ hm hne) (mem_insert_of_mem (mem_singleton_self v1)) (mem_insert_of_mem (mem_singleton_self v1))
          · have hne : ({u2, v1} : Finset (Fin 13)) ≠ {u2, v2} := fun heq => by
              have : v1 ∈ ({u2, v2} : Finset (Fin 13)) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hv1u2 h; exact hv12 h
            exact disjoint_left.mp (hM5m _ hM _ hm hne) (mem_insert_self u2 _) (mem_insert_self u2 _)
        have h2b : ({u1, v2} : Finset (Fin 13)) ∉ M5 := fun hM => by
          rcases h1' with hm | hm
          · have hne : ({u1, v2} : Finset (Fin 13)) ≠ {u1, v1} := fun heq => by
              have : v2 ∈ ({u1, v1} : Finset (Fin 13)) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hv2u1 h; exact hv12 h.symm
            exact disjoint_left.mp (hM5m _ hM _ hm hne) (mem_insert_self u1 _) (mem_insert_self u1 _)
          · have hne : ({u1, v2} : Finset (Fin 13)) ≠ {u2, v2} := fun heq => by
              have : u1 ∈ ({u2, v2} : Finset (Fin 13)) := heq ▸ by simp
              simp only [mem_insert, mem_singleton] at this; rcases this with h | h; exact hu12 h; exact hv2u1 h.symm
            exact disjoint_left.mp (hM5m _ hM _ hm hne) (mem_insert_of_mem (mem_singleton_self v2)) (mem_insert_of_mem (mem_singleton_self v2))
        exact hmk u2 u1 (mem_sdiff.mpr ⟨hDW_Fr_Kr u2 hu2 v1 hv1, h2a⟩)
          (mem_sdiff.mpr ⟨hDW_Fr_Kr u1 hu1 v2 hv2, h2b⟩) (pair_comm u2 u1) hu12.symm hv1u2.symm hv2u2.symm hv1u1.symm hv2u1.symm
  exact ⟨Mr, hMrE, hMrm, hMr_Fr, hMr_D1o_1, hMr_D1o_hit, hMr_Fr_S5_2, hMr_D0_S5, hMr_Fr_D1o, hMr_S5_4, hMr_S5_2, hMr_fr3_4, hMr_fr2_s2, hMr_d1o_wr⟩

set_option maxHeartbeats 400000 in
/-- Pure arithmetic closure for `sum_rem2 ≤ 13` when `raw ≤ 18`. -/
private lemma T2_raw18_arith (d0 d1o d2o d1v d2v s5_d1o s5_d2o s5_d2v wr_d1v wr_s5_d2v
    act raw tight hits5 miss5 in_w5 d01_w5 fr s5_wr hitsr sum_rem2 : ℕ)
    (hraw18 : raw ≤ 18)
    (hact : act = d0 + d1o + d2o + d1v + d2v)
    (hraw : raw = 6 * d0 + 4 * (d1o + d1v) + 2 * (d2o + d2v))
    (hoa : d0 + d1o + d2o ≤ 2) (_hd01 : d0 + d1o + d1v ≤ 4)
    (hs5_le : s5_d1o ≤ d1o) (hs5_2o : s5_d2o ≤ d2o) (_hs5_2v : s5_d2v ≤ d2v)
    (hs5_6 : s5_d1o + s5_d2o + s5_d2v ≤ 6)
    (hw5_sp : in_w5 + (s5_d1o + s5_d2o + s5_d2v) = act) (_hw5_6 : in_w5 ≤ 6)
    (hd01w : d01_w5 + s5_d1o = d0 + d1v + d1o)
    (_hwr1 : wr_d1v ≤ d1v) (_hwr2 : wr_s5_d2v ≤ s5_d2v)
    (hsr2 : d1v + s5_d2v ≤ wr_d1v + wr_s5_d2v + 2)
    (hfr : fr = d0 + wr_d1v) (hs5wr : s5_wr = s5_d1o + wr_s5_d2v) (_hwr4 : fr + s5_wr ≤ 4)
    (ht : tight = min 2 act)
    (hh5_eq : hits5 + miss5 = in_w5) (hh5_d01 : d01_w5 ≤ hits5)
    (hh5_le2 : in_w5 ≤ 2 → hits5 = in_w5)
    (hh5_m : miss5 ≤ 1 ∨ (miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4))
    (hhr_fr : fr ≤ hitsr)
    (hhr_d1o : 1 ≤ s5_d1o → 1 ≤ hitsr)
    (hhr_f1s2 : 1 ≤ fr → 2 ≤ s5_wr → 2 ≤ hitsr)
    (hhr_d0s1 : 1 ≤ d0 → 1 ≤ s5_wr → 2 ≤ hitsr)
    (hhr_fd1o : 1 ≤ fr → 1 ≤ s5_d1o → 2 ≤ hitsr)
    (hhr_s4 : 4 ≤ s5_wr → 2 ≤ hitsr)
    (hhr_f0s2 : fr = 0 → 2 ≤ s5_wr → 1 ≤ hitsr)
    (hsum : sum_rem2 + tight + hits5 + hitsr = raw)
    (h4act : 4 * act + raw ≤ 52) :
    sum_rem2 ≤ 13 ∧ (miss5 = 2 → sum_rem2 ≤ 11) ∧ (5 + d01_w5 ≤ in_w5 → 1 ≤ d0 + d1o + d1v → sum_rem2 ≤ 12) := by
  have hraw_eq : raw = 2 * in_w5 + 2 * (d1o + s5_d2o) + 2 * (d1v + s5_d2v + s5_d1o) + 4 * d0 := by
    linarith only [hact, hraw, hw5_sp]
  have hact_le8 : act ≤ 8 := by linarith only [hact, hraw, h4act]
  have hwr_le : d1v + s5_d2v + d0 + s5_d1o ≤ fr + s5_wr + 2 := by linarith only [hsr2, hfr, hs5wr]
  have hdo_le2 : d0 + d1o + s5_d2o ≤ 2 := by linarith only [hoa, hs5_2o]
  have h5_lb : (miss5 = 0 ∧ hits5 = in_w5) ∨ (miss5 = 1 ∧ 3 ≤ in_w5 ∧ hits5 + 1 = in_w5) ∨
      (miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4) := by
    rcases hh5_m with hm1 | hm2
    · by_cases hw2 : in_w5 ≤ 2
      · have h1 := hh5_le2 hw2; left; exact ⟨by linarith only [hh5_eq, h1], h1⟩
      · have hw3 : 3 ≤ in_w5 := Nat.lt_of_not_ge hw2
        by_cases hm0 : miss5 = 0
        · left; exact ⟨hm0, by linarith only [hh5_eq, hm0]⟩
        · have hm1' : miss5 = 1 := le_antisymm hm1 (Nat.pos_of_ne_zero hm0)
          right; left; exact ⟨hm1', hw3, by linarith only [hh5_eq, hm1']⟩
    · right; right; exact hm2
  have hr_lb : (fr = 0 ∧ s5_d1o = 0 ∧ s5_wr ≤ 1) ∨
      (fr = 0 ∧ 1 ≤ hitsr ∧ s5_wr ≤ 3) ∨
      (fr = 1 ∧ d0 = 0 ∧ s5_d1o = 0 ∧ s5_wr ≤ 1 ∧ 1 ≤ hitsr) ∨
      (fr = 1 ∧ d0 = 1 ∧ s5_wr = 0 ∧ 1 ≤ hitsr) ∨
      (2 ≤ hitsr) := by
    by_cases hfr0 : fr = 0
    · by_cases hs4 : 4 ≤ s5_wr
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hhr_s4 hs4))))
      · by_cases hs2 : 2 ≤ s5_wr
        · exact Or.inr (Or.inl ⟨hfr0, hhr_f0s2 hfr0 hs2, Nat.le_of_lt_succ (Nat.lt_of_not_ge hs4)⟩)
        · by_cases hd1 : 1 ≤ s5_d1o
          · exact Or.inr (Or.inl ⟨hfr0, hhr_d1o hd1, le_trans (Nat.le_of_lt_succ (Nat.lt_of_not_ge hs2)) (by decide)⟩)
          · exact Or.inl ⟨hfr0, Nat.eq_zero_of_not_pos hd1, Nat.le_of_lt_succ (Nat.lt_of_not_ge hs2)⟩
    · by_cases hfr2 : 2 ≤ fr
      · exact Or.inr (Or.inr (Or.inr (Or.inr (le_trans hfr2 hhr_fr))))
      · have hfr1 : fr = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hfr2)) (Nat.pos_of_ne_zero hfr0)
        by_cases hs2 : 2 ≤ s5_wr
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hhr_f1s2 (hfr1 ▸ le_rfl) hs2))))
        · by_cases hd1 : 1 ≤ s5_d1o
          · exact Or.inr (Or.inr (Or.inr (Or.inr (hhr_fd1o (hfr1 ▸ le_rfl) hd1))))
          · by_cases hd0s : 1 ≤ d0 ∧ 1 ≤ s5_wr
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hhr_d0s1 hd0s.1 hd0s.2))))
            · by_cases hd0_0 : d0 = 0
              · exact Or.inr (Or.inr (Or.inl ⟨hfr1, hd0_0, Nat.eq_zero_of_not_pos hd1, Nat.le_of_lt_succ (Nat.lt_of_not_ge hs2), hfr1 ▸ hhr_fr⟩))
              · have hd0_1 : 1 ≤ d0 := Nat.pos_of_ne_zero hd0_0
                have hs0 : s5_wr = 0 := Nat.eq_zero_of_not_pos fun h => hd0s ⟨hd0_1, h⟩
                have hd0_le : d0 ≤ 1 := by rw [hfr] at hfr1; exact le_trans (Nat.le_add_right _ _) (le_of_eq hfr1)
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfr1, le_antisymm hd0_le hd0_1, hs0, hfr1 ▸ hhr_fr⟩)))
  have hsum_miss2 : miss5 = 2 → sum_rem2 ≤ 11 := fun hm2 => by
    have ⟨_, hw6, hd01_0, hh4⟩ : miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4 := by
      rcases h5_lb with ⟨h0, _⟩ | ⟨h1, _, _⟩ | h2
      · exfalso; linarith only [hm2, h0]
      · exfalso; linarith only [hm2, h1]
      · exact h2
    have ht2 : tight = 2 := by rw [ht]; exact min_eq_left (by linarith only [hw5_sp, hw6])
    have hraw2 : raw = 2 * act + 2 * s5_d1o := by linarith only [hact, hraw, hd01w, hd01_0, hs5_le]
    by_cases hs1 : 1 ≤ s5_d1o
    · have hh := hhr_d1o hs1; linarith only [hsum, hraw18, ht2, hh4, hh]
    · have hs0 : s5_d1o = 0 := Nat.eq_zero_of_not_pos hs1
      linarith only [hsum, hraw2, hact_le8, hs0, ht2, hh4]
  refine ⟨?_, hsum_miss2, ?_⟩
  · by_cases hact2 : 2 ≤ act
    · have ht2 : tight = 2 := by rw [ht]; exact min_eq_left hact2
      by_cases h3 : 3 ≤ hits5 + hitsr
      · linarith only [hsum, hraw18, ht2, h3]
      have hle2 : hits5 + hitsr ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h3)
      by_cases hr0 : hitsr = 0
      · have ⟨hfr0, hs1o, hs_w1⟩ : fr = 0 ∧ s5_d1o = 0 ∧ s5_wr ≤ 1 := by
          rcases hr_lb with h | ⟨_, h1, _⟩ | ⟨_, _, _, _, h1⟩ | ⟨_, _, _, h1⟩ | h2
          · exact h
          · exfalso; linarith only [hr0, h1]
          · exfalso; linarith only [hr0, h1]
          · exfalso; linarith only [hr0, h1]
          · exfalso; linarith only [hr0, h2]
        have hd0_0 : d0 = 0 := by linarith only [hfr, hfr0]
        rcases h5_lb with ⟨_, hh5⟩ | ⟨_, hw3, hh5⟩ | ⟨_, _, _, hh4⟩
        · linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr0, hfr0, hs1o, hs_w1, hd0_0, hh5, hle2]
        · linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr0, hfr0, hs1o, hs_w1, hd0_0, hw3, hh5, hle2]
        · linarith only [hle2, hh4]
      · by_cases hr1 : hitsr = 1
        · have hin1 : in_w5 ≤ 1 := by
            rcases h5_lb with ⟨_, hh5⟩ | ⟨_, hw3, hh5⟩ | ⟨_, _, _, hh4⟩
            · linarith only [hle2, hr1, hh5]
            · linarith only [hle2, hr1, hh5, hw3]
            · linarith only [hle2, hh4]
          rcases hr_lb with ⟨hfr0, hs1o, hs_w1⟩ | ⟨hfr0, _, hs_w3⟩ | ⟨hfr1, hd0, hs1o, hs_w1, _⟩ | ⟨hfr1, hd0, hs_w0, _⟩ | h2
          · have hd0_0 : d0 = 0 := by linarith only [hfr, hfr0]
            linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr1, hfr0, hs1o, hs_w1, hd0_0, hin1]
          · have hd0_0 : d0 = 0 := by linarith only [hfr, hfr0]
            linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr1, hfr0, hs_w3, hd0_0, hin1]
          · linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr1, hfr1, hd0, hs1o, hs_w1, hin1]
          · linarith only [hsum, hraw_eq, hwr_le, hdo_le2, ht2, hr1, hfr1, hd0, hs_w0, hin1, hd01w, hh5_d01, hs5wr, hle2]
          · exfalso; linarith only [hr1, h2]
        · have hr2_ge : 2 ≤ hitsr := by
            have hpos : 1 ≤ hitsr := Nat.pos_of_ne_zero hr0
            exact lt_of_le_of_ne hpos (Ne.symm hr1)
          have hr2 : hitsr = 2 ∧ hits5 = 0 := ⟨by linarith only [hr2_ge, hle2], by linarith only [hr2_ge, hle2]⟩
          have hin0 : in_w5 = 0 := by
            rcases h5_lb with ⟨_, hh5⟩ | ⟨_, hw3, hh5⟩ | ⟨_, _, _, hh4⟩
            · linarith only [hr2.2, hh5]
            · linarith only [hr2.2, hh5, hw3]
            · linarith only [hr2.2, hh4]
          have hd01_0 : d01_w5 = 0 := by linarith only [hh5_d01, hr2.2]
          linarith only [hsum, hraw_eq, hw5_sp, hs5_6, hd01w, hd01_0, hs5_le, hoa, ht2, hr2.1, hr2.2, hin0]
    · have ht1 : tight = act := by rw [ht]; exact min_eq_right (le_of_not_ge hact2)
      have hle1 : act ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hact2)
      linarith only [hsum, hact, hraw, hle1, ht1]
  · intro h5d _
    have ht2 : tight = 2 := by rw [ht]; exact min_eq_left (by linarith only [hw5_sp, h5d])
    rcases h5_lb with ⟨_, hh5⟩ | ⟨_, _, hh5⟩ | ⟨hm2, _, _, _⟩
    · linarith only [hsum, hraw18, ht2, hh5, h5d]
    · linarith only [hsum, hraw18, ht2, hh5, h5d]
    · exact (hsum_miss2 hm2).trans (by decide)

/-- Blazing-fast unconditional arithmetic proof of `|B23 ∪ T0| ≤ 4` (`raw ≤ 18`, 0.1s). -/
private lemma T2_b23_le4_arith (d0 d1o d2o d1v d2v s5_d1o s5_d2o s5_d2v wr_d1v wr_s5_d2v d1o_wr
    act raw tight hits5 miss5 in_w5 d01_w5 fr s5_wr hitsr b23 : ℕ)
    (hraw18 : raw ≤ 18)
    (hact : act = d0 + d1o + d2o + d1v + d2v)
    (hraw : raw = 6 * d0 + 4 * (d1o + d1v) + 2 * (d2o + d2v))
    (hoa : d0 + d1o + d2o ≤ 2) (hd01 : d0 + d1o + d1v ≤ 4)
    (hs5_le : s5_d1o ≤ d1o) (hs5_2o : s5_d2o ≤ d2o) (hs5_2v : s5_d2v ≤ d2v)
    (hw5_sp : in_w5 + (s5_d1o + s5_d2o + s5_d2v) = act) (hw5_6 : in_w5 ≤ 6)
    (hd01w : d01_w5 + s5_d1o = d0 + d1v + d1o)
    (hwr1 : wr_d1v ≤ d1v) (hwr2 : wr_s5_d2v ≤ s5_d2v) (hd1ow : d1o_wr + s5_d1o ≤ d1o)
    (hfr : fr = d0 + wr_d1v) (hs5wr : s5_wr = s5_d1o + wr_s5_d2v) (hwr4 : fr + s5_wr + d1o_wr ≤ 4)
    (ht : tight = min 2 act)
    (hh5_m : miss5 ≤ 1 ∨ (miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4))
    (hhr_fr : fr ≤ hitsr)
    (hhr_f1s2 : 1 ≤ fr → 2 ≤ s5_wr → 2 ≤ hitsr)
    (hhr_f0s2 : fr = 0 → 2 ≤ s5_wr → 1 ≤ hitsr)
    (hhr_f3 : fr = 3 → fr + s5_wr + d1o_wr = 4 → 4 ≤ hitsr)
    (hhr_f2s2 : fr = 2 → s5_wr = 2 → 4 ≤ hitsr)
    (hhr_f2sd : fr = 2 → 1 ≤ s5_wr → 1 ≤ d1o_wr → 4 ≤ hitsr)
    (hhr_f2d2 : fr = 2 → d1o_wr = 2 → 4 ≤ hitsr)
    (hhr_dw_s5 : 1 ≤ d1o_wr → 1 ≤ s5_wr → 2 ≤ hitsr)
    (h4act : 4 * act + raw ≤ 52)
    (hb1 : b23 + hitsr ≤ wr_d1v + 4 + miss5)
    (hb2 : b23 ≤ wr_d1v + d1o_wr + wr_s5_d2v + miss5)
    (hb3 : b23 + tight ≤ act + d1o_wr) : b23 ≤ 4 := by
  by_cases hact2 : act ≤ 1
  · have : d1o_wr ≤ act := by
      have : d1o_wr ≤ d1o := Nat.le_trans (Nat.le_add_right _ _) hd1ow
      have : d1o ≤ act := by rw [hact]; omega
      omega
    have : b23 ≤ act + d1o_wr := Nat.le_trans (Nat.le_add_right _ _) hb3
    omega
  have ht2 : tight = 2 := by rw [ht]; exact min_eq_left (by omega)
  clear ht hact2
  rcases hh5_m with hm1 | ⟨hm2, hw6, hd01_0, _⟩
  · by_cases hm0 : miss5 = 0
    · have : wr_d1v + d1o_wr + wr_s5_d2v ≤ 4 := by
        have h1 : wr_d1v ≤ fr := by rw [hfr]; exact Nat.le_add_left _ _
        have h2 : wr_s5_d2v ≤ s5_wr := by rw [hs5wr]; exact Nat.le_add_left _ _
        omega
      omega
    have hm1_eq : miss5 = 1 := by omega
    by_cases hsum3 : wr_d1v + d1o_wr + wr_s5_d2v ≤ 3
    · omega
    have h1 : wr_d1v ≤ fr := by rw [hfr]; exact Nat.le_add_left _ _
    have h2 : wr_s5_d2v ≤ s5_wr := by rw [hs5wr]; exact Nat.le_add_left _ _
    have hsum4 : fr + s5_wr + d1o_wr = 4 := by omega
    have hwr_eq1 : wr_d1v = fr := by omega
    have hwr_eq2 : wr_s5_d2v = s5_wr := by omega
    have hfr_le4 : fr ≤ 4 := by omega
    interval_cases fr
    · have hdo2 : d1o_wr ≤ 2 := by
        have : d1o_wr ≤ d1o := Nat.le_trans (Nat.le_add_right _ _) hd1ow; omega
      have hs2 : 2 ≤ s5_wr := by omega
      have hh := hhr_f0s2 rfl hs2
      omega
    · by_cases hs2 : 2 ≤ s5_wr
      · have hh := hhr_f1s2 (by omega) hs2; omega
      · have hh := hhr_dw_s5 (by omega) (by omega); omega
    · by_cases hs2 : s5_wr = 2
      · have hh := hhr_f2s2 rfl hs2; omega
      · by_cases hs1 : 1 ≤ s5_wr
        · have hh := hhr_f2sd rfl hs1 (by omega); omega
        · have hh := hhr_f2d2 rfl (by omega); omega
    · have hh := hhr_f3 rfl hsum4; omega
    · have hact5 : act ≤ 5 := by
        have : 4 ≤ d1v := by omega
        have : d0 = 0 ∧ d1o = 0 ∧ d1v = 4 := by omega
        have : d2o + d2v ≤ 1 := by omega
        omega
      omega
  · have hact8 : act ≤ 8 := by
      have hraw2 : 2 * act ≤ raw := by rw [hact, hraw]; omega
      omega
    have hs5_d2v_le2 : s5_d2v ≤ 2 := by omega
    have hd0_0 : d0 = 0 := by omega
    have hd1v_0 : d1v = 0 := by omega
    have hd1ow_0 : d1o_wr = 0 := by omega
    have hwr1_0 : wr_d1v = 0 := by omega
    omega

set_option maxHeartbeats 1600000 in
/-- Unified Phase 1 of Type 2 (`M_5` + `M_r` with `tight2.card = min 2 Act.card`):
    handles BOTH `raw ≤ 18` AND `raw = 20` (where `convexity_d01_and_need_bound` gives
    `Act.card = 4`, `d0 = 2`, `d1 = 2`, `d2 = 0`, so `sum_rem2 ≤ 12` and `T0_init = ∅`)! -/
private lemma T2_run_M5_Mr (ctx : Star5K6Ctx)
    (r c0 c1 c2 c3 : Fin 5)
    (hpart : ({r, c0, c1, c2, c3} : Finset (Fin 5)) = univ)
    (hSr : (ctx.S r.castSucc).card = 9)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6)
    (hSc2 : (ctx.S c2.castSucc).card = 6) (hSc3 : (ctx.S c3.castSucc).card = 6)
    (hS5 : (ctx.S 5).card = 6)
    (tight2 : Finset (Fin 13)) (ht2_sub : tight2 ⊆ ctx.Act) (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (ht2_card : tight2.card = min 2 ctx.Act.card) :
    let need0 : Fin 13 → ℕ := fun v => 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0)
    let av_small : Fin 13 → ℕ := fun v =>
      (if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
      (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3.castSucc then 1 else 0)
    ∃ M5 ⊆ ctx.K 5, ∃ Mr ⊆ ctx.K r.castSucc \ M5,
      (∀ e₁ ∈ M5, ∀ e₂ ∈ M5, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ e₁ ∈ Mr, ∀ e₂ ∈ Mr, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      let rem2 : Fin 13 → ℕ := fun v => need0 v - (if v ∈ M5.biUnion id then 1 else 0) - (if v ∈ Mr.biUnion id then 1 else 0)
      (∀ v ∈ ctx.Act, rem2 v ≤ 3) ∧
      (∀ v ∈ ctx.Act, 2 ≤ av_small v) ∧
      (∀ v ∈ ctx.Act, rem2 v ≤ av_small v) ∧
      (∀ v ∈ ctx.Act, rem2 v = 3 → av_small v = 4) ∧
      (∑ v ∈ ctx.Act, rem2 v ≤ 13) ∧
      ((ctx.Act.filter fun v => rem2 v = 3).card ≤ 3 ∨ ctx.Act.card = 4) ∧
      ((ctx.Act.filter fun v => 1 ≤ rem2 v ∧ rem2 v = av_small v).card ≤ 2) ∧
      ((ctx.Act.filter fun v => 1 ≤ rem2 v ∧ rem2 v = av_small v).card = 2 →
        ∑ v ∈ ctx.Act, rem2 v ≤ 11 ∧ 6 ≤ ctx.Act.card ∧ (ctx.Act.filter fun v => rem2 v = 3).card ≤ 1 ∧
        ((ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3).card ≤ 3 ∨ ∑ v ∈ ctx.Act, rem2 v ≤ 9) ∧
        (ctx.Act.filter fun v => 1 ≤ rem2 v).card + (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card ≤ 8) ∧
      ((ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3).card ≤ 4) ∧
      ((ctx.Act.filter fun v => av_small v = 2).card ≤ 4) ∧
      ((ctx.Act.filter fun v => av_small v = 2).card +
        (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card +
        (ctx.Act.filter fun v => 1 ≤ rem2 v ∧ rem2 v = av_small v).card ≤
        4 + (if ∑ v ∈ ctx.Act, rem2 v ≤ 11 then 2 else 1)) ∧
      ((ctx.Act.filter fun v => 1 ≤ rem2 v ∧ rem2 v = av_small v).card +
        ((ctx.Act.filter fun v => 1 ≤ rem2 v ∧ av_small v = 2) ∩ tight2).card ≤
        if ∑ v ∈ ctx.Act, rem2 v ≤ 11 then 2 else 1) ∧
      (∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), (ctx.Act ∩ ctx.S c.castSucc).card ≤ 5) ∧
      (∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), (ctx.Act \ ctx.S c.castSucc).card ≤ 7) ∧
      (∀ x ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), ∀ y ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), x ≠ y →
        ((ctx.Act \ tight2) ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 2 ∧
        (ctx.Act ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 3) := by
  intro need0 av_small
  have h5_last : (5 : Fin 6) = Fin.last 5 := rfl
  have hr_ne5 : r.castSucc ≠ (5 : Fin 6) := h5_last ▸ Fin.castSucc_ne_last r
  have ⟨hSsum, ⟨a, b, haL, hbL, _, hab_disj, hS5_eq, hv0_na, hv0_nb, ha3, hb3⟩, hW5_7, hv0_W5⟩ :=
    ctx.T2_extract_ab r c0 c1 c2 c3 hpart hSr hSc0 hSc1 hSc2 hSc3 hS5
  have ⟨_, hSdeg⟩ := ctx.S_eq_biUnion_color_class hSsum
  have hconv := convexity_d01_and_need_bound ctx.L3 ctx.hcard3 ctx.hlin3 ctx.hL13 ctx.v0 ctx.sOf
    ctx.hsOf_mem ctx.hsOf_v0 ctx.hsOf_inj ctx.hStar_eq ctx.hd5
  have h5_card : ({r, c0, c1, c2, c3} : Finset (Fin 5)).card = 5 := by rw [hpart, card_univ, Fintype.card_fin]
  have h_dist : r ∉ ({c0, c1, c2, c3} : Finset (Fin 5)) ∧ c0 ∉ ({c1, c2, c3} : Finset (Fin 5)) ∧
      c1 ∉ ({c2, c3} : Finset (Fin 5)) ∧ c2 ≠ c3 := by
    have hle4 : ({c0, c1, c2, c3} : Finset (Fin 5)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)
    have hr_not : r ∉ ({c0, c1, c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h5_card; omega
    have h4 : ({c0, c1, c2, c3} : Finset (Fin 5)).card = 4 := by rw [card_insert_of_notMem hr_not] at h5_card; omega
    have hle3 : ({c1, c2, c3} : Finset (Fin 5)).card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
    have hc0_not : c0 ∉ ({c1, c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h4; omega
    have h3 : ({c1, c2, c3} : Finset (Fin 5)).card = 3 := by rw [card_insert_of_notMem hc0_not] at h4; omega
    have hc1_not : c1 ∉ ({c2, c3} : Finset (Fin 5)) := fun h => by rw [insert_eq_of_mem h] at h3; have := card_le_two (a := c2) (b := c3); omega
    have h2 : ({c2, c3} : Finset (Fin 5)).card = 2 := by rw [card_insert_of_notMem hc1_not] at h3; omega
    exact ⟨hr_not, hc0_not, hc1_not, fun h => by subst h; simp at h2⟩
  have hSc_all : ∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), (ctx.S c.castSucc).card = 6 := fun c hc => by
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl; exact hSc0; exact hSc1; exact hSc2; exact hSc3
  -- Build M5 and Mr
  obtain ⟨M5, hM5K, hM5m, hM5_D01, hM5_le2, hM5_miss⟩ := ctx.T2_build_M5 hS5
  let rem1 : Fin 13 → ℕ := fun v => need0 v - (if v ∈ M5.biUnion id then 1 else 0)
  let Act1 := ctx.Act.filter fun v => 1 ≤ rem1 v
  have hK5_W : ∀ e ∈ ctx.K 5, e ⊆ ctx.W 5 := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp he).2 hxe hS⟩
  have hFr_sub_A1 : ((ctx.Act ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar)) ⊆ Act1 := by
    intro v hv; have hvA := (mem_inter.mp (mem_filter.mp hv).1).1
    refine mem_filter.mpr ⟨hvA, ?_⟩
    dsimp only [rem1, need0]; rcases (mem_filter.mp hv).2 with h0 | ⟨h1, _⟩
    · rw [h0]; split_ifs <;> omega
    · rw [h1]; split_ifs <;> omega
  have hS5_sub_A1 : ((ctx.Act ∩ ctx.S 5) ∩ ctx.W r.castSucc).filter
      (fun v => (ctx.d3 v = 1 ∧ v ∈ ctx.Out) ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ⊆ Act1 := by
    intro v hv
    have hvA := (mem_inter.mp (mem_inter.mp (mem_filter.mp hv).1).1).1
    have hvS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hv).1).1).2
    have hvnM5 : v ∉ M5.biUnion id := fun hm => by
      obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm; exact (mem_sdiff.mp (hK5_W e (hM5K he) hve)).2 hvS5
    refine mem_filter.mpr ⟨hvA, ?_⟩
    have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    dsimp only [rem1, need0]; rw [if_neg hvnM5]; split_ifs <;> omega
  obtain ⟨Mr, hMrE, hMrm, hMr_Fr, hMr_D1o_1, hMr_D1o_hit, hMr_Fr_S5_2, hMr_D0_S5, hMr_Fr_D1o, hMr_S5_4, hMr_S5_2, hMr_fr3_4, hMr_fr2_s2, hMr_d1o_wr⟩ :=
    ctx.T2_build_Mr r hSr hSdeg a b haL hbL hab_disj hS5_eq hv0_na hv0_nb ha3 hb3 M5 hM5K hM5m Act1 hFr_sub_A1 hS5_sub_A1
  let rem2 : Fin 13 → ℕ := fun v => need0 v - (if v ∈ M5.biUnion id then 1 else 0) - (if v ∈ Mr.biUnion id then 1 else 0)
  let raw : ℕ := ∑ v ∈ ctx.Act, (6 - 2 * ctx.d3 v)
  -- Availability identity
  have hav_tot : ∀ v ∈ ctx.Act,
      (if v ∈ ctx.W r.castSucc then 1 else 0) + (if v ∈ ctx.W 5 then 1 else 0) + av_small v = 6 - ctx.d3 v := fun v hvA => by
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
    have hW_card : (univ.filter fun c : Fin 6 => v ∈ ctx.W c).card = 6 - ctx.d3 v := by
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ ctx.S c)
      have hWeq : (univ.filter fun c : Fin 6 => v ∈ ctx.W c) = univ.filter fun c : Fin 6 => v ∉ ctx.S c := by ext c; simp [Star5K6Ctx.W]
      rw [← hWeq, card_univ, Fintype.card_fin, hSdeg v hvv0] at hsp; omega
    have hsum6 : ∑ c : Fin 6, (if v ∈ ctx.W c then 1 else 0) = (univ.filter fun c : Fin 6 => v ∈ ctx.W c).card := by rw [card_filter]
    rw [← hW_card, ← hsum6, Fin.sum_univ_castSucc]
    have hsum5 : ∑ c : Fin 5, (if v ∈ ctx.W c.castSucc then 1 else 0) = (if v ∈ ctx.W r.castSucc then 1 else 0) + av_small v := by
      rw [← hpart, sum_insert h_dist.1, sum_insert h_dist.2.1, sum_insert h_dist.2.2.1, sum_pair h_dist.2.2.2]; dsimp only [av_small]; omega
    rw [hsum5, ← h5_last]; omega
  have h2_le_av : ∀ v ∈ ctx.Act, 2 ≤ av_small v := fun v hvA => by
    have htot := hav_tot v hvA; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; split_ifs at htot <;> omega
  have hrem2_per_v : ∀ v ∈ ctx.Act, rem2 v ≤ 3 ∧ (rem2 v = 3 → av_small v = 4) ∧ rem2 v ≤ av_small v := fun v hvA => by
    have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
    have htot := hav_tot v hvA
    have hV_or_O : v ∈ ctx.Vstar ∨ v ∈ ctx.Out := by
      by_cases hV : v ∈ ctx.Vstar; exact Or.inl hV
      exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvv0, mem_univ _⟩, hV⟩)
    dsimp only [rem2, need0]
    interval_cases hd : ctx.d3 v
    · have hvO : v ∈ ctx.Out := by
        rcases hV_or_O with hV | hO
        · exfalso; obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hV
          have : 0 < ctx.d3 v := card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩; omega
        · exact hO
      have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
      have hW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, fun hS => by
        have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
        rw [hSdeg v hvv0, hd] at this; omega⟩
      have hWr : v ∈ ctx.W r.castSucc := mem_sdiff.mpr ⟨mem_univ _, fun hS => by
        have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := card_pos.mpr ⟨r.castSucc, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
        rw [hSdeg v hvv0, hd] at this; omega⟩
      have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hW5⟩) (by omega)
      have hmr := hMr_Fr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hWr⟩, Or.inl hd⟩)
      rw [if_pos hvt, if_pos hm5, if_pos hmr]; rw [if_pos hWr, if_pos hW5] at htot
      exact ⟨by omega, fun _ => by omega, by omega⟩
    · rcases hV_or_O with hV | hO
      · have hW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, fun hS => by
          rw [hS5_eq] at hS; rcases mem_union.mp hS with ha | hb
          · exact hv0_na (ctx.T2_only_star_triples v (Or.inr ⟨hd, hV⟩) a haL ha)
          · exact hv0_nb (ctx.T2_only_star_triples v (Or.inr ⟨hd, hV⟩) b hbL hb)⟩
        have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hW5⟩) (by omega)
        rw [if_pos hm5]; rw [if_pos hW5] at htot
        by_cases hWr : v ∈ ctx.W r.castSucc
        · have hmr := hMr_Fr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hWr⟩, Or.inr ⟨hd, hV⟩⟩)
          rw [if_pos hmr]; rw [if_pos hWr] at htot; split_ifs <;> exact ⟨by omega, fun _ => by omega, by omega⟩
        · rw [if_neg hWr] at htot; split_ifs <;> exact ⟨by omega, fun _ => by omega, by omega⟩
      · have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hO, hvA⟩)
        rw [if_pos hvt]
        by_cases hW5 : v ∈ ctx.W 5
        · have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hW5⟩) (by omega)
          rw [if_pos hm5]; rw [if_pos hW5] at htot; split_ifs at * <;> exact ⟨by omega, fun _ => by omega, by omega⟩
        · have hWr : v ∈ ctx.W r.castSucc := by
            by_contra hnWr
            have hS5v : v ∈ ctx.S 5 := by by_contra h; exact hW5 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
            have hSrv : v ∈ ctx.S r.castSucc := by by_contra h; exact hnWr (mem_sdiff.mpr ⟨mem_univ _, h⟩)
            have hsub : ({r.castSucc, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hSrv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hS5v⟩))
            have hc := card_le_card hsub; rw [card_pair hr_ne5, hSdeg v hvv0, hd] at hc; omega
          rw [if_pos hWr, if_neg hW5] at htot; split_ifs <;> exact ⟨by omega, fun _ => by omega, by omega⟩
    · have h2 := h2_le_av v hvA; clear htot; split_ifs <;> exact ⟨by decide, fun h => absurd h (by decide), by omega⟩
  -- Sum identity: sum_rem2 + tight2.card + hits5 + hitsr = raw (zero Nat subtraction!)
  have hsum_rem2_eq : (∑ v ∈ ctx.Act, rem2 v) + tight2.card + (ctx.Act ∩ M5.biUnion id).card + (Act1 ∩ Mr.biUnion id).card = raw := by
    have h1 : (∑ v ∈ ctx.Act, need0 v) + tight2.card = raw := by
      have hadd : (∑ v ∈ ctx.Act, need0 v) + ∑ v ∈ ctx.Act, (if v ∈ tight2 then 1 else 0) = raw := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun v hv => ?_
        have : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; dsimp only [need0]; split_ifs <;> omega
      have ht_sum : ∑ v ∈ ctx.Act, (if v ∈ tight2 then 1 else 0) = tight2.card := by
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr ht2_sub]
      omega
    have h2 : (∑ v ∈ ctx.Act, rem1 v) + (ctx.Act ∩ M5.biUnion id).card = ∑ v ∈ ctx.Act, need0 v := by
      have hadd : (∑ v ∈ ctx.Act, rem1 v) + ∑ v ∈ ctx.Act, (if v ∈ M5.biUnion id then 1 else 0) = ∑ v ∈ ctx.Act, need0 v := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun v hv => ?_
        have : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; dsimp only [rem1, need0]; split_ifs <;> omega
      have hm_sum : ∑ v ∈ ctx.Act, (if v ∈ M5.biUnion id then 1 else 0) = (ctx.Act ∩ M5.biUnion id).card := by
        rw [← card_filter, filter_mem_eq_inter]
      omega
    have h3 : (∑ v ∈ ctx.Act, rem2 v) + (Act1 ∩ Mr.biUnion id).card = ∑ v ∈ ctx.Act, rem1 v := by
      have hsp1 := sum_filter_add_sum_filter_not ctx.Act (fun v => 1 ≤ rem1 v) rem1
      have hsp2 := sum_filter_add_sum_filter_not ctx.Act (fun v => 1 ≤ rem1 v) rem2
      have hz1 : ∑ v ∈ ctx.Act.filter (fun v => ¬ 1 ≤ rem1 v), rem1 v = 0 := sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
      have hz2 : ∑ v ∈ ctx.Act.filter (fun v => ¬ 1 ≤ rem1 v), rem2 v = 0 := sum_eq_zero fun v hv => by
        have := (mem_filter.mp hv).2; dsimp only [rem2, rem1] at *; omega
      have hadd : (∑ v ∈ Act1, rem2 v) + ∑ v ∈ Act1, (if v ∈ Mr.biUnion id then 1 else 0) = ∑ v ∈ Act1, rem1 v := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun v hv => ?_
        have h1v : 1 ≤ rem1 v := (mem_filter.mp hv).2
        change (rem1 v - if v ∈ Mr.biUnion id then 1 else 0) + (if v ∈ Mr.biUnion id then 1 else 0) = rem1 v
        split_ifs <;> omega
      have hm_sum : ∑ v ∈ Act1, (if v ∈ Mr.biUnion id then 1 else 0) = (Act1 ∩ Mr.biUnion id).card := by
        rw [← card_filter, filter_mem_eq_inter]
      change (∑ v ∈ Act1, rem1 v) + _ = _ at hsp1
      change (∑ v ∈ Act1, rem2 v) + _ = _ at hsp2
      omega
    omega
  -- 5-class partition of Act
  let D0 := ctx.Act.filter fun v => ctx.d3 v = 0
  let D1o := ctx.Act.filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out
  let D1v := ctx.Act.filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Vstar
  let D2o := ctx.Act.filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.Out
  let D2v := ctx.Act.filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.Vstar
  have hAct_part : ∀ v ∈ ctx.Act, (v ∈ ctx.Vstar ↔ v ∉ ctx.Out) := fun v hv => by
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hv); simp [Star5K6Ctx.Out, hvv0]
  have hD0_Out : D0 ⊆ ctx.Out ∩ ctx.Act := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
    have hvnV : v ∉ ctx.Vstar := fun hV => by
      obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hV
      have : 0 < ctx.d3 v := card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩; omega
    exact mem_inter.mpr ⟨by rwa [← not_not (a := v ∈ ctx.Out), ← hAct_part v hvA], hvA⟩
  have hD0_W5 : D0 ⊆ ctx.W 5 := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
    exact mem_sdiff.mpr ⟨mem_univ _, fun hS => by
      have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := card_pos.mpr ⟨5, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
      rw [hSdeg v hvv0, hd0] at this; omega⟩
  have hD1v_W5 : D1v ⊆ ctx.W 5 := fun v hv => by
    have hd1 := (mem_filter.mp hv).2.1; have hV := (mem_filter.mp hv).2.2
    exact mem_sdiff.mpr ⟨mem_univ _, fun hS => by
      rw [hS5_eq] at hS; rcases mem_union.mp hS with ha | hb
      · exact hv0_na (ctx.T2_only_star_triples v (Or.inr ⟨hd1, hV⟩) a haL ha)
      · exact hv0_nb (ctx.T2_only_star_triples v (Or.inr ⟨hd1, hV⟩) b hbL hb)⟩
  have hAct_sum : ctx.Act.card = D0.card + D1o.card + D1v.card + D2o.card + D2v.card := by
    have h1 : ∀ v ∈ ctx.Act, (1 : ℕ) = (if v ∈ D0 then 1 else 0) + (if v ∈ D1o then 1 else 0) +
        (if v ∈ D1v then 1 else 0) + (if v ∈ D2o then 1 else 0) + (if v ∈ D2v then 1 else 0) := fun v hv => by
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; have hVO := hAct_part v hv
      have h0O : ctx.d3 v = 0 → v ∈ ctx.Out := fun h0 => (mem_inter.mp (hD0_Out (mem_filter.mpr ⟨hv, h0⟩))).1
      simp only [D0, D1o, D1v, D2o, D2v, mem_filter]
      by_cases hV : v ∈ ctx.Vstar <;> interval_cases ctx.d3 v
      · exfalso; exact (mem_sdiff.mp (h0O rfl)).2 hV
      · simp [hv, hV, hVO.mp hV]
      · simp [hv, hV, hVO.mp hV]
      · simp [hv, hV]
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
    calc ctx.Act.card = ∑ _v ∈ ctx.Act, 1 := by simp
      _ = ∑ v ∈ ctx.Act, _ := sum_congr rfl h1
      _ = _ := by
        simp only [sum_add_distrib, ← card_filter, filter_mem_eq_inter]
        rw [inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _),
            inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _),
            inter_eq_right.mpr (filter_subset _ _)]
  have hraw_eq : raw = 6 * D0.card + 4 * (D1o.card + D1v.card) + 2 * (D2o.card + D2v.card) := by
    have h1 : ∀ v ∈ ctx.Act, 6 - 2 * ctx.d3 v = 6 * (if v ∈ D0 then 1 else 0) +
        4 * (if v ∈ D1o then 1 else 0) + 4 * (if v ∈ D1v then 1 else 0) +
        2 * (if v ∈ D2o then 1 else 0) + 2 * (if v ∈ D2v then 1 else 0) := fun v hv => by
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hv).2; have hVO := hAct_part v hv
      have h0O : ctx.d3 v = 0 → v ∈ ctx.Out := fun h0 => (mem_inter.mp (hD0_Out (mem_filter.mpr ⟨hv, h0⟩))).1
      simp only [D0, D1o, D1v, D2o, D2v, mem_filter]
      by_cases hV : v ∈ ctx.Vstar <;> interval_cases ctx.d3 v
      · exfalso; exact (mem_sdiff.mp (h0O rfl)).2 hV
      · simp [hv, hV, hVO.mp hV]
      · simp [hv, hV, hVO.mp hV]
      · simp [hv, hV]
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
    calc raw = ∑ v ∈ ctx.Act, _ := sum_congr rfl h1
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← card_filter, filter_mem_eq_inter]
        rw [inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _),
            inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _),
            inter_eq_right.mpr (filter_subset _ _)]
        ring
  have hOA_eq_sum : (ctx.Out ∩ ctx.Act).card = D0.card + D1o.card + D2o.card := by
    have h1 : ∀ v ∈ ctx.Out ∩ ctx.Act, (1 : ℕ) = (if v ∈ D0 then 1 else 0) + (if v ∈ D1o then 1 else 0) + (if v ∈ D2o then 1 else 0) := fun v hv => by
      have hvO := (mem_inter.mp hv).1; have hvA := (mem_inter.mp hv).2; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      simp only [D0, D1o, D2o, mem_filter]; interval_cases ctx.d3 v <;> simp [hvA, hvO]
    calc (ctx.Out ∩ ctx.Act).card = ∑ _v ∈ ctx.Out ∩ ctx.Act, 1 := by simp
      _ = ∑ v ∈ ctx.Out ∩ ctx.Act, _ := sum_congr rfl h1
      _ = _ := by
        simp only [sum_add_distrib, ← card_filter, filter_mem_eq_inter]
        rw [inter_eq_right.mpr hD0_Out,
            inter_eq_right.mpr (fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).2.2, (mem_filter.mp hv).1⟩),
            inter_eq_right.mpr (fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).2.2, (mem_filter.mp hv).1⟩)]
  have hOA_le2 : (ctx.Out ∩ ctx.Act).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq ctx.T2_out_card_eq_two)
  have hD01_le4 : D0.card + D1o.card + D1v.card ≤ 4 := by
    have hsub : D0 ∪ D1o ∪ D1v ⊆ univ.filter fun v => ctx.d3 v ≤ 1 := fun v hv => by
      rcases mem_union.mp hv with h1 | h3
      · rcases mem_union.mp h1 with h0 | h2
        · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h0).2; omega⟩
        · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h2).2.1; omega⟩
      · exact mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp h3).2.1; omega⟩
    have hd1 : Disjoint D0 D1o := disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint (D0 ∪ D1o) D1v := disjoint_left.mpr fun x h1 h2 => by
      rcases mem_union.mp h1 with h0 | h1'
      · have := (mem_filter.mp h0).2; have := (mem_filter.mp h2).2.1; omega
      · exact (mem_sdiff.mp (mem_filter.mp h1').2.2).2 (mem_filter.mp h2).2.2
    have hc := (card_le_card hsub).trans hconv.1; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc; exact hc
  -- S5 and Wr sub-counts
  let D1oS5 := (ctx.Act ∩ ctx.S 5).filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out
  let D2oS5 := (ctx.Act ∩ ctx.S 5).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.Out
  let D2vS5 := (ctx.Act ∩ ctx.S 5).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.Vstar
  let Fr := (ctx.Act ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar)
  let S5_Wr := ((ctx.Act ∩ ctx.S 5) ∩ ctx.W r.castSucc).filter fun v =>
    (ctx.d3 v = 1 ∧ v ∈ ctx.Out) ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)
  let D1v_Wr := (ctx.Act ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Vstar
  let D2vS5_Wr := ((ctx.Act ∩ ctx.S 5) ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.Vstar
  have hS5_card_sum : (ctx.Act ∩ ctx.S 5).card = D1oS5.card + D2oS5.card + D2vS5.card := by
    have h1 : ∀ v ∈ ctx.Act ∩ ctx.S 5, (1 : ℕ) = (if v ∈ D1oS5 then 1 else 0) + (if v ∈ D2oS5 then 1 else 0) + (if v ∈ D2vS5 then 1 else 0) := fun v hv => by
      have hvA := (mem_inter.mp hv).1; have hvS5 := (mem_inter.mp hv).2; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      have hVO := hAct_part v hvA
      have hne0 : ctx.d3 v ≠ 0 := fun h0 => (mem_sdiff.mp (hD0_W5 (mem_filter.mpr ⟨hvA, h0⟩))).2 hvS5
      have hne1v : ¬(ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) := fun h1v => (mem_sdiff.mp (hD1v_W5 (mem_filter.mpr ⟨hvA, h1v⟩))).2 hvS5
      simp only [D1oS5, D2oS5, D2vS5, mem_filter]; by_cases hV : v ∈ ctx.Vstar <;> interval_cases ctx.d3 v
      · exact absurd rfl hne0
      · exact absurd ⟨rfl, hV⟩ hne1v
      · simp [hv, hV, hVO.mp hV]
      · exact absurd rfl hne0
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
      · simp [hv, hV, not_not.mp (mt hVO.mpr hV)]
    calc (ctx.Act ∩ ctx.S 5).card = ∑ _v ∈ ctx.Act ∩ ctx.S 5, 1 := by simp
      _ = ∑ v ∈ ctx.Act ∩ ctx.S 5, _ := sum_congr rfl h1
      _ = _ := by
        simp only [sum_add_distrib, ← card_filter, filter_mem_eq_inter]
        rw [inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _), inter_eq_right.mpr (filter_subset _ _)]
  have hW5_S5_split : (ctx.Act ∩ ctx.W 5).card + (ctx.Act ∩ ctx.S 5).card = ctx.Act.card := by
    have hdj : Disjoint (ctx.Act ∩ ctx.W 5) (ctx.Act ∩ ctx.S 5) :=
      disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (ctx.Act ∩ ctx.W 5) ∪ (ctx.Act ∩ ctx.S 5) = ctx.Act := by
      ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h => by rcases h with ⟨hA, _⟩ | ⟨hA, _⟩ <;> exact hA, fun hA => by by_cases h : x ∈ ctx.S 5; exact Or.inr ⟨hA, h⟩; exact Or.inl ⟨hA, h⟩⟩
    rw [← card_union_of_disjoint hdj, hun]
  have hAct_W5_le6 : (ctx.Act ∩ ctx.W 5).card ≤ 6 := by
    have hsub : ctx.Act ∩ ctx.W 5 ⊆ (ctx.W 5).erase ctx.v0 := fun x hx =>
      mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv0_W5, hW5_7])
  have hAct_S5_le6 : (ctx.Act ∩ ctx.S 5).card ≤ 6 := (card_le_card inter_subset_right).trans (le_of_eq hS5)
  have hD1oS5_le : D1oS5.card ≤ D1o.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have hD2oS5_le : D2oS5.card ≤ D2o.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have hD2vS5_le : D2vS5.card ≤ D2v.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have hD1vWr_le : D1v_Wr.card ≤ D1v.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have hD2vS5Wr_le : D2vS5_Wr.card ≤ D2vS5.card := card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have hD01_W5_eq : ((ctx.Act ∩ ctx.W 5).filter fun v => ctx.d3 v ≤ 1).card + D1oS5.card = D0.card + D1v.card + D1o.card := by
    have hD1o_sp : (D1o ∩ ctx.W 5).card + D1oS5.card = D1o.card := by
      have hEq : D1oS5 = D1o ∩ ctx.S 5 := by
        ext x; simp only [D1oS5, D1o, mem_filter, mem_inter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩, fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
      rw [hEq]; have hd : Disjoint (D1o ∩ ctx.W 5) (D1o ∩ ctx.S 5) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : (D1o ∩ ctx.W 5) ∪ (D1o ∩ ctx.S 5) = D1o := by
        ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1, fun h1 => by by_cases h : x ∈ ctx.S 5; exact Or.inr ⟨h1,h⟩; exact Or.inl ⟨h1,h⟩⟩
      rw [← card_union_of_disjoint hd, hu]
    have hEqW : (ctx.Act ∩ ctx.W 5).filter (fun v => ctx.d3 v ≤ 1) = D0 ∪ D1v ∪ (D1o ∩ ctx.W 5) := by
      ext x; simp only [D0, D1v, D1o, mem_filter, mem_inter, mem_union]
      constructor
      · rintro ⟨⟨hxA, hxW⟩, hd1⟩; have hVO := hAct_part x hxA
        by_cases hV : x ∈ ctx.Vstar <;> interval_cases hdx : ctx.d3 x
        · exfalso; obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hV
          have : 0 < ctx.d3 x := card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hxc).2⟩⟩; omega
        · exact Or.inl (Or.inr ⟨hxA, rfl, hV⟩)
        · exact Or.inl (Or.inl ⟨hxA, rfl⟩)
        · exact Or.inr ⟨⟨hxA, rfl, by rwa [← not_not (a := x ∈ ctx.Out), ← hVO]⟩, hxW⟩
      · rintro ((⟨hxA, h0⟩ | ⟨hxA, h1, hV⟩) | ⟨⟨hxA, h1, _⟩, hxW⟩)
        · exact ⟨⟨hxA, hD0_W5 (mem_filter.mpr ⟨hxA, h0⟩)⟩, by omega⟩
        · exact ⟨⟨hxA, hD1v_W5 (mem_filter.mpr ⟨hxA, h1, hV⟩)⟩, by omega⟩
        · exact ⟨⟨hxA, hxW⟩, by omega⟩
    have hdj1 : Disjoint D0 D1v := disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
    have hdj2 : Disjoint (D0 ∪ D1v) (D1o ∩ ctx.W 5) := disjoint_left.mpr fun x h1 h2 => by
      have h2d := (mem_filter.mp (mem_inter.mp h2).1).2
      rcases mem_union.mp h1 with h0 | hv
      · have := (mem_filter.mp h0).2; omega
      · exact (mem_sdiff.mp h2d.2).2 (mem_filter.mp hv).2.2
    rw [hEqW, card_union_of_disjoint hdj2, card_union_of_disjoint hdj1]; omega
  -- Key identity: |(D1v ∪ D2vS5) ∩ S r| ≤ 2
  have hSr2_bound : D1v.card + D2vS5.card ≤ D1v_Wr.card + D2vS5_Wr.card + 2 := by
    let X := (D1v ∩ ctx.S r.castSucc) ∪ (D2vS5 ∩ ctx.S r.castSucc)
    have hX_sub : X ⊆ (ctx.sOf r).erase ctx.v0 := by
      intro v hv
      have hvv0 : v ≠ ctx.v0 := by
        rcases mem_union.mp hv with h1 | h2
        · exact fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_filter.mp (mem_inter.mp h1).1).1)
        · exact fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp (mem_filter.mp (mem_inter.mp h2).1).1).1)
      refine mem_erase.mpr ⟨hvv0, ?_⟩
      have hSbi := (ctx.S_eq_biUnion_color_class hSsum).1 r.castSucc
      rcases mem_union.mp hv with h1 | h2
      · have hvD1 := (mem_inter.mp h1).1; have hvSr := (mem_inter.mp h1).2
        rw [hSbi] at hvSr; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvSr
        have hv0A := ctx.T2_only_star_triples v (Or.inr (mem_filter.mp hvD1).2) A.1 A.2 hvA
        have hA_in : A.1 ∈ (ctx.L.filter fun p => 3 ≤ p.card).filter fun p => ctx.v0 ∈ p := mem_filter.mpr ⟨A.2, hv0A⟩
        rw [ctx.hStar_eq] at hA_in; obtain ⟨c, _, hcA⟩ := mem_image.mp hA_in
        have hcr : c = r := Fin.castSucc_injective 5 ((ctx.hsOf_c3 c).symm.trans ((congrArg ctx.c3 (Subtype.ext hcA)).trans (mem_filter.mp hA).2))
        exact hcr ▸ (hcA ▸ hvA)
      · have hvD2 := (mem_inter.mp h2).1; have hvSr := (mem_inter.mp h2).2
        have hvS5 := (mem_inter.mp (mem_filter.mp hvD2).1).2
        have hd2 := (mem_filter.mp hvD2).2.1; have hvV := (mem_filter.mp hvD2).2.2
        obtain ⟨cu, _, hvcu⟩ := mem_biUnion.mp hvV
        have ⟨t5, ht5L, hvt5, hv0nt5⟩ : ∃ t5 ∈ ctx.L3, v ∈ t5 ∧ ctx.v0 ∉ t5 := by
          rw [hS5_eq] at hvS5; rcases mem_union.mp hvS5 with ha | hb; exact ⟨a, haL, ha, hv0_na⟩; exact ⟨b, hbL, hb, hv0_nb⟩
        have hpair : ctx.L3.filter (fun p => v ∈ p) = {t5, ctx.sOf cu} :=
          (eq_of_subset_of_card_le
            (insert_subset (mem_filter.mpr ⟨ht5L, hvt5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsOf_mem cu, (mem_erase.mp hvcu).2⟩)))
            (by rw [card_pair (fun h => hv0nt5 (by rw [h]; exact ctx.hsOf_v0 cu))]; exact le_of_eq hd2)).symm
        rw [hSbi] at hvSr; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvSr
        have hAr : ctx.c3 A = r.castSucc := (mem_filter.mp hA).2
        have hAin : A.1 ∈ ({t5, ctx.sOf cu} : Finset (Finset (Fin 13))) := hpair ▸ mem_filter.mpr ⟨A.2, hvA⟩
        rcases mem_insert.mp hAin with hAt5 | hAscu
        · exfalso
          have hA5 : ctx.c3 A = 5 := by
            have hS5bi := (ctx.S_eq_biUnion_color_class hSsum).1 5
            have ht5_c3 : ctx.c3 ⟨t5, ht5L⟩ = 5 := by
              have hv5' : v ∈ ctx.S 5 := hvS5; rw [hS5bi] at hv5'
              obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv5'
              have hBin : B.1 ∈ ({t5, ctx.sOf cu} : Finset (Finset (Fin 13))) := hpair ▸ mem_filter.mpr ⟨B.2, hvB⟩
              rcases mem_insert.mp hBin with hBt5 | hBscu
              · exact (congrArg ctx.c3 (Subtype.ext hBt5)).symm.trans (mem_filter.mp hB).2
              · exfalso; exact absurd ((ctx.hsOf_c3 cu).symm.trans ((congrArg ctx.c3 (Subtype.ext (mem_singleton.mp hBscu))).symm.trans (mem_filter.mp hB).2)) (h5_last ▸ Fin.castSucc_ne_last cu)
            exact (congrArg ctx.c3 (Subtype.ext hAt5)).trans ht5_c3
          exact hr_ne5 (hAr.symm.trans hA5)
        · have hcr : cu = r := Fin.castSucc_injective 5 ((ctx.hsOf_c3 cu).symm.trans ((congrArg ctx.c3 (Subtype.ext (mem_singleton.mp hAscu))).symm.trans hAr))
          exact hcr ▸ (mem_erase.mp hvcu).2
    have hdj : Disjoint (D1v ∩ ctx.S r.castSucc) (D2vS5 ∩ ctx.S r.castSucc) := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp (mem_inter.mp h1).1).2.1; have := (mem_filter.mp (mem_inter.mp h2).1).2.1; omega
    have hX_le2 : X.card ≤ 2 := (card_le_card hX_sub).trans (by rw [card_erase_of_mem (ctx.hsOf_v0 r), ctx.hcard3 _ (ctx.hsOf_mem r)])
    rw [card_union_of_disjoint hdj] at hX_le2
    have hsp1 : D1v_Wr.card + (D1v ∩ ctx.S r.castSucc).card = D1v.card := by
      have hEq : D1v_Wr = D1v ∩ ctx.W r.castSucc := by
        ext x; simp only [D1v_Wr, D1v, mem_filter, mem_inter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩, fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
      rw [hEq]; have hd : Disjoint (D1v ∩ ctx.W r.castSucc) (D1v ∩ ctx.S r.castSucc) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : (D1v ∩ ctx.W r.castSucc) ∪ (D1v ∩ ctx.S r.castSucc) = D1v := by
        ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1, fun h1 => by by_cases h : x ∈ ctx.S r.castSucc; exact Or.inr ⟨h1,h⟩; exact Or.inl ⟨h1,h⟩⟩
      rw [← card_union_of_disjoint hd, hu]
    have hsp2 : D2vS5_Wr.card + (D2vS5 ∩ ctx.S r.castSucc).card = D2vS5.card := by
      have hEq : D2vS5_Wr = D2vS5 ∩ ctx.W r.castSucc := by
        ext x; simp only [D2vS5_Wr, D2vS5, mem_filter, mem_inter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩, fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
      rw [hEq]; have hd : Disjoint (D2vS5 ∩ ctx.W r.castSucc) (D2vS5 ∩ ctx.S r.castSucc) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : (D2vS5 ∩ ctx.W r.castSucc) ∪ (D2vS5 ∩ ctx.S r.castSucc) = D2vS5 := by
        ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1, fun h1 => by by_cases h : x ∈ ctx.S r.castSucc; exact Or.inr ⟨h1,h⟩; exact Or.inl ⟨h1,h⟩⟩
      rw [← card_union_of_disjoint hd, hu]
    omega
  have hFr_eq : Fr.card = D0.card + D1v_Wr.card := by
    have hD0_Wr : D0 ⊆ ctx.W r.castSucc := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hd0 := (mem_filter.mp hv).2
      have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
      exact mem_sdiff.mpr ⟨mem_univ _, fun hS => by
        have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := card_pos.mpr ⟨r.castSucc, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
        rw [hSdeg v hvv0, hd0] at this; omega⟩
    have hEq : Fr = D0 ∪ D1v_Wr := by
      ext x; simp only [Fr, D0, D1v_Wr, mem_filter, mem_inter, mem_union]
      exact ⟨fun ⟨⟨hA, hW⟩, h⟩ => by rcases h with h0 | h1; exact Or.inl ⟨hA, h0⟩; exact Or.inr ⟨⟨hA, hW⟩, h1⟩,
             fun h => by rcases h with ⟨hA, h0⟩ | ⟨⟨hA, hW⟩, h1⟩; exact ⟨⟨hA, hD0_Wr (mem_filter.mpr ⟨hA, h0⟩)⟩, Or.inl h0⟩; exact ⟨⟨hA, hW⟩, Or.inr h1⟩⟩
    have hdj : Disjoint D0 D1v_Wr := disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
    rw [hEq, card_union_of_disjoint hdj]
  have hS5_Wr_eq : S5_Wr.card = D1oS5.card + D2vS5_Wr.card := by
    have hD1o_Wr : D1oS5 ⊆ ctx.W r.castSucc := fun v hv => by
      have hvAS5 := (mem_filter.mp hv).1; have hd1 := (mem_filter.mp hv).2.1
      have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp hvAS5).1)
      by_contra hnWr
      have hSrv : v ∈ ctx.S r.castSucc := by by_contra h; exact hnWr (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have hsub : ({r.castSucc, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hSrv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hvAS5).2⟩))
      have hc := card_le_card hsub; rw [card_pair hr_ne5, hSdeg v hvv0, hd1] at hc; omega
    have hEq : S5_Wr = D1oS5 ∪ D2vS5_Wr := by
      ext x; simp only [S5_Wr, D1oS5, D2vS5_Wr, mem_filter, mem_inter, mem_union]
      exact ⟨fun ⟨⟨⟨hA, hS⟩, hW⟩, h⟩ => by rcases h with h1 | h2; exact Or.inl ⟨⟨hA, hS⟩, h1⟩; exact Or.inr ⟨⟨⟨hA, hS⟩, hW⟩, h2⟩,
             fun h => by rcases h with ⟨⟨hA, hS⟩, h1⟩ | ⟨⟨⟨hA, hS⟩, hW⟩, h2⟩; exact ⟨⟨⟨hA, hS⟩, hD1o_Wr (mem_filter.mpr ⟨mem_inter.mpr ⟨hA, hS⟩, h1⟩)⟩, Or.inl h1⟩; exact ⟨⟨⟨hA, hS⟩, hW⟩, Or.inr h2⟩⟩
    have hdj : Disjoint D1oS5 D2vS5_Wr := disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    rw [hEq, card_union_of_disjoint hdj]
  have hFr_S5_le4 : Fr.card + S5_Wr.card ≤ 4 := by
    have hdj : Disjoint Fr S5_Wr := disjoint_left.mpr fun x hF hS => by
      have hxS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hS).1).1).2
      rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with ha | hb
      · exact hv0_na (ctx.T2_only_star_triples x (mem_filter.mp hF).2 a haL ha)
      · exact hv0_nb (ctx.T2_only_star_triples x (mem_filter.mp hF).2 b hbL hb)
    have hWr4 : (ctx.W r.castSucc).card = 4 := by change (univ \ ctx.S r.castSucc).card = 4; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr]
    rw [← card_union_of_disjoint hdj]
    exact (card_le_card (union_subset (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2) (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2))).trans (le_of_eq hWr4)
  -- M5 & Mr hits
  have hhits5_eq : (ctx.Act ∩ M5.biUnion id).card + ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card = (ctx.Act ∩ ctx.W 5).card := by
    have heq : ctx.Act ∩ M5.biUnion id = (ctx.Act ∩ ctx.W 5) ∩ M5.biUnion id := by
      ext x; simp only [mem_inter]
      exact ⟨fun ⟨hA, hM⟩ => ⟨⟨hA, by obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hM; exact hK5_W e (hM5K he) hxe⟩, hM⟩, fun ⟨⟨hA, _⟩, hM⟩ => ⟨hA, hM⟩⟩
    rw [heq]; have hsp := card_sdiff_add_card_inter (ctx.Act ∩ ctx.W 5) (M5.biUnion id); omega
  have hhits5_ge_d01 : ((ctx.Act ∩ ctx.W 5).filter fun v => ctx.d3 v ≤ 1).card ≤ (ctx.Act ∩ M5.biUnion id).card :=
    card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, hM5_D01 v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩
  have hhitsr_ge_Fr : Fr.card ≤ (Act1 ∩ Mr.biUnion id).card :=
    card_le_card fun v hv => mem_inter.mpr ⟨hFr_sub_A1 hv, hMr_Fr hv⟩
  set hits5 := (ctx.Act ∩ M5.biUnion id).card
  set hitsr := (Act1 ∩ Mr.biUnion id).card
  set miss5 := ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id).card
  set in_w5 := (ctx.Act ∩ ctx.W 5).card
  set d01_w5 := ((ctx.Act ∩ ctx.W 5).filter fun v => ctx.d3 v ≤ 1).card
  have hmiss5_or : miss5 ≤ 1 ∨ (miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4) := by
    rcases hM5_miss with h1 | ⟨hm2, h6, hall2, hh4⟩
    · exact Or.inl h1
    · right; refine ⟨hm2, h6, ?_, hh4⟩
      rw [card_eq_zero]; exact eq_empty_iff_forall_notMem.mpr fun v hv => by
        have h2 := hall2 v (mem_filter.mp hv).1; have h1 := (mem_filter.mp hv).2; linarith only [h1, h2]
  -- Split on convexity: raw ≤ 18 OR (raw = 20 ∧ Act.card = 4 ∧ d0 = 2 ∧ d1 = 2 ∧ d2 = 0)!
  have hmain_arith : ∑ v ∈ ctx.Act, rem2 v ≤ 13 ∧
      (miss5 = 2 → ∑ v ∈ ctx.Act, rem2 v ≤ 11) ∧
      (5 + d01_w5 ≤ in_w5 → 1 ≤ D0.card + D1o.card + D1v.card → ∑ v ∈ ctx.Act, rem2 v ≤ 12) := by
    rcases hconv.2 with hraw18 | ⟨_, hd0_2, hd1_2, hd2_0, hraw20⟩
    · exact T2_raw18_arith D0.card D1o.card D2o.card D1v.card D2v.card
        D1oS5.card D2oS5.card D2vS5.card D1v_Wr.card D2vS5_Wr.card
        ctx.Act.card raw tight2.card hits5 miss5 in_w5 d01_w5 Fr.card S5_Wr.card hitsr (∑ v ∈ ctx.Act, rem2 v)
        hraw18 (by linarith only [hAct_sum]) hraw_eq (by linarith only [hOA_eq_sum, hOA_le2]) hD01_le4 hD1oS5_le hD2oS5_le hD2vS5_le (by linarith only [hS5_card_sum, hAct_S5_le6])
        (by linarith only [hW5_S5_split, hS5_card_sum]) hAct_W5_le6 hD01_W5_eq hD1vWr_le hD2vS5Wr_le hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4
        ht2_card hhits5_eq hhits5_ge_d01
        (fun h => by
          have hm0 : miss5 = 0 := by rw [← card_empty]; exact congrArg Finset.card (sdiff_eq_empty_iff_subset.mpr (hM5_le2 h))
          linarith only [hhits5_eq, hm0])
        hmiss5_or hhitsr_ge_Fr
        (fun h => hMr_D1o_1 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h)))
        (fun h1 h2 => hMr_Fr_S5_2 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) h2)
        (fun h1 h2 => hMr_D0_S5 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2)))
        (fun h1 h2 => hMr_Fr_D1o (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2)))
        hMr_S5_4 (fun h0 h2 => hMr_S5_2 (card_eq_zero.mp h0) h2) hsum_rem2_eq ctx.T2_act_raw_bound
    · -- raw = 20: D0.card = 2, D1o + D1v = 2, D2o = D2v = 0, Act.card = 4!
      have hD0_eq2 : D0.card = 2 := by
        have hEq : D0 = univ.filter fun v => ctx.d3 v = 0 := by
          ext v; simp only [D0, Star5K6Ctx.Act, mem_filter, mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; decide, h⟩⟩
        rw [hEq]; exact hd0_2
      have hD2o_0 : D2o.card = 0 := by
        have hsub : D2o ⊆ univ.filter fun v => ctx.d3 v = 2 := fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
        have hle := (card_le_card hsub).trans (le_of_eq hd2_0); linarith only [hle]
      have hD2v_0 : D2v.card = 0 := by
        have hsub : D2v ⊆ univ.filter fun v => ctx.d3 v = 2 := fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
        have hle := (card_le_card hsub).trans (le_of_eq hd2_0); linarith only [hle]
      -- Since D0 = 2 and Out ∩ Act ≤ 2, D1o = 0, so D1v = 2, Act = 4, D1v ⊆ W 5 -> hits5 = 4, hitsr ≥ 2 -> sum_rem2 ≤ 12!
      have hD1o_0 : D1o.card = 0 := by linarith only [hD0_eq2, hOA_eq_sum, hOA_le2]
      have hD1v_2 : D1v.card = 2 := by
        have hEq : D1v = univ.filter fun v => ctx.d3 v = 1 := by
          ext v; simp only [D1v, Star5K6Ctx.Act, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨_, h1, _⟩; exact h1
          · intro h1; refine ⟨by linarith only [h1], h1, ?_⟩
            by_contra hnV
            have hvA : v ∈ ctx.Act := mem_filter.mpr ⟨mem_univ _, by linarith only [h1]⟩
            have hvO : v ∈ ctx.Out := by rwa [← not_not (a := v ∈ ctx.Out), ← hAct_part v hvA]
            have hpos : 0 < D1o.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvA, h1, hvO⟩⟩; linarith only [hpos, hD1o_0]
        rw [hEq]; exact hd1_2
      have hAct4 : ctx.Act.card = 4 := by linarith only [hAct_sum, hD0_eq2, hD1o_0, hD1v_2, hD2o_0, hD2v_0]
      have ht2 : tight2.card = 2 := by rw [ht2_card, hAct4]; decide
      have hraw20' : raw = 20 := by linarith only [hraw_eq, hD0_eq2, hD1o_0, hD1v_2, hD2o_0, hD2v_0]
      have hD1oS5_0 : D1oS5.card = 0 := by linarith only [hD1oS5_le, hD1o_0]
      have hd01_4 : d01_w5 = 4 := by linarith only [hD01_W5_eq, hD0_eq2, hD1v_2, hD1o_0, hD1oS5_0]
      have hh5_4 : 4 ≤ hits5 := by linarith only [hhits5_ge_d01, hd01_4]
      have hhr_2 : 2 ≤ hitsr := by linarith only [hhitsr_ge_Fr, hFr_eq, hD0_eq2]
      refine ⟨by linarith only [hsum_rem2_eq, hraw20', ht2, hh5_4, hhr_2],
        fun hm2 => by
          rcases hmiss5_or with hm1 | ⟨_, _, hd0, _⟩
          · linarith only [hm2, hm1]
          · linarith only [hd0, hd01_4],
        fun h5d _ => by linarith only [h5d, hW5_S5_split, hAct4, hd01_4]⟩
  -- Prove `|U3| ≤ 3 ∨ Act.card = 4`
  have hU3_bound : (ctx.Act.filter fun v => rem2 v = 3).card ≤ 3 ∨ ctx.Act.card = 4 := by
    let U3 := ctx.Act.filter fun v => rem2 v = 3
    have hU3_sub : U3 ⊆ D0 ∪ (D1oS5 \ Mr.biUnion id) ∪ (D1v ∩ ctx.S r.castSucc) := by
      clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
      intro v hv
      have hvA := (mem_filter.mp hv).1; have hr3 := (mem_filter.mp hv).2
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; have hVO := hAct_part v hvA
      dsimp only [rem2, need0] at hr3
      interval_cases hdv : ctx.d3 v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvA, hdv⟩))
      · by_cases hV : v ∈ ctx.Vstar
        · have hvW5 := hD1v_W5 (mem_filter.mpr ⟨hvA, hdv, hV⟩)
          have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hvW5⟩) (by omega)
          by_cases hSr_v : v ∈ ctx.S r.castSucc
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨hvA, hdv, hV⟩, hSr_v⟩)
          · exfalso
            have hvWr : v ∈ ctx.W r.castSucc := mem_sdiff.mpr ⟨mem_univ _, hSr_v⟩
            have hmr := hMr_Fr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvWr⟩, Or.inr ⟨hdv, hV⟩⟩)
            rw [if_pos hm5, if_pos hmr] at hr3; split_ifs at hr3 <;> omega
        · have hvO : v ∈ ctx.Out := by rwa [← not_not (a := v ∈ ctx.Out), ← hVO]
          have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
          by_cases hS5v : v ∈ ctx.S 5
          · by_cases hmr : v ∈ Mr.biUnion id
            · exfalso; rw [if_pos hvt, if_pos hmr] at hr3; split_ifs at hr3 <;> omega
            · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hS5v⟩, hdv, hvO⟩, hmr⟩))
          · exfalso
            have hvW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hS5v⟩
            have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hvW5⟩) (by omega)
            rw [if_pos hvt, if_pos hm5] at hr3; split_ifs at hr3 <;> omega
      · exfalso; split_ifs at hr3 <;> omega
    have hD1vSr_le2 : (D1v ∩ ctx.S r.castSucc).card ≤ 2 := by
      have hsp1 : D1v_Wr.card + (D1v ∩ ctx.S r.castSucc).card = D1v.card := by
        have hEq : D1v_Wr = D1v ∩ ctx.W r.castSucc := by
          ext x; simp only [D1v_Wr, D1v, mem_filter, mem_inter]
          exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩, fun ⟨⟨h1, h3, h4⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
        rw [hEq]; have hd : Disjoint (D1v ∩ ctx.W r.castSucc) (D1v ∩ ctx.S r.castSucc) :=
          disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hu : (D1v ∩ ctx.W r.castSucc) ∪ (D1v ∩ ctx.S r.castSucc) = D1v := by
          ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1, fun h1 => by by_cases h : x ∈ ctx.S r.castSucc; exact Or.inr ⟨h1,h⟩; exact Or.inl ⟨h1,h⟩⟩
        rw [← card_union_of_disjoint hd, hu]
      linarith only [hsp1, hSr2_bound, hD2vS5Wr_le]
    have hU3_le : U3.card ≤ D0.card + (D1oS5 \ Mr.biUnion id).card + (D1v ∩ ctx.S r.castSucc).card :=
      (card_le_card hU3_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    by_cases hle3 : U3.card ≤ 3
    · exact Or.inl hle3
    · right
      have hD1o_rem_le : (D1oS5 \ Mr.biUnion id).card ≤ D1oS5.card := card_le_card sdiff_subset
      have hge4 : 4 ≤ U3.card := Nat.lt_of_not_ge hle3
      have hsum2 : D0.card + D1oS5.card = 2 := by linarith only [hge4, hU3_le, hD1o_rem_le, hD1vSr_le2, hD1oS5_le, hOA_eq_sum, hOA_le2]
      have hD1o_em : D1oS5.card = 0 := by
        by_contra hpos
        obtain ⟨u, hu⟩ := hMr_D1o_hit (card_pos.mp (Nat.pos_of_ne_zero hpos)) hsum2
        have hsp := card_sdiff_add_card_inter D1oS5 (Mr.biUnion id)
        have h1 : 1 ≤ (D1oS5 ∩ Mr.biUnion id).card := card_pos.mpr ⟨u, hu⟩
        linarith only [hge4, hU3_le, hD1vSr_le2, hsum2, hsp, h1]
      have hD1v2 : 2 ≤ D1v.card := by
        have hle := card_le_card (inter_subset_left (s₁ := D1v) (s₂ := ctx.S r.castSucc))
        linarith only [hge4, hU3_le, hD1o_rem_le, hD1o_em, hsum2, hle]
      have hraw_le20 : raw ≤ 20 := by
        rcases hconv.2 with h18 | ⟨_, _, _, _, h20⟩
        · change raw ≤ 18 at h18; linarith only [h18]
        · change raw = 20 at h20; linarith only [h20]
      linarith only [hAct_sum, hraw_eq, hraw_le20, hsum2, hD1o_em, hD1v2]
  -- Prove T0_init bounds
  let T0_init := ctx.Act.filter fun v => 1 ≤ rem2 v ∧ rem2 v = av_small v
  have hT0_sub_miss5 : T0_init ⊆ (ctx.Act ∩ ctx.W 5) \ M5.biUnion id := by
    clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
    intro v hv
    have hvA := (mem_filter.mp hv).1; have hr_pos := (mem_filter.mp hv).2.1; have hr_eq := (mem_filter.mp hv).2.2
    have h2av := h2_le_av v hvA; have ⟨hr3, hr3_av4, _⟩ := hrem2_per_v v hvA
    have hr2 : rem2 v = 2 := by omega
    have hav2 : av_small v = 2 := by omega
    have htot := hav_tot v hvA; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    have hW5 : v ∈ ctx.W 5 := by by_contra h; rw [if_neg h] at htot; split_ifs at htot <;> omega
    have hnM5 : v ∉ M5.biUnion id := fun hm => by
      dsimp only [rem2, need0] at hr2; rw [if_pos hm] at hr2
      have hd2_eq : ctx.d3 v = 2 := by rw [if_pos hW5] at htot; split_ifs at htot <;> omega
      rw [hd2_eq] at hr2; split_ifs at hr2 <;> omega
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hW5⟩, hnM5⟩
  have hT0_le2 : T0_init.card ≤ 2 := by
    have h1 : T0_init.card ≤ miss5 := card_le_card hT0_sub_miss5
    rcases hmiss5_or with hm1 | ⟨hm2, _, _, _⟩
    · linarith only [h1, hm1]
    · linarith only [h1, hm2]
  have hT0_eq2 : T0_init.card = 2 →
      ∑ v ∈ ctx.Act, rem2 v ≤ 11 ∧ 6 ≤ ctx.Act.card ∧ (ctx.Act.filter fun v => rem2 v = 3).card ≤ 1 ∧
      ((ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3).card ≤ 3 ∨ ∑ v ∈ ctx.Act, rem2 v ≤ 9) ∧
      (ctx.Act.filter fun v => 1 ≤ rem2 v).card + (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card ≤ 8 := fun hT2 => by
    have hm2_ge : 2 ≤ miss5 := hT2 ▸ card_le_card hT0_sub_miss5
    have ⟨hm2, hin6, hd01_0, hh4⟩ : miss5 = 2 ∧ in_w5 = 6 ∧ d01_w5 = 0 ∧ hits5 = 4 := by
      rcases hmiss5_or with h1 | h2; linarith only [hm2_ge, h1]; exact h2
    have hsum_le11 : ∑ v ∈ ctx.Act, rem2 v ≤ 11 := hmain_arith.2.1 hm2
    have hU3_le1 : (ctx.Act.filter fun v => rem2 v = 3).card ≤ 1 := by
      have hsub : ctx.Act.filter (fun v => rem2 v = 3) ⊆ D1oS5 := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvA := (mem_filter.mp hv).1; have hr3 := (mem_filter.mp hv).2
        have hd1 : ctx.d3 v ≤ 1 := by dsimp only [rem2, need0] at hr3; have : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; split_ifs at hr3 <;> omega
        have hnW5 : v ∉ ctx.W 5 := fun hw => by
          have : 0 < d01_w5 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hw⟩, hd1⟩⟩; omega
        have hvS5 : v ∈ ctx.S 5 := by by_contra h; exact hnW5 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        have hne0 : ctx.d3 v ≠ 0 := fun h0 => hnW5 (hD0_W5 (mem_filter.mpr ⟨hvA, h0⟩))
        have hVO := hAct_part v hvA
        have hnV : v ∉ ctx.Vstar := fun hV => hnW5 (hD1v_W5 (mem_filter.mpr ⟨hvA, by omega, hV⟩))
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvS5⟩, by omega, by rwa [← not_not (a := v ∈ ctx.Out), ← hVO]⟩
      -- If D1oS5.card ≥ 2, raw ≥ 12 + 8 = 20 ⇒ contradicts raw ≤ 18 (since Act.card ≥ 6 ≠ 4)!
      have hD1o_le1 : D1oS5.card ≤ 1 := by
        have hraw18 : raw ≤ 18 := by
          rcases hconv.2 with h18 | ⟨_, _, _, hd2_0, _⟩
          · exact h18
          · exfalso
            have h2o : D2o.card = 0 := by
              have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2o ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
              linarith only [hle]
            have h2v : D2v.card = 0 := by
              have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2v ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
              linarith only [hle]
            linarith only [hAct_sum, hW5_S5_split, hin6, hD01_le4, h2o, h2v]
        linarith only [hraw18, hraw_eq, hAct_sum, hW5_S5_split, hS5_card_sum, hin6, hd01_0, hD01_W5_eq, hD1oS5_le]
      exact (card_le_card hsub).trans hD1o_le1
    have hr2_sub2 : (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3) ⊆
        ((ctx.Act ∩ ctx.W 5) \ M5.biUnion id) ∪ (D2vS5_Wr \ Mr.biUnion id) := by
      clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
      intro v hv
      have hvA := (mem_filter.mp hv).1; have hr2 := (mem_filter.mp hv).2.1; have hav3 := (mem_filter.mp hv).2.2
      by_cases hvW5 : v ∈ ctx.W 5
      · have hvnM5 : v ∉ M5.biUnion id := fun hm => by
          have hd2v : ctx.d3 v = 2 := by
            have hd2' : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
            by_contra hne; have : 0 < d01_w5 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW5⟩, by omega⟩⟩; omega
          dsimp only [rem2, need0] at hr2; rw [hd2v, if_pos hm] at hr2; split_ifs at hr2 <;> omega
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hvW5⟩, hvnM5⟩)
      · have hvS5 : v ∈ ctx.S 5 := by by_contra h; exact hvW5 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
        have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; have hVO := hAct_part v hvA
        have hne0 : ctx.d3 v ≠ 0 := fun h0 => hvW5 (hD0_W5 (mem_filter.mpr ⟨hvA, h0⟩))
        have hne1v : ¬(ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) := fun h1 => hvW5 (hD1v_W5 (mem_filter.mpr ⟨hvA, h1⟩))
        by_cases hV : v ∈ ctx.Vstar
        · have hne1 : ctx.d3 v ≠ 1 := fun h1 => hne1v ⟨h1, hV⟩
          have hd2v : ctx.d3 v = 2 := by omega
          have hvnMr : v ∉ Mr.biUnion id := fun hm => by dsimp only [rem2, need0] at hr2; rw [hd2v, if_pos hm] at hr2; split_ifs at hr2 <;> omega
          have hvWr : v ∈ ctx.W r.castSucc := by
            by_contra hnWr; have htot := hav_tot v hvA; rw [if_neg hnWr, if_neg hvW5, hd2v] at htot; omega
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨hvA, hvS5⟩, hvWr⟩, hd2v, hV⟩, hvnMr⟩)
        · exfalso
          have hvO : v ∈ ctx.Out := by rwa [← not_not (a := v ∈ ctx.Out), ← hVO]
          have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
          by_cases hd1 : ctx.d3 v = 1
          · have htot := hav_tot v hvA
            have hWr : v ∈ ctx.W r.castSucc := by
              by_contra hnWr; have hSrv : v ∈ ctx.S r.castSucc := by by_contra h; exact hnWr (mem_sdiff.mpr ⟨mem_univ _, h⟩)
              have hsub : ({r.castSucc, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hSrv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvS5⟩))
              have hc := card_le_card hsub; rw [card_pair hr_ne5, hSdeg v (fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)), hd1] at hc; omega
            rw [if_pos hWr, if_neg hvW5, hd1] at htot; omega
          · have hd2v : ctx.d3 v = 2 := by omega
            dsimp only [rem2, need0] at hr2; rw [hd2v, if_pos hvt] at hr2; split_ifs at hr2 <;> omega
    have hD2v_or : (D2vS5_Wr \ Mr.biUnion id).card ≤ 1 ∨ ∑ v ∈ ctx.Act, rem2 v ≤ 9 := by
      by_cases hle1 : D2vS5_Wr.card ≤ 1
      · exact Or.inl ((card_le_card sdiff_subset).trans hle1)
      · right
        have hge2 : 2 ≤ D2vS5_Wr.card := Nat.lt_of_not_ge hle1
        have hFr0 : Fr.card = 0 := by linarith only [hFr_eq, hD1vWr_le, hD01_W5_eq, hd01_0, hD1oS5_le]
        have hh1 : 1 ≤ hitsr := hMr_S5_2 (card_eq_zero.mp hFr0) (by change 2 ≤ S5_Wr.card; linarith only [hS5_Wr_eq, hge2])
        have h4act : 4 * ctx.Act.card + raw ≤ 52 := ctx.T2_act_raw_bound
        have hraw18 : raw ≤ 18 := by
          rcases hconv.2 with h18 | ⟨_, _, _, hd2_0, _⟩
          · exact h18
          · exfalso
            have h2o : D2o.card = 0 := by
              have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2o ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
              linarith only [hle]
            have h2v : D2v.card = 0 := by
              have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2v ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
              linarith only [hle]
            linarith only [hAct_sum, hW5_S5_split, hin6, hD01_le4, h2o, h2v]
        have hD1o_0 : D1oS5.card = 0 := by
          have hact8 := ctx.T2_act_card_le_eight
          linarith only [hW5_S5_split, hS5_card_sum, hin6, hD2vS5Wr_le, hge2, hact8]
        have ht2 : tight2.card = 2 := by rw [ht2_card]; exact min_eq_left (by linarith only [hW5_S5_split, hin6])
        have hact_le8 : ctx.Act.card ≤ 8 := by linarith only [h4act, hraw_eq, hAct_sum]
        linarith only [hsum_rem2_eq, hraw_eq, hAct_sum, hact_le8, hD01_W5_eq, hd01_0, hD1oS5_le, hD1o_0, ht2, hh4, hh1]
    have hT0_eq_miss5 : T0_init = (ctx.Act ∩ ctx.W 5) \ M5.biUnion id :=
      eq_of_subset_of_card_le hT0_sub_miss5 (by linarith only [hT2, hm2])
    have hActP_B23_le8 : (ctx.Act.filter fun v => 1 ≤ rem2 v).card + (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card ≤ 8 := by
      have hAct8 := ctx.T2_act_card_le_eight
      have hActP_sub : ctx.Act.filter (fun v => 1 ≤ rem2 v) ⊆ ctx.Act \ (tight2 ∩ ctx.W 5) := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvA := (mem_filter.mp hv).1; have hr1 := (mem_filter.mp hv).2
        refine mem_sdiff.mpr ⟨hvA, fun htw => ?_⟩
        have hvt := (mem_inter.mp htw).1; have hvW := (mem_inter.mp htw).2
        have hd2 : ctx.d3 v = 2 := by
          have : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
          by_contra hne2
          have : 0 < d01_w5 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW⟩, by omega⟩⟩; omega
        have hvM5 : v ∈ M5.biUnion id := by
          by_contra hnM5
          have hvT0 : v ∈ T0_init := hT0_eq_miss5.symm ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hvW⟩, hnM5⟩
          have hr_eq := (mem_filter.mp hvT0).2.2; have h2a := h2_le_av v hvA
          dsimp only [rem2, need0] at hr_eq; rw [hd2, if_pos hvt, if_neg hnM5] at hr_eq; omega
        dsimp only [rem2, need0] at hr1; rw [hd2, if_pos hvt, if_pos hvM5] at hr1; omega
      have hB23_sub : ctx.Act.filter (fun v => rem2 v = 2 ∧ av_small v = 3) ⊆ (ctx.Act ∩ ctx.S 5) \ tight2 := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvA := (mem_filter.mp hv).1; have hr2 := (mem_filter.mp hv).2.1; have hav3 := (mem_filter.mp hv).2.2
        have hvS5 : v ∈ ctx.S 5 := by
          by_contra hnS5
          have hvW : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hnS5⟩
          have hd2 : ctx.d3 v = 2 := by
            have : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
            by_contra hne2
            have : 0 < d01_w5 := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW⟩, by omega⟩⟩; omega
          have hnM5 : v ∉ M5.biUnion id := fun hm => by dsimp only [rem2, need0] at hr2; rw [hd2, if_pos hm] at hr2; split_ifs at hr2 <;> omega
          have hvT0 : v ∈ T0_init := hT0_eq_miss5.symm ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hvW⟩, hnM5⟩
          have hr_eq := (mem_filter.mp hvT0).2.2; omega
        have hnt2 : v ∉ tight2 := fun hvt => by
          have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
          have htot := hav_tot v hvA; have hnW5 : v ∉ ctx.W 5 := fun hw => (mem_sdiff.mp hw).2 hvS5
          rw [if_neg hnW5] at htot
          have hd2_eq : ctx.d3 v = 2 := by
            by_contra hne2
            have hd1 : ctx.d3 v = 1 := by
              have hne0 : ctx.d3 v ≠ 0 := fun h0 => hnW5 (hD0_W5 (mem_filter.mpr ⟨hvA, h0⟩))
              omega
            have hWr : v ∈ ctx.W r.castSucc := by
              by_contra hnWr
              have hSrv : v ∈ ctx.S r.castSucc := by by_contra h; exact hnWr (mem_sdiff.mpr ⟨mem_univ _, h⟩)
              have hsub : ({r.castSucc, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hSrv⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvS5⟩))
              have hc := card_le_card hsub; rw [card_pair hr_ne5, hSdeg v (fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)), hd1] at hc; omega
            rw [if_pos hWr, hd1] at htot; omega
          dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hvt] at hr2; split_ifs at hr2 <;> omega
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hvS5⟩, hnt2⟩
      have h1 := (card_le_card hActP_sub).trans (by rw [card_sdiff_of_subset (inter_subset_left.trans ht2_sub)])
      have h2 := (card_le_card hB23_sub).trans (by
        have hEq : (ctx.Act ∩ ctx.S 5) \ tight2 = (ctx.Act ∩ ctx.S 5) \ (tight2 ∩ ctx.S 5) := by
          ext x; simp only [mem_sdiff, mem_inter]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 h.1⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 ⟨h, h2⟩⟩⟩
        rw [hEq, card_sdiff_of_subset (fun x hx => mem_inter.mpr ⟨ht2_sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)])
      have ht_sp : (tight2 ∩ ctx.W 5).card + (tight2 ∩ ctx.S 5).card = tight2.card := by
        have hd : Disjoint (tight2 ∩ ctx.W 5) (tight2 ∩ ctx.S 5) :=
          disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hu : (tight2 ∩ ctx.W 5) ∪ (tight2 ∩ ctx.S 5) = tight2 := by
          ext x; simp only [mem_union, mem_inter, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => by rcases h with ⟨h1,_⟩ | ⟨h1,_⟩ <;> exact h1, fun h1 => by by_cases h : x ∈ ctx.S 5; exact Or.inr ⟨h1,h⟩; exact Or.inl ⟨h1,h⟩⟩
        rw [← card_union_of_disjoint hd, hu]
      have ht2 : tight2.card = 2 := by rw [ht2_card]; exact min_eq_left (by linarith only [hW5_S5_split, hin6])
      have hle_tW : (tight2 ∩ ctx.W 5).card ≤ ctx.Act.card := card_le_card (inter_subset_left.trans ht2_sub)
      have hle_tS : (tight2 ∩ ctx.S 5).card ≤ (ctx.Act ∩ ctx.S 5).card := card_le_card (fun x hx => mem_inter.mpr ⟨ht2_sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩)
      have h1' : (ctx.Act.filter fun v => 1 ≤ rem2 v).card + (tight2 ∩ ctx.W 5).card ≤ ctx.Act.card := by
        exact (Nat.add_le_add_right h1 _).trans (le_of_eq (Nat.sub_add_cancel hle_tW))
      have h2' : (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card + (tight2 ∩ ctx.S 5).card ≤ (ctx.Act ∩ ctx.S 5).card := by
        exact (Nat.add_le_add_right h2 _).trans (le_of_eq (Nat.sub_add_cancel hle_tS))
      linarith only [h1', h2', ht_sp, ht2, hW5_S5_split, hin6, hAct8]
    refine ⟨hsum_le11, by linarith only [hW5_S5_split, hin6], hU3_le1, ?_, hActP_B23_le8⟩
    rcases hD2v_or with h1 | h9
    · exact Or.inl ((card_le_card hr2_sub2).trans ((card_union_le _ _).trans (by linarith only [hm2, h1])))
    · exact Or.inr h9
  have hB23_le4 : (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3).card ≤ 4 := by
    let B23 := ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3
    let B23T0 := ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v ≤ 3
    have hB23T0_eq : B23T0 = B23 ∪ T0_init := by
      clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
      ext v; simp only [B23T0, B23, T0_init, mem_filter, mem_union]
      constructor
      · rintro ⟨hvA, hr2, hav3⟩
        have h2a := h2_le_av v hvA
        by_cases h3 : av_small v = 3; exact Or.inl ⟨hvA, hr2, h3⟩; exact Or.inr ⟨hvA, by omega, by omega⟩
      · rintro (⟨hvA, hr2, h3⟩ | ⟨hvA, hr1, heq⟩)
        · exact ⟨hvA, hr2, by omega⟩
        · have ⟨hr3, hr3_av4, _⟩ := hrem2_per_v v hvA; have h2a := h2_le_av v hvA
          exact ⟨hvA, by omega, by omega⟩
    have hB23_dj_T0 : Disjoint B23 T0_init := disjoint_left.mpr fun v h1 h2 => by
      clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
      have hvA := (mem_filter.mp h1).1; have hr2 := (mem_filter.mp h1).2.1; have h3 := (mem_filter.mp h1).2.2
      have heq := (mem_filter.mp h2).2.2; omega
    rcases hconv.2 with hraw18 | ⟨_, hd0_2, hd1_2, hd2_0, _⟩
    · let D1oW := (ctx.Act ∩ ctx.W 5 ∩ ctx.W r.castSucc).filter fun v => ctx.d3 v = 1 ∧ v ∈ ctx.Out
      have hD1oW_A1 : D1oW ⊆ Act1 := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvA := (mem_inter.mp (mem_inter.mp (mem_filter.mp hv).1).1).1; have hd1 := (mem_filter.mp hv).2.1
        refine mem_filter.mpr ⟨hvA, ?_⟩; dsimp only [rem1, need0]; rw [hd1]; split_ifs <;> omega
      have hD1oW_le : D1oW.card + D1oS5.card ≤ D1o.card := by
        have hsub : D1oW ⊆ D1o \ D1oS5 := fun v hv => by
          have hv1 := (mem_filter.mp hv).1; have hvA := (mem_inter.mp (mem_inter.mp hv1).1).1
          have hvW5 := (mem_inter.mp (mem_inter.mp hv1).1).2; have h2 := (mem_filter.mp hv).2
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvA, h2⟩, fun hS => (mem_sdiff.mp hvW5).2 (mem_inter.mp (mem_filter.mp hS).1).2⟩
        have hD1oS5_sub : D1oS5 ⊆ D1o := fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
        have hc := card_le_card hsub; rw [card_sdiff_of_subset hD1oS5_sub] at hc
        exact (Nat.add_le_add_right hc _).trans (le_of_eq (Nat.sub_add_cancel hD1oS5_le))
      have hFr_S5_DW_le4 : Fr.card + S5_Wr.card + D1oW.card ≤ 4 := by
        have hdj1 : Disjoint Fr S5_Wr := disjoint_left.mpr fun x hF hS => by
          have hxS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hS).1).1).2
          rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with ha | hb
          · exact hv0_na (ctx.T2_only_star_triples x (mem_filter.mp hF).2 a haL ha)
          · exact hv0_nb (ctx.T2_only_star_triples x (mem_filter.mp hF).2 b hbL hb)
        have hdj2 : Disjoint (Fr ∪ S5_Wr) D1oW := disjoint_left.mpr fun x h1 h2 => by
          have hxW5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2
          have hxd1 := (mem_filter.mp h2).2.1; have hxO := (mem_filter.mp h2).2.2
          rcases mem_union.mp h1 with hF | hS
          · rcases (mem_filter.mp hF).2 with h0 | ⟨_, hV⟩; linarith only [hxd1, h0]; exact (mem_sdiff.mp hxO).2 hV
          · exact (mem_sdiff.mp hxW5).2 (mem_inter.mp (mem_inter.mp (mem_filter.mp hS).1).1).2
        have hWr4 : (ctx.W r.castSucc).card = 4 := by change (univ \ ctx.S r.castSucc).card = 4; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr]
        rw [← card_union_of_disjoint hdj1, ← card_union_of_disjoint hdj2]
        exact (card_le_card (union_subset (union_subset (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2)
          (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2)) (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).2))).trans (le_of_eq hWr4)
      have hB23_Wr_sub : B23.filter (fun v => v ∈ ctx.W r.castSucc) ⊆ D1v_Wr ∪ ((D1oW ∪ D2vS5_Wr) \ Mr.biUnion id) := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvB := (mem_filter.mp hv).1; have hvWr := (mem_filter.mp hv).2
        have hvA := (mem_filter.mp hvB).1; have hr2 := (mem_filter.mp hvB).2.1; have hav3 := (mem_filter.mp hvB).2.2
        have htot := hav_tot v hvA; rw [if_pos hvWr] at htot
        have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; have hVO := hAct_part v hvA
        by_cases hvW5 : v ∈ ctx.W 5
        · rw [if_pos hvW5] at htot
          have hd1 : ctx.d3 v = 1 := by omega
          by_cases hV : v ∈ ctx.Vstar
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvWr⟩, hd1, hV⟩)
          · have hvO : v ∈ ctx.Out := by rwa [← not_not (a := v ∈ ctx.Out), ← hVO]
            have hvt : v ∈ tight2 := hOA (mem_inter.mpr ⟨hvO, hvA⟩)
            have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hvW5⟩) (by omega)
            have hnMr : v ∉ Mr.biUnion id := fun hmr => by dsimp only [rem2, need0] at hr2; rw [hd1, if_pos hvt, if_pos hm5, if_pos hmr] at hr2; omega
            exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨hvA, hvW5⟩, hvWr⟩, hd1, hvO⟩), hnMr⟩)
        · rw [if_neg hvW5] at htot
          have hd2_eq : ctx.d3 v = 2 := by omega
          have hvS5 : v ∈ ctx.S 5 := by by_contra h; exact hvW5 (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          have hvV : v ∈ ctx.Vstar := by
            by_contra hnV; have hvO : v ∈ ctx.Out := by rwa [← not_not (a := v ∈ ctx.Out), ← hVO]
            have hvt := hOA (mem_inter.mpr ⟨hvO, hvA⟩); dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hvt] at hr2; omega
          have hnMr : v ∉ Mr.biUnion id := fun hmr => by dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hmr] at hr2; split_ifs at hr2 <;> omega
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨hvA, hvS5⟩, hvWr⟩, hd2_eq, hvV⟩), hnMr⟩)
      have hB23_Sr_sub : B23.filter (fun v => v ∉ ctx.W r.castSucc) ⊆ (ctx.Act ∩ ctx.W 5) \ M5.biUnion id := fun v hv => by
        clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
        have hvB := (mem_filter.mp hv).1; have hnWr := (mem_filter.mp hv).2
        have hvA := (mem_filter.mp hvB).1; have hr2 := (mem_filter.mp hvB).2.1; have hav3 := (mem_filter.mp hvB).2.2
        have htot := hav_tot v hvA; rw [if_neg hnWr] at htot
        have hW5 : v ∈ ctx.W 5 := by by_contra h; rw [if_neg h] at htot; have : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; omega
        have hd2_eq : ctx.d3 v = 2 := by rw [if_pos hW5] at htot; omega
        have hnM5 : v ∉ M5.biUnion id := fun hm => by dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hm] at hr2; split_ifs at hr2 <;> omega
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hW5⟩, hnM5⟩
      have hB23Sr_dj_T0 : Disjoint (B23.filter fun v => v ∉ ctx.W r.castSucc) T0_init :=
        disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hB23_dj_T0 (mem_filter.mp h1).1 h2
      have hB23_Sr_T0_le : (B23.filter fun v => v ∉ ctx.W r.castSucc).card + T0_init.card ≤ miss5 := by
        rw [← card_union_of_disjoint hB23Sr_dj_T0]
        exact card_le_card (union_subset hB23_Sr_sub hT0_sub_miss5)
      have hB23_sp := card_filter_add_card_filter_not (s := B23) (p := fun v => v ∈ ctx.W r.castSucc)
      have hB23T0_card : B23T0.card = B23.card + T0_init.card := by rw [hB23T0_eq, card_union_of_disjoint hB23_dj_T0]
      have hWr_notMr_le : ((D1oW ∪ D2vS5_Wr) \ Mr.biUnion id).card + hitsr ≤ 4 := by
        have hsub : (D1oW ∪ D2vS5_Wr) \ Mr.biUnion id ⊆ ctx.W r.castSucc \ (Act1 ∩ Mr.biUnion id) := fun v hv => by
          have hv1 := (mem_sdiff.mp hv).1; have hnm := (mem_sdiff.mp hv).2
          refine mem_sdiff.mpr ⟨?_, fun hm => hnm (mem_inter.mp hm).2⟩
          rcases mem_union.mp hv1 with h | h; exact (mem_inter.mp (mem_filter.mp h).1).2; exact (mem_inter.mp (mem_filter.mp h).1).2
        have hsub_Wr : Act1 ∩ Mr.biUnion id ⊆ ctx.W r.castSucc := fun v hv => by
          obtain ⟨e, he, hve⟩ := mem_biUnion.mp (mem_inter.mp hv).2
          exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMrE he)).1).2 hve hS⟩
        have hWr4 : (ctx.W r.castSucc).card = 4 := by change (univ \ ctx.S r.castSucc).card = 4; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr]
        have hc := card_le_card hsub; rw [card_sdiff_of_subset hsub_Wr, hWr4] at hc
        have hle4 : hitsr ≤ 4 := (card_le_card hsub_Wr).trans (le_of_eq hWr4)
        exact (Nat.add_le_add_right hc hitsr).trans (le_of_eq (Nat.sub_add_cancel hle4))
      have hb1 : B23T0.card + hitsr ≤ D1v_Wr.card + 4 + miss5 := by
        have h1 := (card_le_card hB23_Wr_sub).trans (card_union_le _ _)
        linarith only [h1, hWr_notMr_le, hB23_Sr_T0_le, hB23_sp, hB23T0_card]
      have hb2 : B23T0.card ≤ D1v_Wr.card + D1oW.card + D2vS5_Wr.card + miss5 := by
        have h1 := (card_le_card hB23_Wr_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card sdiff_subset).trans (card_union_le _ _)) _))
        linarith only [h1, hB23_Sr_T0_le, hB23_sp, hB23T0_card]
      have hb3 : B23T0.card + tight2.card ≤ ctx.Act.card + D1oW.card := by
        have hsub : B23T0 ⊆ (ctx.Act \ tight2) ∪ D1oW := fun v hv => by
          clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hS5_card_sum hW5_S5_split hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hmiss5_or ht2_card hmain_arith
          by_cases hvt : v ∈ tight2
          · refine mem_union_right _ ?_
            have hvA := (mem_filter.mp hv).1; have hr2 := (mem_filter.mp hv).2.1; have hav3 := (mem_filter.mp hv).2.2
            have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2; have hVO := hAct_part v hvA
            have htot := hav_tot v hvA; have h2a := h2_le_av v hvA
            have hd1 : ctx.d3 v = 1 := by
              by_contra hne1
              interval_cases hdv : ctx.d3 v
              · split_ifs at htot <;> omega
              · exact hne1 rfl
              · dsimp only [rem2, need0] at hr2; rw [hdv, if_pos hvt] at hr2; split_ifs at hr2 <;> omega
            have hvW5 : v ∈ ctx.W 5 := by
              by_contra hnW5; rw [if_neg hnW5, hd1] at htot; split_ifs at htot <;> omega
            have hvWr : v ∈ ctx.W r.castSucc := by
              by_contra hnWr; rw [if_neg hnWr, if_pos hvW5, hd1] at htot; omega
            have hvO : v ∈ ctx.Out := by
              by_contra hnO; have hV : v ∈ ctx.Vstar := (hVO.mpr hnO)
              have hm5 := hM5_D01 v (mem_inter.mpr ⟨hvA, hvW5⟩) (by omega)
              have hmr := hMr_Fr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvWr⟩, Or.inr ⟨hd1, hV⟩⟩)
              dsimp only [rem2, need0] at hr2; rw [hd1, if_pos hvt, if_pos hm5, if_pos hmr] at hr2; omega
            exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨hvA, hvW5⟩, hvWr⟩, hd1, hvO⟩
          · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hv).1, hvt⟩)
        have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_sdiff_of_subset ht2_sub]))
        have htl := card_le_card ht2_sub
        have hle_sub : ctx.Act.card - tight2.card + tight2.card = ctx.Act.card := Nat.sub_add_cancel htl
        linarith only [hc, hle_sub]
      have ⟨hDW_S5, _, hDW_f2sd, hDW_f2d2⟩ := hMr_d1o_wr D1oW hD1oW_A1 Subset.rfl
      have hA1Wr_ge : Fr.card + S5_Wr.card + D1oW.card ≤ (Act1 ∩ ctx.W r.castSucc).card := by
        have hdj1 : Disjoint Fr S5_Wr := disjoint_left.mpr fun x hF hS => by
          have hxS5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp hS).1).1).2
          rw [hS5_eq] at hxS5; rcases mem_union.mp hxS5 with ha | hb
          · exact hv0_na (ctx.T2_only_star_triples x (mem_filter.mp hF).2 a haL ha)
          · exact hv0_nb (ctx.T2_only_star_triples x (mem_filter.mp hF).2 b hbL hb)
        have hdj2 : Disjoint (Fr ∪ S5_Wr) D1oW := disjoint_left.mpr fun x h1 h2 => by
          have hxW5 := (mem_inter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2
          have hxd1 := (mem_filter.mp h2).2.1; have hxO := (mem_filter.mp h2).2.2
          rcases mem_union.mp h1 with hF | hS
          · rcases (mem_filter.mp hF).2 with h0 | ⟨_, hV⟩; linarith only [hxd1, h0]; exact (mem_sdiff.mp hxO).2 hV
          · exact (mem_sdiff.mp hxW5).2 (mem_inter.mp (mem_inter.mp (mem_filter.mp hS).1).1).2
        rw [← card_union_of_disjoint hdj1, ← card_union_of_disjoint hdj2]
        exact card_le_card (union_subset (union_subset
          (fun x hx => mem_inter.mpr ⟨hFr_sub_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩)
          (fun x hx => mem_inter.mpr ⟨hS5_sub_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩))
          (fun x hx => mem_inter.mpr ⟨hD1oW_A1 hx, (mem_inter.mp (mem_filter.mp hx).1).2⟩))
      have hA1Wr_le4 : (Act1 ∩ ctx.W r.castSucc).card ≤ 4 :=
        (card_le_card inter_subset_right).trans (by change (univ \ ctx.S r.castSucc).card ≤ 4; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr])
      exact T2_b23_le4_arith D0.card D1o.card D2o.card D1v.card D2v.card
        D1oS5.card D2oS5.card D2vS5.card D1v_Wr.card D2vS5_Wr.card D1oW.card
        ctx.Act.card raw tight2.card hits5 miss5 in_w5 d01_w5 Fr.card S5_Wr.card hitsr B23T0.card
        hraw18 (by linarith only [hAct_sum]) hraw_eq (by linarith only [hOA_eq_sum, hOA_le2]) hD01_le4 hD1oS5_le hD2oS5_le hD2vS5_le
        (by linarith only [hW5_S5_split, hS5_card_sum]) hAct_W5_le6 hD01_W5_eq hD1vWr_le hD2vS5Wr_le hD1oW_le hFr_eq hS5_Wr_eq hFr_S5_DW_le4
        ht2_card hmiss5_or hhitsr_ge_Fr
        (fun h1 h2 => hMr_Fr_S5_2 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) h2)
        (fun h0 h2 => hMr_S5_2 (card_eq_zero.mp h0) h2)
        (fun h3 h4 => hMr_fr3_4 h3 (by linarith only [h4, hA1Wr_ge, hA1Wr_le4])) hMr_fr2_s2
        (fun h2 h1s h1d => hDW_f2sd h2 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1s)) (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1d)))
        hDW_f2d2
        (fun h1 h2 => hDW_S5 (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) (card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2)))
        ctx.T2_act_raw_bound hb1 hb2 hb3
    · have hD0_2 : D0.card ≤ 2 := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)).trans (le_of_eq hd0_2)
      have hD2o_0 : D2o.card = 0 := by
        have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2o ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
        linarith only [hle]
      have hD2v_0 : D2v.card = 0 := by
        have hle := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩ : D2v ⊆ univ.filter fun v => ctx.d3 v = 2)).trans (le_of_eq hd2_0)
        linarith only [hle]
      have hB_le : B23T0.card ≤ ctx.Act.card := card_le_card (filter_subset _ _)
      change B23T0.card ≤ 4
      linarith only [hB_le, hAct_sum, hD01_le4, hD2o_0, hD2v_0]
  clear hsum_rem2_eq hAct_sum hraw_eq hOA_eq_sum hOA_le2 hD01_le4 hS5_card_sum hW5_S5_split hAct_W5_le6 hAct_S5_le6 hD1oS5_le hD2oS5_le hD2vS5_le hD1vWr_le hD2vS5Wr_le hD01_W5_eq hSr2_bound hFr_eq hS5_Wr_eq hFr_S5_le4 hhits5_eq hhits5_ge_d01 hhitsr_ge_Fr ht2_card
  have hWr4_eq : (ctx.W r.castSucc).card = 4 := by
    change (univ \ ctx.S r.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr]
  have hAv2_sub_Wr : ctx.Act.filter (fun v => av_small v = 2) ⊆ ctx.W r.castSucc := fun v hv => by
    have hvA := (mem_filter.mp hv).1; have hav2 := (mem_filter.mp hv).2
    have htot := hav_tot v hvA; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    by_contra hnWr; rw [if_neg hnWr] at htot; split_ifs at htot <;> omega
  have hAv2_le4 : (ctx.Act.filter fun v => av_small v = 2).card ≤ 4 :=
    (card_le_card hAv2_sub_Wr).trans (le_of_eq hWr4_eq)
  have hWr_r2_bound : (ctx.Act.filter fun v => av_small v = 2).card +
      (ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3).card +
      T0_init.card ≤ 4 + (if ∑ v ∈ ctx.Act, rem2 v ≤ 11 then 2 else 1) := by
    let A2 := ctx.Act.filter fun v => av_small v = 2
    let B23 := ctx.Act.filter fun v => rem2 v = 2 ∧ av_small v = 3
    let B23_Wr := B23.filter fun v => v ∈ ctx.W r.castSucc
    let B23_Sr := B23.filter fun v => v ∉ ctx.W r.castSucc
    have hB23_sp : B23_Wr.card + B23_Sr.card = B23.card := card_filter_add_card_filter_not _
    have hdj_Wr : Disjoint A2 B23_Wr := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp (mem_filter.mp h2).1).2.2; omega
    have hsub_Wr : A2 ∪ B23_Wr ⊆ ctx.W r.castSucc := union_subset hAv2_sub_Wr (fun v hv => (mem_filter.mp hv).2)
    have hWr_sum : A2.card + B23_Wr.card ≤ 4 := by
      rw [← card_union_of_disjoint hdj_Wr]; exact (card_le_card hsub_Wr).trans (le_of_eq hWr4_eq)
    have hB23_Sr_sub_miss5 : B23_Sr ⊆ (ctx.Act ∩ ctx.W 5) \ M5.biUnion id := fun v hv => by
      have hvB := (mem_filter.mp hv).1; have hnWr := (mem_filter.mp hv).2
      have hvA := (mem_filter.mp hvB).1; have hr2 := (mem_filter.mp hvB).2.1; have hav3 := (mem_filter.mp hvB).2.2
      have htot := hav_tot v hvA; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      rw [if_neg hnWr] at htot
      have hW5 : v ∈ ctx.W 5 := by by_contra h; rw [if_neg h] at htot; omega
      have hd2_eq : ctx.d3 v = 2 := by rw [if_pos hW5] at htot; omega
      have hnM5 : v ∉ M5.biUnion id := fun hm => by
        dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hm] at hr2; split_ifs at hr2 <;> omega
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hW5⟩, hnM5⟩
    have hdj_m5 : Disjoint B23_Sr T0_init := disjoint_left.mpr fun v h1 h2 => by
      have hav3 := (mem_filter.mp (mem_filter.mp h1).1).2.2
      have hvA := (mem_filter.mp h2).1; have hr_eq := (mem_filter.mp h2).2.2
      have ⟨hr3, hr3_av4, _⟩ := hrem2_per_v v hvA; have := h2_le_av v hvA; omega
    have hm5_sum : B23_Sr.card + T0_init.card ≤ miss5 := by
      rw [← card_union_of_disjoint hdj_m5]
      exact card_le_card (union_subset hB23_Sr_sub_miss5 hT0_sub_miss5)
    have hm5_bound : miss5 ≤ if ∑ v ∈ ctx.Act, rem2 v ≤ 11 then 2 else 1 := by
      rcases hmiss5_or with hm1 | ⟨hm2, _, _, _⟩
      · split_ifs <;> linarith only [hm1]
      · rw [if_pos (hmain_arith.2.1 hm2)]; exact le_of_eq hm2
    change A2.card + B23.card + T0_init.card ≤ _
    linarith only [hWr_sum, hm5_sum, hm5_bound, hB23_sp]
  have hT0_t2_bound : T0_init.card + ((ctx.Act.filter fun v => 1 ≤ rem2 v ∧ av_small v = 2) ∩ tight2).card ≤
      if ∑ v ∈ ctx.Act, rem2 v ≤ 11 then 2 else 1 := by
    let A2t := (ctx.Act.filter fun v => 1 ≤ rem2 v ∧ av_small v = 2) ∩ tight2
    have hA2t_sub_m5 : A2t ⊆ (ctx.Act ∩ ctx.W 5) \ M5.biUnion id := fun v hv => by
      have hvF := (mem_inter.mp hv).1; have hvt := (mem_inter.mp hv).2
      have hvA := (mem_filter.mp hvF).1; have hr1 := (mem_filter.mp hvF).2.1; have hav2 := (mem_filter.mp hvF).2.2
      have htot := hav_tot v hvA; have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      have hW5 : v ∈ ctx.W 5 := by by_contra h; rw [if_neg h] at htot; split_ifs at htot <;> omega
      have hd2_eq : ctx.d3 v = 2 := by rw [if_pos hW5] at htot; split_ifs at htot <;> omega
      have hnM5 : v ∉ M5.biUnion id := fun hm => by
        dsimp only [rem2, need0] at hr1; rw [hd2_eq, if_pos hvt, if_pos hm] at hr1; omega
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvA, hW5⟩, hnM5⟩
    have hdj : Disjoint T0_init A2t := disjoint_left.mpr fun v h1 h2 => by
      have hvA := (mem_filter.mp h1).1; have hr_eq := (mem_filter.mp h1).2.2
      have ⟨hr3, hr3_av4, _⟩ := hrem2_per_v v hvA; have h2a := h2_le_av v hvA
      have hr2 : rem2 v = 2 := by omega
      have hvt := (mem_inter.mp h2).2
      have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
      have htot := hav_tot v hvA; have hav2 : av_small v = 2 := by omega
      have hW5 : v ∈ ctx.W 5 := by by_contra h; rw [if_neg h] at htot; split_ifs at htot <;> omega
      have hd2_eq : ctx.d3 v = 2 := by rw [if_pos hW5] at htot; split_ifs at htot <;> omega
      dsimp only [rem2, need0] at hr2; rw [hd2_eq, if_pos hvt] at hr2; omega
    have hm5_le : T0_init.card + A2t.card ≤ miss5 := by
      rw [← card_union_of_disjoint hdj]
      exact card_le_card (union_subset hT0_sub_miss5 hA2t_sub_m5)
    change T0_init.card + A2t.card ≤ _
    rcases hmiss5_or with hm1 | ⟨hm2, _, _, _⟩
    · split_ifs <;> linarith only [hm5_le, hm1]
    · rw [if_pos (hmain_arith.2.1 hm2)]; linarith only [hm5_le, hm2]
  have hS_le5 : ∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), (ctx.Act ∩ ctx.S c.castSucc).card ≤ 5 := fun c hc => by
    have hv0S : ctx.v0 ∈ ctx.S c.castSucc := by
      have := ctx.hS_cov ⟨ctx.sOf c, ctx.hsOf_mem c⟩ (ctx.hsOf_v0 c); rwa [ctx.hsOf_c3 c] at this
    have hsub : ctx.Act ∩ ctx.S c.castSucc ⊆ (ctx.S c.castSucc).erase ctx.v0 := fun x hx =>
      mem_erase.mpr ⟨fun h => ctx.T2_v0_not_mem_Act (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv0S, hSc_all c hc])
  have hW_le7 : ∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), (ctx.Act \ ctx.S c.castSucc).card ≤ 7 := fun c hc => by
    have hsub : ctx.Act \ ctx.S c.castSucc ⊆ ctx.W c.castSucc := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    have hW7 : (ctx.W c.castSucc).card = 7 := by
      change (univ \ ctx.S c.castSucc).card = 7
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc_all c hc]
    exact (card_le_card hsub).trans (le_of_eq hW7)
  have hinter_le2 : ∀ x ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), ∀ y ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), x ≠ y →
      ((ctx.Act \ tight2) ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 2 ∧
      (ctx.Act ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 3 := fun x hx y hy hxy => by
    have h2 : ((ctx.Act \ tight2) ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 2 := by
      have hsub : (ctx.Act \ tight2) ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc ⊆
          (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.S x.castSucc ∧ v ∈ ctx.S y.castSucc := by
        intro v hv
        have hvAt := (mem_inter.mp (mem_inter.mp hv).1).1; have hvSx := (mem_inter.mp (mem_inter.mp hv).1).2; have hvSy := (mem_inter.mp hv).2
        have hvA := (mem_sdiff.mp hvAt).1; have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
        have hd2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
        have hge2 : 2 ≤ ctx.d3 v := by
          have hsub2 : ({x.castSucc, y.castSucc} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hvSx⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvSy⟩))
          have := card_le_card hsub2; rw [card_pair (fun h => hxy (Fin.castSucc_injective 5 h)), hSdeg v hvv0] at this; exact this
        exact mem_filter.mpr ⟨hvAt, by omega, hvSx, hvSy⟩
      exact (card_le_card hsub).trans (ctx.inter_two_small_d2_le2 hSsum hOA x y hxy (hSc_all x hx) (hSc_all y hy))
    have h3 : (ctx.Act ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc).card ≤ 3 := by
      have hSeq := (ctx.S_eq_biUnion_color_class hSsum).1
      have hex_t : ∀ c : Fin 5, (ctx.S c.castSucc).card = 6 →
          ∃ t : Finset (Fin 13), ∃ ht : t ∈ ctx.L3, ctx.c3 ⟨t, ht⟩ = c.castSucc ∧ ctx.S c.castSucc = ctx.sOf c ∪ t := fun c hSc6 => by
        let Cc := (ctx.L.filter fun b => 3 ≤ b.card).attach.filter fun A => ctx.c3 A = c.castSucc
        have hCc_pw : (Cc : Set ↑(ctx.L.filter fun b => 3 ≤ b.card)).PairwiseDisjoint fun A => A.1 := by
          intro A hA B hB hne; dsimp only [Function.onFun]
          by_contra hndj; rw [not_disjoint_iff] at hndj; obtain ⟨z, hzA, hzB⟩ := hndj
          exact ctx.hc3 A B hne ⟨z, mem_inter.mpr ⟨hzA, hzB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
        have hSc_bi : ctx.S c.castSucc = Cc.biUnion fun A => A.1 := hSeq c.castSucc
        have hCc2 : Cc.card = 2 := by
          have h1 := congrArg Finset.card hSc_bi; rw [hSc6, card_biUnion hCc_pw] at h1
          have h2' : ∑ A ∈ Cc, A.1.card = 3 * Cc.card := by
            calc ∑ A ∈ Cc, A.1.card = ∑ _A ∈ Cc, 3 := sum_congr rfl fun A _ => ctx.hcard3 A.1 A.2
              _ = 3 * Cc.card := by rw [sum_const, smul_eq_mul, mul_comm]
          omega
        have hs_in : (⟨ctx.sOf c, ctx.hsOf_mem c⟩ : ↑(ctx.L.filter fun b => 3 ≤ b.card)) ∈ Cc :=
          mem_filter.mpr ⟨mem_attach _ _, ctx.hsOf_c3 c⟩
        obtain ⟨T, hT_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hs_in, hCc2] : (Cc.erase ⟨ctx.sOf c, ctx.hsOf_mem c⟩).card = 1)
        have hTM : T ∈ Cc := mem_of_mem_erase (hT_eq ▸ mem_singleton_self T)
        have hCc_eq : Cc = {⟨ctx.sOf c, ctx.hsOf_mem c⟩, T} := by rw [← insert_erase hs_in, hT_eq]
        exact ⟨T.1, T.2, (mem_filter.mp hTM).2, by rw [hSc_bi, hCc_eq, biUnion_insert, singleton_biUnion]⟩
      obtain ⟨tx, htxL, htxc, hSx_eq⟩ := hex_t x (hSc_all x hx)
      obtain ⟨ty, htyL, htyc, hSy_eq⟩ := hex_t y (hSc_all y hy)
      have hsub : ctx.Act ∩ ctx.S x.castSucc ∩ ctx.S y.castSucc ⊆
          (ctx.sOf x ∩ ty) ∪ (tx ∩ ctx.sOf y) ∪ (tx ∩ ty) := by
        intro v hv
        have hvA := (mem_inter.mp (mem_inter.mp hv).1).1; have hvSx := (mem_inter.mp (mem_inter.mp hv).1).2; have hvSy := (mem_inter.mp hv).2
        have hvv0 : v ≠ ctx.v0 := fun h => ctx.T2_v0_not_mem_Act (h ▸ hvA)
        rw [hSx_eq] at hvSx; rw [hSy_eq] at hvSy
        rcases mem_union.mp hvSx with hx1 | hx2 <;> rcases mem_union.mp hvSy with hy1 | hy2
        · exfalso
          have hsub2 : ({ctx.v0, v} : Finset (Fin 13)) ⊆ ctx.sOf x ∩ ctx.sOf y :=
            insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 x, ctx.hsOf_v0 y⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1, hy1⟩))
          have := (card_le_card hsub2).trans (ctx.hlin3 _ (ctx.hsOf_mem x) _ (ctx.hsOf_mem y) (fun h => hxy (ctx.hsOf_inj h)))
          rw [card_pair hvv0.symm] at this; omega
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx1, hy2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx2, hy1⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hx2, hy2⟩)
      have hne1 : ctx.sOf x ≠ ty := fun h => hxy (Fin.castSucc_injective 5 ((ctx.hsOf_c3 x).symm.trans ((congrArg ctx.c3 (Subtype.ext h)).trans htyc)))
      have hne2 : tx ≠ ctx.sOf y := fun h => hxy (Fin.castSucc_injective 5 (htxc.symm.trans ((congrArg ctx.c3 (Subtype.ext h)).trans (ctx.hsOf_c3 y))))
      have hne3 : tx ≠ ty := fun h => hxy (Fin.castSucc_injective 5 (htxc.symm.trans ((congrArg ctx.c3 (Subtype.ext h)).trans htyc)))
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
        (ctx.hlin3 _ (ctx.hsOf_mem x) ty htyL hne1) (ctx.hlin3 tx htxL _ (ctx.hsOf_mem y) hne2)))
        (ctx.hlin3 tx htxL ty htyL hne3)))
    exact ⟨h2, h3⟩
  exact ⟨M5, hM5K, Mr, hMrE, hM5m, hMrm,
    fun v hv => (hrem2_per_v v hv).1, h2_le_av, fun v hv => (hrem2_per_v v hv).2.2,
    fun v hv => (hrem2_per_v v hv).2.1, hmain_arith.1, hU3_bound, hT0_le2, hT0_eq2, hB23_le4,
    hAv2_le4, hWr_r2_bound, hT0_t2_bound, hS_le5, hW_le7, hinter_le2⟩

end Star5K6Ctx

def H1 : Prop :=
∀ (S : Fin 4 → Finset (Fin 13)) (E : Fin 4 → Finset (Finset (Fin 13))) (A : Finset (Fin 13)) (r : Fin 13 → ℕ),
  let av := fun v => (if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)
  A.card ≤ 4 →
  (∀ i, (S i).card = 6 ∧ ∀ e ∈ E i, e.card = 2 ∧ Disjoint e (S i)) →
  (∀ i, ∀ v ∈ A \ S i, 1 ≤ r v → r v + 1 ≤ ((E i).filter fun e => v ∈ e).card) →
  (∀ v ∈ A, r v ≤ 3 ∧ 2 ≤ av v ∧ r v ≤ av v ∧ (r v = 3 → av v = 4)) →
  (A.filter fun v => 1 ≤ r v ∧ r v = av v).card ≤ 1 →
  ∃ M : Fin 4 → Finset (Finset (Fin 13)),
    (∀ i, M i ⊆ E i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    ∀ v ∈ A, r v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0

def H2 : Prop :=
∀ (S : Fin 4 → Finset (Fin 13)) (E : Fin 4 → Finset (Finset (Fin 13))) (A t2 : Finset (Fin 13)) (r : Fin 13 → ℕ),
  let av := fun v => (if v ∉ S 0 then 1 else 0) + (if v ∉ S 1 then 1 else 0) + (if v ∉ S 2 then 1 else 0) + (if v ∉ S 3 then 1 else 0)
  5 ≤ A.card → A.card ≤ 8 →
  (∀ i, (S i).card = 6 ∧ ∀ e ∈ E i, e.card = 2 ∧ Disjoint e (S i)) →
  (∀ i, ∀ v ∈ A \ S i, 1 ≤ r v → r v + 1 ≤ ((E i).filter fun e => v ∈ e).card) →
  (∀ v ∈ A, r v ≤ 3 ∧ 2 ≤ av v ∧ r v ≤ av v ∧ (r v = 3 → av v = 4)) →
  ∑ v ∈ A, r v ≤ 13 → (A.filter fun v => r v = 3).card ≤ 3 →
  (A.filter fun v => 1 ≤ r v ∧ r v = av v).card ≤ 2 →
  ((A.filter fun v => 1 ≤ r v ∧ r v = av v).card = 2 →
    ∑ v ∈ A, r v ≤ 11 ∧ 6 ≤ A.card ∧ (A.filter fun v => r v = 3).card ≤ 1 ∧
    ((A.filter fun v => r v = 2 ∧ av v ≤ 3).card ≤ 3 ∨ ∑ v ∈ A, r v ≤ 9) ∧
    (A.filter fun v => 1 ≤ r v).card + (A.filter fun v => r v = 2 ∧ av v = 3).card ≤ 8) →
  (A.filter fun v => r v = 2 ∧ av v ≤ 3).card ≤ 4 →
  (A.filter fun v => av v = 2).card ≤ 4 →
  (A.filter fun v => av v = 2).card + (A.filter fun v => r v = 2 ∧ av v = 3).card +
    (A.filter fun v => 1 ≤ r v ∧ r v = av v).card ≤ 4 + (if ∑ v ∈ A, r v ≤ 11 then 2 else 1) →
  (A.filter fun v => 1 ≤ r v ∧ r v = av v).card + ((A.filter fun v => 1 ≤ r v ∧ av v = 2) ∩ t2).card ≤
    (if ∑ v ∈ A, r v ≤ 11 then 2 else 1) →
  (∀ i, (A ∩ S i).card ≤ 5 ∧ (A \ S i).card ≤ 7) →
  (∀ i j, i ≠ j → ((A \ t2) ∩ S i ∩ S j).card ≤ 2 ∧ (A ∩ S i ∩ S j).card ≤ 3) →
  ∃ M : Fin 4 → Finset (Finset (Fin 13)),
    (∀ i, M i ⊆ E i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
    ∀ v ∈ A, r v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hHas
  obtain ⟨c3, S, hc3, hS_cov, hS_star, hv0S5, r, hSr, hS_other, hS5⟩ := hHas
  have hc3_ne5 : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ ≠ Fin.last 5 := fun c heq => by
    have hv0S : v0 ∈ S (c3 ⟨sOf c, hsOf_mem c⟩) := hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c)
    rw [heq] at hv0S
    exact hv0S5 hv0S
  let g : Fin 5 → Fin 5 := fun c => (c3 ⟨sOf c, hsOf_mem c⟩).castPred (hc3_ne5 c)
  have hg_inj : Function.Injective g := fun c1 c2 h => by
    have hval : c3 ⟨sOf c1, hsOf_mem c1⟩ = c3 ⟨sOf c2, hsOf_mem c2⟩ := by
      have hh := congrArg Fin.castSucc h
      simpa [g, Fin.castSucc_castPred] using hh
    by_contra hne
    have hneS : (⟨sOf c1, hsOf_mem c1⟩ : ↑L3) ≠ ⟨sOf c2, hsOf_mem c2⟩ := fun hs =>
      hne (hsOf_inj (congrArg Subtype.val hs))
    exact hc3 _ _ hneS ⟨v0, mem_inter.mpr ⟨hsOf_v0 c1, hsOf_v0 c2⟩⟩ hval
  let geq : Fin 5 ≃ Fin 5 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let sOf' : Fin 5 → Finset (Fin 13) := fun c => sOf (geq.symm c)
  have hsOf'_mem : ∀ c, sOf' c ∈ L3 := fun c => hsOf_mem (geq.symm c)
  have hsOf'_v0 : ∀ c, v0 ∈ sOf' c := fun c => hsOf_v0 (geq.symm c)
  have hsOf'_inj : Function.Injective sOf' := hsOf_inj.comp geq.symm.injective
  have hStar'_eq : L3.filter (fun b => v0 ∈ b) = univ.image sOf' := by
    rw [hStar_eq]
    ext b; simp only [mem_image, mem_univ, true_and, sOf']
    exact ⟨fun ⟨c, hc⟩ => ⟨geq c, by simpa using hc⟩, fun ⟨c, hc⟩ => ⟨geq.symm c, hc⟩⟩
  have hsOf'_c3 : ∀ c : Fin 5, c3 ⟨sOf' c, hsOf'_mem c⟩ = c.castSucc := fun c => by
    have hh1 : g (geq.symm c) = c := geq.apply_symm_apply c
    have hh2 := congrArg Fin.castSucc hh1
    simpa [g, sOf', Fin.castSucc_castPred] using hh2
  let ctx : Star5K6Ctx :=
    { L := L, hsize := hsize, hlin := hlin, hcov := hcov, hb3 := hb3, hL13 := hL13, hd5 := hd5,
       v0 := v0, sOf := sOf', hsOf_mem := hsOf'_mem, hsOf_v0 := hsOf'_v0, hsOf_inj := hsOf'_inj,
       hStar_eq := hStar'_eq, c3 := c3, S := S, hc3 := hc3, hS_cov := hS_cov,
       hv0_in := fun c => hS_star c (hsOf_v0 c), hv0_not5 := hv0S5, hsOf_c3 := hsOf'_c3 }
  have hU0 : ((univ : Finset (Fin 5)).erase r).card = 4 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < ((univ : Finset (Fin 5)).erase r).card)
  have hU1 : (((univ : Finset (Fin 5)).erase r).erase c0).card = 3 := by
    rw [card_erase_of_mem hc0, hU0]
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (((univ : Finset (Fin 5)).erase r).erase c0).card)
  have hU2 : ((((univ : Finset (Fin 5)).erase r).erase c0).erase c1).card = 2 := by
    rw [card_erase_of_mem hc1, hU1]
  obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < ((((univ : Finset (Fin 5)).erase r).erase c0).erase c1).card)
  have hU3 : (((((univ : Finset (Fin 5)).erase r).erase c0).erase c1).erase c2).card = 1 := by
    rw [card_erase_of_mem hc2, hU2]
  obtain ⟨c3s, hc3_eq⟩ := card_eq_one.mp hU3
  have hc3s : c3s ∈ ((((univ : Finset (Fin 5)).erase r).erase c0).erase c1).erase c2 :=
    hc3_eq.symm ▸ mem_singleton_self c3s
  have hr0 : r ≠ c0 := (mem_erase.mp hc0).1.symm
  have hr1 : r ≠ c1 := (mem_erase.mp (mem_erase.mp hc1).2).1.symm
  have hr2 : r ≠ c2 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc2).2).2).1.symm
  have hr3 : r ≠ c3s := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hc3s).2).2).2).1.symm
  have h01 : c0 ≠ c1 := (mem_erase.mp hc1).1.symm
  have h02 : c0 ≠ c2 := (mem_erase.mp (mem_erase.mp hc2).2).1.symm
  have h03 : c0 ≠ c3s := (mem_erase.mp (mem_erase.mp (mem_erase.mp hc3s).2).2).1.symm
  have h12 : c1 ≠ c2 := (mem_erase.mp hc2).1.symm
  have h13 : c1 ≠ c3s := (mem_erase.mp (mem_erase.mp hc3s).2).1.symm
  have h23 : c2 ≠ c3s := (mem_erase.mp hc3s).1.symm
  have hpart : ({r, c0, c1, c2, c3s} : Finset (Fin 5)) = univ := by
    ext x; simp only [mem_insert, mem_singleton, mem_univ, iff_true]
    by_cases hxr : x = r; exact Or.inl hxr
    by_cases hx0 : x = c0; exact Or.inr (Or.inl hx0)
    by_cases hx1 : x = c1; exact Or.inr (Or.inr (Or.inl hx1))
    by_cases hx2 : x = c2; exact Or.inr (Or.inr (Or.inr (Or.inl hx2)))
    right; right; right; right
    have hx3 : x ∈ ((((univ : Finset (Fin 5)).erase r).erase c0).erase c1).erase c2 :=
      mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, mem_erase.mpr ⟨hx0, mem_erase.mpr ⟨hxr, mem_univ _⟩⟩⟩⟩
    rw [hc3_eq, mem_singleton] at hx3; exact hx3
  have hSc0 : (ctx.S c0.castSucc).card = 6 := hS_other c0 hr0.symm
  have hSc1 : (ctx.S c1.castSucc).card = 6 := hS_other c1 hr1.symm
  have hSc2 : (ctx.S c2.castSucc).card = 6 := hS_other c2 hr2.symm
  have hSc3 : (ctx.S c3s.castSucc).card = 6 := hS_other c3s hr3.symm
  have hOut2 : ctx.Out.card = 2 := by
    have hpw : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint fun c => (ctx.sOf c).erase ctx.v0 := by
      intro a _ b _ hne; dsimp only [Function.onFun]
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxne : x ≠ ctx.v0 := (mem_erase.mp hx1).1
      have hsub : ({ctx.v0, x} : Finset (Fin 13)) ⊆ ctx.sOf a ∩ ctx.sOf b :=
        insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 a, ctx.hsOf_v0 b⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
      have hlin' := ctx.hlin3 _ (ctx.hsOf_mem a) _ (ctx.hsOf_mem b) (fun h => hne (ctx.hsOf_inj h))
      have := (card_le_card hsub).trans hlin'; rw [card_pair hxne.symm] at this; omega
    have hVc : ctx.Vstar.card = 10 := by
      change (univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0).card = 10
      rw [card_biUnion hpw]
      calc ∑ c : Fin 5, ((ctx.sOf c).erase ctx.v0).card
          = ∑ _c : Fin 5, 2 := sum_congr rfl fun c _ => by
              rw [card_erase_of_mem (ctx.hsOf_v0 c), ctx.hcard3 _ (ctx.hsOf_mem c)]
        _ = 10 := by simp
    have hVsub : ctx.Vstar ⊆ univ.erase ctx.v0 := fun x hx => by
      obtain ⟨c, _, hxc⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxc).1, mem_univ _⟩
    change ((univ.erase ctx.v0) \ ctx.Vstar).card = 2
    rw [card_sdiff_of_subset hVsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hVc]
  have hOA_le2 : (ctx.Out ∩ ctx.Act).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq hOut2)
  have hOA_leA : (ctx.Out ∩ ctx.Act).card ≤ ctx.Act.card := card_le_card inter_subset_right
  have hk_le : min 2 ctx.Act.card - (ctx.Out ∩ ctx.Act).card ≤ (ctx.Act \ (ctx.Out ∩ ctx.Act)).card := by
    rw [card_sdiff_of_subset inter_subset_right]; omega
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hk_le
  let tight2 : Finset (Fin 13) := (ctx.Out ∩ ctx.Act) ∪ E
  have ht2_sub : tight2 ⊆ ctx.Act := union_subset inter_subset_right (hEsub.trans sdiff_subset)
  have hOA : ctx.Out ∩ ctx.Act ⊆ tight2 := subset_union_left
  have ht2_card : tight2.card = min 2 ctx.Act.card := by
    have hdj : Disjoint (ctx.Out ∩ ctx.Act) E :=
      disjoint_left.mpr fun x hx1 hx2 => (mem_sdiff.mp (hEsub hx2)).2 hx1
    rw [card_union_of_disjoint hdj, hEcard]; omega
  obtain ⟨M5, hM5K, Mr, hMrE, hM5m, hMrm,
    hrem_le3, h2_le_av, hrem_le_av, hrem3_av4, hsum_le13, hU3_bound,
    hT0_le2, hT0_eq2, hB23_le4, hAv2_le4, hWr_r2_bound, hT0_t2_bound,
    hS_le5, hW_le7, hinter_le2⟩ :=
    ctx.T2_run_M5_Mr r c0 c1 c2 c3s hpart hSr hSc0 hSc1 hSc2 hSc3 (by simpa using hS5) tight2 ht2_sub hOA ht2_card
  let need0 : Fin 13 → ℕ := fun v => 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0)
  let rem : Fin 13 → ℕ := fun v =>
    need0 v - (if v ∈ M5.biUnion id then 1 else 0) - (if v ∈ Mr.biUnion id then 1 else 0)
  let Used : Finset (Finset (Fin 13)) := M5 ∪ Mr
  have hM5_dj_Mr : Disjoint M5 Mr := disjoint_left.mpr fun e he1 he2 => (mem_sdiff.mp (hMrE he2)).2 he1
  have hmatch_hit : ∀ (M : Finset (Finset (Fin 13))),
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∀ v : Fin 13, (M.filter fun e => v ∈ e).card = if v ∈ M.biUnion id then 1 else 0 := fun M hMm v => by
    by_cases hvm : v ∈ M.biUnion id
    · rw [if_pos hvm]; obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hvm
      have hsing : M.filter (fun e' => v ∈ e') = {e} := by
        ext e'; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨he'M, hve'⟩ => by by_contra hne; exact disjoint_left.mp (hMm e' he'M e heM hne) hve' hve,
               fun h => h ▸ ⟨heM, hve⟩⟩
      rw [hsing, card_singleton]
    · rw [if_neg hvm, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he; exact hvm (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  have hrem_eq : ∀ v ∈ ctx.Act, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = need0 v := fun v _ h1' => by
    have hu : (Used.filter fun e => v ∈ e).card =
        (if v ∈ M5.biUnion id then 1 else 0) + (if v ∈ Mr.biUnion id then 1 else 0) := by
      dsimp only [Used]; rw [filter_union, card_union_of_disjoint (hM5_dj_Mr.mono (filter_subset _ _) (filter_subset _ _)),
        hmatch_hit M5 hM5m v, hmatch_hit Mr hMrm v]
    rw [hu]; dsimp only [rem] at h1' ⊢; omega
  let cOf : Fin 4 → Fin 5 := ![c0, c1, c2, c3s]
  have hcOf_inj : Function.Injective cOf := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [cOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢
    all_goals first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 | exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
  have hcOf_mem : ∀ i : Fin 4, cOf i ∈ ({c0, c1, c2, c3s} : Finset (Fin 5)) := fun i => by
    fin_cases i <;> simp [cOf]
  have hScOf : ∀ i : Fin 4, (ctx.S (cOf i).castSucc).card = 6 := fun i => by
    fin_cases i <;> simp [cOf, hSc0, hSc1, hSc2, hSc3]
  let S4 : Fin 4 → Finset (Fin 13) := fun i => ctx.S (cOf i).castSucc
  let E4 : Fin 4 → Finset (Finset (Fin 13)) := fun i => ctx.K (cOf i).castSucc \ Used
  have hav_eq : ∀ v : Fin 13,
      ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) +
       (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0)) =
      ((if v ∈ ctx.W c0.castSucc then 1 else 0) + (if v ∈ ctx.W c1.castSucc then 1 else 0) +
       (if v ∈ ctx.W c2.castSucc then 1 else 0) + (if v ∈ ctx.W c3s.castSucc then 1 else 0)) := fun v => by
    simp only [S4, cOf, Star5K6Ctx.W, mem_sdiff, mem_univ, true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; by_cases h0 : v ∈ ctx.S c0.castSucc <;> by_cases h1 : v ∈ ctx.S c1.castSucc <;> by_cases h2 : v ∈ ctx.S c2.castSucc <;> by_cases h3 : v ∈ ctx.S c3s.castSucc <;> simp [h0, h1, h2, h3]
  have hS4_E4 : ∀ i : Fin 4, (S4 i).card = 6 ∧ ∀ e ∈ E4 i, e.card = 2 ∧ Disjoint e (S4 i) := fun i =>
    ⟨hScOf i, fun e he => ⟨(mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2, (mem_filter.mp (mem_sdiff.mp he).1).2⟩⟩
  have hdeg4 : ∀ i : Fin 4, ∀ v ∈ ctx.Act \ S4 i, 1 ≤ rem v → rem v + 1 ≤ ((E4 i).filter fun e => v ∈ e).card := fun i v hv h1' => by
    have hvA := (mem_sdiff.mp hv).1; have hv_nS := (mem_sdiff.mp hv).2
    have hK := ctx.deg_K_small_ge_need0_add_one hOA (cOf i) (le_of_eq (hScOf i)) v hvA hv_nS
    have hsp : ((ctx.K (cOf i).castSucc).filter fun e => v ∈ e) ⊆
        ((E4 i).filter fun e => v ∈ e) ∪ (Used.filter fun e => v ∈ e) := fun e he => by
      by_cases hu : e ∈ Used
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hc := (card_le_card hsp).trans (card_union_le _ _)
    have heq := hrem_eq v hvA h1'; dsimp only [need0] at heq; omega
  have hinv4 : ∀ v ∈ ctx.Act, rem v ≤ 3 ∧
      2 ≤ ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) + (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0)) ∧
      rem v ≤ ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) + (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0)) ∧
      (rem v = 3 → ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) + (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0)) = 4) := fun v hv => by
    rw [hav_eq v]; exact ⟨hrem_le3 v hv, h2_le_av v hv, hrem_le_av v hv, hrem3_av4 v hv⟩
  have hM4_ex : ∃ M : Fin 4 → Finset (Finset (Fin 13)),
      (∀ i, M i ⊆ E4 i ∧ ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      ∀ v ∈ ctx.Act, rem v ≤ ∑ i : Fin 4, if v ∈ (M i).biUnion id then 1 else 0 := by
    by_cases hA4 : ctx.Act.card ≤ 4
    · refine h1 S4 E4 ctx.Act rem hA4 hS4_E4 hdeg4 hinv4 ?_
      have ht0 := hT0_le2
      have hne2 : (ctx.Act.filter fun v => 1 ≤ rem v ∧ rem v = ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) + (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0))).card ≠ 2 := fun heq => by
        have h6 := (hT0_eq2 (by simpa only [← hav_eq] using heq)).2.1; omega
      have hle2' : (ctx.Act.filter fun v => 1 ≤ rem v ∧ rem v = ((if v ∉ S4 0 then 1 else 0) + (if v ∉ S4 1 then 1 else 0) + (if v ∉ S4 2 then 1 else 0) + (if v ∉ S4 3 then 1 else 0))).card ≤ 2 := by
        simpa only [← hav_eq] using ht0
      dsimp only; omega
    · have hA5 : 5 ≤ ctx.Act.card := by omega
      have hA8 : ctx.Act.card ≤ 8 := ctx.act_card_le8
      have hU3' : (ctx.Act.filter fun v => rem v = 3).card ≤ 3 := by rcases hU3_bound with h | h; exact h; omega
      refine h2 S4 E4 ctx.Act tight2 rem hA5 hA8 hS4_E4 hdeg4 hinv4 hsum_le13 hU3'
        (by simpa only [← hav_eq] using hT0_le2)
        (fun h => by simpa only [← hav_eq] using hT0_eq2 (by simpa only [← hav_eq] using h))
        (by simpa only [← hav_eq] using hB23_le4)
        (by simpa only [← hav_eq] using hAv2_le4)
        (by simpa only [← hav_eq] using hWr_r2_bound)
        (by simpa only [← hav_eq] using hT0_t2_bound)
        (fun i => ⟨hS_le5 (cOf i) (hcOf_mem i), hW_le7 (cOf i) (hcOf_mem i)⟩)
        (fun i j hij => hinter_le2 (cOf i) (hcOf_mem i) (cOf j) (hcOf_mem j) (fun h => hij (hcOf_inj h)))
  obtain ⟨M, hME, hMdj, hMcov⟩ := hM4_ex
  let M0 := M 0; let M1 := M 1; let M2 := M 2; let M3 := M 3
  have hM0 : M0 ⊆ ctx.K c0.castSucc \ Used := (hME 0).1
  have hM1 : M1 ⊆ ctx.K c1.castSucc \ Used := (hME 1).1
  have hM2 : M2 ⊆ ctx.K c2.castSucc \ Used := (hME 2).1
  have hM3 : M3 ⊆ ctx.K c3s.castSucc \ Used := (hME 3).1
  have hm0 := (hME 0).2; have hm1 := (hME 1).2; have hm2 := (hME 2).2; have hm3 := (hME 3).2
  have d01 : Disjoint M0 M1 := hMdj 0 1 (by decide)
  have d02 : Disjoint M0 M2 := hMdj 0 2 (by decide)
  have d03 : Disjoint M0 M3 := hMdj 0 3 (by decide)
  have d12 : Disjoint M1 M2 := hMdj 1 2 (by decide)
  have d13 : Disjoint M1 M3 := hMdj 1 3 (by decide)
  have d23 : Disjoint M2 M3 := hMdj 2 3 (by decide)
  have hcov4 : ∀ v ∈ ctx.Act, rem v ≤
      (if v ∈ M0.biUnion id then 1 else 0) + (if v ∈ M1.biUnion id then 1 else 0) +
      (if v ∈ M2.biUnion id then 1 else 0) + (if v ∈ M3.biUnion id then 1 else 0) := fun v hv => by
    have h := hMcov v hv; simp only [Fin.sum_univ_four] at h; exact h
  let N : Fin 6 → Finset (Finset (Fin 13)) := fun c =>
    if c = (5 : Fin 6) then M5
    else if c = r.castSucc then Mr
    else if c = c0.castSucc then M0
    else if c = c1.castSucc then M1
    else if c = c2.castSucc then M2
    else M3
  have h5_ne : ∀ c : Fin 5, c.castSucc ≠ (5 : Fin 6) := fun c => Fin.castSucc_ne_last c
  have hN5 : N (5 : Fin 6) = M5 := by simp [N]
  have hNr : N r.castSucc = Mr := by simp [N, h5_ne r]
  have hN0 : N c0.castSucc = M0 := by simp [N, h5_ne c0, Fin.castSucc_inj.not.mpr hr0.symm]
  have hN1 : N c1.castSucc = M1 := by simp [N, h5_ne c1, Fin.castSucc_inj.not.mpr hr1.symm, Fin.castSucc_inj.not.mpr h01.symm]
  have hN2 : N c2.castSucc = M2 := by simp [N, h5_ne c2, Fin.castSucc_inj.not.mpr hr2.symm, Fin.castSucc_inj.not.mpr h02.symm, Fin.castSucc_inj.not.mpr h12.symm]
  have hN3 : N c3s.castSucc = M3 := by simp [N, h5_ne c3s, Fin.castSucc_inj.not.mpr hr3.symm, Fin.castSucc_inj.not.mpr h03.symm, Fin.castSucc_inj.not.mpr h13.symm, Fin.castSucc_inj.not.mpr h23.symm]
  have h6_cases : ∀ c : Fin 6, c = (5 : Fin 6) ∨ c = r.castSucc ∨ c = c0.castSucc ∨ c = c1.castSucc ∨ c = c2.castSucc ∨ c = c3s.castSucc := fun c => by
    refine Fin.lastCases (Or.inl rfl) (fun i => ?_) c
    have hi : i ∈ ({r, c0, c1, c2, c3s} : Finset (Fin 5)) := hpart ▸ mem_univ i
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hN_K : ∀ c : Fin 6, N c ⊆ ctx.K c := fun c => by
    rcases h6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hN5]; exact hM5K
    · rw [hNr]; exact hMrE.trans sdiff_subset
    · rw [hN0]; exact hM0.trans sdiff_subset
    · rw [hN1]; exact hM1.trans sdiff_subset
    · rw [hN2]; exact hM2.trans sdiff_subset
    · rw [hN3]; exact hM3.trans sdiff_subset
  have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c => by
    rcases h6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hN5]; exact hM5m
    · rw [hNr]; exact hMrm
    · rw [hN0]; exact hm0
    · rw [hN1]; exact hm1
    · rw [hN2]; exact hm2
    · rw [hN3]; exact hm3
  have hN_disjB : ∀ B : ↑ctx.L3, ∀ e ∈ N (ctx.c3 B), Disjoint B.1 e := fun B e he =>
    ((mem_filter.mp (hN_K (ctx.c3 B) he)).2.symm).mono_left (ctx.hS_cov B)
  have hN_pw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint N := by
    intro a _ b _ hab; dsimp only [Function.onFun]
    have hdjU : ∀ (Mx : Finset (Finset (Fin 13))) (c : Fin 5), Mx ⊆ ctx.K c.castSucc \ Used → Disjoint M5 Mx ∧ Disjoint Mr Mx := fun Mx c hM =>
      ⟨disjoint_left.mpr fun e he1 he2 => (mem_sdiff.mp (hM he2)).2 (mem_union_left _ he1),
       disjoint_left.mpr fun e he1 he2 => (mem_sdiff.mp (hM he2)).2 (mem_union_right _ he1)⟩
    have ⟨d50, dr0⟩ := hdjU M0 c0 hM0; have ⟨d51, dr1⟩ := hdjU M1 c1 hM1
    have ⟨d52, dr2⟩ := hdjU M2 c2 hM2; have ⟨d53, dr3⟩ := hdjU M3 c3s hM3
    rcases h6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h6_cases b with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | simp only [hN5, hNr, hN0, hN1, hN2, hN3]
    all_goals first | exact hM5_dj_Mr | exact hM5_dj_Mr.symm | exact d50 | exact d50.symm | exact d51 | exact d51.symm | exact d52 | exact d52.symm | exact d53 | exact d53.symm | exact dr0 | exact dr0.symm | exact dr1 | exact dr1.symm | exact dr2 | exact dr2.symm | exact dr3 | exact dr3.symm | exact d01 | exact d01.symm | exact d02 | exact d02.symm | exact d03 | exact d03.symm | exact d12 | exact d12.symm | exact d13 | exact d13.symm | exact d23 | exact d23.symm
  have hcov_act : ∀ v ∈ ctx.Act,
      6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N).card := fun v hvA => by
    have hbi : (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N =
        (univ : Finset (Fin 6)).biUnion fun c => (N c).filter fun e => v ∈ e := by
      ext e; simp only [mem_inter, mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨⟨_, _, hve⟩, c, hec⟩; exact ⟨c, hec, hve⟩
      · rintro ⟨c, hec, hve⟩
        have heK := hN_K c hec
        exact ⟨⟨(mem_filter.mp (mem_filter.mp heK).1).1, (mem_filter.mp (mem_filter.mp heK).1).2, hve⟩, c, hec⟩
    rw [hbi, card_biUnion (fun a ha b hb hab => (hN_pw ha hb hab).mono (filter_subset _ _) (filter_subset _ _))]
    have hsum6 : ∑ c : Fin 6, ((N c).filter fun e => v ∈ e).card =
        (if v ∈ M5.biUnion id then 1 else 0) + (if v ∈ Mr.biUnion id then 1 else 0) +
        (if v ∈ M0.biUnion id then 1 else 0) + (if v ∈ M1.biUnion id then 1 else 0) +
        (if v ∈ M2.biUnion id then 1 else 0) + (if v ∈ M3.biUnion id then 1 else 0) := by
      have huniv6 : (univ : Finset (Fin 6)) = {(5 : Fin 6), r.castSucc, c0.castSucc, c1.castSucc, c2.castSucc, c3s.castSucc} := by
        ext c; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact h6_cases c
      rw [huniv6,
        sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨(h5_ne r).symm, (h5_ne c0).symm, (h5_ne c1).symm, (h5_ne c2).symm, (h5_ne c3s).symm⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or, Fin.castSucc_inj]; exact ⟨hr0, hr1, hr2, hr3⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or, Fin.castSucc_inj]; exact ⟨h01, h02, h03⟩),
        sum_insert (by simp only [mem_insert, mem_singleton, not_or, Fin.castSucc_inj]; exact ⟨h12, h13⟩),
        sum_pair (Fin.castSucc_inj.not.mpr h23),
        hN5, hNr, hN0, hN1, hN2, hN3,
        hmatch_hit M5 hM5m v, hmatch_hit Mr hMrm v, hmatch_hit M0 hm0 v, hmatch_hit M1 hm1 v, hmatch_hit M2 hm2 v, hmatch_hit M3 hm3 v]
      omega
    rw [hsum6]; have h4 := hcov4 v hvA; dsimp only [rem, need0] at h4; omega
  exact ctx.close_of_k6_precover_tight2 hMcore (ht2_card.le.trans (min_le_left _ _)) N hN_match hN_disjB hcov_act

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
