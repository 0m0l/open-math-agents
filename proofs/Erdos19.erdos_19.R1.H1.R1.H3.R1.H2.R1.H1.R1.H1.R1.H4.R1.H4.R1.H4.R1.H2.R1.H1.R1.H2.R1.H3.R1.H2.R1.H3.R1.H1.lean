import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace E19Leaf2H3T3

open Finset Function E19BatchAEngine OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
open scoped Classical

/-- Context for a star-5 6-coloring (`T2` or `T3`) of a 13-block `Δ_3 = 5` linear space. -/
structure Star5K6Ctx where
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

def L3 (ctx : Star5K6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun b => 3 ≤ b.card
def L2 (ctx : Star5K6Ctx) : Finset (Finset (Fin 13)) := ctx.L.filter fun e => e.card = 2
def d3 (ctx : Star5K6Ctx) (v : Fin 13) : ℕ := (ctx.L3.filter fun b => v ∈ b).card
def Act (ctx : Star5K6Ctx) : Finset (Fin 13) := univ.filter fun v => ctx.d3 v ≤ 2
def Vstar (ctx : Star5K6Ctx) : Finset (Fin 13) := univ.biUnion fun c : Fin 5 => (ctx.sOf c).erase ctx.v0
def Out (ctx : Star5K6Ctx) : Finset (Fin 13) := (univ.erase ctx.v0) \ ctx.Vstar
def W (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Fin 13) := univ \ ctx.S c
def K (ctx : Star5K6Ctx) (c : Fin 6) : Finset (Finset (Fin 13)) :=
  ctx.L2.filter fun e => Disjoint e (ctx.S c)

lemma hcard3 (ctx : Star5K6Ctx) : ∀ t ∈ ctx.L3, t.card = 3 := fun t ht => by
  have h1 := (mem_filter.mp ht).1; have h2 := (mem_filter.mp ht).2
  have h3 := ctx.hb3 t h1; omega

lemma hlin3 (ctx : Star5K6Ctx) : ∀ a ∈ ctx.L3, ∀ b ∈ ctx.L3, a ≠ b → (a ∩ b).card ≤ 1 :=
  fun a ha b hb hne => ctx.hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne

/-- Close `hMcore` from a `k = 6` precover `N : Fin 6 → Matching` with `tight2.card ≤ 2`. -/
lemma close_of_k6_precover_tight2 (ctx : Star5K6Ctx)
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
lemma deg_K_small_ge_need0_add_one (ctx : Star5K6Ctx)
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
lemma deg_K_small_after_used (ctx : Star5K6Ctx)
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
lemma deg_K_ge_W_sub (ctx : Star5K6Ctx) (c : Fin 6) (v : Fin 13) (hvW : v ∈ ctx.W c) :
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
lemma no_4_indep_in_Act (ctx : Star5K6Ctx) (A : Finset (Fin 13)) (hA : A ⊆ ctx.Act) (hA4 : A.card = 4) :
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
lemma act_card_le8 (ctx : Star5K6Ctx) : ctx.Act.card ≤ 8 := by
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
lemma H_pair_count_k0 (ctx : Star5K6Ctx) :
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
lemma S_eq_biUnion_color_class (ctx : Star5K6Ctx) (hSsum : ∑ c : Fin 6, (ctx.S c).card = 39) :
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
lemma inter_two_small_d2_le2 (ctx : Star5K6Ctx)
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

/-- Helper: 2-edge augmentation replacing `{y, p} ∈ M` with `{u, y}, {p, z}` contradicts maximality
    when `u ≠ z ∉ V(M)` and `1 ≤ wt u ∨ 1 ≤ wt z`. -/
lemma matching_augment_two_false
    (E : Finset (Finset (Fin 13)))
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u z y p : Fin 13) (huz : u ≠ z) (hyp : y ≠ p)
    (huM : u ∉ M.biUnion id) (hzM : z ∉ M.biUnion id)
    (hw : 1 ≤ wt u ∨ 1 ≤ wt z)
    (heM : ({y, p} : Finset (Fin 13)) ∈ M)
    (huy : ({u, y} : Finset (Fin 13)) ∈ E) (hpz : ({p, z} : Finset (Fin 13)) ∈ E) : False := by
  have hyM : y ∈ M.biUnion id := mem_biUnion.mpr ⟨{y, p}, heM, mem_insert_self _ _⟩
  have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨{y, p}, heM, mem_insert_of_mem (mem_singleton_self _)⟩
  have huy_ne : u ≠ y := fun h => huM (h ▸ hyM)
  have hup_ne : u ≠ p := fun h => huM (h ▸ hpM)
  have hzy_ne : z ≠ y := fun h => hzM (h ▸ hyM)
  have hzp_ne : z ≠ p := fun h => hzM (h ▸ hpM)
  let base := M.erase {y, p}
  let M' := insert ({u, y} : Finset (Fin 13)) (insert ({p, z} : Finset (Fin 13)) base)
  have hd_new : Disjoint ({u, y} : Finset (Fin 13)) {p, z} := disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hup_ne h
    · exact huz h
    · exact hyp h
    · exact hzy_ne h.symm
  have hd_base : ∀ e' ∈ base, Disjoint e' {u, y} ∧ Disjoint e' {p, z} := fun e' he' => by
    have hne := (mem_erase.mp he').1; have he'M := (mem_erase.mp he').2
    refine ⟨disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_⟩
    · rcases mem_insert.mp hx with hxu | hxy
      · exact huM (hxu ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
      · exact disjoint_left.mp (hMm e' he'M {y, p} heM hne) hxe' (by rw [mem_singleton.mp hxy]; simp)
    · rcases mem_insert.mp hx with hxp | hxz
      · exact disjoint_left.mp (hMm e' he'M {y, p} heM hne) hxe' (by rw [hxp]; simp)
      · exact hzM (mem_singleton.mp hxz ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
  have hM'm : ∀ e1 ∈ M', ∀ e2 ∈ M', e1 ≠ e2 → Disjoint e1 e2 := by
    intro e1 h1 e2 h2 hne
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · rcases mem_insert.mp h2' with rfl | h2''
      · exact hd_new
      · exact (hd_base e2 h2'').1.symm
    · rcases mem_insert.mp h1' with rfl | h1''
      · exact hd_new.symm
      · exact (hd_base e1 h1'').1
    · rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
      · exact absurd rfl hne
      · exact (hd_base e2 h2'').2.symm
      · exact (hd_base e1 h1'').2
      · exact hMm e1 (mem_erase.mp h1'').2 e2 (mem_erase.mp h2'').2 hne
  have hle := hMmax M' (insert_subset huy (insert_subset hpz ((erase_subset _ _).trans hME))) hM'm
  have hbi : M'.biUnion id = insert u (insert z (M.biUnion id)) := by
    ext x; simp only [M', base, mem_biUnion, mem_insert, mem_erase, id_eq]
    constructor
    · rintro ⟨e', rfl | rfl | ⟨_, he'M⟩, hxe'⟩
      · rcases mem_insert.mp hxe' with rfl | hxy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨{y, p}, heM, by rw [mem_singleton.mp hxy]; simp⟩)
      · rcases mem_insert.mp hxe' with hxp | hxz
        · exact Or.inr (Or.inr ⟨{y, p}, heM, by rw [hxp]; simp⟩)
        · exact Or.inr (Or.inl (mem_singleton.mp hxz))
      · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
    · rintro (rfl | rfl | ⟨e', he'M, hxe'⟩)
      · exact ⟨{x, y}, Or.inl rfl, mem_insert_self _ _⟩
      · exact ⟨{p, x}, Or.inr (Or.inl rfl), mem_insert_of_mem (mem_singleton_self _)⟩
      · by_cases h1 : e' = {y, p}
        · subst h1; rcases mem_insert.mp hxe' with rfl | hxp
          · exact ⟨{u, x}, Or.inl rfl, mem_insert_of_mem (mem_singleton_self _)⟩
          · exact ⟨{p, z}, Or.inr (Or.inl rfl), by rw [mem_singleton.mp hxp]; simp⟩
        · exact ⟨e', Or.inr (Or.inr ⟨h1, he'M⟩), hxe'⟩
  rw [hbi, sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact huz rfl; exact huM h'),
      sum_insert hzM] at hle
  omega

/-- Helper: 3-edge path augmentation replacing `{a, b}, {y, p} ∈ M` with `{u, b}, {a, y}, {p, z}`
    when `u ≠ z ∉ V(M)` and `1 ≤ wt u`, OR replacing `{a, b}, {y, p}, {z, z'} ∈ M` with
    `{u, b}, {a, y}, {p, z}` when `wt z' < wt u`. -/
lemma matching_path3_false
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (wt : Fin 13 → ℕ)
    (M : Finset (Finset (Fin 13))) (hME : M ⊆ E)
    (hMm : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMmax : ∀ M' ⊆ E, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      ∑ x ∈ M'.biUnion id, wt x ≤ ∑ x ∈ M.biUnion id, wt x)
    (u a b y p z : Fin 13)
    (hab : a ≠ b) (hyp : y ≠ p)
    (he1 : ({a, b} : Finset (Fin 13)) ∈ M) (he2 : ({y, p} : Finset (Fin 13)) ∈ M)
    (hne12 : ({a, b} : Finset (Fin 13)) ≠ {y, p})
    (huM : u ∉ M.biUnion id) (hzu : z ≠ u)
    (hz_not12 : z ∉ ({a, b} : Finset (Fin 13)) ∧ z ∉ ({y, p} : Finset (Fin 13)))
    (hwu : 1 ≤ wt u) (hwz_lt : ∀ z' : Fin 13, ({z, z'} : Finset (Fin 13)) ∈ M → wt z' < wt u)
    (hub : ({u, b} : Finset (Fin 13)) ∈ E) (hay : ({a, y} : Finset (Fin 13)) ∈ E)
    (hpz : ({p, z} : Finset (Fin 13)) ∈ E) : False := by
  have hd12 := hMm {a, b} he1 {y, p} he2 hne12
  have haM : a ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, he1, mem_insert_self _ _⟩
  have hbM : b ∈ M.biUnion id := mem_biUnion.mpr ⟨{a, b}, he1, mem_insert_of_mem (mem_singleton_self _)⟩
  have hyM : y ∈ M.biUnion id := mem_biUnion.mpr ⟨{y, p}, he2, mem_insert_self _ _⟩
  have hpM : p ∈ M.biUnion id := mem_biUnion.mpr ⟨{y, p}, he2, mem_insert_of_mem (mem_singleton_self _)⟩
  have hd_ub_ay : Disjoint ({u, b} : Finset (Fin 13)) {a, y} := disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact huM (h ▸ haM)
    · exact huM (h ▸ hyM)
    · exact hab h.symm
    · exact disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (by rw [h]; simp)
  have hd_ub_pz : Disjoint ({u, b} : Finset (Fin 13)) {p, z} := disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact huM (h ▸ hpM)
    · exact hzu h.symm
    · exact disjoint_left.mp hd12 (mem_insert_of_mem (mem_singleton_self _)) (by rw [h]; simp)
    · exact hz_not12.1 (by rw [← h]; simp)
  have hd_ay_pz : Disjoint ({a, y} : Finset (Fin 13)) {p, z} := disjoint_left.mpr fun x h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact disjoint_left.mp hd12 (mem_insert_self _ _) (by rw [h]; simp)
    · exact hz_not12.1 (by rw [← h]; simp)
    · exact hyp h
    · exact hz_not12.2 (by rw [← h]; simp)
  by_cases hzM : z ∈ M.biUnion id
  · obtain ⟨z', hzz', he3⟩ := matching_partner' E hE2 M hME z hzM
    have hne31 : ({z, z'} : Finset (Fin 13)) ≠ {a, b} := fun h => hz_not12.1 (h ▸ mem_insert_self _ _)
    have hne32 : ({z, z'} : Finset (Fin 13)) ≠ {y, p} := fun h => hz_not12.2 (h ▸ mem_insert_self _ _)
    have hd31 := hMm {z, z'} he3 {a, b} he1 hne31
    have hd32 := hMm {z, z'} he3 {y, p} he2 hne32
    let base := ((M.erase {a, b}).erase {y, p}).erase {z, z'}
    let M' := insert ({u, b} : Finset (Fin 13)) (insert ({a, y} : Finset (Fin 13)) (insert ({p, z} : Finset (Fin 13)) base))
    have hd_base : ∀ e' ∈ base, Disjoint e' {u, b} ∧ Disjoint e' {a, y} ∧ Disjoint e' {p, z} := fun e' he' => by
      have hne3 := (mem_erase.mp he').1
      have hne2 := (mem_erase.mp (mem_erase.mp he').2).1
      have hne1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp he').2).2).1
      have he'M := (mem_erase.mp (mem_erase.mp (mem_erase.mp he').2).2).2
      refine ⟨disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_⟩
      · rcases mem_insert.mp hx with hxu | hxb
        · exact huM (hxu ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
        · exact disjoint_left.mp (hMm e' he'M {a, b} he1 hne1) hxe' (by rw [mem_singleton.mp hxb]; simp)
      · rcases mem_insert.mp hx with hxa | hxy
        · exact disjoint_left.mp (hMm e' he'M {a, b} he1 hne1) hxe' (by rw [hxa]; simp)
        · exact disjoint_left.mp (hMm e' he'M {y, p} he2 hne2) hxe' (by rw [mem_singleton.mp hxy]; simp)
      · rcases mem_insert.mp hx with hxp | hxz
        · exact disjoint_left.mp (hMm e' he'M {y, p} he2 hne2) hxe' (by rw [hxp]; simp)
        · exact disjoint_left.mp (hMm e' he'M {z, z'} he3 hne3) hxe' (by rw [mem_singleton.mp hxz]; simp)
    have hM'm : ∀ e1' ∈ M', ∀ e2' ∈ M', e1' ≠ e2' → Disjoint e1' e2' := by
      intro e1' h1' e2' h2' hne
      rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
      · exact absurd rfl hne
      · rcases mem_insert.mp h2'' with rfl | h2'''
        · exact hd_ub_ay
        · rcases mem_insert.mp h2''' with rfl | h2''''
          · exact hd_ub_pz
          · exact (hd_base e2' h2'''').1.symm
      · rcases mem_insert.mp h1'' with rfl | h1'''
        · exact hd_ub_ay.symm
        · rcases mem_insert.mp h1''' with rfl | h1''''
          · exact hd_ub_pz.symm
          · exact (hd_base e1' h1'''').1
      · rcases mem_insert.mp h1'' with rfl | h1''' <;> rcases mem_insert.mp h2'' with rfl | h2'''
        · exact absurd rfl hne
        · rcases mem_insert.mp h2''' with rfl | h2''''
          · exact hd_ay_pz
          · exact (hd_base e2' h2'''').2.1.symm
        · rcases mem_insert.mp h1''' with rfl | h1''''
          · exact hd_ay_pz.symm
          · exact (hd_base e1' h1'''').2.1
        · rcases mem_insert.mp h1''' with rfl | h1'''' <;> rcases mem_insert.mp h2''' with rfl | h2''''
          · exact absurd rfl hne
          · exact (hd_base e2' h2'''').2.2.symm
          · exact (hd_base e1' h1'''').2.2
          · exact hMm e1' (mem_erase.mp (mem_erase.mp (mem_erase.mp h1'''').2).2).2
              e2' (mem_erase.mp (mem_erase.mp (mem_erase.mp h2'''').2).2).2 hne
    have hle := hMmax M' (insert_subset hub (insert_subset hay (insert_subset hpz
      (((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))).trans hME)))) hM'm
    have hz'_in : z' ∈ M.biUnion id := mem_biUnion.mpr ⟨{z, z'}, he3, mem_insert_of_mem (mem_singleton_self _)⟩
    have hbi : M'.biUnion id = insert u ((M.biUnion id).erase z') := by
      ext x; simp only [M', base, mem_biUnion, mem_insert, mem_erase, id_eq]
      constructor
      · rintro ⟨e', rfl | rfl | rfl | ⟨hne3, hne2, hne1, he'M⟩, hxe'⟩
        · rcases mem_insert.mp hxe' with rfl | hxb
          · exact Or.inl rfl
          · rw [mem_singleton.mp hxb]
            exact Or.inr ⟨fun h => disjoint_left.mp hd31 (by rw [← h]; simp) (mem_insert_of_mem (mem_singleton_self _)), ⟨{a, b}, he1, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        · rcases mem_insert.mp hxe' with hxa | hxy
          · rw [hxa]
            exact Or.inr ⟨fun h => disjoint_left.mp hd31 (by rw [← h]; simp) (mem_insert_self _ _), ⟨{a, b}, he1, mem_insert_self _ _⟩⟩
          · rw [mem_singleton.mp hxy]
            exact Or.inr ⟨fun h => disjoint_left.mp hd32 (by rw [← h]; simp) (mem_insert_self _ _), ⟨{y, p}, he2, mem_insert_self _ _⟩⟩
        · rcases mem_insert.mp hxe' with hxp | hxz
          · rw [hxp]
            exact Or.inr ⟨fun h => disjoint_left.mp hd32 (by rw [← h]; simp) (mem_insert_of_mem (mem_singleton_self _)), ⟨{y, p}, he2, mem_insert_of_mem (mem_singleton_self _)⟩⟩
          · rw [mem_singleton.mp hxz]
            exact Or.inr ⟨hzz', ⟨{z, z'}, he3, mem_insert_self _ _⟩⟩
        · refine Or.inr ⟨fun hxz' => ?_, ⟨e', he'M, hxe'⟩⟩
          exact disjoint_left.mp (hMm e' he'M {z, z'} he3 hne3) hxe' (by rw [hxz']; simp)
      · rintro (rfl | ⟨hxz', e', he'M, hxe'⟩)
        · exact ⟨{x, b}, Or.inl rfl, mem_insert_self _ _⟩
        · by_cases h1 : e' = {a, b}
          · subst h1; rcases mem_insert.mp hxe' with rfl | hxb
            · exact ⟨{x, y}, Or.inr (Or.inl rfl), mem_insert_self _ _⟩
            · exact ⟨{u, b}, Or.inl rfl, by rw [mem_singleton.mp hxb]; simp⟩
          · by_cases h2 : e' = {y, p}
            · subst h2; rcases mem_insert.mp hxe' with rfl | hxp
              · exact ⟨{a, x}, Or.inr (Or.inl rfl), mem_insert_of_mem (mem_singleton_self _)⟩
              · exact ⟨{p, z}, Or.inr (Or.inr (Or.inl rfl)), by rw [mem_singleton.mp hxp]; simp⟩
            · by_cases h3 : e' = {z, z'}
              · subst h3; rcases mem_insert.mp hxe' with rfl | hxz''
                · exact ⟨{p, x}, Or.inr (Or.inr (Or.inl rfl)), mem_insert_of_mem (mem_singleton_self _)⟩
                · exact absurd (mem_singleton.mp hxz'') hxz'
              · exact ⟨e', Or.inr (Or.inr (Or.inr ⟨h3, h2, h1, he'M⟩)), hxe'⟩
    rw [hbi, sum_insert (fun h => huM (mem_of_mem_erase h))] at hle
    have hsp := add_sum_erase (M.biUnion id) wt hz'_in
    have hlt := hwz_lt z' he3
    omega
  · let base := (M.erase {a, b}).erase {y, p}
    let M' := insert ({u, b} : Finset (Fin 13)) (insert ({a, y} : Finset (Fin 13)) (insert ({p, z} : Finset (Fin 13)) base))
    have hd_base : ∀ e' ∈ base, Disjoint e' {u, b} ∧ Disjoint e' {a, y} ∧ Disjoint e' {p, z} := fun e' he' => by
      have hne2 := (mem_erase.mp he').1
      have hne1 := (mem_erase.mp (mem_erase.mp he').2).1
      have he'M := (mem_erase.mp (mem_erase.mp he').2).2
      refine ⟨disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_, disjoint_left.mpr fun x hxe' hx => ?_⟩
      · rcases mem_insert.mp hx with hxu | hxb
        · exact huM (hxu ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
        · exact disjoint_left.mp (hMm e' he'M {a, b} he1 hne1) hxe' (by rw [mem_singleton.mp hxb]; simp)
      · rcases mem_insert.mp hx with hxa | hxy
        · exact disjoint_left.mp (hMm e' he'M {a, b} he1 hne1) hxe' (by rw [hxa]; simp)
        · exact disjoint_left.mp (hMm e' he'M {y, p} he2 hne2) hxe' (by rw [mem_singleton.mp hxy]; simp)
      · rcases mem_insert.mp hx with hxp | hxz
        · exact disjoint_left.mp (hMm e' he'M {y, p} he2 hne2) hxe' (by rw [hxp]; simp)
        · exact hzM (mem_singleton.mp hxz ▸ mem_biUnion.mpr ⟨e', he'M, hxe'⟩)
    have hM'm : ∀ e1' ∈ M', ∀ e2' ∈ M', e1' ≠ e2' → Disjoint e1' e2' := by
      intro e1' h1' e2' h2' hne
      rcases mem_insert.mp h1' with rfl | h1'' <;> rcases mem_insert.mp h2' with rfl | h2''
      · exact absurd rfl hne
      · rcases mem_insert.mp h2'' with rfl | h2'''
        · exact hd_ub_ay
        · rcases mem_insert.mp h2''' with rfl | h2''''
          · exact hd_ub_pz
          · exact (hd_base e2' h2'''').1.symm
      · rcases mem_insert.mp h1'' with rfl | h1'''
        · exact hd_ub_ay.symm
        · rcases mem_insert.mp h1''' with rfl | h1''''
          · exact hd_ub_pz.symm
          · exact (hd_base e1' h1'''').1
      · rcases mem_insert.mp h1'' with rfl | h1''' <;> rcases mem_insert.mp h2'' with rfl | h2'''
        · exact absurd rfl hne
        · rcases mem_insert.mp h2''' with rfl | h2''''
          · exact hd_ay_pz
          · exact (hd_base e2' h2'''').2.1.symm
        · rcases mem_insert.mp h1''' with rfl | h1''''
          · exact hd_ay_pz.symm
          · exact (hd_base e1' h1'''').2.1
        · rcases mem_insert.mp h1''' with rfl | h1'''' <;> rcases mem_insert.mp h2''' with rfl | h2''''
          · exact absurd rfl hne
          · exact (hd_base e2' h2'''').2.2.symm
          · exact (hd_base e1' h1'''').2.2
          · exact hMm e1' (mem_erase.mp (mem_erase.mp h1'''').2).2
              e2' (mem_erase.mp (mem_erase.mp h2'''').2).2 hne
    have hle := hMmax M' (insert_subset hub (insert_subset hay (insert_subset hpz
      (((erase_subset _ _).trans (erase_subset _ _)).trans hME)))) hM'm
    have hbi : M'.biUnion id = insert u (insert z (M.biUnion id)) := by
      ext x; simp only [M', base, mem_biUnion, mem_insert, mem_erase, id_eq]
      constructor
      · rintro ⟨e', rfl | rfl | rfl | ⟨_, _, he'M⟩, hxe'⟩
        · rcases mem_insert.mp hxe' with rfl | hxb
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨{a, b}, he1, by rw [mem_singleton.mp hxb]; simp⟩)
        · rcases mem_insert.mp hxe' with hxa | hxy
          · exact Or.inr (Or.inr ⟨{a, b}, he1, by rw [hxa]; simp⟩)
          · exact Or.inr (Or.inr ⟨{y, p}, he2, by rw [mem_singleton.mp hxy]; simp⟩)
        · rcases mem_insert.mp hxe' with hxp | hxz
          · exact Or.inr (Or.inr ⟨{y, p}, he2, by rw [hxp]; simp⟩)
          · exact Or.inr (Or.inl (mem_singleton.mp hxz))
        · exact Or.inr (Or.inr ⟨e', he'M, hxe'⟩)
      · rintro (rfl | rfl | ⟨e', he'M, hxe'⟩)
        · exact ⟨{x, b}, Or.inl rfl, mem_insert_self _ _⟩
        · exact ⟨{p, x}, Or.inr (Or.inr (Or.inl rfl)), mem_insert_of_mem (mem_singleton_self _)⟩
        · by_cases h1 : e' = {a, b}
          · subst h1; rcases mem_insert.mp hxe' with rfl | hxb
            · exact ⟨{x, y}, Or.inr (Or.inl rfl), mem_insert_self _ _⟩
            · exact ⟨{u, b}, Or.inl rfl, by rw [mem_singleton.mp hxb]; simp⟩
          · by_cases h2 : e' = {y, p}
            · subst h2; rcases mem_insert.mp hxe' with rfl | hxp
              · exact ⟨{a, x}, Or.inr (Or.inl rfl), mem_insert_of_mem (mem_singleton_self _)⟩
              · exact ⟨{p, z}, Or.inr (Or.inr (Or.inl rfl)), by rw [mem_singleton.mp hxp]; simp⟩
            · exact ⟨e', Or.inr (Or.inr (Or.inr ⟨h2, h1, he'M⟩)), hxe'⟩
    rw [hbi, sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hzu rfl; exact huM h'),
        sum_insert hzM] at hle
    omega

set_option maxHeartbeats 1600000 in
/-- 10-vertex matching cover lemma for `M_5` in Type 3:
    If `|W| = 10`, `U ⊆ W`, `|U| ≤ 6`, every `x ∈ U` has `deg_E(x) ≥ 4`,
    there is NO 5-independent set `A ⊆ U` whose vertices all have `deg_E = 4`,
    and there is NO isolated `K_5` `C ⊆ U` (clique of size 5 with no edges to `W \ C`, hence `deg_E = 4`),
    then there exists a matching `M ⊆ E` covering `U`! -/
lemma matching_cover_10_U6
    (W U : Finset (Fin 13)) (hUW : U ⊆ W) (hW10 : W.card = 10) (hU6 : U.card ≤ 6)
    (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) (hEW : ∀ e ∈ E, e ⊆ W)
    (hdeg4 : ∀ x ∈ U, 4 ≤ (E.filter fun e => x ∈ e).card)
    (hno5i : ∀ A ⊆ U, A.card = 5 →
      (∀ x ∈ A, (E.filter fun e => x ∈ e).card = 4) →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ({x, y} : Finset (Fin 13)) ∈ E)
    (hnoK5 : ∀ C ⊆ U, C.card = 5 →
      (∀ x ∈ C, (E.filter fun e => x ∈ e).card = 4) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ E) →
      ∃ x ∈ C, ∃ y ∈ W \ C, ({x, y} : Finset (Fin 13)) ∈ E) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ U ⊆ M.biUnion id := by
  let wt : Fin 13 → ℕ := fun x => if x ∈ U then 100 else 1
  obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
  by_cases hcov : U ⊆ M.biUnion id
  · exact ⟨M, hME, hMm, hcov⟩
  exfalso
  have hwt_pos : ∀ x : Fin 13, 1 ≤ wt x := fun x => by dsimp only [wt]; split_ifs <;> omega
  have hwt_U : ∀ x ∈ U, wt x = 100 := fun x hx => if_pos hx
  have hwt_nU : ∀ x, x ∉ U → wt x = 1 := fun x hx => if_neg hx
  have hU_of_wt : ∀ x : Fin 13, 100 ≤ wt x → x ∈ U := fun x hx => by
    dsimp only [wt] at hx; by_contra h; rw [if_neg h] at hx; omega
  have hVM_sub : M.biUnion id ⊆ W := fun x hx => by
    obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME heM) hxe
  have hVM_card : (M.biUnion id).card = 2 * M.card := by
    have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e1 h1 e2 h2 hne =>
      hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne
    rw [card_biUnion hpw]
    calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => hE2 e (hME he)
      _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdeg_eq_nb : ∀ x : Fin 13, (E.filter fun e => x ∈ e).card =
      (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).card := by
    intro x
    have hbij : (E.filter fun e => x ∈ e) =
        (W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E).image (fun y => ({x, y} : Finset (Fin 13))) := by
      ext e; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨heE, hxe⟩
        have he2 := hE2 e heE
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hxe, he2]; omega : 0 < (e.erase x).card)
        have hyx := (mem_erase.mp hy).1; have hye := (mem_erase.mp hy).2
        have heq : e = {x, y} := (eq_of_subset_of_card_le
          (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hyx.symm])).symm
        exact ⟨y, ⟨hEW e heE hye, hyx, heq ▸ heE⟩, heq.symm⟩
      · rintro ⟨y, ⟨_, _, hxyE⟩, rfl⟩; exact ⟨hxyE, mem_insert_self _ _⟩
    rw [hbij, card_image_of_injOn]
    intro y1 h1 y2 h2 heq
    have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
    dsimp only at heq
    have hy1_in : y1 ∈ ({x, y2} : Finset (Fin 13)) := by rw [← heq]; simp
    rcases mem_insert.mp hy1_in with h | h
    · exact absurd h h1'
    · exact mem_singleton.mp h
  have hmiss_pos : 0 < (U \ M.biUnion id).card := by
    rw [card_pos]; by_contra hem
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem; exact hcov hem
  obtain ⟨u, hu_sd⟩ := card_pos.mp hmiss_pos
  have huU := (mem_sdiff.mp hu_sd).1; have huM := (mem_sdiff.mp hu_sd).2
  have hM_le4 : M.card ≤ 4 := by
    have h1 : (insert u (M.biUnion id)).card ≤ W.card := card_le_card (insert_subset (hUW huU) hVM_sub)
    rw [card_insert_of_notMem huM, hVM_card, hW10] at h1; omega
  -- Helper: any neighbor y of a missed u ∈ U lies in V(M) and its M-partner lies in U
  have hnb_of_miss : ∀ x ∈ U \ M.biUnion id, ∀ y : Fin 13, ({x, y} : Finset (Fin 13)) ∈ E →
      ∃ p : Fin 13, y ≠ p ∧ ({y, p} : Finset (Fin 13)) ∈ M ∧ p ∈ U := fun x hx y hxy => by
    have hxU := (mem_sdiff.mp hx).1; have hxM := (mem_sdiff.mp hx).2
    have hyx : y ≠ x := fun h => by have := hE2 _ hxy; rw [h, pair_eq_singleton, card_singleton] at this; omega
    have hyM : y ∈ M.biUnion id := by
      by_contra hyn
      exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax x y hyx.symm hxM hyn (Or.inl (hwt_pos x)) hxy
    obtain ⟨p, hyp, heyp⟩ := matching_partner' E hE2 M hME y hyM
    have hwp := matching_weight_partner_ge E wt M hME hMm hMmax x y p hyp hxM heyp hxy
    exact ⟨p, hyp, heyp, hU_of_wt p (by rw [hwt_U x hxU] at hwp; exact hwp)⟩
  -- Partition M into M2 (both ends in U), M1 (1 end in U), M0 (0 ends in U)
  let M2 := M.filter fun e => (e ∩ U).card = 2
  let M1 := M.filter fun e => (e ∩ U).card = 1
  have hM21_disj : Disjoint M2 M1 := disjoint_left.mpr fun e h2 h1 => by
    have := (mem_filter.mp h2).2; have := (mem_filter.mp h1).2; omega
  have hUM_sum : (U ∩ M.biUnion id).card = 2 * M2.card + M1.card := by
    have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ U) := fun e1 h1 e2 h2 hne =>
      (hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne).mono inter_subset_left inter_subset_left
    have heq : U ∩ M.biUnion id = M.biUnion fun e => e ∩ U := by
      ext x; simp only [mem_inter, mem_biUnion, id_eq]
      exact ⟨fun ⟨hxU, e, heM, hxe⟩ => ⟨e, heM, hxe, hxU⟩, fun ⟨e, heM, hxe, hxU⟩ => ⟨hxU, e, heM, hxe⟩⟩
    rw [heq, card_biUnion hpw]
    have hper : ∀ e ∈ M, (e ∩ U).card = (if (e ∩ U).card = 2 then 2 else 0) + (if (e ∩ U).card = 1 then 1 else 0) := by
      intro e he
      have hle2 : (e ∩ U).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq (hE2 e (hME he)))
      interval_cases h : (e ∩ U).card <;> simp
    rw [sum_congr rfl hper, sum_add_distrib]
    have h2 : ∑ e ∈ M, (if (e ∩ U).card = 2 then 2 else 0) = 2 * M2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ e ∈ M, (if (e ∩ U).card = 1 then 1 else 0) = M1.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [h2, h1]
  have hUM_eq : (U ∩ M.biUnion id).card + (U \ M.biUnion id).card = U.card := by
    have := card_sdiff_add_card_inter U (M.biUnion id); omega
  -- For any missed x ∈ U \ V(M), its neighbors in M are at most 2 per edge in M2, 1 per edge in M1, 0 in M0
  have hdeg_miss_le : ∀ x ∈ U \ M.biUnion id, (E.filter fun e => x ∈ e).card ≤ 2 * M2.card + M1.card := by
    intro x hx
    rw [hdeg_eq_nb]
    let Nx := W.filter fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E
    have hsub : Nx ⊆ M.biUnion fun e => e.filter fun y => y ∈ Nx := fun y hy => by
      obtain ⟨p, _, heyp, _⟩ := hnb_of_miss x hx y (mem_filter.mp hy).2.2
      exact mem_biUnion.mpr ⟨{y, p}, heyp, mem_filter.mpr ⟨mem_insert_self _ _, hy⟩⟩
    have hcard_le : Nx.card ≤ ∑ e ∈ M, (e.filter fun y => y ∈ Nx).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hper : ∀ e ∈ M, (e.filter fun y => y ∈ Nx).card ≤ (e ∩ U).card := by
      intro e he
      have he2 := hE2 e (hME he)
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      have ha_ok : a ∈ Nx → b ∈ U := fun ha => by
        obtain ⟨p, hpa, heap, hpU⟩ := hnb_of_miss x hx a (mem_filter.mp ha).2.2
        have hpeq : ({a, p} : Finset (Fin 13)) = {a, b} := by
          by_contra hne
          exact disjoint_left.mp (hMm _ heap _ he hne) (mem_insert_self _ _) (mem_insert_self _ _)
        have hpb : p = b := by
          have hp_in : p ∈ ({a, b} : Finset (Fin 13)) := hpeq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hp_in with h | h
          · exact absurd h.symm hpa
          · exact mem_singleton.mp h
        exact hpb ▸ hpU
      have hb_ok : b ∈ Nx → a ∈ U := fun hb => by
        obtain ⟨p, hpb, hebp, hpU⟩ := hnb_of_miss x hx b (mem_filter.mp hb).2.2
        have hpeq : ({b, p} : Finset (Fin 13)) = {a, b} := by
          by_contra hne
          exact disjoint_left.mp (hMm _ hebp _ he hne) (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        have hpa : p = a := by
          have hp_in : p ∈ ({a, b} : Finset (Fin 13)) := hpeq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hp_in with h | h
          · exact h
          · exact absurd (mem_singleton.mp h).symm hpb
        exact hpa ▸ hpU
      by_cases ha : a ∈ Nx <;> by_cases hb : b ∈ Nx
      · have h2 : ({a, b} : Finset (Fin 13)) ∩ U = {a, b} :=
          inter_eq_left.mpr (insert_subset (hb_ok hb) (singleton_subset_iff.mpr (ha_ok ha)))
        rw [h2]; exact card_le_card (filter_subset _ _)
      · have h1 : ({a, b} : Finset (Fin 13)).filter (fun y => y ∈ Nx) = {a} := by
          ext y; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hy, hyN⟩ => by rcases hy with rfl | rfl; rfl; exact absurd hyN hb, fun h => ⟨Or.inl h, h ▸ ha⟩⟩
        rw [h1, card_singleton]
        exact card_pos.mpr ⟨b, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), ha_ok ha⟩⟩
      · have h1 : ({a, b} : Finset (Fin 13)).filter (fun y => y ∈ Nx) = {b} := by
          ext y; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hy, hyN⟩ => by rcases hy with rfl | rfl; exact absurd hyN ha; rfl, fun h => ⟨Or.inr h, h ▸ hb⟩⟩
        rw [h1, card_singleton]
        exact card_pos.mpr ⟨a, mem_inter.mpr ⟨mem_insert_self _ _, hb_ok hb⟩⟩
      · have h0 : ({a, b} : Finset (Fin 13)).filter (fun y => y ∈ Nx) = ∅ := by
          ext y; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hyN; exact ha hyN; exact hb hyN
        rw [h0, card_empty]; omega
    have hsum_U : ∑ e ∈ M, (e ∩ U).card = 2 * M2.card + M1.card := by
      have hpw : (M : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ U) := fun e1 h1 e2 h2 hne =>
        (hMm e1 (mem_coe.mp h1) e2 (mem_coe.mp h2) hne).mono inter_subset_left inter_subset_left
      rw [← card_biUnion hpw]
      have heq : M.biUnion (fun e => e ∩ U) = U ∩ M.biUnion id := by
        ext y; simp only [mem_biUnion, mem_inter, id_eq]
        exact ⟨fun ⟨e, heM, hye, hyU⟩ => ⟨hyU, e, heM, hye⟩, fun ⟨hyU, e, heM, hye⟩ => ⟨e, heM, hye, hyU⟩⟩
      rw [heq, hUM_sum]
    exact hcard_le.trans ((sum_le_sum hper).trans (le_of_eq hsum_U))
  -- Helper: extract the unique non-U and U endpoints of an edge in M1
  have hM1_ends : ∀ e ∈ M1, ∃ y p : Fin 13, y ≠ p ∧ e = {y, p} ∧ y ∉ U ∧ p ∈ U := fun e he => by
    have heM := (mem_filter.mp he).1; have he1 := (mem_filter.mp he).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e (hME heM))
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · have : ({a, b} : Finset (Fin 13)) ∩ U = {a, b} := inter_eq_left.mpr (insert_subset ha (singleton_subset_iff.mpr hb))
      rw [this, card_pair hab] at he1; omega
    · exact ⟨b, a, hab.symm, pair_comm a b, hb, ha⟩
    · exact ⟨a, b, hab, rfl, ha, hb⟩
    · have : ({a, b} : Finset (Fin 13)) ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
        rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | h
        · exact ha (mem_inter.mp hz).2
        · exact hb (mem_singleton.mp h ▸ (mem_inter.mp hz).2)
      rw [this, card_empty] at he1; omega
  have hM1_other_nU : ∀ (x y : Fin 13), x ≠ y → ({x, y} : Finset (Fin 13)) ∈ M1 → x ∈ U → y ∉ U := fun x y hxy h1 hxU hyU => by
    have he1 := (mem_filter.mp h1).2
    rw [inter_eq_left.mpr (insert_subset hxU (singleton_subset_iff.mpr hyU)), card_pair hxy] at he1; omega
  have hM1_other_U : ∀ (x y : Fin 13), x ≠ y → ({x, y} : Finset (Fin 13)) ∈ M1 → x ∉ U → y ∈ U := fun x y hxy h1 hxnU => by
    by_contra hynU
    have he1 := (mem_filter.mp h1).2
    have hem : ({x, y} : Finset (Fin 13)) ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
      rcases mem_insert.mp (mem_inter.mp hz).1 with rfl | h
      · exact hxnU (mem_inter.mp hz).2
      · exact hynU (mem_singleton.mp h ▸ (mem_inter.mp hz).2)
    rw [hem, card_empty] at he1; omega
  -- Helper: extract the two U endpoints of an edge in M2
  have hM2_ends : ∀ e ∈ M2, ∃ a b : Fin 13, a ≠ b ∧ e = {a, b} ∧ a ∈ U ∧ b ∈ U := fun e he => by
    have heM := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e (hME heM))
    have hsub : ({a, b} : Finset (Fin 13)) = {a, b} ∩ U :=
      (eq_of_subset_of_card_le inter_subset_left (by rw [he2, card_pair hab])).symm
    have haU : a ∈ U := (mem_inter.mp (hsub ▸ mem_insert_self _ _)).2
    have hbU : b ∈ U := (mem_inter.mp (hsub ▸ mem_insert_of_mem (mem_singleton_self _))).2
    exact ⟨a, b, hab, rfl, haU, hbU⟩
  -- Helper: if u1 ∉ V(M) with u1 ∈ U, and {y, p} ∈ M with u1 ~ y, then p is NOT adjacent to any x ∉ U outside M1-y's,
  -- specifically: if x ∉ V(M) ∧ x ≠ u1, then {p, x} ∉ E; if {x, x'} ∈ M with x' ∉ U and {x, x'} ≠ {y, p}, then {p, x} ∉ E.
  have hp_not_outside : ∀ (u0 y p x : Fin 13), u0 ∈ U → u0 ∉ M.biUnion id → y ≠ p →
      ({y, p} : Finset (Fin 13)) ∈ M → ({u0, y} : Finset (Fin 13)) ∈ E →
      x ≠ u0 → (x ∉ M.biUnion id ∨ ∃ x' : Fin 13, x ≠ x' ∧ ({x, x'} : Finset (Fin 13)) ∈ M ∧ ({x, x'} : Finset (Fin 13)) ≠ {y, p} ∧ x' ∉ U) →
      ({p, x} : Finset (Fin 13)) ∉ E := fun u0 y p x hu0U hu0M hyp heyp hu0y hxu0 hxcond hpx => by
    rcases hxcond with hxM | ⟨x', hxx', hexx', hne, hx'nU⟩
    · exact matching_augment_two_false E wt M hME hMm hMmax u0 x y p hxu0.symm hyp hu0M hxM (Or.inl (hwt_pos u0)) heyp hu0y hpx
    · have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u0 y p x' x hyp hxx'.symm (fun h => hne (by rw [pair_comm x x', ← h])) hu0M
        heyp (by rw [pair_comm]; exact hexx') hu0y hpx
      rw [hwt_U u0 hu0U, hwt_nU x' hx'nU] at hle; omega
  -- Case split on whether M misses ≥ 2 vertices of U or exactly 1 vertex of U!
  by_cases hmiss2 : 2 ≤ (U \ M.biUnion id).card
  · -- CASE A: ≥ 2 missed vertices u1 ≠ u2 in U!
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U \ M.biUnion id).card)
    have hu1U := (mem_sdiff.mp hu1).1; have hu1M := (mem_sdiff.mp hu1).2
    have hu2U := (mem_sdiff.mp hu2).1; have hu2M := (mem_sdiff.mp hu2).2
    have hsum12 := matching_miss_two_deg_sum E hE2 wt M hME hMm hMmax u1 u2 hu12 hu1M hu2M (hwt_pos u1) (hwt_pos u2)
    have hd1 := hdeg4 u1 hu1U; have hd2 := hdeg4 u2 hu2U
    have hM4 : M.card = 4 := by omega
    have hmiss_eq2 : (U \ M.biUnion id).card = 2 := by
      have h1 := card_union_of_disjoint (disjoint_sdiff (s := M.biUnion id) (t := U))
      have h2 : (M.biUnion id ∪ (U \ M.biUnion id)).card ≤ W.card :=
        card_le_card (union_subset hVM_sub (sdiff_subset.trans hUW))
      rw [h1, hVM_card, hM4, hW10] at h2; omega
    have hUM_le4 : 2 * M2.card + M1.card ≤ 4 := by omega
    have hdeg1_le := hdeg_miss_le u1 hu1
    have hUM_eq4 : 2 * M2.card + M1.card = 4 := by omega
    -- Also show M2 = ∅: if e ∈ M2, u1 and u2 together send ≤ 2 edges to e (not_opposite_ends),
    -- so deg(u1)+deg(u2) ≤ 2*M2.card + 2*M1.card = 8 - 2*M2.card!
    have hM2_0 : M2.card = 0 := by
      -- Bound deg(u1) + deg(u2) ≤ 2 * (M2.card + M1.card)
      let N1 := W.filter fun y => y ≠ u1 ∧ ({u1, y} : Finset (Fin 13)) ∈ E
      let N2 := W.filter fun y => y ≠ u2 ∧ ({u2, y} : Finset (Fin 13)) ∈ E
      have h1_le : N1.card ≤ ∑ e ∈ M2 ∪ M1, (e.filter fun y => y ∈ N1).card := by
        have hsub : N1 ⊆ (M2 ∪ M1).biUnion fun e => e.filter fun y => y ∈ N1 := fun y hy => by
          obtain ⟨p, hyp, heyp, hpU⟩ := hnb_of_miss u1 hu1 y (mem_filter.mp hy).2.2
          have hpos : 1 ≤ (({y, p} : Finset (Fin 13)) ∩ U).card :=
            card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hpU⟩⟩
          have hle2 : (({y, p} : Finset (Fin 13)) ∩ U).card ≤ 2 :=
            (card_le_card inter_subset_left).trans (le_of_eq (card_pair hyp))
          have hmem : ({y, p} : Finset (Fin 13)) ∈ M2 ∪ M1 := by
            rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
            · exact mem_union_right _ (mem_filter.mpr ⟨heyp, by omega⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨heyp, h2⟩)
          exact mem_biUnion.mpr ⟨{y, p}, hmem, mem_filter.mpr ⟨mem_insert_self _ _, hy⟩⟩
        exact (card_le_card hsub).trans card_biUnion_le
      have h2_le : N2.card ≤ ∑ e ∈ M2 ∪ M1, (e.filter fun y => y ∈ N2).card := by
        have hsub : N2 ⊆ (M2 ∪ M1).biUnion fun e => e.filter fun y => y ∈ N2 := fun y hy => by
          obtain ⟨p, hyp, heyp, hpU⟩ := hnb_of_miss u2 hu2 y (mem_filter.mp hy).2.2
          have hpos : 1 ≤ (({y, p} : Finset (Fin 13)) ∩ U).card :=
            card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hpU⟩⟩
          have hle2 : (({y, p} : Finset (Fin 13)) ∩ U).card ≤ 2 :=
            (card_le_card inter_subset_left).trans (le_of_eq (card_pair hyp))
          have hmem : ({y, p} : Finset (Fin 13)) ∈ M2 ∪ M1 := by
            rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
            · exact mem_union_right _ (mem_filter.mpr ⟨heyp, by omega⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨heyp, h2⟩)
          exact mem_biUnion.mpr ⟨{y, p}, hmem, mem_filter.mpr ⟨mem_insert_self _ _, hy⟩⟩
        exact (card_le_card hsub).trans card_biUnion_le
      have hper : ∀ e ∈ M2 ∪ M1, (e.filter fun y => y ∈ N1).card + (e.filter fun y => y ∈ N2).card ≤ 2 := by
        intro e he
        have heM : e ∈ M := by rcases mem_union.mp he with h | h; exact (mem_filter.mp h).1; exact (mem_filter.mp h).1
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hE2 e (hME heM))
        have hn12 : ¬ (a ∈ N1 ∧ b ∈ N2) := fun ⟨ha, hb⟩ =>
          matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 a b hu12 hab hu1M hu2M heM (Or.inl (hwt_pos u1))
            (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2
        have hn21 : ¬ (b ∈ N1 ∧ a ∈ N2) := fun ⟨hb, ha⟩ =>
          matching_not_opposite_ends E wt M hME hMm hMmax u1 u2 b a hu12 hab.symm hu1M hu2M
            (by rw [pair_comm]; exact heM) (Or.inl (hwt_pos u1)) (mem_filter.mp hb).2.2 (mem_filter.mp ha).2.2
        have hle_a : ∀ S : Finset (Fin 13), (({a, b} : Finset (Fin 13)).filter fun y => y ∈ S).card =
            (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := fun S => by
          rw [filter_insert, filter_singleton]
          by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
          · simp [ha, hb, hab]
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        rw [hle_a N1, hle_a N2]
        by_cases ha1 : a ∈ N1
        · by_cases hb1 : b ∈ N1
          · have ha2 : a ∉ N2 := fun h => hn21 ⟨hb1, h⟩
            have hb2 : b ∉ N2 := fun h => hn12 ⟨ha1, h⟩
            rw [if_pos ha1, if_pos hb1, if_neg ha2, if_neg hb2]
          · have hb2 : b ∉ N2 := fun h => hn12 ⟨ha1, h⟩
            rw [if_pos ha1, if_neg hb1, if_neg hb2]; split_ifs <;> omega
        · by_cases hb1 : b ∈ N1
          · have ha2 : a ∉ N2 := fun h => hn21 ⟨hb1, h⟩
            rw [if_neg ha1, if_pos hb1, if_neg ha2]; split_ifs <;> omega
          · rw [if_neg ha1, if_neg hb1]; split_ifs <;> omega
      have htot : N1.card + N2.card ≤ 2 * (M2.card + M1.card) := by
        have h12 := Nat.add_le_add h1_le h2_le
        rw [← sum_add_distrib] at h12
        have h3 := (sum_le_sum hper).trans (by rw [sum_const, smul_eq_mul, mul_comm, card_union_of_disjoint hM21_disj])
        exact h12.trans h3
      have hN1_eq : N1.card = (E.filter fun e => u1 ∈ e).card := (hdeg_eq_nb u1).symm
      have hN2_eq : N2.card = (E.filter fun e => u2 ∈ e).card := (hdeg_eq_nb u2).symm
      omega
    have hM1_4 : M1.card = 4 := by omega
    have hM1_eq : M1 = M := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    -- Every edge of M is in M1 = {y, p} with y ∉ U, p ∈ U, and BOTH u1 ~ y and u2 ~ y!
    have hM_all_y : ∀ (y p : Fin 13), y ≠ p → ({y, p} : Finset (Fin 13)) ∈ M → y ∉ U → p ∈ U →
        ({u1, y} : Finset (Fin 13)) ∈ E ∧ ({u2, y} : Finset (Fin 13)) ∈ E := by
      intro y p hyp heyp hynU hpU
      have hhit : ∀ u0 ∈ ({u1, u2} : Finset (Fin 13)), ({u0, y} : Finset (Fin 13)) ∈ E := by
        intro u0 hu0
        have hu0_sd : u0 ∈ U \ M.biUnion id := by
          rcases mem_insert.mp hu0 with rfl | h; exact hu1; rw [mem_singleton.mp h]; exact hu2
        have hu0U := (mem_sdiff.mp hu0_sd).1
        by_contra hny
        let Nu := W.filter fun z => z ≠ u0 ∧ ({u0, z} : Finset (Fin 13)) ∈ E
        have hsub : Nu ⊆ (M.erase {y, p}).biUnion fun e => e.filter fun z => z ∈ Nu := fun z hz => by
          obtain ⟨q, hzq, hezq, hqU⟩ := hnb_of_miss u0 hu0_sd z (mem_filter.mp hz).2.2
          have hne : ({z, q} : Finset (Fin 13)) ≠ {y, p} := by
            intro heq
            have hz_in : z ∈ ({y, p} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hz_in with rfl | hzp
            · exact hny (mem_filter.mp hz).2.2
            · rw [mem_singleton.mp hzp] at heq
              have hq_in : q ∈ ({y, p} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hq_in with rfl | hqp
              · exact hynU hqU
              · exact hzq ((mem_singleton.mp hzp).trans (mem_singleton.mp hqp).symm)
          exact mem_biUnion.mpr ⟨{z, q}, mem_erase.mpr ⟨hne, hezq⟩, mem_filter.mpr ⟨mem_insert_self _ _, hz⟩⟩
        have hper : ∀ e ∈ M.erase {y, p}, (e.filter fun z => z ∈ Nu).card ≤ 1 := fun e he => by
          have he1 : e ∈ M1 := hM1_eq.symm ▸ (mem_erase.mp he).2
          obtain ⟨y', p', hyp', rfl, hy'nU, _⟩ := hM1_ends e he1
          have hp'_not : p' ∉ Nu := fun hp' => by
            obtain ⟨q, hpq, hepq, hqU⟩ := hnb_of_miss u0 hu0_sd p' (mem_filter.mp hp').2.2
            have heq : ({p', q} : Finset (Fin 13)) = {y', p'} := by
              by_contra hne
              exact disjoint_left.mp (hMm _ hepq _ (mem_erase.mp he).2 hne) (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
            have hqy : q = y' := by
              have hqin : q ∈ ({y', p'} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hqin with h | h; exact h; exact absurd (mem_singleton.mp h).symm hpq
            exact hy'nU (hqy ▸ hqU)
          have hsub1 : ({y', p'} : Finset (Fin 13)).filter (fun z => z ∈ Nu) ⊆ {y'} := fun z hz => by
            rcases mem_insert.mp (mem_filter.mp hz).1 with rfl | h; exact mem_singleton_self _
            exact absurd (mem_singleton.mp h ▸ (mem_filter.mp hz).2) hp'_not
          exact (card_le_card hsub1).trans (le_of_eq (card_singleton _))
        have hle := (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hper).trans (by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem heyp, hM4])))
        rw [← hdeg_eq_nb] at hle; have := hdeg4 u0 hu0U; omega
      exact ⟨hhit u1 (mem_insert_self _ _), hhit u2 (mem_insert_of_mem (mem_singleton_self _))⟩
    -- Take A = U.erase u2 (card = 5): A is a 5-independent set and every x ∈ A has deg = 4!
    have hU_eq6 : U.card = 6 := by omega
    let A := U.erase u2
    have hAU : A ⊆ U := erase_subset _ _
    have hA5 : A.card = 5 := by rw [card_erase_of_mem hu2U, hU_eq6]
    have hno_edge_U : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → ({x, z} : Finset (Fin 13)) ∉ E := by
      intro x hxU z hzU hxz hxzE
      by_cases hxM : x ∈ M.biUnion id <;> by_cases hzM : z ∈ M.biUnion id
      · obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
        obtain ⟨yz, hyzz, hez⟩ := matching_partner' E hE2 M hME z hzM
        have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx (hM1_eq.symm ▸ hex) hxU
        have hyznU : yz ∉ U := hM1_other_nU z yz hyzz (hM1_eq.symm ▸ hez) hzU
        have hne_xz : ({yx, x} : Finset (Fin 13)) ≠ {yz, z} := by
          intro heq
          have hz_in : z ∈ ({yx, x} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hz_in with rfl | h; exact hyxnU hzU; exact hxz (mem_singleton.mp h).symm
        have h1 := hM_all_y yx x hyxx.symm (by rw [pair_comm]; exact hex) hyxnU hxU
        have h2 := hM_all_y yz z hyzz.symm (by rw [pair_comm]; exact hez) hyznU hzU
        exact matching_augment_three_false E wt M hME hMm hMmax u1 u2 yx x yz z hu12 hne_xz hu1M hu2M
          (Or.inl (hwt_pos u1)) (by rw [pair_comm]; exact hex) (by rw [pair_comm]; exact hez) hyxx.symm hyzz.symm h1.1 h2.2 hxzE
      · obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
        have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx (hM1_eq.symm ▸ hex) hxU
        have hle := matching_weight_partner_ge E wt M hME hMm hMmax z x yx hyxx hzM hex (by rw [pair_comm]; exact hxzE)
        rw [hwt_U z hzU, hwt_nU yx hyxnU] at hle; omega
      · obtain ⟨yz, hyzz, hez⟩ := matching_partner' E hE2 M hME z hzM
        have hyznU : yz ∉ U := hM1_other_nU z yz hyzz (hM1_eq.symm ▸ hez) hzU
        have hle := matching_weight_partner_ge E wt M hME hMm hMmax x z yz hyzz hxM hez hxzE
        rw [hwt_U x hxU, hwt_nU yz hyznU] at hle; omega
      · exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax x z hxz hxM hzM (Or.inl (hwt_pos x)) hxzE
    have hdeg_A4 : ∀ x ∈ A, (E.filter fun e => x ∈ e).card = 4 := fun x hxA => by
      have hxU := hAU hxA
      have hge := hdeg4 x hxU
      rw [hdeg_eq_nb] at hge ⊢
      have hsub : W.filter (fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E) ⊆ W \ U := fun y hy =>
        mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun hyU => hno_edge_U x hxU y hyU (mem_filter.mp hy).2.1.symm (mem_filter.mp hy).2.2⟩
      have hle := (card_le_card hsub).trans (by rw [card_sdiff_of_subset hUW, hW10, hU_eq6])
      omega
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ := hno5i A hAU hA5 hdeg_A4
    exact hno_edge_U x (hAU hx) y (hAU hy) hxy hexy
  · -- CASE B: M misses ONLY u ∈ U!
    have hmiss1 : (U \ M.biUnion id).card = 1 := by omega
    have hU_sdiff_eq : U \ M.biUnion id = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu_sd) (by rw [card_singleton, hmiss1])).symm
    have h4_le_sum : 4 ≤ 2 * M2.card + M1.card := (hdeg4 u huU).trans (hdeg_miss_le u hu_sd)
    have hsum_le5 : 2 * M2.card + M1.card ≤ 5 := by omega
    have hM2_le2 : M2.card ≤ 2 := by omega
    -- Every w ∈ W \ (V(M) ∪ {u}) has w ∉ U
    have hout_nU : ∀ w ∈ W, w ∉ M.biUnion id → w ≠ u → w ∉ U := fun w _ hwM hwu hwU =>
      hwu (mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hwU, hwM⟩))
    -- Every e ∈ M \ (M2 ∪ M1) has both ends ∉ U
    have hM0_nU : ∀ e ∈ M, e ∉ M2 → e ∉ M1 → ∀ z ∈ e, z ∉ U := fun e heM h2 h1 z hze hzU => by
      have hpos : 1 ≤ (e ∩ U).card := card_pos.mpr ⟨z, mem_inter.mpr ⟨hze, hzU⟩⟩
      have hle2 : (e ∩ U).card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq (hE2 e (hME heM)))
      rcases Nat.lt_or_eq_of_le hle2 with hlt | heq
      · exact h1 (mem_filter.mpr ⟨heM, by omega⟩)
      · exact h2 (mem_filter.mpr ⟨heM, heq⟩)
    -- Dispatch on M2.card ∈ {0, 1, 2}!
    interval_cases hM2c : M2.card
    · -- SUBCASE k_in = 0: M1.card = 4, M = M1, U.card = 5, U is a 5-independent set with deg = 4!
      have hM1_leM : M1.card ≤ M.card := card_le_card (filter_subset _ _)
      have hM1_le4 : M1.card ≤ 4 := hM1_leM.trans hM_le4
      have hM1_4 : M1.card = 4 := by omega
      have hM4 : M.card = 4 := by omega
      have hM1_eq : M1 = M := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hU5 : U.card = 5 := by omega
      have hM_all_y : ∀ (y p : Fin 13), y ≠ p → ({y, p} : Finset (Fin 13)) ∈ M → y ∉ U → p ∈ U →
          ({u, y} : Finset (Fin 13)) ∈ E := by
        intro y p hyp heyp hynU hpU
        by_contra hny
        let Nu := W.filter fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E
        have hsub : Nu ⊆ (M.erase {y, p}).biUnion fun e => e.filter fun z => z ∈ Nu := fun z hz => by
          obtain ⟨q, hzq, hezq, hqU⟩ := hnb_of_miss u hu_sd z (mem_filter.mp hz).2.2
          have hne : ({z, q} : Finset (Fin 13)) ≠ {y, p} := by
            intro heq
            have hz_in : z ∈ ({y, p} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hz_in with rfl | hzp
            · exact hny (mem_filter.mp hz).2.2
            · rw [mem_singleton.mp hzp] at heq
              have hq_in : q ∈ ({y, p} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hq_in with rfl | hqp; exact hynU hqU; exact hzq ((mem_singleton.mp hzp).trans (mem_singleton.mp hqp).symm)
          exact mem_biUnion.mpr ⟨{z, q}, mem_erase.mpr ⟨hne, hezq⟩, mem_filter.mpr ⟨mem_insert_self _ _, hz⟩⟩
        have hper : ∀ e ∈ M.erase {y, p}, (e.filter fun z => z ∈ Nu).card ≤ 1 := fun e he => by
          obtain ⟨y', p', _, rfl, hy'nU, _⟩ := hM1_ends e (hM1_eq.symm ▸ (mem_erase.mp he).2)
          have hp'_not : p' ∉ Nu := fun hp' => by
            obtain ⟨q, hpq, hepq, hqU⟩ := hnb_of_miss u hu_sd p' (mem_filter.mp hp').2.2
            have heq : ({p', q} : Finset (Fin 13)) = {y', p'} := by
              by_contra hne
              exact disjoint_left.mp (hMm _ hepq _ (mem_erase.mp he).2 hne) (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
            have hqy : q = y' := by
              have hqin : q ∈ ({y', p'} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hqin with h | h; exact h; exact absurd (mem_singleton.mp h).symm hpq
            exact hy'nU (hqy ▸ hqU)
          have hsub1 : ({y', p'} : Finset (Fin 13)).filter (fun z => z ∈ Nu) ⊆ {y'} := fun z hz => by
            rcases mem_insert.mp (mem_filter.mp hz).1 with rfl | h; exact mem_singleton_self _
            exact absurd (mem_singleton.mp h ▸ (mem_filter.mp hz).2) hp'_not
          exact (card_le_card hsub1).trans (le_of_eq (card_singleton _))
        have hle := (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hper).trans (by
          rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem heyp, hM4])))
        rw [← hdeg_eq_nb] at hle; have := hdeg4 u huU; omega
      -- Unique 10th vertex z0 ∈ W \ (V(M) ∪ {u})
      have hno_U : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → ({x, z} : Finset (Fin 13)) ∉ E := by
        intro x hxU z hzU hxz hxzE
        by_cases hxM : x ∈ M.biUnion id <;> by_cases hzM : z ∈ M.biUnion id
        · obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
          obtain ⟨yz, hyzz, hez⟩ := matching_partner' E hE2 M hME z hzM
          have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx (hM1_eq.symm ▸ hex) hxU
          have hyznU : yz ∉ U := hM1_other_nU z yz hyzz (hM1_eq.symm ▸ hez) hzU
          have hne_xz : ({yx, x} : Finset (Fin 13)) ≠ {yz, z} := by
            intro heq
            have hz_in : z ∈ ({yx, x} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hz_in with rfl | h; exact hyxnU hzU; exact hxz (mem_singleton.mp h).symm
          have huyx := hM_all_y yx x hyxx.symm (by rw [pair_comm]; exact hex) hyxnU hxU
          have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u yx x yz z hyxx.symm hyzz.symm hne_xz huM
            (by rw [pair_comm]; exact hex) (by rw [pair_comm]; exact hez) huyx hxzE
          rw [hwt_U u huU, hwt_nU yz hyznU] at hle; omega
        · have hzu : z = u := mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hzU, hzM⟩); subst hzu
          obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
          have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx (hM1_eq.symm ▸ hex) hxU
          have hle := matching_weight_partner_ge E wt M hME hMm hMmax z x yx hyxx hzM hex (by rw [pair_comm]; exact hxzE)
          rw [hwt_U z hzU, hwt_nU yx hyxnU] at hle; omega
        · have hxu : x = u := mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hxU, hxM⟩); subst hxu
          obtain ⟨yz, hyzz, hez⟩ := matching_partner' E hE2 M hME z hzM
          have hyznU : yz ∉ U := hM1_other_nU z yz hyzz (hM1_eq.symm ▸ hez) hzU
          have hle := matching_weight_partner_ge E wt M hME hMm hMmax x z yz hyzz hxM hez hxzE
          rw [hwt_U x hxU, hwt_nU yz hyznU] at hle; omega
        · have hxu : x = u := mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hxU, hxM⟩)
          have hzu : z = u := mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hzU, hzM⟩)
          exact hxz (hxu.trans hzu.symm)
      -- Every x ∈ U has N(x) ⊆ V(M) \ U (size 4), so deg = 4!
      have hdeg_U4 : ∀ x ∈ U, (E.filter fun e => x ∈ e).card = 4 := fun x hxU => by
        have hge := hdeg4 x hxU
        rw [hdeg_eq_nb] at hge ⊢
        have hsub : W.filter (fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E) ⊆ M.biUnion id \ U := fun y hy => by
          have hyW := (mem_filter.mp hy).1; have hyx := (mem_filter.mp hy).2.1; have hxyE := (mem_filter.mp hy).2.2
          have hynU : y ∉ U := fun hyU => hno_U x hxU y hyU hyx.symm hxyE
          have hyM : y ∈ M.biUnion id := by
            by_cases hxM : x ∈ M.biUnion id
            · obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
              have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx (hM1_eq.symm ▸ hex) hxU
              have huyx := hM_all_y yx x hyxx.symm (by rw [pair_comm]; exact hex) hyxnU hxU
              by_contra hynM
              have hyu : y ≠ u := fun h => hynU (h ▸ huU)
              exact hp_not_outside u yx x y huU huM hyxx.symm (by rw [pair_comm]; exact hex) huyx hyu (Or.inl hynM) hxyE
            · have hxu : x = u := mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hxU, hxM⟩); subst hxu
              by_contra hynM
              exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax x y hyx.symm hxM hynM (Or.inl (hwt_pos x)) hxyE
          exact mem_sdiff.mpr ⟨hyM, hynU⟩
        have hsd4 : (M.biUnion id \ U).card = 4 := by
          have hsp := card_sdiff_add_card_inter (M.biUnion id) U
          rw [inter_comm (M.biUnion id) U, hUM_sum, hM1_4, hVM_card, hM4] at hsp; omega
        have hle := (card_le_card hsub).trans (le_of_eq hsd4)
        omega
      obtain ⟨x, hx, y, hy, hxy, hexy⟩ := hno5i U Subset.rfl hU5 hdeg_U4
      exact hno_U x hx y hy hxy hexy
    · -- SUBCASE k_in = 1: M2 = {{a, b}}, M1.card ∈ {2, 3}!
      obtain ⟨e0, he0_eq⟩ := card_eq_one.mp hM2c
      have he0M2 : e0 ∈ M2 := he0_eq.symm ▸ mem_singleton_self _
      have he0M : e0 ∈ M := (mem_filter.mp he0M2).1
      obtain ⟨a, b, hab, rfl, haU, hbU⟩ := hM2_ends e0 he0M2
      have hM1_23 : M1.card = 2 ∨ M1.card = 3 := by omega
      -- Helper: any neighbor of u lies in {a, b} or is the non-U end of some edge in M1
      have hu_nb_in : ∀ y : Fin 13, ({u, y} : Finset (Fin 13)) ∈ E →
          y = a ∨ y = b ∨ ∃ p : Fin 13, y ≠ p ∧ ({y, p} : Finset (Fin 13)) ∈ M1 ∧ y ∉ U ∧ p ∈ U := by
        intro y huy
        obtain ⟨p, hyp, heyp, hpU⟩ := hnb_of_miss u hu_sd y huy
        by_cases hyU : y ∈ U
        · have he2 : ({y, p} : Finset (Fin 13)) ∈ M2 := mem_filter.mpr ⟨heyp, by
            rw [inter_eq_left.mpr (insert_subset hyU (singleton_subset_iff.mpr hpU)), card_pair hyp]⟩
          have heq : ({y, p} : Finset (Fin 13)) = {a, b} := mem_singleton.mp (he0_eq ▸ he2)
          have hyin : y ∈ ({a, b} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
          rcases mem_insert.mp hyin with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h))
        · have he1 : ({y, p} : Finset (Fin 13)) ∈ M1 := mem_filter.mpr ⟨heyp, by
            have : ({y, p} : Finset (Fin 13)) ∩ U = {p} := by
              ext z; simp only [mem_inter, mem_insert, mem_singleton]
              exact ⟨fun ⟨hz, hzU⟩ => by rcases hz with rfl | rfl; exact absurd hzU hyU; rfl, fun h => ⟨Or.inr h, h ▸ hpU⟩⟩
            rw [this, card_singleton]⟩
          exact Or.inr (Or.inr ⟨p, hyp, he1, hyU, hpU⟩)
      -- Helper: if u ~ a, u ~ b, and {y1, p1} ∈ M1 with u ~ y1, then N(p1) ⊆ M1-y's (card ≤ M1.card ≤ 3 < 4)!
      have hkill_ab : ({u, a} : Finset (Fin 13)) ∈ E → ({u, b} : Finset (Fin 13)) ∈ E →
          ∀ (y1 p1 : Fin 13), y1 ≠ p1 → ({y1, p1} : Finset (Fin 13)) ∈ M1 → y1 ∉ U → p1 ∈ U →
          ({u, y1} : Finset (Fin 13)) ∈ E → False := by
        intro hua hub y1 p1 hyp1 he1M1 hy1nU hp1U huy1
        have he1M : ({y1, p1} : Finset (Fin 13)) ∈ M := (mem_filter.mp he1M1).1
        have hne10 : ({y1, p1} : Finset (Fin 13)) ≠ {a, b} := fun h => by
          have : ({y1, p1} : Finset (Fin 13)) ∈ M2 := h.symm ▸ he0M2
          exact disjoint_left.mp hM21_disj this he1M1
        have hsub : W.filter (fun z => z ≠ p1 ∧ ({p1, z} : Finset (Fin 13)) ∈ E) ⊆ M1.biUnion fun e => e \ U := by
          intro z hz
          have hzW := (mem_filter.mp hz).1; have hzp1 := (mem_filter.mp hz).2.1; have hp1z := (mem_filter.mp hz).2.2
          have hzu : z ≠ u := fun h => by
            subst h
            have hle := matching_weight_partner_ge E wt M hME hMm hMmax z p1 y1 hyp1.symm huM
              (by rw [pair_comm]; exact he1M) (by rw [pair_comm]; exact hp1z)
            rw [hwt_U z huU, hwt_nU y1 hy1nU] at hle; omega
          have hzM : z ∈ M.biUnion id := by
            by_contra hznM
            exact hp_not_outside u y1 p1 z huU huM hyp1 he1M huy1 hzu (Or.inl hznM) hp1z
          obtain ⟨q, hzq, hezq⟩ := matching_partner' E hE2 M hME z hzM
          by_cases hzq1 : ({z, q} : Finset (Fin 13)) = {y1, p1}
          · have hzy1 : z = y1 := by
              have hzin : z ∈ ({y1, p1} : Finset (Fin 13)) := hzq1 ▸ mem_insert_self _ _
              rcases mem_insert.mp hzin with rfl | h; rfl; exact absurd (mem_singleton.mp h) hzp1
            exact mem_biUnion.mpr ⟨{y1, p1}, he1M1, mem_sdiff.mpr ⟨hzy1 ▸ mem_insert_self _ _, hzy1 ▸ hy1nU⟩⟩
          · by_cases hzq2 : ({z, q} : Finset (Fin 13)) ∈ M2
            · have heq : ({z, q} : Finset (Fin 13)) = {a, b} := mem_singleton.mp (he0_eq ▸ hzq2)
              have hzin : z ∈ ({a, b} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp hzin with hza | hzb
              · rw [hza] at hp1z
                have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u b a y1 p1 hab.symm hyp1
                  (fun h => hne10 (by rw [← h, pair_comm])) huM (by rw [pair_comm]; exact he0M) he1M hub (by rw [pair_comm]; exact hp1z)
                rw [hwt_U u huU, hwt_nU y1 hy1nU] at hle; omega
              · rw [mem_singleton.mp hzb] at hp1z
                have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u a b y1 p1 hab hyp1
                  hne10.symm huM he0M he1M hua (by rw [pair_comm]; exact hp1z)
                rw [hwt_U u huU, hwt_nU y1 hy1nU] at hle; omega
            · by_cases hzqM1 : ({z, q} : Finset (Fin 13)) ∈ M1
              · by_cases hzU : z ∈ U
                · have hqnU : q ∉ U := hM1_other_nU z q hzq hzqM1 hzU
                  exact absurd hp1z (hp_not_outside u y1 p1 z huU huM hyp1 he1M huy1 hzu
                    (Or.inr ⟨q, hzq, hezq, hzq1, hqnU⟩))
                · exact mem_biUnion.mpr ⟨{z, q}, hzqM1, mem_sdiff.mpr ⟨mem_insert_self _ _, hzU⟩⟩
              · have hqnU := hM0_nU _ hezq hzq2 hzqM1 q (mem_insert_of_mem (mem_singleton_self _))
                exact absurd hp1z (hp_not_outside u y1 p1 z huU huM hyp1 he1M huy1 hzu
                  (Or.inr ⟨q, hzq, hezq, hzq1, hqnU⟩))
        have hbi_le : (M1.biUnion fun e => e \ U).card ≤ M1.card := by
          calc (M1.biUnion fun e => e \ U).card ≤ ∑ e ∈ M1, (e \ U).card := card_biUnion_le
            _ = ∑ _e ∈ M1, 1 := sum_congr rfl fun e he => by
                have he1 := (mem_filter.mp he).2
                have he2 := hE2 e (hME (mem_filter.mp he).1)
                have hsp := card_sdiff_add_card_inter e U; omega
            _ = M1.card := by simp
        have hge := hdeg4 p1 hp1U; rw [hdeg_eq_nb] at hge
        have hle := (card_le_card hsub).trans hbi_le
        omega
      -- Helper: count how many edges of M1 have u ~ y
      let Y1 := M1.biUnion fun e => e \ U
      have hY1_card : Y1.card = M1.card := by
        have hpw : (M1 : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e \ U) := fun e1 h1 e2 h2 hne =>
          (hMm e1 (mem_filter.mp (mem_coe.mp h1)).1 e2 (mem_filter.mp (mem_coe.mp h2)).1 hne).mono sdiff_subset sdiff_subset
        rw [card_biUnion hpw]
        calc ∑ e ∈ M1, (e \ U).card = ∑ _e ∈ M1, 1 := sum_congr rfl fun e he => by
              have hsp := card_sdiff_add_card_inter e U
              have := hE2 e (hME (mem_filter.mp he).1); have := (mem_filter.mp he).2; omega
          _ = M1.card := by simp
      have hNu_sub : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ {a, b} ∪ Y1 := by
        intro z hz
        rcases hu_nb_in z (mem_filter.mp hz).2.2 with rfl | rfl | ⟨p, _, heM1, hznU, _⟩
        · exact mem_union_left _ (mem_insert_self _ _)
        · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨{z, p}, heM1, mem_sdiff.mpr ⟨mem_insert_self _ _, hznU⟩⟩)
      have hNu_ge4 : 4 ≤ (W.filter fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E).card := by
        rw [← hdeg_eq_nb]; exact hdeg4 u huU
      have hdj_ab_Y1 : Disjoint ({a, b} : Finset (Fin 13)) Y1 := disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨e, _, hxe⟩ := mem_biUnion.mp h2
        rcases mem_insert.mp h1 with rfl | h
        · exact (mem_sdiff.mp hxe).2 haU
        · exact (mem_sdiff.mp hxe).2 (mem_singleton.mp h ▸ hbU)
      by_cases hab_both : ({u, a} : Finset (Fin 13)) ∈ E ∧ ({u, b} : Finset (Fin 13)) ∈ E
      · -- u ~ a and u ~ b: since deg(u) ≥ 4, u hits at least one y1 ∈ Y1!
        have hY1_hit : (Y1.filter fun z => ({u, z} : Finset (Fin 13)) ∈ E).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
          have hsub2 : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ {a, b} := fun z hz => by
            rcases mem_union.mp (hNu_sub hz) with h | h; exact h
            exfalso; exact notMem_empty z (hem ▸ mem_filter.mpr ⟨h, (mem_filter.mp hz).2.2⟩)
          have := (card_le_card hsub2).trans (le_of_eq (card_pair hab)); omega
        obtain ⟨y1, hy1⟩ := hY1_hit
        obtain ⟨e1, he1M1, hy1_sd⟩ := mem_biUnion.mp (mem_filter.mp hy1).1
        obtain ⟨y1', p1, hyp1, rfl, hy1'nU, hp1U⟩ := hM1_ends e1 he1M1
        have hy1eq : y1 = y1' := by
          rcases mem_insert.mp (mem_sdiff.mp hy1_sd).1 with h | h; exact h
          exact absurd (mem_singleton.mp h ▸ hp1U) (mem_sdiff.mp hy1_sd).2
        subst hy1eq
        exact hkill_ab hab_both.1 hab_both.2 y1 p1 hyp1 he1M1 hy1'nU hp1U (mem_filter.mp hy1).2
      · -- At most one of {u~a, u~b} holds! Then M1.card = 3, u hits ALL 3 of Y1, and exactly one of {a, b}!
        have hM1_3 : M1.card = 3 := by
          rcases hM1_23 with h2 | h3
          · exfalso
            have hab_le1 : (({a, b} : Finset (Fin 13)).filter fun z => ({u, z} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
              rw [filter_insert, filter_singleton]
              by_cases ha' : ({u, a} : Finset (Fin 13)) ∈ E <;> by_cases hb' : ({u, b} : Finset (Fin 13)) ∈ E
              · exact absurd ⟨ha', hb'⟩ hab_both
              · simp [ha', hb']
              · simp [ha', hb']
              · simp [ha', hb']
            have hsub' : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆
                (({a, b} : Finset (Fin 13)).filter fun z => ({u, z} : Finset (Fin 13)) ∈ E) ∪ Y1 := fun z hz => by
              rcases mem_union.mp (hNu_sub hz) with h | h
              · exact mem_union_left _ (mem_filter.mpr ⟨h, (mem_filter.mp hz).2.2⟩)
              · exact mem_union_right _ h
            have hle : (W.filter fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E).card ≤ 3 :=
              (card_le_card hsub').trans ((card_union_le _ _).trans (by rw [hY1_card, h2]; omega))
            omega
          · exact h3
        have hM4 : M.card = 4 := by
          have : (M2 ∪ M1).card ≤ M.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
          rw [card_union_of_disjoint hM21_disj, hM2c, hM1_3] at this; omega
        have hM_eq21 : M = M2 ∪ M1 := (eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
          (by rw [card_union_of_disjoint hM21_disj, hM2c, hM1_3, hM4])).symm
        -- WLOG pick a_miss ∈ {a, b} with {u, a_miss} ∉ E and b_hit ∈ {a, b} with {u, b_hit} ∈ E,
        -- and show u hits ALL 3 vertices of Y1!
        have hY1_all : ∀ y ∈ Y1, ({u, y} : Finset (Fin 13)) ∈ E := by
          intro y hyY1; by_contra hny
          have hab_le1 : (({a, b} : Finset (Fin 13)).filter fun z => ({u, z} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            rw [filter_insert, filter_singleton]
            by_cases ha' : ({u, a} : Finset (Fin 13)) ∈ E <;> by_cases hb' : ({u, b} : Finset (Fin 13)) ∈ E
            · exact absurd ⟨ha', hb'⟩ hab_both
            · simp [ha', hb']
            · simp [ha', hb']
            · simp [ha', hb']
          have hsub' : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆
              (({a, b} : Finset (Fin 13)).filter fun z => ({u, z} : Finset (Fin 13)) ∈ E) ∪ Y1.erase y := fun z hz => by
            rcases mem_union.mp (hNu_sub hz) with h | h
            · exact mem_union_left _ (mem_filter.mpr ⟨h, (mem_filter.mp hz).2.2⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨fun hzy => hny (hzy ▸ (mem_filter.mp hz).2.2), h⟩)
          have hle : (W.filter fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E).card ≤ 3 :=
            (card_le_card hsub').trans ((card_union_le _ _).trans (by rw [card_erase_of_mem hyY1, hY1_card, hM1_3]; omega))
          omega
        have hex_ab : ∃ a0 b0 : Fin 13, a0 ≠ b0 ∧ ({a0, b0} : Finset (Fin 13)) = {a, b} ∧
            a0 ∈ U ∧ b0 ∈ U ∧ ({u, a0} : Finset (Fin 13)) ∉ E ∧ ({u, b0} : Finset (Fin 13)) ∈ E := by
          by_cases hua : ({u, a} : Finset (Fin 13)) ∈ E
          · have hnb : ({u, b} : Finset (Fin 13)) ∉ E := fun h => hab_both ⟨hua, h⟩
            exact ⟨b, a, hab.symm, pair_comm b a, hbU, haU, hnb, hua⟩
          · have hub : ({u, b} : Finset (Fin 13)) ∈ E := by
              by_contra hnb
              have hsub' : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ Y1 := fun z hz => by
                rcases mem_union.mp (hNu_sub hz) with h | h
                · rcases mem_insert.mp h with rfl | h'; exact absurd (mem_filter.mp hz).2.2 hua
                  exact absurd (mem_singleton.mp h' ▸ (mem_filter.mp hz).2.2) hnb
                · exact h
              have := (card_le_card hsub').trans (le_of_eq (by rw [hY1_card, hM1_3])); omega
            exact ⟨a, b, hab, rfl, haU, hbU, hua, hub⟩
        obtain ⟨a0, b0, hab0, hab0_eq, ha0U, hb0U, hua0, hub0⟩ := hex_ab
        have he0M' : ({a0, b0} : Finset (Fin 13)) ∈ M := hab0_eq.symm ▸ he0M
        have hU6' : U.card = 6 := by omega
        -- A = U.erase b0 has card 5 and is a 5-independent set with deg = 4!
        let A := U.erase b0
        have hAU : A ⊆ U := erase_subset _ _
        have hA5 : A.card = 5 := by rw [card_erase_of_mem hb0U, hU6']
        have hno_A : ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ({x, z} : Finset (Fin 13)) ∉ E := by
          intro x hxA z hzA hxz hxzE
          have hxU := (mem_erase.mp hxA).2; have hxb0 := (mem_erase.mp hxA).1
          have hzU := (mem_erase.mp hzA).2; have hzb0 := (mem_erase.mp hzA).1
          -- Helper: any x ∈ A \ {u, a0} is the U-end of an edge {yx, x} ∈ M1 with u ~ yx
          have hM1_of_A : ∀ v ∈ A, v ≠ u → v ≠ a0 →
              ∃ yv : Fin 13, yv ≠ v ∧ ({yv, v} : Finset (Fin 13)) ∈ M1 ∧ yv ∉ U ∧ ({u, yv} : Finset (Fin 13)) ∈ E := by
            intro v hvA hvu hva0
            have hvU := (mem_erase.mp hvA).2; have hvb0 := (mem_erase.mp hvA).1
            have hvM : v ∈ M.biUnion id := by
              by_contra hvnM; exact hvu (mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hvU, hvnM⟩))
            obtain ⟨yv, hyvv, hev⟩ := matching_partner' E hE2 M hME v hvM
            have hev1 : ({v, yv} : Finset (Fin 13)) ∈ M1 := by
              rw [hM_eq21] at hev; rcases mem_union.mp hev with h2 | h1
              · exfalso
                have heq : ({v, yv} : Finset (Fin 13)) = {a0, b0} := (mem_singleton.mp (he0_eq ▸ h2)).trans hab0_eq.symm
                have hvin : v ∈ ({a0, b0} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp hvin with rfl | h'; exact hva0 rfl; exact hvb0 (mem_singleton.mp h')
              · exact h1
            have hyvnU : yv ∉ U := hM1_other_nU v yv hyvv hev1 hvU
            have hyvY1 : yv ∈ Y1 := mem_biUnion.mpr ⟨{v, yv}, hev1, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hyvnU⟩⟩
            exact ⟨yv, hyvv.symm, by rw [pair_comm]; exact hev1, hyvnU, hY1_all yv hyvY1⟩
          -- Case split on whether x or z is u or a0
          by_cases hxu : x = u
          · subst hxu
            by_cases hza0 : z = a0
            · exact hua0 (hza0 ▸ hxzE)
            · obtain ⟨yz, hyzz, hez1, hyznU, _⟩ := hM1_of_A z hzA hxz.symm hza0
              have hle := matching_weight_partner_ge E wt M hME hMm hMmax x z yz hyzz.symm huM
                (by rw [pair_comm]; exact (mem_filter.mp hez1).1) hxzE
              rw [hwt_U x huU, hwt_nU yz hyznU] at hle; omega
          · by_cases hzu : z = u
            · subst hzu
              by_cases hxa0 : x = a0
              · exact hua0 (by rw [← hxa0, pair_comm]; exact hxzE)
              · obtain ⟨yx, hyxx, hex1, hyxnU, _⟩ := hM1_of_A x hxA hxu hxa0
                have hle := matching_weight_partner_ge E wt M hME hMm hMmax z x yx hyxx.symm huM
                  (by rw [pair_comm]; exact (mem_filter.mp hex1).1) (by rw [pair_comm]; exact hxzE)
                rw [hwt_U z huU, hwt_nU yx hyxnU] at hle; omega
            · by_cases hxa0 : x = a0
              · subst hxa0
                obtain ⟨yz, hyzz, hez1, hyznU, _⟩ := hM1_of_A z hzA hzu hxz.symm
                have hne : ({b0, x} : Finset (Fin 13)) ≠ {yz, z} := fun h => by
                  have : ({yz, z} : Finset (Fin 13)) ∈ M2 := by
                    rw [← h, pair_comm, hab0_eq]; exact he0M2
                  exact disjoint_left.mp hM21_disj this hez1
                have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u b0 x yz z hab0.symm hyzz hne huM
                  (by rw [pair_comm]; exact he0M') (mem_filter.mp hez1).1 hub0 hxzE
                rw [hwt_U u huU, hwt_nU yz hyznU] at hle; omega
              · by_cases hza0 : z = a0
                · subst hza0
                  obtain ⟨yx, hyxx, hex1, hyxnU, _⟩ := hM1_of_A x hxA hxu hxa0
                  have hne : ({b0, z} : Finset (Fin 13)) ≠ {yx, x} := fun h => by
                    have : ({yx, x} : Finset (Fin 13)) ∈ M2 := by
                      rw [← h, pair_comm, hab0_eq]; exact he0M2
                    exact disjoint_left.mp hM21_disj this hex1
                  have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u b0 z yx x hab0.symm hyxx hne huM
                    (by rw [pair_comm]; exact he0M') (mem_filter.mp hex1).1 hub0 (by rw [pair_comm]; exact hxzE)
                  rw [hwt_U u huU, hwt_nU yx hyxnU] at hle; omega
                · obtain ⟨yx, hyxx, hex1, hyxnU, huyx⟩ := hM1_of_A x hxA hxu hxa0
                  obtain ⟨yz, hyzz, hez1, hyznU, _⟩ := hM1_of_A z hzA hzu hza0
                  have hne : ({yx, x} : Finset (Fin 13)) ≠ {yz, z} := fun h => by
                    have hzin : z ∈ ({yx, x} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                    rcases mem_insert.mp hzin with rfl | h'; exact hyxnU hzU; exact hxz (mem_singleton.mp h').symm
                  have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u yx x yz z hyxx hyzz hne huM
                    (mem_filter.mp hex1).1 (mem_filter.mp hez1).1 huyx hxzE
                  rw [hwt_U u huU, hwt_nU yz hyznU] at hle; omega
        -- Every x ∈ A has N(x) ⊆ {b0} ∪ Y1 (size 4), so deg = 4!
        have hdeg_A4 : ∀ x ∈ A, (E.filter fun e => x ∈ e).card = 4 := fun x hxA => by
          have hxU := (mem_erase.mp hxA).2; have hxb0 := (mem_erase.mp hxA).1
          have hge := hdeg4 x hxU; rw [hdeg_eq_nb] at hge ⊢
          have hsub : W.filter (fun z => z ≠ x ∧ ({x, z} : Finset (Fin 13)) ∈ E) ⊆ insert b0 Y1 := by
            intro z hz
            have hzW := (mem_filter.mp hz).1; have hzx := (mem_filter.mp hz).2.1; have hxzE := (mem_filter.mp hz).2.2
            by_cases hzb0 : z = b0
            · exact hzb0 ▸ mem_insert_self _ _
            · by_cases hzU : z ∈ U
              · exact absurd hxzE (hno_A x hxA z (mem_erase.mpr ⟨hzb0, hzU⟩) hzx.symm)
              · have hzu : z ≠ u := fun h => hzU (h ▸ huU)
                have hzM : z ∈ M.biUnion id := by
                  by_contra hznM
                  by_cases hxu : x = u
                  · subst hxu
                    exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax x z hzx.symm huM hznM (Or.inl (hwt_pos x)) hxzE
                  · by_cases hxa0 : x = a0
                    · subst hxa0
                      exact hp_not_outside u b0 x z huU huM hab0.symm (by rw [pair_comm]; exact he0M') hub0 hzu (Or.inl hznM) hxzE
                    · have hxM : x ∈ M.biUnion id := by
                        by_contra hxnM; exact hxu (mem_singleton.mp (hU_sdiff_eq ▸ mem_sdiff.mpr ⟨hxU, hxnM⟩))
                      obtain ⟨yx, hyxx, hex⟩ := matching_partner' E hE2 M hME x hxM
                      have hex1 : ({x, yx} : Finset (Fin 13)) ∈ M1 := by
                        rw [hM_eq21] at hex; rcases mem_union.mp hex with h2 | h1
                        · exfalso
                          have heq : ({x, yx} : Finset (Fin 13)) = {a0, b0} := (mem_singleton.mp (he0_eq ▸ h2)).trans hab0_eq.symm
                          have hxin : x ∈ ({a0, b0} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                          rcases mem_insert.mp hxin with rfl | h'; exact hxa0 rfl; exact hxb0 (mem_singleton.mp h')
                        · exact h1
                      have hyxnU : yx ∉ U := hM1_other_nU x yx hyxx hex1 hxU
                      have huyx := hY1_all yx (mem_biUnion.mpr ⟨{x, yx}, hex1, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hyxnU⟩⟩)
                      exact hp_not_outside u yx x z huU huM hyxx.symm (by rw [pair_comm]; exact hex) huyx hzu (Or.inl hznM) hxzE
                obtain ⟨e, heM, hze⟩ := mem_biUnion.mp hzM
                rw [hM_eq21] at heM
                rcases mem_union.mp heM with he2 | he1
                · exfalso
                  have heq : e = {a, b} := mem_singleton.mp (he0_eq ▸ he2)
                  rw [heq] at hze; rcases mem_insert.mp hze with rfl | h; exact hzU haU; exact hzU (mem_singleton.mp h ▸ hbU)
                · exact mem_insert_of_mem (mem_biUnion.mpr ⟨e, he1, mem_sdiff.mpr ⟨hze, hzU⟩⟩)
          have hle := (card_le_card hsub).trans ((card_insert_le _ _).trans (by rw [hY1_card, hM1_3]))
          omega
        obtain ⟨x, hx, y, hy, hxy, hexy⟩ := hno5i A hAU hA5 hdeg_A4
        exact hno_A x hx y hy hxy hexy
    · -- SUBCASE k_in = 2: M2 = {{a1, b1}, {a2, b2}}, M1.card ∈ {0, 1}!
      obtain ⟨e1, e2, he12, hM2_eq⟩ := card_eq_two.mp hM2c
      have he1M2 : e1 ∈ M2 := hM2_eq.symm ▸ mem_insert_self _ _
      have he2M2 : e2 ∈ M2 := hM2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have he1M : e1 ∈ M := (mem_filter.mp he1M2).1
      have he2M : e2 ∈ M := (mem_filter.mp he2M2).1
      obtain ⟨a1, b1, hab1, rfl, ha1U, hb1U⟩ := hM2_ends e1 he1M2
      obtain ⟨a2, b2, hab2, rfl, ha2U, hb2U⟩ := hM2_ends e2 he2M2
      have hdj12 := hMm _ he1M _ he2M he12
      let C : Finset (Fin 13) := {u, a1, b1, a2, b2}
      have hCU : C ⊆ U := insert_subset huU (insert_subset ha1U (insert_subset hb1U (insert_subset ha2U (singleton_subset_iff.mpr hb2U))))
      have hC5 : C.card = 5 := by
        have h1 : u ∉ ({a1, b1, a2, b2} : Finset (Fin 13)) := fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl
          · exact huM (mem_biUnion.mpr ⟨{u, b1}, he1M, mem_insert_self _ _⟩)
          · exact huM (mem_biUnion.mpr ⟨{a1, u}, he1M, mem_insert_of_mem (mem_singleton_self _)⟩)
          · exact huM (mem_biUnion.mpr ⟨{u, b2}, he2M, mem_insert_self _ _⟩)
          · exact huM (mem_biUnion.mpr ⟨{a2, u}, he2M, mem_insert_of_mem (mem_singleton_self _)⟩)
        have h2 : a1 ∉ ({b1, a2, b2} : Finset (Fin 13)) := fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact hab1 rfl
          · exact disjoint_left.mp hdj12 (mem_insert_self _ _) (mem_insert_self _ _)
          · exact disjoint_left.mp hdj12 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        have h3 : b1 ∉ ({a2, b2} : Finset (Fin 13)) := fun h => by
          simp only [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
          · exact disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3, card_pair hab2]
      have hM1_01 : M1.card = 0 ∨ M1.card = 1 := by omega
      -- Helper: if u is adjacent to ALL 4 of {a1, b1, a2, b2}, then C has NO edge to W \ (C ∪ (M1.biUnion id)),
      -- and even if M1 = {{y1, p1}} with u ≁ y1, C has NO edge to {y1, p1} either -> isolated K_5!
      have hkill_all4 : ({u, a1} : Finset (Fin 13)) ∈ E → ({u, b1} : Finset (Fin 13)) ∈ E →
          ({u, a2} : Finset (Fin 13)) ∈ E → ({u, b2} : Finset (Fin 13)) ∈ E →
          (∀ e ∈ M1, ∀ y ∈ e \ U, ({u, y} : Finset (Fin 13)) ∉ E) → False := by
        intro hua1 hub1 hua2 hub2 hnu_M1
        have hno_C_W : ∀ x ∈ C, ∀ w ∈ W \ C, ({x, w} : Finset (Fin 13)) ∉ E := by
          intro x hxC w hwWC hxwE
          have hwW := (mem_sdiff.mp hwWC).1; have hwnC := (mem_sdiff.mp hwWC).2
          have hwu : w ≠ u := fun h => hwnC (h ▸ mem_insert_self _ _)
          have hwn1 : w ∉ ({a1, b1} : Finset (Fin 13)) := fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hwnC (by simp [C]); exact hwnC (by rw [mem_singleton.mp h']; simp [C])
          have hwn2 : w ∉ ({a2, b2} : Finset (Fin 13)) := fun h => by
            rcases mem_insert.mp h with rfl | h'; exact hwnC (by simp [C]); exact hwnC (by rw [mem_singleton.mp h']; simp [C])
          -- Helper: show x ∈ C cannot have an edge to a vertex w that satisfies the outside condition
          have hno_out : (w ∉ M.biUnion id ∨ ∃ w' : Fin 13, w ≠ w' ∧ ({w, w'} : Finset (Fin 13)) ∈ M ∧ w' ∉ U) → False := by
            intro hwcond
            have h12 : ∀ (c d : Fin 13), c ≠ d → ({c, d} : Finset (Fin 13)) ∈ M → ({u, d} : Finset (Fin 13)) ∈ E →
                w ∉ ({c, d} : Finset (Fin 13)) → ({c, w} : Finset (Fin 13)) ∈ E → False := fun c d hcd hcdM hud hwnc hcw => by
              rcases hwcond with hwM | ⟨w', hww', heww', hw'nU⟩
              · exact hp_not_outside u d c w huU huM hcd.symm (by rw [pair_comm]; exact hcdM) hud hwu (Or.inl hwM) hcw
              · have hne : ({w, w'} : Finset (Fin 13)) ≠ {d, c} := fun h => hwnc (by rw [pair_comm]; exact h ▸ mem_insert_self _ _)
                exact hp_not_outside u d c w huU huM hcd.symm (by rw [pair_comm]; exact hcdM) hud hwu
                  (Or.inr ⟨w', hww', heww', hne, hw'nU⟩) hcw
            simp only [C, mem_insert, mem_singleton] at hxC
            rcases hxC with hx | hx | hx | hx | hx <;> rw [hx] at hxwE
            · rcases hwcond with hwM | ⟨w', hww', heww', hw'nU⟩
              · exact matching_not_edge_of_both_missed E hE2 wt M hME hMm hMmax u w hwu.symm huM hwM (Or.inl (hwt_pos u)) hxwE
              · have hle := matching_weight_partner_ge E wt M hME hMm hMmax u w w' hww' huM heww' hxwE
                rw [hwt_U u huU, hwt_nU w' hw'nU] at hle; omega
            · exact h12 a1 b1 hab1 he1M hub1 hwn1 hxwE
            · exact h12 b1 a1 hab1.symm (by rw [pair_comm]; exact he1M) hua1 (by rw [pair_comm]; exact hwn1) hxwE
            · exact h12 a2 b2 hab2 he2M hub2 hwn2 hxwE
            · exact h12 b2 a2 hab2.symm (by rw [pair_comm]; exact he2M) hua2 (by rw [pair_comm]; exact hwn2) hxwE
          by_cases hwM : w ∈ M.biUnion id
          · obtain ⟨w', hww', heww'⟩ := matching_partner' E hE2 M hME w hwM
            by_cases h2 : ({w, w'} : Finset (Fin 13)) ∈ M2
            · exfalso; rw [hM2_eq] at h2
              rcases mem_insert.mp h2 with heq | heq
              · exact hwn1 (heq ▸ mem_insert_self _ _)
              · exact hwn2 (mem_singleton.mp heq ▸ mem_insert_self _ _)
            · by_cases h1 : ({w, w'} : Finset (Fin 13)) ∈ M1
              · by_cases hwU : w ∈ U
                · -- w = p1 (the U-end of M1), so w' = y1 ∉ U!
                  have hw'nU : w' ∉ U := hM1_other_nU w w' hww' h1 hwU
                  exact hno_out (Or.inr ⟨w', hww', heww', hw'nU⟩)
                · -- w = y1 (the non-U end of M1), w' = p1 ∈ U!
                  have hw'U : w' ∈ U := hM1_other_U w w' hww' h1 hwU
                  -- First check x ≠ u (by hnu_M1)
                  have hxu : x ≠ u := fun h => hnu_M1 _ h1 w (mem_sdiff.mpr ⟨mem_insert_self _ _, hwU⟩) (h ▸ hxwE)
                  -- Next show w' = p1 has NO edges to C!
                  have hw'_noC : ∀ c ∈ C, ({w', c} : Finset (Fin 13)) ∉ E := by
                    intro c hcC hw'c
                    have hne_w' : ({w', w} : Finset (Fin 13)) ≠ {a1, b1} ∧ ({w', w} : Finset (Fin 13)) ≠ {a2, b2} :=
                      ⟨fun h => hwn1 (h ▸ mem_insert_of_mem (mem_singleton_self _)),
                       fun h => hwn2 (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
                    have h12' : ∀ (c0 d0 : Fin 13), c0 ≠ d0 → ({c0, d0} : Finset (Fin 13)) ∈ M → ({u, d0} : Finset (Fin 13)) ∈ E →
                        ({w', w} : Finset (Fin 13)) ≠ {c0, d0} → ({c0, w'} : Finset (Fin 13)) ∈ E → False := fun c0 d0 hcd hcdM hud hne hcw' => by
                      have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u d0 c0 w w' hcd.symm hww'
                        (fun h => hne (by rw [pair_comm w' w, ← h, pair_comm])) huM (by rw [pair_comm]; exact hcdM) heww' hud hcw'
                      rw [hwt_U u huU, hwt_nU w hwU] at hle; omega
                    simp only [C, mem_insert, mem_singleton] at hcC
                    rcases hcC with hc | hc | hc | hc | hc <;> rw [hc] at hw'c
                    · have hle := matching_weight_partner_ge E wt M hME hMm hMmax u w' w hww'.symm huM (by rw [pair_comm]; exact heww') (by rw [pair_comm]; exact hw'c)
                      rw [hwt_U u huU, hwt_nU w hwU] at hle; omega
                    · exact h12' a1 b1 hab1 he1M hub1 hne_w'.1 (by rw [pair_comm]; exact hw'c)
                    · exact h12' b1 a1 hab1.symm (by rw [pair_comm]; exact he1M) hua1 (by intro h; exact hne_w'.1 (by rw [h, pair_comm])) (by rw [pair_comm]; exact hw'c)
                    · exact h12' a2 b2 hab2 he2M hub2 hne_w'.2 (by rw [pair_comm]; exact hw'c)
                    · exact h12' b2 a2 hab2.symm (by rw [pair_comm]; exact he2M) hua2 (by intro h; exact hne_w'.2 (by rw [h, pair_comm])) (by rw [pair_comm]; exact hw'c)
                  -- Since deg(w') ≥ 4 and w' has no edges to C and w' ∉ C, w' has a neighbor z ∈ W \ (C ∪ {w, w'})!
                  have hex_z : ∃ z ∈ W, z ≠ w' ∧ z ≠ w ∧ z ∉ C ∧ ({w', z} : Finset (Fin 13)) ∈ E := by
                    by_contra hno
                    push_neg at hno
                    have hsub_w' : W.filter (fun z => z ≠ w' ∧ ({w', z} : Finset (Fin 13)) ∈ E) ⊆ {w} := by
                      intro z hz
                      have hzW := (mem_filter.mp hz).1; have hzw' := (mem_filter.mp hz).2.1; have hw'z := (mem_filter.mp hz).2.2
                      by_contra hzw
                      have hznC : z ∉ C := fun hzC => hw'_noC z hzC hw'z
                      exact hno z hzW hzw' (fun h => hzw (mem_singleton.mpr h)) hznC hw'z
                    have hge := hdeg4 w' hw'U; rw [hdeg_eq_nb] at hge
                    have hle := (card_le_card hsub_w').trans (le_of_eq (card_singleton _)); omega
                  obtain ⟨z, hzW, hzw', hzw, hznC, hw'z⟩ := hex_z
                  have hzu : z ≠ u := fun h => hznC (h ▸ mem_insert_self _ _)
                  have hzn12 : z ∉ ({a1, b1} : Finset (Fin 13)) ∧ z ∉ ({a2, b2} : Finset (Fin 13)) :=
                    ⟨fun h => by rcases mem_insert.mp h with rfl | h'; exact hznC (by simp [C]); exact hznC (by rw [mem_singleton.mp h']; simp [C]),
                     fun h => by rcases mem_insert.mp h with rfl | h'; exact hznC (by simp [C]); exact hznC (by rw [mem_singleton.mp h']; simp [C])⟩
                  have hznw : z ∉ ({w, w'} : Finset (Fin 13)) := fun h => by
                    rcases mem_insert.mp h with rfl | h'; exact hzw rfl; exact hzw' (mem_singleton.mp h')
                  have hwz_lt : ∀ z' : Fin 13, ({z, z'} : Finset (Fin 13)) ∈ M → wt z' < wt u := by
                    intro z' hezz'
                    have hne2 : ({z, z'} : Finset (Fin 13)) ∉ M2 := fun h => by
                      rw [hM2_eq] at h; rcases mem_insert.mp h with h' | h'
                      · exact hzn12.1 (h' ▸ mem_insert_self _ _)
                      · exact hzn12.2 (mem_singleton.mp h' ▸ mem_insert_self _ _)
                    have hne1 : ({z, z'} : Finset (Fin 13)) ∉ M1 := fun h => by
                      have hM1_1 : M1.card = 1 := by
                        rcases hM1_01 with h0 | h1'; exfalso; exact notMem_empty _ (card_eq_zero.mp h0 ▸ h1); exact h1'
                      obtain ⟨em, hem⟩ := card_eq_one.mp hM1_1
                      have h1eq : ({w, w'} : Finset (Fin 13)) = em := mem_singleton.mp (hem ▸ h1)
                      have h2eq : ({z, z'} : Finset (Fin 13)) = em := mem_singleton.mp (hem ▸ h)
                      exact hznw ((h2eq.trans h1eq.symm) ▸ mem_insert_self _ _)
                    have hz'nU := hM0_nU _ hezz' hne2 hne1 z' (mem_insert_of_mem (mem_singleton_self _))
                    rw [hwt_nU z' hz'nU, hwt_U u huU]; omega
                  -- Apply 3-edge path augmentation/swap on the edge of x in M2!
                  have hne1w : ({a1, b1} : Finset (Fin 13)) ≠ {w, w'} := fun h => hwn1 (h.symm ▸ mem_insert_self _ _)
                  have hne2w : ({a2, b2} : Finset (Fin 13)) ≠ {w, w'} := fun h => hwn2 (h.symm ▸ mem_insert_self _ _)
                  simp only [C, mem_insert, mem_singleton] at hxC
                  rcases hxC with hx | hx | hx | hx | hx
                  · exact hxu hx
                  · rw [hx] at hxwE
                    exact matching_path3_false E hE2 wt M hME hMm hMmax u a1 b1 w w' z hab1 hww' he1M heww' hne1w huM hzu ⟨hzn12.1, hznw⟩ (hwt_pos u) hwz_lt hub1 hxwE hw'z
                  · rw [hx] at hxwE
                    exact matching_path3_false E hE2 wt M hME hMm hMmax u b1 a1 w w' z hab1.symm hww' (by rw [pair_comm]; exact he1M) heww' (by intro h; exact hne1w (by rw [pair_comm a1 b1, h])) huM hzu ⟨by rw [pair_comm]; exact hzn12.1, hznw⟩ (hwt_pos u) hwz_lt hua1 hxwE hw'z
                  · rw [hx] at hxwE
                    exact matching_path3_false E hE2 wt M hME hMm hMmax u a2 b2 w w' z hab2 hww' he2M heww' hne2w huM hzu ⟨hzn12.2, hznw⟩ (hwt_pos u) hwz_lt hub2 hxwE hw'z
                  · rw [hx] at hxwE
                    exact matching_path3_false E hE2 wt M hME hMm hMmax u b2 a2 w w' z hab2.symm hww' (by rw [pair_comm]; exact he2M) heww' (by intro h; exact hne2w (by rw [pair_comm a2 b2, h])) huM hzu ⟨by rw [pair_comm]; exact hzn12.2, hznw⟩ (hwt_pos u) hwz_lt hua2 hxwE hw'z
              · have hw'nU := hM0_nU _ heww' h2 h1 w' (mem_insert_of_mem (mem_singleton_self _))
                exact hno_out (Or.inr ⟨w', hww', heww', hw'nU⟩)
          · exact hno_out (Or.inl hwM)
        -- Now C has NO edges to W \ C -> every x ∈ C has deg(x) = 4 and is adjacent to all other y ∈ C -> isolated K_5!
        have hC_deg4 : ∀ x ∈ C, (E.filter fun e => x ∈ e).card = 4 := fun x hxC => by
          have hge := hdeg4 x (hCU hxC); rw [hdeg_eq_nb] at hge ⊢
          have hsub : W.filter (fun y => y ≠ x ∧ ({x, y} : Finset (Fin 13)) ∈ E) ⊆ C.erase x := fun y hy => by
            have hyW := (mem_filter.mp hy).1; have hyx := (mem_filter.mp hy).2.1; have hxyE := (mem_filter.mp hy).2.2
            by_contra hyn
            have hynC : y ∉ C := fun hyC => hyn (mem_erase.mpr ⟨hyx, hyC⟩)
            exact hno_C_W x hxC y (mem_sdiff.mpr ⟨hyW, hynC⟩) hxyE
          have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hxC, hC5])
          omega
        have hC_clq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ E := fun x hxC y hyC hxy => by
          have hsub : W.filter (fun z => z ≠ x ∧ ({x, z} : Finset (Fin 13)) ∈ E) ⊆ C.erase x := fun z hz => by
            have hzW := (mem_filter.mp hz).1; have hzx := (mem_filter.mp hz).2.1; have hxzE := (mem_filter.mp hz).2.2
            by_contra hzn
            exact hno_C_W x hxC z (mem_sdiff.mpr ⟨hzW, fun hzC => hzn (mem_erase.mpr ⟨hzx, hzC⟩)⟩) hxzE
          have heq := eq_of_subset_of_card_le hsub (by rw [← hdeg_eq_nb, hC_deg4 x hxC, card_erase_of_mem hxC, hC5])
          have hy_in : y ∈ W.filter (fun z => z ≠ x ∧ ({x, z} : Finset (Fin 13)) ∈ E) := heq.symm ▸ mem_erase.mpr ⟨hxy.symm, hyC⟩
          exact (mem_filter.mp hy_in).2.2
        obtain ⟨x, hxC, y, hyWC, hxyE⟩ := hnoK5 C hCU hC5 hC_deg4 hC_clq
        exact hno_C_W x hxC y hyWC hxyE
      -- Dispatch on M1.card = 0 vs M1.card = 1!
      rcases hM1_01 with hM1_0 | hM1_1
      · -- M1 = ∅: u's ≥ 4 neighbors must ALL lie in {a1, b1, a2, b2}, so u hits all 4!
        have hM1_em : M1 = ∅ := card_eq_zero.mp hM1_0
        have hNu_sub : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ {a1, b1, a2, b2} := by
          intro z hz
          obtain ⟨p, hzp, hezp, hpU⟩ := hnb_of_miss u hu_sd z (mem_filter.mp hz).2.2
          have h2 : ({z, p} : Finset (Fin 13)) ∈ M2 := by
            by_contra h2'
            have h1 : ({z, p} : Finset (Fin 13)) ∈ M1 := mem_filter.mpr ⟨hezp, by
              have hpos : 1 ≤ (({z, p} : Finset (Fin 13)) ∩ U).card :=
                card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hpU⟩⟩
              have hle2 : (({z, p} : Finset (Fin 13)) ∩ U).card ≤ 2 :=
                (card_le_card inter_subset_left).trans (le_of_eq (card_pair hzp))
              rcases Nat.lt_or_eq_of_le hle2 with hlt | heq; omega; exact absurd (mem_filter.mpr ⟨hezp, heq⟩) h2'⟩
            exact notMem_empty _ (hM1_em ▸ h1)
          rw [hM2_eq] at h2; rcases mem_insert.mp h2 with heq | heq
          · have hzin : z ∈ ({a1, b1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
          · have hzin : z ∈ ({a2, b2} : Finset (Fin 13)) := mem_singleton.mp heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
        have h4 : ({a1, b1, a2, b2} : Finset (Fin 13)).card = 4 := by
          have : C = insert u {a1, b1, a2, b2} := rfl
          have hu_not : u ∉ ({a1, b1, a2, b2} : Finset (Fin 13)) := fun h => by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl
            · exact huM (mem_biUnion.mpr ⟨{u, b1}, he1M, mem_insert_self _ _⟩)
            · exact huM (mem_biUnion.mpr ⟨{a1, u}, he1M, mem_insert_of_mem (mem_singleton_self _)⟩)
            · exact huM (mem_biUnion.mpr ⟨{u, b2}, he2M, mem_insert_self _ _⟩)
            · exact huM (mem_biUnion.mpr ⟨{a2, u}, he2M, mem_insert_of_mem (mem_singleton_self _)⟩)
          rw [this, card_insert_of_notMem hu_not] at hC5; omega
        have heq := eq_of_subset_of_card_le hNu_sub (by rw [← hdeg_eq_nb, h4]; exact hdeg4 u huU)
        have hmem : ∀ z ∈ ({a1, b1, a2, b2} : Finset (Fin 13)), ({u, z} : Finset (Fin 13)) ∈ E := fun z hz =>
          (mem_filter.mp (heq.symm ▸ hz)).2.2
        exact hkill_all4 (hmem a1 (by simp)) (hmem b1 (by simp)) (hmem a2 (by simp)) (hmem b2 (by simp))
          (fun e he => absurd (hM1_em ▸ he) (notMem_empty _))
      · -- M1 = {{y1, p1}}: either u ≁ y1 (then u hits all 4 of {a1, b1, a2, b2} -> hkill_all4)
        -- or u ~ y1 (then u hits ≥ 3 of {a1, b1, a2, b2}, so deg(p1) ≤ 2 < 4!).
        obtain ⟨em, hem_eq⟩ := card_eq_one.mp hM1_1
        have hemM1 : em ∈ M1 := hem_eq.symm ▸ mem_singleton_self _
        have hemM : em ∈ M := (mem_filter.mp hemM1).1
        obtain ⟨y1, p1, hyp1, rfl, hy1nU, hp1U⟩ := hM1_ends em hemM1
        have hNu_sub : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ {y1, a1, b1, a2, b2} := by
          intro z hz
          obtain ⟨p, hzp, hezp, hpU⟩ := hnb_of_miss u hu_sd z (mem_filter.mp hz).2.2
          by_cases h2 : ({z, p} : Finset (Fin 13)) ∈ M2
          · rw [hM2_eq] at h2; rcases mem_insert.mp h2 with heq | heq
            · have hzin : z ∈ ({a1, b1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
              rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
            · have hzin : z ∈ ({a2, b2} : Finset (Fin 13)) := mem_singleton.mp heq ▸ mem_insert_self _ _
              rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
          · have h1 : ({z, p} : Finset (Fin 13)) ∈ M1 := mem_filter.mpr ⟨hezp, by
              have hpos : 1 ≤ (({z, p} : Finset (Fin 13)) ∩ U).card :=
                card_pos.mpr ⟨p, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hpU⟩⟩
              have hle2 : (({z, p} : Finset (Fin 13)) ∩ U).card ≤ 2 :=
                (card_le_card inter_subset_left).trans (le_of_eq (card_pair hzp))
              rcases Nat.lt_or_eq_of_le hle2 with hlt | heq; omega; exact absurd (mem_filter.mpr ⟨hezp, heq⟩) h2⟩
            have heq : ({z, p} : Finset (Fin 13)) = {y1, p1} := mem_singleton.mp (hem_eq ▸ h1)
            have hzin : z ∈ ({y1, p1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
            rcases mem_insert.mp hzin with rfl | h
            · simp
            · exfalso; rw [mem_singleton.mp h] at heq
              have hpin : p ∈ ({y1, p1} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hpin with rfl | hp'
              · exact hy1nU hpU
              · exact hzp ((mem_singleton.mp h).trans (mem_singleton.mp hp').symm)
        by_cases huy1 : ({u, y1} : Finset (Fin 13)) ∈ E
        · -- u ~ y1: u has ≥ 3 neighbors in {a1, b1, a2, b2}, so at most 1 of {a1, b1, a2, b2} is NOT a neighbor of u!
          have hNu_4 : 4 ≤ (W.filter fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E).card := by
            rw [← hdeg_eq_nb]; exact hdeg4 u huU
          -- Every vertex of {a1, b1, a2, b2} whose partner is adjacent to u is NOT adjacent to p1!
          have hp1_not_part : ∀ (c d : Fin 13), c ≠ d → ({c, d} : Finset (Fin 13)) ∈ M2 →
              ({u, d} : Finset (Fin 13)) ∈ E → ({p1, c} : Finset (Fin 13)) ∉ E := fun c d hcd hcdM2 hud hp1c => by
            have hne : ({d, c} : Finset (Fin 13)) ≠ {y1, p1} := fun h =>
              disjoint_left.mp hM21_disj (by rw [← h, pair_comm]; exact hcdM2) hemM1
            have hle := matching_swap2_weight_ge E wt M hME hMm hMmax u d c y1 p1 hcd.symm hyp1 hne huM
              (by rw [pair_comm]; exact (mem_filter.mp hcdM2).1) hemM hud (by rw [pair_comm]; exact hp1c)
            rw [hwt_U u huU, hwt_nU y1 hy1nU] at hle; omega
          -- Moreover p1 has NO edge to u or any w ∉ C ∪ {y1, p1}!
          have hp1_sub : W.filter (fun z => z ≠ p1 ∧ ({p1, z} : Finset (Fin 13)) ∈ E) ⊆
              insert y1 (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({p1, c} : Finset (Fin 13)) ∈ E) := by
            intro z hz
            have hzW := (mem_filter.mp hz).1; have hzp1 := (mem_filter.mp hz).2.1; have hp1z := (mem_filter.mp hz).2.2
            have hzu : z ≠ u := fun h => by
              subst h
              have hle := matching_weight_partner_ge E wt M hME hMm hMmax z p1 y1 hyp1.symm huM
                (by rw [pair_comm]; exact hemM) (by rw [pair_comm]; exact hp1z)
              rw [hwt_U z huU, hwt_nU y1 hy1nU] at hle; omega
            have hzM : z ∈ M.biUnion id := by
              by_contra hznM
              exact hp_not_outside u y1 p1 z huU huM hyp1 hemM huy1 hzu (Or.inl hznM) hp1z
            obtain ⟨q, hzq, hezq⟩ := matching_partner' E hE2 M hME z hzM
            by_cases h2 : ({z, q} : Finset (Fin 13)) ∈ M2
            · apply mem_insert_of_mem; refine mem_filter.mpr ⟨?_, hp1z⟩
              rw [hM2_eq] at h2; rcases mem_insert.mp h2 with heq | heq
              · have hzin : z ∈ ({a1, b1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
              · have hzin : z ∈ ({a2, b2} : Finset (Fin 13)) := mem_singleton.mp heq ▸ mem_insert_self _ _
                rcases mem_insert.mp hzin with rfl | h; simp; rw [mem_singleton.mp h]; simp
            · by_cases h1 : ({z, q} : Finset (Fin 13)) ∈ M1
              · have heq : ({z, q} : Finset (Fin 13)) = {y1, p1} := mem_singleton.mp (hem_eq ▸ h1)
                have hzin : z ∈ ({y1, p1} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
                rcases mem_insert.mp hzin with rfl | h; exact mem_insert_self _ _; exact absurd (mem_singleton.mp h) hzp1
              · have hqnU := hM0_nU _ hezq h2 h1 q (mem_insert_of_mem (mem_singleton_self _))
                have hne : ({z, q} : Finset (Fin 13)) ≠ {y1, p1} := fun h => h1 (h.symm ▸ hemM1)
                exact absurd hp1z (hp_not_outside u y1 p1 z huU huM hyp1 hemM huy1 hzu (Or.inr ⟨q, hzq, hezq, hne, hqnU⟩))
          -- Count how many of {a1, b1, a2, b2} are adjacent to p1: at most 1 (since ≥ 3 of {a1, b1, a2, b2} are adjacent to u)!
          have hcount_p1 : (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({p1, c} : Finset (Fin 13)) ∈ E).card ≤ 1 := by
            have h3_u : 3 ≤ (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({u, c} : Finset (Fin 13)) ∈ E).card := by
              have hsub' : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆
                  insert y1 (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({u, c} : Finset (Fin 13)) ∈ E) := by
                intro z hz
                have hz5 := hNu_sub hz
                rcases mem_insert.mp hz5 with rfl | h4; exact mem_insert_self _ _
                exact mem_insert_of_mem (mem_filter.mpr ⟨h4, (mem_filter.mp hz).2.2⟩)
              have hle := (card_le_card hsub').trans (card_insert_le _ _)
              omega
            -- Map each c ∈ {a1, b1, a2, b2} with p1 ~ c to its M2-partner (which is ∉ N(u))!
            let swap : Fin 13 → Fin 13 := fun c =>
              if c = a1 then b1 else if c = b1 then a1 else if c = a2 then b2 else a2
            have hsub_sw : (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({p1, c} : Finset (Fin 13)) ∈ E).image swap ⊆
                ({a1, b1, a2, b2} : Finset (Fin 13)).filter fun d => ({u, d} : Finset (Fin 13)) ∉ E := by
              intro d hd
              obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
              have hc4 := (mem_filter.mp hc).1; have hp1c := (mem_filter.mp hc).2
              simp only [mem_insert, mem_singleton] at hc4
              have hda1 : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 :=
                ⟨fun h => disjoint_left.mp hdj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _),
                 fun h => disjoint_left.mp hdj12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)),
                 fun h => disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _),
                 fun h => disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
              rcases hc4 with hc | hc | hc | hc <;> rw [hc] at hp1c ⊢
              · simp only [swap, if_true]; exact mem_filter.mpr ⟨by simp, fun hub1 => hp1_not_part a1 b1 hab1 he1M2 hub1 hp1c⟩
              · simp only [swap, hab1.symm, if_false, if_true]; exact mem_filter.mpr ⟨by simp, fun hua1 => hp1_not_part b1 a1 hab1.symm (by rw [pair_comm]; exact he1M2) hua1 hp1c⟩
              · simp only [swap, hda1.1.symm, hda1.2.2.1.symm, if_false, if_true]; exact mem_filter.mpr ⟨by simp, fun hub2 => hp1_not_part a2 b2 hab2 he2M2 hub2 hp1c⟩
              · simp only [swap, hda1.2.1.symm, hda1.2.2.2.symm, hab2.symm, if_false]; exact mem_filter.mpr ⟨by simp, fun hua2 => hp1_not_part b2 a2 hab2.symm (by rw [pair_comm]; exact he2M2) hua2 hp1c⟩
            have hinj : Set.InjOn swap (({a1, b1, a2, b2} : Finset (Fin 13)).filter fun c => ({p1, c} : Finset (Fin 13)) ∈ E) := by
              have hda1 : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 :=
                ⟨fun h => disjoint_left.mp hdj12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _),
                 fun h => disjoint_left.mp hdj12 (mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _)),
                 fun h => disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _),
                 fun h => disjoint_left.mp hdj12 (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
              have hinv : ∀ c ∈ ({a1, b1, a2, b2} : Finset (Fin 13)), swap (swap c) = c := fun c hc => by
                simp only [mem_insert, mem_singleton] at hc
                rcases hc with rfl | rfl | rfl | rfl
                · simp only [swap, if_true, hab1.symm, if_false]
                · simp only [swap, hab1.symm, if_false, if_true]
                · simp only [swap, hda1.1.symm, hda1.2.2.1.symm, hda1.2.1.symm, hda1.2.2.2.symm, hab2.symm, if_false, if_true]
                · simp only [swap, hda1.1.symm, hda1.2.2.1.symm, hda1.2.1.symm, hda1.2.2.2.symm, hab2.symm, if_false, if_true]
              intro c1 h1 c2 h2 heq
              have h1' := hinv c1 (mem_filter.mp (mem_coe.mp h1)).1
              have h2' := hinv c2 (mem_filter.mp (mem_coe.mp h2)).1
              rw [← h1', ← h2', heq]
            have h4c : ({a1, b1, a2, b2} : Finset (Fin 13)).card ≤ 4 := by
              exact (card_insert_le _ _).trans (by have := card_insert_le b1 {a2, b2}; have := card_le_two (a := a2) (b := b2); omega)
            have hsp := card_filter_add_card_filter_not (s := ({a1, b1, a2, b2} : Finset (Fin 13))) (p := fun d => ({u, d} : Finset (Fin 13)) ∈ E)
            have hle := (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub_sw)
            omega
          have hge := hdeg4 p1 hp1U; rw [hdeg_eq_nb] at hge
          have hle : (W.filter fun z => z ≠ p1 ∧ ({p1, z} : Finset (Fin 13)) ∈ E).card ≤ 2 :=
            (card_le_card hp1_sub).trans ((card_insert_le _ _).trans (by omega))
          omega
        · -- u ≁ y1: u hits all 4 of {a1, b1, a2, b2} -> hkill_all4!
          have hNu_sub4 : W.filter (fun z => z ≠ u ∧ ({u, z} : Finset (Fin 13)) ∈ E) ⊆ {a1, b1, a2, b2} := by
            intro z hz
            rcases mem_insert.mp (hNu_sub hz) with rfl | h4
            · exact absurd (mem_filter.mp hz).2.2 huy1
            · exact h4
          have h4 : ({a1, b1, a2, b2} : Finset (Fin 13)).card = 4 := by
            have : C = insert u {a1, b1, a2, b2} := rfl
            have hu_not : u ∉ ({a1, b1, a2, b2} : Finset (Fin 13)) := fun h => by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl | rfl | rfl
              · exact huM (mem_biUnion.mpr ⟨{u, b1}, he1M, mem_insert_self _ _⟩)
              · exact huM (mem_biUnion.mpr ⟨{a1, u}, he1M, mem_insert_of_mem (mem_singleton_self _)⟩)
              · exact huM (mem_biUnion.mpr ⟨{u, b2}, he2M, mem_insert_self _ _⟩)
              · exact huM (mem_biUnion.mpr ⟨{a2, u}, he2M, mem_insert_of_mem (mem_singleton_self _)⟩)
            rw [this, card_insert_of_notMem hu_not] at hC5; omega
          have heq := eq_of_subset_of_card_le hNu_sub4 (by rw [← hdeg_eq_nb, h4]; exact hdeg4 u huU)
          have hmem : ∀ z ∈ ({a1, b1, a2, b2} : Finset (Fin 13)), ({u, z} : Finset (Fin 13)) ∈ E := fun z hz =>
            (mem_filter.mp (heq.symm ▸ hz)).2.2
          exact hkill_all4 (hmem a1 (by simp)) (hmem b1 (by simp)) (hmem a2 (by simp)) (hmem b2 (by simp))
            (fun e he y hy => by
              have heq' : e = {y1, p1} := mem_singleton.mp (hem_eq ▸ he)
              rw [heq'] at hy
              have hyin := (mem_sdiff.mp hy).1; have hynU := (mem_sdiff.mp hy).2
              rcases mem_insert.mp hyin with rfl | h; exact huy1; exact absurd (mem_singleton.mp h ▸ hp1U) hynU)

namespace Star5K6Ctx

/-- For `G5 = K 5 \ Used` in Type 3 (`|W 5| = 10`, `v0 ∈ W 5`), if every `x ∈ U ⊆ Act ∩ W 5` has
    `hits_prior x ≤ 5 - 2 * d3 x - (if x ∈ tight2 then 1 else 0)`, then:
    (1) There is NO 5-independent set `A ⊆ U` whose vertices all have `deg_{G5}(x) = 4`.
    (2) There is NO isolated `K_5` `C ⊆ U` (deg = 4, clique in `G5`, no edges to `W 5 \ C`). -/
lemma no_5_indep_and_no_K5_in_G5 (ctx : Star5K6Ctx)
    {tight2 U : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (hW5_10 : (ctx.W 5).card = 10) (hv0_W5 : ctx.v0 ∈ ctx.W 5)
    (hU_sub : U ⊆ ctx.Act ∩ ctx.W 5)
    (Used : Finset (Finset (Fin 13))) (hUsed2 : ∀ e ∈ Used, e.card = 2)
    (hUsed_deg : ∀ x ∈ U, (Used.filter fun e => x ∈ e).card ≤ 5 - 2 * ctx.d3 x - (if x ∈ tight2 then 1 else 0)) :
    (∀ A ⊆ U, A.card = 5 →
      (∀ x ∈ A, ((ctx.K 5 \ Used).filter fun e => x ∈ e).card = 4) →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ({x, y} : Finset (Fin 13)) ∈ ctx.K 5 \ Used) ∧
    (∀ C ⊆ U, C.card = 5 →
      (∀ x ∈ C, ((ctx.K 5 \ Used).filter fun e => x ∈ e).card = 4) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ({x, y} : Finset (Fin 13)) ∈ ctx.K 5 \ Used) →
      ∃ x ∈ C, ∃ y ∈ ctx.W 5 \ C, ({x, y} : Finset (Fin 13)) ∈ ctx.K 5 \ Used) := by
  let G5 := ctx.K 5 \ Used
  have hdeg_lb : ∀ x ∈ U, 4 + (if x ∈ tight2 then 1 else 0) ≤ (G5.filter fun e => x ∈ e).card ∧
      (ctx.K 5 |>.filter fun e => x ∈ e).card ≤ (G5.filter fun e => x ∈ e).card + (Used.filter fun e => x ∈ e).card := by
    intro x hxU
    have hxA := (mem_inter.mp (hU_sub hxU)).1; have hxW := (mem_inter.mp (hU_sub hxU)).2
    have hdv2 : ctx.d3 x ≤ 2 := (mem_filter.mp hxA).2
    have hK := ctx.deg_K_ge_W_sub 5 x hxW
    rw [hW5_10] at hK
    have hU_le := hUsed_deg x hxU
    have hsp : (ctx.K 5 |>.filter fun e => x ∈ e) ⊆ (G5.filter fun e => x ∈ e) ∪ (Used.filter fun e => x ∈ e) := by
      intro e he
      by_cases hu : e ∈ Used
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hcard_le := (card_le_card hsp).trans (card_union_le _ _)
    refine ⟨?_, hcard_le⟩
    split_ifs at hU_le ⊢ <;> omega
  have hVstar_of_deg4 : ∀ x ∈ U, (G5.filter fun e => x ∈ e).card = 4 →
      x ∉ tight2 ∧ x ∈ ctx.Vstar ∧ x ≠ ctx.v0 ∧ 1 ≤ ctx.d3 x := by
    intro x hxU hdeg4
    have hlb := (hdeg_lb x hxU).1
    have hxnt2 : x ∉ tight2 := fun h => by rw [if_pos h] at hlb; omega
    have hxA := (mem_inter.mp (hU_sub hxU)).1
    have hdv2 : ctx.d3 x ≤ 2 := (mem_filter.mp hxA).2
    have hxv0 : x ≠ ctx.v0 := fun h => by
      have hd5 : ctx.d3 ctx.v0 = 5 := by
        change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
        rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
      rw [h, hd5] at hdv2; omega
    have hxV : x ∈ ctx.Vstar := by
      by_contra hnv
      exact hxnt2 (hOA (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ _⟩, hnv⟩, hxA⟩))
    obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
    have hd1 : 1 ≤ ctx.d3 x := card_pos.mpr ⟨ctx.sOf cx, mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩⟩
    exact ⟨hxnt2, hxV, hxv0, hd1⟩
  constructor
  · -- Part (1): No 5-independent set A ⊆ U with all deg_{G5} = 4 (odd handshaking parity!)
    intro A hAU hA5 hAdeg4
    by_contra hno
    push_neg at hno
    -- For each x ∈ A, every y ∈ A.erase x is either a triple-neighbor (≤ 2*d3 x - 1) or a Used-neighbor (≤ 5 - 2*d3 x)!
    have huA_odd : ∀ x ∈ A, ((Used.filter fun e => e ⊆ A ∧ x ∈ e).card) % 2 = 1 := by
      intro x hxA
      have ⟨hxnt2, hxV, hxv0, hdx1⟩ := hVstar_of_deg4 x (hAU hxA) (hAdeg4 x hxA)
      have hxW := (mem_inter.mp (hU_sub (hAU hxA))).2
      have hdx2 : ctx.d3 x ≤ 2 := (mem_filter.mp (mem_inter.mp (hU_sub (hAU hxA))).1).2
      obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
      have hv0_notA : ctx.v0 ∉ A := fun h => (hVstar_of_deg4 ctx.v0 (hAU h) (hAdeg4 ctx.v0 h)).2.2.1 rfl
      -- Count triple-neighbors of x inside A.erase x: at most 2 * d3 x - 1!
      let Tnb := (ctx.L3.filter fun t => x ∈ t).biUnion fun t => (t.erase x).erase ctx.v0
      have hTnb_le : Tnb.card ≤ 2 * ctx.d3 x - 1 := by
        have hs_in : ctx.sOf cx ∈ ctx.L3.filter fun t => x ∈ t :=
          mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩
        calc Tnb.card ≤ ∑ t ∈ ctx.L3.filter fun t => x ∈ t, ((t.erase x).erase ctx.v0).card := card_biUnion_le
          _ = ((ctx.sOf cx |>.erase x).erase ctx.v0).card +
              ∑ t ∈ (ctx.L3.filter fun t => x ∈ t).erase (ctx.sOf cx), ((t.erase x).erase ctx.v0).card :=
              (add_sum_erase _ _ hs_in).symm
          _ ≤ 1 + ∑ _t ∈ (ctx.L3.filter fun t => x ∈ t).erase (ctx.sOf cx), 2 := by
              have h1 : (((ctx.sOf cx).erase x).erase ctx.v0).card = 1 := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hxv0.symm, ctx.hsOf_v0 cx⟩),
                    card_erase_of_mem (mem_erase.mp hxcx).2, ctx.hcard3 _ (ctx.hsOf_mem cx)]
              have h2 : ∑ t ∈ (ctx.L3.filter fun t => x ∈ t).erase (ctx.sOf cx), ((t.erase x).erase ctx.v0).card ≤
                  ∑ _t ∈ (ctx.L3.filter fun t => x ∈ t).erase (ctx.sOf cx), 2 := sum_le_sum fun t ht => by
                have ht' := (mem_erase.mp ht).2
                exact (card_erase_le).trans (by rw [card_erase_of_mem (mem_filter.mp ht').2, ctx.hcard3 t (mem_filter.mp ht').1])
              omega
          _ = 2 * ctx.d3 x - 1 := by
              rw [sum_const, smul_eq_mul, mul_comm, card_erase_of_mem hs_in]; change 1 + 2 * (ctx.d3 x - 1) = 2 * ctx.d3 x - 1; omega
      -- Count Used-neighbors of x inside A.erase x: at most (Used.filter fun e => e ⊆ A ∧ x ∈ e).card!
      let Unb := (Used.filter fun e => e ⊆ A ∧ x ∈ e).biUnion fun e => e.erase x
      have hUnb_le : Unb.card ≤ (Used.filter fun e => e ⊆ A ∧ x ∈ e).card := by
        calc Unb.card ≤ ∑ e ∈ Used.filter fun e => e ⊆ A ∧ x ∈ e, (e.erase x).card := card_biUnion_le
          _ = ∑ _e ∈ Used.filter fun e => e ⊆ A ∧ x ∈ e, 1 := sum_congr rfl fun e he => by
              rw [card_erase_of_mem (mem_filter.mp he).2.2, hUsed2 e (mem_filter.mp he).1]
          _ = (Used.filter fun e => e ⊆ A ∧ x ∈ e).card := by simp
      have hU_card_le : (Used.filter fun e => e ⊆ A ∧ x ∈ e).card ≤ 5 - 2 * ctx.d3 x := by
        have hsub : Used.filter (fun e => e ⊆ A ∧ x ∈ e) ⊆ Used.filter (fun e => x ∈ e) :=
          fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2⟩
        have h1 := (card_le_card hsub).trans (hUsed_deg x (hAU hxA))
        rw [if_neg hxnt2] at h1; exact h1
      -- Every y ∈ A.erase x lies in Tnb ∪ Unb!
      have hcov : A.erase x ⊆ Tnb ∪ Unb := by
        intro y hy
        have hyx := (mem_erase.mp hy).1; have hyA := (mem_erase.mp hy).2
        have hyW := (mem_inter.mp (hU_sub (hAU hyA))).2
        obtain ⟨b, hbL, hxb, hyb⟩ := ctx.hcov x y hyx.symm
        by_cases hb3 : 3 ≤ b.card
        · apply mem_union_left
          have hyv0 : y ≠ ctx.v0 := fun h => hv0_notA (h ▸ hyA)
          exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hbL, hb3⟩, hxb⟩, mem_erase.mpr ⟨hyv0, mem_erase.mpr ⟨hyx, hyb⟩⟩⟩
        · have hb2 : b.card = 2 := by have := ctx.hsize b hbL; omega
          have hbeq : b = {x, y} := (eq_of_subset_of_card_le
            (insert_subset hxb (singleton_subset_iff.mpr hyb)) (by rw [hb2, card_pair hyx.symm])).symm
          have hxyK : ({x, y} : Finset (Fin 13)) ∈ ctx.K 5 := mem_filter.mpr ⟨mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hyx.symm⟩,
            disjoint_left.mpr fun z hzx hzS => by
              rcases mem_insert.mp hzx with rfl | hzy
              · exact (mem_sdiff.mp hxW).2 hzS
              · exact (mem_sdiff.mp hyW).2 (mem_singleton.mp hzy ▸ hzS)⟩
          have hxyUsed : ({x, y} : Finset (Fin 13)) ∈ Used := by
            by_contra hnu; exact hno x hxA y hyA hyx.symm (mem_sdiff.mpr ⟨hxyK, hnu⟩)
          exact mem_union_right _ (mem_biUnion.mpr ⟨{x, y},
            mem_filter.mpr ⟨hxyUsed, insert_subset hxA (singleton_subset_iff.mpr hyA), mem_insert_self _ _⟩,
            mem_erase.mpr ⟨hyx, mem_insert_of_mem (mem_singleton_self _)⟩⟩)
      have h4_le : 4 ≤ Tnb.card + Unb.card := by
        have := (card_le_card hcov).trans (card_union_le _ _)
        rw [card_erase_of_mem hxA, hA5] at this; omega
      have hEq : (Used.filter fun e => e ⊆ A ∧ x ∈ e).card = 5 - 2 * ctx.d3 x := by omega
      rw [hEq]; omega
    -- Handshaking lemma: ∑_{x ∈ A} deg_{Used|_A}(x) = 2 * |(Used.filter (· ⊆ A))| (EVEN),
    -- while sum of 5 odd numbers is ODD!
    have hhand : ∑ x ∈ A, (Used.filter fun e => e ⊆ A ∧ x ∈ e).card = 2 * (Used.filter fun e => e ⊆ A).card := by
      have h1 : ∑ x ∈ A, (Used.filter fun e => e ⊆ A ∧ x ∈ e).card =
          ∑ x ∈ A, ∑ e ∈ Used.filter (fun e => e ⊆ A), if x ∈ e then 1 else 0 := sum_congr rfl fun x _ => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext e; simp [and_assoc]
      rw [h1, sum_comm]
      calc ∑ e ∈ Used.filter (fun e => e ⊆ A), ∑ x ∈ A, (if x ∈ e then 1 else 0)
          = ∑ e ∈ Used.filter (fun e => e ⊆ A), e.card := sum_congr rfl fun e he => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            congr 1; ext x; simp only [mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp he).2 h, h⟩⟩
        _ = ∑ _e ∈ Used.filter (fun e => e ⊆ A), 2 := sum_congr rfl fun e he => hUsed2 e (mem_filter.mp he).1
        _ = 2 * (Used.filter fun e => e ⊆ A).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hodd_sum : (∑ x ∈ A, (Used.filter fun e => e ⊆ A ∧ x ∈ e).card) % 2 = 1 := by
      have hmod : ∀ S : Finset (Fin 13), (∀ x ∈ S, (Used.filter fun e => e ⊆ A ∧ x ∈ e).card % 2 = 1) →
          (∑ x ∈ S, (Used.filter fun e => e ⊆ A ∧ x ∈ e).card) % 2 = S.card % 2 := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hS
          rw [sum_insert ha, card_insert_of_notMem ha]
          have h1 := hS a (mem_insert_self _ _)
          have h2 := ih (fun x hx => hS x (mem_insert_of_mem hx))
          omega
      rw [hmod A huA_odd, hA5]
    omega
  · -- Part (2): No isolated K_5 C ⊆ U with deg_{G5} = 4 (5 star-partners in 4-set W 5 \ (C ∪ {v0})!)
    intro C hCU hC5 hCdeg4 hCclq
    by_contra hno
    push_neg at hno
    have hv0_notC : ctx.v0 ∉ C := fun h => (hVstar_of_deg4 ctx.v0 (hCU h) (hCdeg4 ctx.v0 h)).2.2.1 rfl
    -- For every x ∈ C, deg_{K 5}(x) = 9 - 2 * d3 x, which forces ALL triple-neighbors of x (including its star partner!) to lie in W 5!
    have hex_part : ∀ x ∈ C, ∃ p ∈ ctx.W 5 \ insert ctx.v0 C,
        ∃ c : Fin 5, ctx.sOf c = {ctx.v0, x, p} := by
      intro x hxC
      have ⟨hxnt2, hxV, hxv0, _⟩ := hVstar_of_deg4 x (hCU hxC) (hCdeg4 x hxC)
      have hxW := (mem_inter.mp (hU_sub (hCU hxC))).2
      have hdx2 : ctx.d3 x ≤ 2 := (mem_filter.mp (mem_inter.mp (hU_sub (hCU hxC))).1).2
      have hK_le : ((ctx.K 5).filter fun e => x ∈ e).card ≤ 9 - 2 * ctx.d3 x := by
        have h2 := (hdeg_lb x (hCU hxC)).2
        have h3 := hUsed_deg x (hCU hxC)
        rw [if_neg hxnt2] at h3; rw [hCdeg4 x hxC] at h2; omega
      obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
      have hxs : x ∈ ctx.sOf cx := (mem_erase.mp hxcx).2
      have hv0s : ctx.v0 ∈ ctx.sOf cx := ctx.hsOf_v0 cx
      have hs3 : (ctx.sOf cx).card = 3 := ctx.hcard3 _ (ctx.hsOf_mem cx)
      obtain ⟨p, hp⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxv0, hxs⟩), card_erase_of_mem hv0s, hs3]; omega :
        0 < (((ctx.sOf cx).erase ctx.v0).erase x).card)
      have hpx : p ≠ x := (mem_erase.mp hp).1
      have hpv0 : p ≠ ctx.v0 := (mem_erase.mp (mem_erase.mp hp).2).1
      have hps : p ∈ ctx.sOf cx := (mem_erase.mp (mem_erase.mp hp).2).2
      have hs_eq : ctx.sOf cx = {ctx.v0, x, p} := (eq_of_subset_of_card_le
        (insert_subset hv0s (insert_subset hxs (singleton_subset_iff.mpr hps)))
        (by rw [hs3, card_insert_of_notMem (by simp [hxv0.symm, hpv0.symm]), card_pair hpx.symm])).symm
      -- Show p ∉ C (since {x, p} ⊆ sOf cx ∈ L3, so {x, p} ∉ L2, hence {x, p} ∉ G5, while C is a clique in G5!)
      have hpnC : p ∉ C := fun hpC => by
        have hxpG5 := hCclq x hxC p hpC hpx.symm
        have hxpL : ({x, p} : Finset (Fin 13)) ∈ ctx.L := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hxpG5).1).1).1
        have hne : ({x, p} : Finset (Fin 13)) ≠ ctx.sOf cx := fun h => by
          have := congrArg Finset.card h; rw [card_pair hpx.symm, hs3] at this; omega
        have hsub2 : ({x, p} : Finset (Fin 13)) ⊆ ({x, p} : Finset (Fin 13)) ∩ ctx.sOf cx :=
          subset_inter Subset.rfl (insert_subset hxs (singleton_subset_iff.mpr hps))
        have hlin := ctx.hlin _ hxpL _ (mem_filter.mp (ctx.hsOf_mem cx)).1 hne
        have := (card_le_card hsub2).trans hlin; rw [card_pair hpx.symm] at this; omega
      -- Show p ∈ W 5 (if p ∉ W 5, then Bad_x ∩ (W 5).erase x has card ≤ 2*d3 x - 1, giving deg_{K 5}(x) ≥ 10 - 2*d3 x!)
      have hpW5 : p ∈ ctx.W 5 := by
        by_contra hpnW5
        let Bad := (ctx.L3.filter fun t => x ∈ t).biUnion fun t => t.erase x
        have hp_in_Bad : p ∈ Bad := mem_biUnion.mpr ⟨ctx.sOf cx, mem_filter.mpr ⟨ctx.hsOf_mem cx, hxs⟩, mem_erase.mpr ⟨hpx, hps⟩⟩
        have hBad_le : Bad.card ≤ 2 * ctx.d3 x := by
          calc Bad.card ≤ ∑ t ∈ ctx.L3.filter fun t => x ∈ t, (t.erase x).card := card_biUnion_le
            _ = ∑ _t ∈ ctx.L3.filter fun t => x ∈ t, 2 := sum_congr rfl fun t ht => by
                rw [card_erase_of_mem (mem_filter.mp ht).2, ctx.hcard3 t (mem_filter.mp ht).1]
            _ = 2 * ctx.d3 x := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
        have hBad_inter : ((ctx.W 5).erase x ∩ Bad).card ≤ 2 * ctx.d3 x - 1 := by
          have hsub : (ctx.W 5).erase x ∩ Bad ⊆ Bad.erase p := fun z hz =>
            mem_erase.mpr ⟨fun hzp => hpnW5 (hzp ▸ (mem_erase.mp (mem_inter.mp hz).1).2), (mem_inter.mp hz).2⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp_in_Bad]; omega)
        have hsubK : ((ctx.W 5).erase x) \ Bad ⊆ ((ctx.K 5).filter fun e => x ∈ e).biUnion fun e => e.erase x := by
          intro u hu
          have huer := (mem_sdiff.mp hu).1; have hunB := (mem_sdiff.mp hu).2
          have hux := (mem_erase.mp huer).1; have huW := (mem_erase.mp huer).2
          obtain ⟨e, heL, hxe, hue⟩ := ctx.hcov x u hux.symm
          have he2 : e.card = 2 := by
            have := ctx.hsize e heL; by_contra hne
            exact hunB (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, by omega⟩, hxe⟩, mem_erase.mpr ⟨hux, hue⟩⟩)
          have heq : e = {x, u} := (eq_of_subset_of_card_le
            (insert_subset hxe (singleton_subset_iff.mpr hue)) (by rw [he2, card_pair hux.symm])).symm
          have heK : e ∈ ctx.K 5 := mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, disjoint_left.mpr fun z hze hzS => by
            rw [heq] at hze; rcases mem_insert.mp hze with rfl | hzu
            · exact (mem_sdiff.mp hxW).2 hzS
            · exact (mem_sdiff.mp huW).2 (mem_singleton.mp hzu ▸ hzS)⟩
          exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heK, hxe⟩, mem_erase.mpr ⟨hux, hue⟩⟩
        have hbi_le : (((ctx.K 5).filter fun e => x ∈ e).biUnion fun e => e.erase x).card ≤ ((ctx.K 5).filter fun e => x ∈ e).card := by
          calc _ ≤ ∑ e ∈ (ctx.K 5).filter fun e => x ∈ e, (e.erase x).card := card_biUnion_le
            _ = ∑ _e ∈ (ctx.K 5).filter fun e => x ∈ e, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2]
            _ = ((ctx.K 5).filter fun e => x ∈ e).card := by simp
        have h1 := (card_le_card hsubK).trans hbi_le
        have h2 := card_sdiff_add_card_inter ((ctx.W 5).erase x) Bad
        rw [card_erase_of_mem hxW, hW5_10] at h2
        omega
      exact ⟨p, mem_sdiff.mpr ⟨hpW5, fun h => by rcases mem_insert.mp h with rfl | h'; exact hpv0 rfl; exact hpnC h'⟩, cx, hs_eq⟩
    -- Choose p(x) for each x ∈ C and show injectivity -> 5 ≤ |W 5 \ insert v0 C| = 4!
    classical
    let pfn : Fin 13 → Fin 13 := fun x => if hx : x ∈ C then (hex_part x hx).choose else x
    have hpfn_mem : ∀ x ∈ C, pfn x ∈ ctx.W 5 \ insert ctx.v0 C := fun x hx => by
      dsimp only [pfn]; rw [dif_pos hx]; exact (hex_part x hx).choose_spec.1
    have hpfn_inj : Set.InjOn pfn C := by
      intro x hx y hy heq
      have hx' := mem_coe.mp hx; have hy' := mem_coe.mp hy
      dsimp only [pfn] at heq; rw [dif_pos hx', dif_pos hy'] at heq
      obtain ⟨cx, hcx⟩ := (hex_part x hx').choose_spec.2
      obtain ⟨cy, hcy⟩ := (hex_part y hy').choose_spec.2
      let p := (hex_part x hx').choose
      have hpv0 : p ≠ ctx.v0 := fun h => (mem_sdiff.mp (hex_part x hx').choose_spec.1).2 (by change p ∈ insert ctx.v0 C; rw [h]; exact mem_insert_self _ _)
      have hscx_eq_scy : ctx.sOf cx = ctx.sOf cy := by
        by_contra hne
        have hsub2 : ({ctx.v0, p} : Finset (Fin 13)) ⊆ ctx.sOf cx ∩ ctx.sOf cy :=
          insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 cx, ctx.hsOf_v0 cy⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hcx]; simp [p], by rw [hcy, ← heq]; simp [p]⟩))
        have hlin := ctx.hlin3 _ (ctx.hsOf_mem cx) _ (ctx.hsOf_mem cy) hne
        have := (card_le_card hsub2).trans hlin; rw [card_pair hpv0.symm] at this; omega
      have hxv0 : x ≠ ctx.v0 := (hVstar_of_deg4 x (hCU hx') (hCdeg4 x hx')).2.2.1
      have hyv0 : y ≠ ctx.v0 := (hVstar_of_deg4 y (hCU hy') (hCdeg4 y hy')).2.2.1
      have hxp : x ≠ p := fun h => (mem_sdiff.mp (hex_part x hx').choose_spec.1).2 (mem_insert_of_mem (by change p ∈ C; rw [← h]; exact hx'))
      have hxin : x ∈ ({ctx.v0, y, p} : Finset (Fin 13)) := by
        have : x ∈ ctx.sOf cx := by rw [hcx]; simp
        rw [hscx_eq_scy, hcy, ← heq] at this; exact this
      simp only [mem_insert, mem_singleton] at hxin
      rcases hxin with h | h | h
      · exact absurd h hxv0
      · exact h
      · exact absurd h hxp
    have hsub_im : C.image pfn ⊆ ctx.W 5 \ insert ctx.v0 C := fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz; exact hpfn_mem x hx
    have hsub_ins : insert ctx.v0 C ⊆ ctx.W 5 := insert_subset hv0_W5 (fun x hx => (mem_inter.mp (hU_sub (hCU hx))).2)
    have hle := (card_le_card hsub_im).trans (by
      rw [card_sdiff_of_subset hsub_ins, card_insert_of_notMem hv0_notC, hW5_10, hC5])
    rw [card_image_of_injOn hpfn_inj, hC5] at hle; omega

end Star5K6Ctx


namespace Star5K6Ctx

/-- Helper: in any `Star5K6Ctx`, `(ctx.Out).card = 2`. -/
lemma out_card_eq_two (ctx : Star5K6Ctx) : ctx.Out.card = 2 := by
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
lemma v0_not_mem_Act (ctx : Star5K6Ctx) : ctx.v0 ∉ ctx.Act := fun h => by
  have hd2 : ctx.d3 ctx.v0 ≤ 2 := (mem_filter.mp h).2
  have hd5 : ctx.d3 ctx.v0 = 5 := by
    change ((ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b).card = 5
    rw [ctx.hStar_eq, card_image_of_injective _ ctx.hsOf_inj, card_univ, Fintype.card_fin]
  omega

/-- Helper: if `x ∈ Act` has `d3 x = 0`, or `d3 x = 1 ∧ x ∈ Vstar`, then every triple `t ∈ L3`
    containing `x` also contains `v0`. -/
lemma only_star_triples_of_D0_D1vs (ctx : Star5K6Ctx) (x : Fin 13)
    (hx : ctx.d3 x = 0 ∨ (ctx.d3 x = 1 ∧ x ∈ ctx.Vstar)) :
    ∀ t ∈ ctx.L3, x ∈ t → ctx.v0 ∈ t := by
  intro t htL hxt
  rcases hx with h0 | ⟨h1, hxV⟩
  · exfalso
    have hpos : 0 < ctx.d3 x := card_pos.mpr ⟨t, mem_filter.mpr ⟨htL, hxt⟩⟩
    omega
  · obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
    have hmem_s : ctx.sOf cx ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩
    have hmem_t : t ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htL, hxt⟩
    have hsing : ctx.L3.filter (fun b => x ∈ b) = {ctx.sOf cx} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem_s) (by rw [card_singleton]; exact le_of_eq h1)).symm
    have hteq : t = ctx.sOf cx := mem_singleton.mp (hsing ▸ hmem_t)
    exact hteq ▸ ctx.hsOf_v0 cx

/-- Helper: if `x ∈ tA` (`tA ∈ L3`, `v0 ∉ tA`) has `d3 x = 1` or (`d3 x = 2 ∧ x ∈ Vstar`),
    then every triple `t ∈ L3` containing `x` is either `tA` or contains `v0`. -/
lemma only_tA_or_star_of_D1_D2vs (ctx : Star5K6Ctx) {tA : Finset (Fin 13)}
    (htA : tA ∈ ctx.L3) (hv0_tA : ctx.v0 ∉ tA)
    (x : Fin 13) (hxtA : x ∈ tA)
    (hx : ctx.d3 x = 1 ∨ (ctx.d3 x = 2 ∧ x ∈ ctx.Vstar)) :
    ∀ t ∈ ctx.L3, x ∈ t → t = tA ∨ ctx.v0 ∈ t := by
  intro t htL hxt
  rcases hx with h1 | ⟨h2, hxV⟩
  · have hmem_A : tA ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htA, hxtA⟩
    have hmem_t : t ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htL, hxt⟩
    have hsing : ctx.L3.filter (fun b => x ∈ b) = {tA} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem_A) (by rw [card_singleton]; exact le_of_eq h1)).symm
    exact Or.inl (mem_singleton.mp (hsing ▸ hmem_t))
  · obtain ⟨cx, _, hxcx⟩ := mem_biUnion.mp hxV
    have hne : ctx.sOf cx ≠ tA := fun h => hv0_tA (h ▸ ctx.hsOf_v0 cx)
    have hmem_s : ctx.sOf cx ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨ctx.hsOf_mem cx, (mem_erase.mp hxcx).2⟩
    have hmem_A : tA ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htA, hxtA⟩
    have hmem_t : t ∈ ctx.L3.filter fun b => x ∈ b := mem_filter.mpr ⟨htL, hxt⟩
    have hpair : ctx.L3.filter (fun b => x ∈ b) = {ctx.sOf cx, tA} :=
      (eq_of_subset_of_card_le (insert_subset hmem_s (singleton_subset_iff.mpr hmem_A))
        (by rw [card_pair hne]; exact le_of_eq h2)).symm
    rcases mem_insert.mp (hpair ▸ hmem_t) with rfl | h
    · exact Or.inr (ctx.hsOf_v0 cx)
    · exact Or.inl (mem_singleton.mp h)

/-- Helper: star-partner relation `F1` on `W ⊆ univ.erase v0` has degree ≤ 1 and is symmetric. -/
lemma star_forb_matching (ctx : Star5K6Ctx) (W : Finset (Fin 13)) (hv0W : ctx.v0 ∉ W) :
    let F1 : Fin 13 → Finset (Fin 13) := fun x => W.filter fun y => y ≠ x ∧ ∃ c : Fin 5, x ∈ ctx.sOf c ∧ y ∈ ctx.sOf c
    (∀ x ∈ W, (F1 x).card ≤ 1) ∧ (∀ x ∈ W, ∀ y ∈ W, y ∈ F1 x → x ∈ F1 y) := by
  intro F1
  refine ⟨fun x hxW => ?_, fun x hxW y _ hy => ?_⟩
  · have hxv0 : x ≠ ctx.v0 := fun h => hv0W (h ▸ hxW)
    by_contra hgt
    have h2 : 1 < (F1 x).card := by omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := one_lt_card.mp h2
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

/-- Big-color matching cover helper: for a color `r : Fin 5` with `|W r| = 4`,
    given a matching `Used ⊆ L2` and `X ⊆ W r` where every `x ∈ X` has ONLY star-triples
    (except possibly when `Used = ∅` and `x ∈ tA` for a triple `tA` with `|tA ∩ W r| ≤ 2`),
    there exists a matching `M ⊆ K r \ Used` covering `X`! -/
lemma big_color_cover_single_matching (ctx : Star5K6Ctx)
    (r : Fin 5) (hSr9 : (ctx.S r.castSucc).card = 9)
    (Used : Finset (Finset (Fin 13))) (_hUsed2 : ∀ e ∈ Used, e.card = 2)
    (hUsed_m : ∀ e1 ∈ Used, ∀ e2 ∈ Used, e1 ≠ e2 → Disjoint e1 e2)
    (X : Finset (Fin 13)) (hXW : X ⊆ ctx.W r.castSucc)
    (hX_star : ∀ x ∈ X, ∀ t ∈ ctx.L3, x ∈ t → ctx.v0 ∈ t) :
    ∃ M ⊆ ctx.K r.castSucc \ Used, (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧ X ⊆ M.biUnion id := by
  have hW4 : (ctx.W r.castSucc).card = 4 := by
    change (univ \ ctx.S r.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr9]
  have hv0_notW : ctx.v0 ∉ ctx.W r.castSucc := fun h =>
    (mem_sdiff.mp h).2 (by
      have := ctx.hS_cov ⟨ctx.sOf r, ctx.hsOf_mem r⟩ (ctx.hsOf_v0 r)
      rwa [ctx.hsOf_c3 r] at this)
  have ⟨hF1_le1, hF1_symm⟩ := ctx.star_forb_matching (ctx.W r.castSucc) hv0_notW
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
  · refine disjoint_left.mpr fun z hzx hzS => ?_
    rcases mem_insert.mp hzx with rfl | hzy
    · exact (mem_sdiff.mp hxW).2 hzS
    · exact (mem_sdiff.mp hyW).2 (mem_singleton.mp hzy ▸ hzS)
  · intro hU; exact hyn2 (mem_filter.mpr ⟨hyW, hxy.symm, hU⟩)

/-- Big-color matching cover helper with `Used = ∅` and one optional triple `tA` (`|tA ∩ W r| ≤ 2`):
    covers `X ⊆ W r` where every `x ∈ X` has ONLY star triples or `tA`. -/
lemma big_color_cover_empty_with_triple (ctx : Star5K6Ctx)
    (r : Fin 5) (hSr9 : (ctx.S r.castSucc).card = 9)
    (tA : Finset (Fin 13)) (htA_le2 : (tA ∩ ctx.W r.castSucc).card ≤ 2)
    (X : Finset (Fin 13)) (hXW : X ⊆ ctx.W r.castSucc)
    (hX_tri : ∀ x ∈ X, ∀ t ∈ ctx.L3, x ∈ t → t = tA ∨ ctx.v0 ∈ t) :
    ∃ M ⊆ ctx.K r.castSucc, (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧ X ⊆ M.biUnion id := by
  have hW4 : (ctx.W r.castSucc).card = 4 := by
    change (univ \ ctx.S r.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr9]
  have hv0_notW : ctx.v0 ∉ ctx.W r.castSucc := fun h =>
    (mem_sdiff.mp h).2 (by
      have := ctx.hS_cov ⟨ctx.sOf r, ctx.hsOf_mem r⟩ (ctx.hsOf_v0 r)
      rwa [ctx.hsOf_c3 r] at this)
  have ⟨hF1_le1, hF1_symm⟩ := ctx.star_forb_matching (ctx.W r.castSucc) hv0_notW
  let F1 : Fin 13 → Finset (Fin 13) := fun x =>
    (ctx.W r.castSucc).filter fun y => y ≠ x ∧ ∃ c : Fin 5, x ∈ ctx.sOf c ∧ y ∈ ctx.sOf c
  let F2 : Fin 13 → Finset (Fin 13) := fun x =>
    if x ∈ tA then (tA ∩ ctx.W r.castSucc).erase x else ∅
  have hF2_le1 : ∀ x ∈ ctx.W r.castSucc, (F2 x).card ≤ 1 := fun x hxW => by
    dsimp only [F2]; split_ifs with hxt
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hxt, hxW⟩)]; omega
    · simp
  have hF2_symm : ∀ x ∈ ctx.W r.castSucc, ∀ y ∈ ctx.W r.castSucc, y ∈ F2 x → x ∈ F2 y := fun x hxW y _ hy => by
    dsimp only [F2] at hy ⊢; split_ifs at hy with hxt
    · have hyt : y ∈ tA := (mem_inter.mp (mem_erase.mp hy).2).1
      rw [if_pos hyt]; exact mem_erase.mpr ⟨(mem_erase.mp hy).1.symm, mem_inter.mpr ⟨hxt, hxW⟩⟩
    · exact absurd hy (notMem_empty _)
  refine matching_cover_of_two_forb_matchings (ctx.W r.castSucc) X hXW (le_of_eq hW4.symm)
    ((card_le_card hXW).trans (le_of_eq hW4)) (ctx.K r.castSucc) F1 F2 hF1_le1 hF2_le1 hF1_symm hF2_symm ?_
  intro x hxX y hyW hxy hyn1 hyn2
  have hxW := hXW hxX
  obtain ⟨e, heL, hxe, hye⟩ := ctx.hcov x y hxy
  have he2 : e.card = 2 := by
    by_contra hne
    have he3 : 3 ≤ e.card := by have := ctx.hsize e heL; omega
    rcases hX_tri x hxX e (mem_filter.mpr ⟨heL, he3⟩) hxe with rfl | hv0e
    · exact hyn2 (by dsimp only [F2]; rw [if_pos hxe]; exact mem_erase.mpr ⟨hxy.symm, mem_inter.mpr ⟨hye, hyW⟩⟩)
    · have he_in : e ∈ (ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
      rw [ctx.hStar_eq] at he_in
      obtain ⟨c, _, rfl⟩ := mem_image.mp he_in
      exact hyn1 (mem_filter.mpr ⟨hyW, hxy.symm, c, hxe, hye⟩)
  have heq : e = {x, y} := (eq_of_subset_of_card_le
    (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [he2, card_pair hxy])).symm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hxy⟩, ?_⟩
  refine disjoint_left.mpr fun z hzx hzS => ?_
  rcases mem_insert.mp hzx with rfl | hzy
  · exact (mem_sdiff.mp hxW).2 hzS
  · exact (mem_sdiff.mp hyW).2 (mem_singleton.mp hzy ▸ hzS)

/-- Reusable single small-star step lemma for Type 3 (`c ∈ {c0, c1, c2}`, `|S c| = 6`, `|W c| = 7`).
    Runs 4-tier max-weight matching `M ⊆ K c \ Used` with weights `10^6, 10^4, 10^2, 1` on `T0, T1, T2, T3`.
    Returns `M` along with:
    (1) `T0 ⊆ V(M)` (given `hT0_cov`),
    (2) `≤ 1` vertex of `T0 ∪ T1` is missed by `M`,
    (3) `≤ 1` vertex of `(T0 ∪ T1 ∪ T2) ∩ Fut` is missed by `M` (where `Fut` = vertices with a future small star),
    (4) if `M` misses `≥ 2` vertices of `U_all = T0 ∪ T1 ∪ T2 ∪ T3`, then `≥ 2` hit vertices of `U_all` had `rem = 1` (so they drop to `rem = 0`!). -/
lemma T3_small_step (ctx : Star5K6Ctx)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (c : Fin 5) (hSc6 : (ctx.S c.castSucc).card = 6)
    (t5 : Finset (Fin 13)) (ht5_card : t5.card = 3) (hS5_eq : ctx.S 5 = t5)
    (Used : Finset (Finset (Fin 13))) (_hUsed2 : ∀ e ∈ Used, e.card = 2)
    (rem : Fin 13 → ℕ)
    (hrem_eq : ∀ v ∈ ctx.Act ∩ ctx.W c.castSucc, 1 ≤ rem v →
      rem v + (Used.filter fun e => v ∈ e).card = 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0))
    (av_rem : Fin 13 → ℕ)
    (hrem_le_av : ∀ v ∈ ctx.Act ∩ ctx.W c.castSucc, rem v ≤ av_rem v)
    (Fut : Finset (Fin 13))
    (hFut_av : ∀ v ∈ ctx.Act ∩ ctx.W c.castSucc, v ∈ Fut → v ∉ t5 → 3 ≤ av_rem v)
    (hT0_t5_of_rem1 : ∀ v ∈ ctx.Act ∩ ctx.W c.castSucc, rem v = 1 → av_rem v = 1 → v ∈ t5)
    (hT0_cov : ∃ M0 ⊆ ctx.K c.castSucc \ Used,
      (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧
      ((ctx.Act ∩ ctx.W c.castSucc).filter fun v => 1 ≤ rem v ∧ rem v = av_rem v) ⊆ M0.biUnion id) :
    let E := ctx.K c.castSucc \ Used
    let U := (ctx.Act ∩ ctx.W c.castSucc).filter fun v => 1 ≤ rem v
    let T0 := U.filter fun v => rem v = av_rem v
    let T1 := U.filter fun v => rem v + 1 = av_rem v ∧ v ∈ t5
    let T2 := U.filter fun v => rem v + 1 = av_rem v ∧ v ∉ t5
    ∃ M ⊆ E, (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      T0 ⊆ M.biUnion id ∧
      ((T0 ∪ T1) \ M.biUnion id).card ≤ 1 ∧
      (((T0 ∪ T1 ∪ T2) ∩ Fut) \ M.biUnion id).card ≤ 1 ∧
      ((T0 ∪ T1).card ≤ 2 → T0 ∪ T1 ⊆ M.biUnion id) ∧
      (2 ≤ (U \ M.biUnion id).card → 2 ≤ ((U ∩ M.biUnion id).filter fun v => rem v = 1).card) := by
  intro E U T0 T1 T2
  let wt : Fin 13 → ℕ := fun v =>
    if v ∈ T0 then 1000000
    else if v ∈ T1 then 10000
    else if v ∈ T2 then 100
    else if v ∈ U then 1
    else 0
  obtain ⟨M, hME, hMm, hMmax⟩ := exists_max_weight_matching E wt
  have hW7 : (ctx.W c.castSucc).card = 7 := by
    change (univ \ ctx.S c.castSucc).card = 7
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc6]
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2
  have hEW : ∀ e ∈ E, e ⊆ ctx.W c.castSucc := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hxS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hxS⟩
  have hdeg_lb : ∀ v ∈ U, rem v + 1 ≤ (E.filter fun e => v ∈ e).card := fun v hv => by
    have hvAW := (mem_filter.mp hv).1
    have hvA := (mem_inter.mp hvAW).1; have hvW := (mem_inter.mp hvAW).2
    have hK := ctx.deg_K_small_ge_need0_add_one hOA c (le_of_eq hSc6) v hvA (mem_sdiff.mp hvW).2
    have hsp : (ctx.K c.castSucc |>.filter fun e => v ∈ e) ⊆ (E.filter fun e => v ∈ e) ∪ (Used.filter fun e => v ∈ e) := by
      intro e he
      by_cases hu : e ∈ Used
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hc := (card_le_card hsp).trans (card_union_le _ _)
    have hre := hrem_eq v hvAW (mem_filter.mp hv).2
    omega
  have hdeg2_U : ∀ v ∈ U, 2 ≤ (E.filter fun e => v ∈ e).card := fun v hv => by
    have := hdeg_lb v hv; have := (mem_filter.mp hv).2; omega
  -- (1) T0 ⊆ V(M): any matching covering T0 has weight ≥ 1000000 * |T0|, while missing any v ∈ T0 caps weight at
  --     1000000 * (|T0| - 1) + 7 * 10000 < 1000000 * |T0|!
  have hT0_cov_M : T0 ⊆ M.biUnion id := by
    obtain ⟨M0, hM0E, hM0m, hM0T0⟩ := hT0_cov
    have hT0_eq : T0 = (ctx.Act ∩ ctx.W c.castSucc).filter fun v => 1 ≤ rem v ∧ rem v = av_rem v := by
      ext v; simp [T0, U, and_assoc]
    rw [← hT0_eq] at hM0T0
    have hM0_lb : 1000000 * T0.card ≤ ∑ x ∈ M0.biUnion id, wt x := by
      have h1 : ∑ x ∈ T0, wt x ≤ ∑ x ∈ M0.biUnion id, wt x := sum_le_sum_of_subset hM0T0
      have h2 : ∑ x ∈ T0, wt x = 1000000 * T0.card := by
        calc ∑ x ∈ T0, wt x = ∑ _x ∈ T0, 1000000 := sum_congr rfl fun x hx => if_pos hx
          _ = 1000000 * T0.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hM_lb := hM0_lb.trans (hMmax M0 hM0E hM0m)
    by_contra hnc
    have hmiss : (T0 ∩ M.biUnion id).card + 1 ≤ T0.card := by
      have hpos : 0 < (T0 \ M.biUnion id).card := by
        rw [card_pos]; by_contra hem
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem; exact hnc hem
      have hsp := card_sdiff_add_card_inter T0 (M.biUnion id); omega
    have hVM_sub : M.biUnion id ⊆ ctx.W c.castSucc := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME heM) hxe
    have hM_ub : ∑ x ∈ M.biUnion id, wt x ≤ 1000000 * (T0 ∩ M.biUnion id).card + 10000 * 7 := by
      have hsp : ∑ x ∈ M.biUnion id, wt x = ∑ x ∈ T0 ∩ M.biUnion id, wt x + ∑ x ∈ M.biUnion id \ T0, wt x := by
        rw [inter_comm, ← sum_union (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)]
        congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have h1 : ∑ x ∈ T0 ∩ M.biUnion id, wt x = 1000000 * (T0 ∩ M.biUnion id).card := by
        calc ∑ x ∈ T0 ∩ M.biUnion id, wt x = ∑ _x ∈ T0 ∩ M.biUnion id, 1000000 :=
              sum_congr rfl fun x hx => if_pos (mem_inter.mp hx).1
          _ = 1000000 * (T0 ∩ M.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ x ∈ M.biUnion id \ T0, wt x ≤ 10000 * 7 := by
        calc ∑ x ∈ M.biUnion id \ T0, wt x ≤ ∑ _x ∈ M.biUnion id \ T0, 10000 := sum_le_sum fun x hx => by
              have hxn := (mem_sdiff.mp hx).2
              dsimp only [wt]; rw [if_neg hxn]; split_ifs <;> omega
          _ = 10000 * (M.biUnion id \ T0).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 10000 * 7 := Nat.mul_le_mul_left _ ((card_le_card (sdiff_subset.trans hVM_sub)).trans (le_of_eq hW7))
      omega
    omega
  -- (2) |(T0 ∪ T1) \ V(M)| ≤ 1: else matching_cover_7_miss_ge2 (W0 = 10000) gives ≥ 4 deg=2 vertices in T0 ∪ T1 ⊆ t5 (card 3)!
  have hT01_le1 : ((T0 ∪ T1) \ M.biUnion id).card ≤ 1 := by
    by_contra hgt
    have hmiss2 : 2 ≤ ((T0 ∪ T1) \ M.biUnion id).card := by omega
    have hT01_sub : T0 ∪ T1 ⊆ ctx.W c.castSucc := union_subset
      (fun v hv => (mem_inter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)
      (fun v hv => (mem_inter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)
    have hT01_def : T0 ∪ T1 = (ctx.W c.castSucc).filter fun x => 10000 ≤ wt x := by
      ext x; simp only [mem_union, mem_filter]
      constructor
      · intro hx; refine ⟨hT01_sub (mem_union.mpr hx), ?_⟩
        rcases hx with h0 | h1
        · dsimp only [wt]; rw [if_pos h0]; omega
        · dsimp only [wt]; split_ifs <;> omega
      · rintro ⟨_, hwx⟩; dsimp only [wt] at hwx
        by_cases h0 : x ∈ T0; exact Or.inl h0
        rw [if_neg h0] at hwx
        by_cases h1 : x ∈ T1; exact Or.inr h1
        rw [if_neg h1] at hwx; split_ifs at hwx <;> omega
    have hdeg2_01 : ∀ x ∈ T0 ∪ T1, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
      rcases mem_union.mp hx with h0 | h1
      · exact hdeg2_U x (mem_filter.mp h0).1
      · exact hdeg2_U x (mem_filter.mp h1).1
    have hres := matching_cover_7_miss_ge2 (ctx.W c.castSucc) hW7 E hE2 hEW wt 10000 (by omega)
      M hME hMm hMmax (T0 ∪ T1) hT01_sub hT01_def hdeg2_01 hmiss2
    have h4_le : 4 ≤ ((T0 ∪ T1).filter fun x => (E.filter fun e => x ∈ e).card = 2).card := by omega
    have hsub_t5 : ((T0 ∪ T1).filter fun x => (E.filter fun e => x ∈ e).card = 2) ⊆ t5 := by
      intro x hx
      have hx01 := (mem_filter.mp hx).1; have hxd2 := (mem_filter.mp hx).2
      rcases mem_union.mp hx01 with h0 | h1
      · have hxU := (mem_filter.mp h0).1; have hrav := (mem_filter.mp h0).2
        have hlb := hdeg_lb x hxU; have h1r := (mem_filter.mp hxU).2
        have hreq1 : rem x = 1 := by omega
        exact hT0_t5_of_rem1 x (mem_filter.mp hxU).1 hreq1 (hrav.symm.trans hreq1)
      · exact (mem_filter.mp h1).2.2
    have hle3 := (card_le_card hsub_t5).trans (le_of_eq ht5_card)
    omega
  -- (3) |((T0 ∪ T1 ∪ T2) ∩ Fut) \ V(M)| ≤ 1!
  have hT012_Fut_le1 : (((T0 ∪ T1 ∪ T2) ∩ Fut) \ M.biUnion id).card ≤ 1 := by
    by_cases h2 : 2 ≤ ((T0 ∪ T1 ∪ T2) \ M.biUnion id).card
    · have hsubW : T0 ∪ T1 ∪ T2 ⊆ ctx.W c.castSucc := union_subset
        (union_subset (fun v hv => (mem_inter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)
          (fun v hv => (mem_inter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2))
        (fun v hv => (mem_inter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)
      have hdef : T0 ∪ T1 ∪ T2 = (ctx.W c.castSucc).filter fun x => 100 ≤ wt x := by
        ext x; simp only [mem_union, mem_filter]
        constructor
        · intro hx; refine ⟨hsubW (by rcases hx with (h | h) | h; exact mem_union_left _ (mem_union_left _ h); exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h), ?_⟩
          rcases hx with (h0 | h1) | h2'
          · dsimp only [wt]; rw [if_pos h0]; omega
          · dsimp only [wt]; split_ifs <;> omega
          · dsimp only [wt]; split_ifs <;> omega
        · rintro ⟨_, hwx⟩; dsimp only [wt] at hwx
          by_cases h0 : x ∈ T0; exact Or.inl (Or.inl h0)
          rw [if_neg h0] at hwx
          by_cases h1 : x ∈ T1; exact Or.inl (Or.inr h1)
          rw [if_neg h1] at hwx
          by_cases h2' : x ∈ T2; exact Or.inr h2'
          rw [if_neg h2'] at hwx; split_ifs at hwx <;> omega
      have hdeg2_012 : ∀ x ∈ T0 ∪ T1 ∪ T2, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
        rcases mem_union.mp hx with h01 | h2'
        · rcases mem_union.mp h01 with h0 | h1; exact hdeg2_U x (mem_filter.mp h0).1; exact hdeg2_U x (mem_filter.mp h1).1
        · exact hdeg2_U x (mem_filter.mp h2').1
      have hres := matching_cover_7_miss_ge2 (ctx.W c.castSucc) hW7 E hE2 hEW wt 100 (by omega)
        M hME hMm hMmax (T0 ∪ T1 ∪ T2) hsubW hdef hdeg2_012 h2
      -- Every missed vertex x ∈ T2 has deg = 2 ⇒ rem x = 1 ⇒ av_rem x = 2 ⇒ x ∉ Fut!
      have hsub_01 : (((T0 ∪ T1 ∪ T2) ∩ Fut) \ M.biUnion id) ⊆ (T0 ∪ T1) \ M.biUnion id := by
        intro x hx
        have hxF := (mem_inter.mp (mem_sdiff.mp hx).1).2
        have hx012 := (mem_inter.mp (mem_sdiff.mp hx).1).1
        have hxM := (mem_sdiff.mp hx).2
        rcases mem_union.mp hx012 with h01 | h2'
        · exact mem_sdiff.mpr ⟨h01, hxM⟩
        · exfalso
          have hxd2 := hres.2.1 x (mem_sdiff.mpr ⟨hx012, hxM⟩)
          have hxU := (mem_filter.mp h2').1
          have hlb := hdeg_lb x hxU; have h1r := (mem_filter.mp hxU).2
          have hrem1 : rem x = 1 := by omega
          have hav2 : av_rem x = 2 := by have := (mem_filter.mp h2').2.1; omega
          have hav3 := hFut_av x (mem_filter.mp hxU).1 hxF (mem_filter.mp h2').2.2
          omega
      exact (card_le_card hsub_01).trans hT01_le1
    · have hsub : (((T0 ∪ T1 ∪ T2) ∩ Fut) \ M.biUnion id) ⊆ (T0 ∪ T1 ∪ T2) \ M.biUnion id :=
        sdiff_subset_sdiff inter_subset_left Subset.rfl
      exact (card_le_card hsub).trans (by omega)
  -- (4) If |(U \ V(M))| ≥ 2, then ≥ 2 hit vertices of U have rem = 1!
  have hdrop2 : 2 ≤ (U \ M.biUnion id).card → 2 ≤ ((U ∩ M.biUnion id).filter fun v => rem v = 1).card := by
    intro hmiss2
    have hUW : U ⊆ ctx.W c.castSucc := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2
    have hUdef : U = (ctx.W c.castSucc).filter fun x => 1 ≤ wt x := by
      ext x; simp only [mem_filter]
      constructor
      · intro hx; refine ⟨hUW hx, ?_⟩; dsimp only [wt]; split_ifs <;> omega
      · rintro ⟨_, hwx⟩; dsimp only [wt] at hwx
        by_cases h0 : x ∈ T0; exact (mem_filter.mp h0).1
        rw [if_neg h0] at hwx
        by_cases h1 : x ∈ T1; exact (mem_filter.mp h1).1
        rw [if_neg h1] at hwx
        by_cases h2' : x ∈ T2; exact (mem_filter.mp h2').1
        rw [if_neg h2'] at hwx
        by_cases hU : x ∈ U; exact hU
        rw [if_neg hU] at hwx; omega
    have hres := matching_cover_7_miss_ge2 (ctx.W c.castSucc) hW7 E hE2 hEW wt 1 (by omega)
      M hME hMm hMmax U hUW hUdef hdeg2_U hmiss2
    have hsub : (U.filter fun x => (E.filter fun e => x ∈ e).card = 2) ⊆
        (U \ M.biUnion id) ∪ ((U ∩ M.biUnion id).filter fun v => rem v = 1) := by
      intro x hx
      have hxU := (mem_filter.mp hx).1; have hxd2 := (mem_filter.mp hx).2
      by_cases hxM : x ∈ M.biUnion id
      · apply mem_union_right
        have hlb := hdeg_lb x hxU; have h1r := (mem_filter.mp hxU).2
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxU, hxM⟩, by omega⟩
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hxU, hxM⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- (3b) If (T0 ∪ T1).card ≤ 2, then T0 ∪ T1 ⊆ V(M)!
  have hT01_cov2 : (T0 ∪ T1).card ≤ 2 → T0 ∪ T1 ⊆ M.biUnion id := by
    intro hle2
    have hdeg2_01 : ∀ x ∈ T0 ∪ T1, 2 ≤ (E.filter fun e => x ∈ e).card := fun x hx => by
      rcases mem_union.mp hx with h0 | h1; exact hdeg2_U x (mem_filter.mp h0).1; exact hdeg2_U x (mem_filter.mp h1).1
    obtain ⟨M01, hM01E, hM01m, hM01cov⟩ := matching_cover_2_deg2 E hE2 (T0 ∪ T1) hle2 hdeg2_01
    have hdisj01 : Disjoint T0 T1 := disjoint_left.mpr fun x h0 h1 => by
      have := (mem_filter.mp h0).2; have := (mem_filter.mp h1).2.1; omega
    have hM01_lb : 1000000 * T0.card + 10000 * T1.card ≤ ∑ x ∈ M01.biUnion id, wt x := by
      have h1 : ∑ x ∈ T0 ∪ T1, wt x ≤ ∑ x ∈ M01.biUnion id, wt x := sum_le_sum_of_subset hM01cov
      rw [sum_union hdisj01] at h1
      have hsum0 : ∑ x ∈ T0, wt x = 1000000 * T0.card := by
        calc ∑ x ∈ T0, wt x = ∑ _x ∈ T0, 1000000 := sum_congr rfl fun x hx => if_pos hx
          _ = 1000000 * T0.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsum1 : ∑ x ∈ T1, wt x = 10000 * T1.card := by
        calc ∑ x ∈ T1, wt x = ∑ _x ∈ T1, 10000 := sum_congr rfl fun x hx => by
              have hxn0 : x ∉ T0 := disjoint_right.mp hdisj01 hx
              dsimp only [wt]; rw [if_neg hxn0, if_pos hx]
          _ = 10000 * T1.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hM_lb := hM01_lb.trans (hMmax M01 hM01E hM01m)
    by_contra hnc
    have hmiss : (T1 ∩ M.biUnion id).card + 1 ≤ T1.card := by
      have hpos : 0 < (T1 \ M.biUnion id).card := by
        rw [card_pos]; by_contra hem
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
        exact hnc (union_subset hT0_cov_M hem)
      have hsp := card_sdiff_add_card_inter T1 (M.biUnion id); omega
    have hVM_sub : M.biUnion id ⊆ ctx.W c.castSucc := fun x hx => by
      obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact hEW e (hME heM) hxe
    have hM_ub : ∑ x ∈ M.biUnion id, wt x ≤ 1000000 * T0.card + 10000 * (T1 ∩ M.biUnion id).card + 100 * 7 := by
      have hsp : ∑ x ∈ M.biUnion id, wt x = ∑ x ∈ (T0 ∪ T1) ∩ M.biUnion id, wt x + ∑ x ∈ M.biUnion id \ (T0 ∪ T1), wt x := by
        rw [inter_comm, ← sum_union (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)]
        congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have h01_inter : (T0 ∪ T1) ∩ M.biUnion id = T0 ∪ (T1 ∩ M.biUnion id) := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hm⟩ => by rcases h with h0 | h1; exact Or.inl h0; exact Or.inr ⟨h1, hm⟩,
               fun h => by rcases h with h0 | ⟨h1, hm⟩; exact ⟨Or.inl h0, hT0_cov_M h0⟩; exact ⟨Or.inr h1, hm⟩⟩
      have hsum01 : ∑ x ∈ (T0 ∪ T1) ∩ M.biUnion id, wt x = 1000000 * T0.card + 10000 * (T1 ∩ M.biUnion id).card := by
        rw [h01_inter, sum_union (hdisj01.mono_right inter_subset_left)]
        have hsum0 : ∑ x ∈ T0, wt x = 1000000 * T0.card := by
          calc ∑ x ∈ T0, wt x = ∑ _x ∈ T0, 1000000 := sum_congr rfl fun x hx => if_pos hx
            _ = 1000000 * T0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hsum1 : ∑ x ∈ T1 ∩ M.biUnion id, wt x = 10000 * (T1 ∩ M.biUnion id).card := by
          calc ∑ x ∈ T1 ∩ M.biUnion id, wt x = ∑ _x ∈ T1 ∩ M.biUnion id, 10000 := sum_congr rfl fun x hx => by
                have hxn0 : x ∉ T0 := disjoint_right.mp hdisj01 (mem_inter.mp hx).1
                dsimp only [wt]; rw [if_neg hxn0, if_pos (mem_inter.mp hx).1]
            _ = 10000 * (T1 ∩ M.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hrest : ∑ x ∈ M.biUnion id \ (T0 ∪ T1), wt x ≤ 100 * 7 := by
        calc ∑ x ∈ M.biUnion id \ (T0 ∪ T1), wt x ≤ ∑ _x ∈ M.biUnion id \ (T0 ∪ T1), 100 := sum_le_sum fun x hx => by
              have hxn := (mem_sdiff.mp hx).2
              have hxn0 : x ∉ T0 := fun h => hxn (mem_union_left _ h)
              have hxn1 : x ∉ T1 := fun h => hxn (mem_union_right _ h)
              dsimp only [wt]; rw [if_neg hxn0, if_neg hxn1]; split_ifs <;> omega
          _ = 100 * (M.biUnion id \ (T0 ∪ T1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 100 * 7 := Nat.mul_le_mul_left _ ((card_le_card (sdiff_subset.trans hVM_sub)).trans (le_of_eq hW7))
      omega
    omega
  exact ⟨M, hME, hMm, hT0_cov_M, hT01_le1, hT012_Fut_le1, hT01_cov2, hdrop2⟩

/-- Helper: given a `Star5K6Ctx` of Type 3 (`|S r1| = |S r2| = 9`, `|S c0| = |S c1| = |S c2| = 6`, `|S 5| = 3`),
    extract the unique triple `t5 ∈ L3` with `S 5 = t5`, `v0 ∉ t5`, `(W 5).card = 10`, and `∑ c, (S c).card = 39`. -/
lemma T3_extract_t5 (ctx : Star5K6Ctx)
    (r1 r2 c0 c1 c2 : Fin 5)
    (hpart : ({r1, r2, c0, c1, c2} : Finset (Fin 5)) = univ)
    (hSr1 : (ctx.S r1.castSucc).card = 9) (hSr2 : (ctx.S r2.castSucc).card = 9)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (hS5 : (ctx.S 5).card = 3) :
    (∑ c : Fin 6, (ctx.S c).card = 39) ∧
    (∃ t5 ∈ ctx.L3, ctx.S 5 = t5 ∧ ctx.v0 ∉ t5 ∧ t5.card = 3) ∧
    (ctx.W 5).card = 10 ∧ ctx.v0 ∈ ctx.W 5 := by
  have h5_dist : r1 ≠ r2 ∧ r1 ≠ c0 ∧ r1 ≠ c1 ∧ r1 ≠ c2 ∧ r2 ≠ c0 ∧ r2 ≠ c1 ∧ r2 ≠ c2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
    have hc5 : ({r1, r2, c0, c1, c2} : Finset (Fin 5)).card = 5 := by rw [hpart, card_univ, Fintype.card_fin]
    have hnot : ∀ (a : Fin 5) (s : Finset (Fin 5)), (insert a s).card = s.card + 1 → a ∉ s := fun a s heq h => by
      rw [insert_eq_of_mem h] at heq; omega
    have hle4 : ({r2, c0, c1, c2} : Finset (Fin 5)).card ≤ 4 :=
      (card_insert_le _ _).trans (by have := card_insert_le c0 {c1, c2}; have := card_le_two (a := c1) (b := c2); omega)
    have h1 := card_insert_le r1 {r2, c0, c1, c2}
    have hc4 : ({r2, c0, c1, c2} : Finset (Fin 5)).card = 4 := by omega
    have hr1_n : r1 ∉ ({r2, c0, c1, c2} : Finset (Fin 5)) := hnot r1 _ (by omega)
    have hle3 : ({c0, c1, c2} : Finset (Fin 5)).card ≤ 3 :=
      (card_insert_le _ _).trans (by have := card_le_two (a := c1) (b := c2); omega)
    have h2 := card_insert_le r2 {c0, c1, c2}
    have hc3 : ({c0, c1, c2} : Finset (Fin 5)).card = 3 := by omega
    have hr2_n : r2 ∉ ({c0, c1, c2} : Finset (Fin 5)) := hnot r2 _ (by omega)
    have hle2 : ({c1, c2} : Finset (Fin 5)).card ≤ 2 := card_le_two
    have h3 := card_insert_le c0 {c1, c2}
    have hc2 : ({c1, c2} : Finset (Fin 5)).card = 2 := by omega
    have hc0_n : c0 ∉ ({c1, c2} : Finset (Fin 5)) := hnot c0 _ (by omega)
    have hc12 : c1 ≠ c2 := fun h => by rw [h, pair_eq_singleton, card_singleton] at hc2; omega
    simp only [mem_insert, mem_singleton, not_or] at hr1_n hr2_n hc0_n
    exact ⟨hr1_n.1, hr1_n.2.1, hr1_n.2.2.1, hr1_n.2.2.2, hr2_n.1, hr2_n.2.1, hr2_n.2.2, hc0_n.1, hc0_n.2, hc12⟩
  have hSsum : ∑ c : Fin 6, (ctx.S c).card = 39 := by
    rw [Fin.sum_univ_castSucc]
    have hsum5 : ∑ c : Fin 5, (ctx.S c.castSucc).card = 36 := by
      rw [← hpart,
          sum_insert (by simp [h5_dist.1, h5_dist.2.1, h5_dist.2.2.1, h5_dist.2.2.2.1]),
          sum_insert (by simp [h5_dist.2.2.2.2.1, h5_dist.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.1]),
          sum_insert (by simp [h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.1]),
          sum_pair h5_dist.2.2.2.2.2.2.2.2.2,
          hSr1, hSr2, hSc0, hSc1, hSc2]
      rfl
    change (∑ c : Fin 5, (ctx.S c.castSucc).card) + (ctx.S 5).card = 39
    omega
  have ⟨hSeq, _⟩ := ctx.S_eq_biUnion_color_class hSsum
  let L3 := ctx.L.filter fun b => 3 ≤ b.card
  let C5 : Finset ↑L3 := L3.attach.filter fun A => ctx.c3 A = 5
  have hpw5 : (C5 : Set ↑L3).PairwiseDisjoint fun A => A.1 := fun A hA B hB hne => by
    dsimp only [Function.onFun]; rw [disjoint_iff_inter_eq_empty]; by_contra hne'
    have hc := ctx.hc3 A B hne (nonempty_iff_ne_empty.mpr hne')
    rw [(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2] at hc; exact hc rfl
  have hC5_1 : C5.card = 1 := by
    have h1 := congrArg Finset.card (hSeq 5)
    change (ctx.S 5).card = (C5.biUnion fun A => A.1).card at h1
    rw [hS5, card_biUnion hpw5] at h1
    have h2 : ∑ A ∈ C5, A.1.card = 3 * C5.card := by
      calc ∑ A ∈ C5, A.1.card = ∑ _A ∈ C5, 3 := sum_congr rfl fun A _ => ctx.hcard3 A.1 A.2
        _ = 3 * C5.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨A5, hA5eq⟩ := card_eq_one.mp hC5_1
  have hA5_in : A5 ∈ C5 := hA5eq.symm ▸ mem_singleton_self _
  have hS5eq : ctx.S 5 = A5.1 := by
    have h1 : ctx.S 5 = C5.biUnion fun A => A.1 := hSeq 5
    rw [h1, hA5eq, singleton_biUnion]
  have hv0_not : ctx.v0 ∉ A5.1 := fun hv0 => by
    have hA5_star : A5.1 ∈ (ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b :=
      mem_filter.mpr ⟨A5.2, hv0⟩
    rw [ctx.hStar_eq] at hA5_star
    obtain ⟨c, _, hc⟩ := mem_image.mp hA5_star
    have hsub : (⟨ctx.sOf c, ctx.hsOf_mem c⟩ : ↑L3) = A5 := Subtype.ext hc
    have hcol := congrArg ctx.c3 hsub
    rw [ctx.hsOf_c3 c, (mem_filter.mp hA5_in).2] at hcol
    exact Fin.castSucc_ne_last c hcol
  have hW5_10 : (ctx.W 5).card = 10 := by
    change (univ \ ctx.S 5).card = 10
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS5]
  exact ⟨hSsum, ⟨A5.1, A5.2, hS5eq, hv0_not, ctx.hcard3 A5.1 A5.2⟩, hW5_10, mem_sdiff.mpr ⟨mem_univ _, hS5eq ▸ hv0_not⟩⟩

set_option maxHeartbeats 800000 in
/-- Big-color phase for Type 3: produces matchings `M_r1 ⊆ K r1`, `M_r2 ⊆ K r2 \ M_r1`
    covering all `(D0 ∪ D1_vs)` vertices in `W r1` and `W r2`, and establishing the 4 regimes for
    `(T5_unhit, D1o_unhit, B_all)`. -/
lemma run_big_pair_T3 (ctx : Star5K6Ctx)
    (r1 r2 c0 c1 c2 : Fin 5)
    (hpart : ({r1, r2, c0, c1, c2} : Finset (Fin 5)) = univ)
    (hSr1 : (ctx.S r1.castSucc).card = 9) (hSr2 : (ctx.S r2.castSucc).card = 9)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (hS5 : (ctx.S 5).card = 3)
    (t5 : Finset (Fin 13)) (ht5L : t5 ∈ ctx.L3) (hS5_eq : ctx.S 5 = t5) (hv0_t5 : ctx.v0 ∉ t5) (ht5_3 : t5.card = 3) :
    let tight2 := ctx.Out ∩ ctx.Act
    ∃ (Mr1 Mr2 : Finset (Finset (Fin 13))),
      Mr1 ⊆ ctx.K r1.castSucc ∧
      (∀ e1 ∈ Mr1, ∀ e2 ∈ Mr1, e1 ≠ e2 → Disjoint e1 e2) ∧
      Mr2 ⊆ ctx.K r2.castSucc \ Mr1 ∧
      (∀ e1 ∈ Mr2, ∀ e2 ∈ Mr2, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ v ∈ ctx.Act ∩ ctx.W r1.castSucc, ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) → v ∈ Mr1.biUnion id) ∧
      (∀ v ∈ ctx.Act ∩ ctx.W r2.castSucc, ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) → v ∈ Mr2.biUnion id) ∧
      let Used0 := Mr1 ∪ Mr2
      let T5u := (t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
        v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
      let D1ou := (ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
        v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
      let Ball := (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
        v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
      Ball.card + D1ou.card ≤ 3 ∧
      ((T5u = ∅ ∧ D1ou = ∅ ∧ Ball.card ≤ 3) ∨
       (T5u = ∅ ∧ D1ou.card = 1 ∧ Ball.card ≤ 1) ∨
       (T5u = ∅ ∧ D1ou.card = 2 ∧ Ball = ∅ ∧ ∃ ck ∈ ({c0, c1, c2} : Finset (Fin 5)), ∀ v ∈ D1ou, v ∈ ctx.S ck.castSucc) ∨
       (T5u.card = 1 ∧ D1ou = ∅ ∧ Ball.card ≤ 1 ∧ t5 ⊆ ctx.W r1.castSucc ∧ t5 ⊆ ctx.W r2.castSucc ∧
         (2 ≤ ((t5 ∩ ctx.Act).filter fun v => ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)).card → Ball = ∅))) := by
  intro tight2
  have hWr1_4 : (ctx.W r1.castSucc).card = 4 := by
    change (univ \ ctx.S r1.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr1]
  have hWr2_4 : (ctx.W r2.castSucc).card = 4 := by
    change (univ \ ctx.S r2.castSucc).card = 4
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSr2]
  have hE2K : ∀ c : Fin 6, ∀ e ∈ ctx.K c, e.card = 2 := fun c e he => (mem_filter.mp (mem_filter.mp he).1).2
  have hEW_K : ∀ c : Fin 6, ∀ e ∈ ctx.K c, e ⊆ ctx.W c := fun c e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hxS => disjoint_left.mp (mem_filter.mp he).2 hxe hxS⟩
  -- Helper: given a pair (ra, rb) with {ra, rb} = {r1, r2} and |t5 ∩ W ra| ≤ 2, run max-weight Ma on K ra
  -- then Mb on K rb \ Ma (covering X_b), achieving T5u = ∅ and the exact D1ou / Ball regimes!
  have hcase_le2 : ∀ (ra rb : Fin 5), (ra = r1 ∧ rb = r2 ∨ ra = r2 ∧ rb = r1) →
      (t5 ∩ ctx.W ra.castSucc).card ≤ 2 →
      ∃ (Ma Mb : Finset (Finset (Fin 13))),
        Ma ⊆ ctx.K ra.castSucc ∧ (∀ e1 ∈ Ma, ∀ e2 ∈ Ma, e1 ≠ e2 → Disjoint e1 e2) ∧
        Mb ⊆ ctx.K rb.castSucc \ Ma ∧ (∀ e1 ∈ Mb, ∀ e2 ∈ Mb, e1 ≠ e2 → Disjoint e1 e2) ∧
        (∀ v ∈ ctx.Act ∩ ctx.W ra.castSucc, ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) → v ∈ Ma.biUnion id) ∧
        (∀ v ∈ ctx.Act ∩ ctx.W rb.castSucc, ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) → v ∈ Mb.biUnion id) ∧
        let Used0 := Ma ∪ Mb
        let T5u := (t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
          v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
        let D1ou := (ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
          v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
        let Ball := (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
          v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
        T5u = ∅ ∧ Ball.card + D1ou.card ≤ 3 ∧
        ((D1ou = ∅ ∧ Ball.card ≤ 3) ∨
         (D1ou.card = 1 ∧ Ball.card ≤ 1) ∨
         (D1ou.card = 2 ∧ Ball = ∅ ∧ ∃ ck ∈ ({c0, c1, c2} : Finset (Fin 5)), ∀ v ∈ D1ou, v ∈ ctx.S ck.castSucc)) := by
    intro ra rb hrarb ht5a_le2
    have hSra : (ctx.S ra.castSucc).card = 9 := by rcases hrarb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSr1; exact hSr2
    have hSrb : (ctx.S rb.castSucc).card = 9 := by rcases hrarb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hSr2; exact hSr1
    have hWra_4 : (ctx.W ra.castSucc).card = 4 := by
      change (univ \ ctx.S ra.castSucc).card = 4
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSra]
    let Xa := (ctx.Act ∩ ctx.W ra.castSucc).filter fun v =>
      ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar) ∨
      (v ∈ t5 ∧ (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)))
    let D1oa := (ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧ v ∈ ctx.W ra.castSucc
    let wta : Fin 13 → ℕ := fun v =>
      if v ∈ Xa then 100000
      else if v ∈ D1oa then 1000
      else if v ∈ ctx.W ra.castSucc then 1
      else 0
    obtain ⟨Ma, hMaK, hMam, hMamax⟩ := exists_max_weight_matching (ctx.K ra.castSucc) wta
    -- Cover Xa via big_color_cover_empty_with_triple!
    have hXa_cov : Xa ⊆ Ma.biUnion id := by
      have hXaW : Xa ⊆ ctx.W ra.castSucc := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2
      have hXa_tri : ∀ x ∈ Xa, ∀ t ∈ ctx.L3, x ∈ t → t = t5 ∨ ctx.v0 ∈ t := fun x hx t htL hxt => by
        rcases (mem_filter.mp hx).2 with h0 | h1v | ⟨hxt5, h12⟩
        · exact Or.inr (ctx.only_star_triples_of_D0_D1vs x (Or.inl h0) t htL hxt)
        · exact Or.inr (ctx.only_star_triples_of_D0_D1vs x (Or.inr h1v) t htL hxt)
        · exact ctx.only_tA_or_star_of_D1_D2vs ht5L hv0_t5 x hxt5 h12 t htL hxt
      obtain ⟨M0, hM0K, hM0m, hM0X⟩ := ctx.big_color_cover_empty_with_triple ra hSra t5 ht5a_le2 Xa hXaW hXa_tri
      have hM0_lb : 100000 * Xa.card ≤ ∑ x ∈ M0.biUnion id, wta x := by
        have h1 : ∑ x ∈ Xa, wta x ≤ ∑ x ∈ M0.biUnion id, wta x := sum_le_sum_of_subset hM0X
        have h2 : ∑ x ∈ Xa, wta x = 100000 * Xa.card := by
          calc ∑ x ∈ Xa, wta x = ∑ _x ∈ Xa, 100000 := sum_congr rfl fun x hx => if_pos hx
            _ = 100000 * Xa.card := by rw [sum_const, smul_eq_mul, mul_comm]
        omega
      have hMa_lb := hM0_lb.trans (hMamax M0 hM0K hM0m)
      by_contra hnc
      have hmiss : (Xa ∩ Ma.biUnion id).card + 1 ≤ Xa.card := by
        have hpos : 0 < (Xa \ Ma.biUnion id).card := by
          rw [card_pos]; by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem; exact hnc hem
        have hsp := card_sdiff_add_card_inter Xa (Ma.biUnion id); omega
      have hVM_sub : Ma.biUnion id ⊆ ctx.W ra.castSucc := fun x hx => by
        obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx; exact hEW_K ra.castSucc e (hMaK heM) hxe
      have hMa_ub : ∑ x ∈ Ma.biUnion id, wta x ≤ 100000 * (Xa ∩ Ma.biUnion id).card + 1000 * 4 := by
        have hsp : ∑ x ∈ Ma.biUnion id, wta x = ∑ x ∈ Xa ∩ Ma.biUnion id, wta x + ∑ x ∈ Ma.biUnion id \ Xa, wta x := by
          rw [inter_comm, ← sum_union (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2)]
          congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have h1 : ∑ x ∈ Xa ∩ Ma.biUnion id, wta x = 100000 * (Xa ∩ Ma.biUnion id).card := by
          calc ∑ x ∈ Xa ∩ Ma.biUnion id, wta x = ∑ _x ∈ Xa ∩ Ma.biUnion id, 100000 :=
                sum_congr rfl fun x hx => if_pos (mem_inter.mp hx).1
            _ = 100000 * (Xa ∩ Ma.biUnion id).card := by rw [sum_const, smul_eq_mul, mul_comm]
        have h2 : ∑ x ∈ Ma.biUnion id \ Xa, wta x ≤ 1000 * 4 := by
          calc ∑ x ∈ Ma.biUnion id \ Xa, wta x ≤ ∑ _x ∈ Ma.biUnion id \ Xa, 1000 := sum_le_sum fun x hx => by
                dsimp only [wta]; rw [if_neg (mem_sdiff.mp hx).2]; split_ifs <;> omega
            _ = 1000 * (Ma.biUnion id \ Xa).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ 1000 * 4 := Nat.mul_le_mul_left _ ((card_le_card (sdiff_subset.trans hVM_sub)).trans (le_of_eq hWra_4))
        omega
      omega
    -- Cover Xb on K rb \ Ma via big_color_cover_single_matching!
    let Xb := (ctx.Act ∩ ctx.W rb.castSucc).filter fun v => ctx.d3 v = 0 ∨ (ctx.d3 v = 1 ∧ v ∈ ctx.Vstar)
    have hXbW : Xb ⊆ ctx.W rb.castSucc := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2
    have hXb_star : ∀ x ∈ Xb, ∀ t ∈ ctx.L3, x ∈ t → ctx.v0 ∈ t := fun x hx =>
      ctx.only_star_triples_of_D0_D1vs x (mem_filter.mp hx).2
    obtain ⟨Mb, hMbK, hMbm, hMbX⟩ := ctx.big_color_cover_single_matching rb hSrb Ma
      (fun e he => hE2K ra.castSucc e (hMaK he)) hMam Xb hXbW hXb_star
    refine ⟨Ma, Mb, hMaK, hMam, hMbK, hMbm, ?_, ?_, ?_⟩
    · intro v hv h01; exact hXa_cov (mem_filter.mpr ⟨hv, by rcases h01 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)⟩)
    · intro v hv h01; exact hMbX (mem_filter.mpr ⟨hv, h01⟩)
    · dsimp only
      let Used0 := Ma ∪ Mb
      let T5u := (t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
        v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
      let D1ou := (ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
        v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
      let Ball := (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
        v ∈ ctx.W ra.castSucc ∧ v ∈ ctx.W rb.castSucc ∧ v ∉ Used0.biUnion id
      change T5u = ∅ ∧ Ball.card + D1ou.card ≤ 3 ∧
        ((D1ou = ∅ ∧ Ball.card ≤ 3) ∨
         (D1ou.card = 1 ∧ Ball.card ≤ 1) ∨
         (D1ou.card = 2 ∧ Ball = ∅ ∧ ∃ ck ∈ ({c0, c1, c2} : Finset (Fin 5)), ∀ v ∈ D1ou, v ∈ ctx.S ck.castSucc))
      have hT5u_em : T5u = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
        have hvt5 := (mem_inter.mp (mem_filter.mp hv).1).1
        have hvA := (mem_inter.mp (mem_filter.mp hv).1).2
        have h12 := (mem_filter.mp hv).2.1
        have hvWra := (mem_filter.mp hv).2.2.1
        have hvnU := (mem_filter.mp hv).2.2.2.2
        have hvMa : v ∈ Ma.biUnion id := hXa_cov (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvWra⟩, Or.inr (Or.inr ⟨hvt5, h12⟩)⟩)
        obtain ⟨e, heMa, hve⟩ := mem_biUnion.mp hvMa
        exact hvnU (mem_biUnion.mpr ⟨e, mem_union_left _ heMa, hve⟩)
      have hD1ou_le2 : D1ou.card ≤ 2 := by
        have hsub : D1ou ⊆ ctx.Out := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2
        exact (card_le_card hsub).trans (le_of_eq ctx.out_card_eq_two)
      have hBall_sub_Wra : Ball ⊆ ctx.W ra.castSucc := fun v hv => (mem_filter.mp hv).2.2.2.1
      have hD1ou_sub_Wra : D1ou ⊆ ctx.W ra.castSucc := fun v hv => (mem_filter.mp hv).2.2.2.1
      have hdj_BD : Disjoint Ball D1ou := disjoint_left.mpr fun v hB hD => by
        have hvA := (mem_sdiff.mp (mem_filter.mp hB).1).1
        have hvnt := (mem_sdiff.mp (mem_filter.mp hB).1).2
        have hvO := (mem_inter.mp (mem_filter.mp hD).1).2
        exact hvnt (mem_inter.mpr ⟨hvO, hvA⟩)
      -- Prove cleanly that wta v ≥ 1 for any v ∈ W ra, so if any edge exists in K ra then Ma is nonempty!
      have hMa_nonempty_of_edge : (ctx.K ra.castSucc).Nonempty → Ma.Nonempty := fun ⟨e, heK⟩ => by
        by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
        have he2 := hE2K ra.castSucc e heK
        obtain ⟨x, hxe⟩ := card_pos.mp (by omega : 0 < e.card)
        have hxW := hEW_K ra.castSucc e heK hxe
        have hle := hMamax {e} (singleton_subset_iff.mpr heK)
          (fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne)
        rw [hem, biUnion_empty, sum_empty, singleton_biUnion, id_eq] at hle
        have hge : wta x ≤ ∑ y ∈ e, wta y := single_le_sum (fun _ _ => Nat.zero_le _) hxe
        have hwt_pos : 1 ≤ wta x := by dsimp only [wta]; split_ifs <;> omega
        omega
      have hMa_disj_BD : Disjoint (Ma.biUnion id) (Ball ∪ D1ou) := disjoint_left.mpr fun v hvM hvBD => by
        obtain ⟨e, heMa, hve⟩ := mem_biUnion.mp hvM
        have hvU : v ∈ Used0.biUnion id := mem_biUnion.mpr ⟨e, mem_union_left _ heMa, hve⟩
        rcases mem_union.mp hvBD with hB | hD
        · exact (mem_filter.mp hB).2.2.2.2.2 hvU
        · exact (mem_filter.mp hD).2.2.2.2.2 hvU
      have hMa_card_ge2 : Ma.Nonempty → 2 ≤ (Ma.biUnion id).card := fun ⟨e, heMa⟩ => by
        have hsub : e ⊆ Ma.biUnion id := fun x hx => mem_biUnion.mpr ⟨e, heMa, hx⟩
        exact (le_of_eq (hE2K ra.castSucc e (hMaK heMa)).symm).trans (card_le_card hsub)
      have hBD_le2_of_Ma : Ma.Nonempty → Ball.card + D1ou.card ≤ 2 := fun hne => by
        have hsub : Ma.biUnion id ∪ (Ball ∪ D1ou) ⊆ ctx.W ra.castSucc :=
          union_subset (fun x hx => by obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx; exact hEW_K ra.castSucc e (hMaK he) hxe)
            (union_subset hBall_sub_Wra hD1ou_sub_Wra)
        have hc := (card_le_card hsub).trans (le_of_eq hWra_4)
        rw [card_union_of_disjoint hMa_disj_BD, card_union_of_disjoint hdj_BD] at hc
        have := hMa_card_ge2 hne; omega
      have hBall_le3 : Ball.card ≤ 3 := by
        by_contra hgt
        have h4 : Ball.card = 4 := by have := (card_le_card hBall_sub_Wra).trans (le_of_eq hWra_4); omega
        have hBeq : Ball = ctx.W ra.castSucc := eq_of_subset_of_card_le hBall_sub_Wra (by rw [hWra_4, h4])
        have hBA : Ball ⊆ ctx.Act := fun v hv => (mem_sdiff.mp (mem_filter.mp hv).1).1
        obtain ⟨x, hx, y, hy, hxy, heL2⟩ := ctx.no_4_indep_in_Act Ball hBA h4
        have heK : ({x, y} : Finset (Fin 13)) ∈ ctx.K ra.castSucc := mem_filter.mpr ⟨heL2,
          disjoint_left.mpr fun z hzx hzS => by
            rcases mem_insert.mp hzx with rfl | hzy
            · exact (mem_sdiff.mp (hBeq ▸ hx)).2 hzS
            · exact (mem_sdiff.mp (hBeq ▸ hy)).2 (mem_singleton.mp hzy ▸ hzS)⟩
        have hle2 := hBD_le2_of_Ma (hMa_nonempty_of_edge ⟨{x, y}, heK⟩)
        omega
      -- Dispatch on D1ou.card ∈ {0, 1, 2}!
      interval_cases hDc : D1ou.card
      · exact ⟨hT5u_em, by omega, Or.inl ⟨card_eq_zero.mp hDc, hBall_le3⟩⟩
      · have hDne : D1ou.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hvD⟩ := hDne
        have hdeg := ctx.deg_K_ge_W_sub ra.castSucc v (hD1ou_sub_Wra hvD)
        rw [hWra_4, (mem_filter.mp hvD).2.1] at hdeg
        obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < ((ctx.K ra.castSucc).filter fun e => v ∈ e).card)
        have hle2 := hBD_le2_of_Ma (hMa_nonempty_of_edge ⟨e, (mem_filter.mp he).1⟩)
        exact ⟨hT5u_em, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
      · obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < D1ou.card)
        have hdeg := ctx.deg_K_ge_W_sub ra.castSucc v1 (hD1ou_sub_Wra hv1)
        rw [hWra_4, (mem_filter.mp hv1).2.1] at hdeg
        obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < ((ctx.K ra.castSucc).filter fun e => v1 ∈ e).card)
        have hMane : Ma.Nonempty := hMa_nonempty_of_edge ⟨e, (mem_filter.mp he).1⟩
        have hle2 := hBD_le2_of_Ma hMane
        have hBall0 : Ball = ∅ := card_eq_zero.mp (by omega)
        -- Show {v1, v2} ∉ K ra (else adding {v1, v2} to Ma increases weight since Ma is disjoint from D1ou!)
        have hno12 : ({v1, v2} : Finset (Fin 13)) ∉ ctx.K ra.castSucc := fun he12 => by
          have hdisj_e : ∀ e' ∈ Ma, Disjoint e' {v1, v2} := fun e' he' => disjoint_left.mpr fun z hze' hz => by
            have hzM : z ∈ Ma.biUnion id := mem_biUnion.mpr ⟨e', he', hze'⟩
            rcases mem_insert.mp hz with rfl | h2
            · exact disjoint_left.mp hMa_disj_BD hzM (mem_union_right _ hv1)
            · exact disjoint_left.mp hMa_disj_BD hzM (mem_union_right _ (mem_singleton.mp h2 ▸ hv2))
          have hM'm : ∀ e1 ∈ insert ({v1, v2} : Finset (Fin 13)) Ma, ∀ e2 ∈ insert ({v1, v2} : Finset (Fin 13)) Ma,
              e1 ≠ e2 → Disjoint e1 e2 := by
            intro e1 h1 e2 h2 hne
            rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
            · exact absurd rfl hne
            · exact (hdisj_e e2 h2').symm
            · exact hdisj_e e1 h1'
            · exact hMam e1 h1' e2 h2' hne
          have hle := hMamax (insert {v1, v2} Ma) (insert_subset he12 hMaK) hM'm
          have hv1_notM : v1 ∉ Ma.biUnion id := fun h => disjoint_left.mp hMa_disj_BD h (mem_union_right _ hv1)
          have hv2_notM : v2 ∉ Ma.biUnion id := fun h => disjoint_left.mp hMa_disj_BD h (mem_union_right _ hv2)
          have hbi : (insert ({v1, v2} : Finset (Fin 13)) Ma).biUnion id = insert v1 (insert v2 (Ma.biUnion id)) := by
            rw [biUnion_insert, id_eq]; ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
          rw [hbi, sum_insert (fun h => by rcases mem_insert.mp h with rfl | h'; exact hv12 rfl; exact hv1_notM h'),
              sum_insert hv2_notM] at hle
          have hwt1 : 1 ≤ wta v1 := by
            have hv1W := hD1ou_sub_Wra hv1; dsimp only [wta]; split_ifs <;> omega
          omega
        -- Hence v1 and v2 lie in the SAME triple t ∈ L3 (their unique triple!), whose color ck ∈ {c0, c1, c2}!
        obtain ⟨b, hbL, hv1b, hv2b⟩ := ctx.hcov v1 v2 hv12
        have hb3 : 3 ≤ b.card := by
          by_contra hlt
          have hb2 : b.card = 2 := by have := ctx.hsize b hbL; omega
          have hbeq : b = {v1, v2} := (eq_of_subset_of_card_le (insert_subset hv1b (singleton_subset_iff.mpr hv2b))
            (by rw [hb2, card_pair hv12])).symm
          exact hno12 (mem_filter.mpr ⟨mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hv12⟩,
            disjoint_left.mpr fun z hzx hzS => by
              rcases mem_insert.mp hzx with rfl | h2
              · exact (mem_sdiff.mp (hD1ou_sub_Wra hv1)).2 hzS
              · exact (mem_sdiff.mp (hD1ou_sub_Wra hv2)).2 (mem_singleton.mp h2 ▸ hzS)⟩)
        let bA : ↑(ctx.L.filter fun t => 3 ≤ t.card) := ⟨b, mem_filter.mpr ⟨hbL, hb3⟩⟩
        have hb_col_ne5 : ctx.c3 bA ≠ 5 := fun h5 => by
          have hv1S5 : v1 ∈ ctx.S 5 := h5 ▸ ctx.hS_cov bA hv1b
          exact (mem_filter.mp hv1).2.2.1 (hS5_eq ▸ hv1S5)
        let ck : Fin 5 := (ctx.c3 bA).castPred hb_col_ne5
        have hck_eq : ck.castSucc = ctx.c3 bA := Fin.castSucc_castPred _ _
        have hck_not_r : ck ≠ ra ∧ ck ≠ rb := by
          constructor
          · intro h; exact (mem_sdiff.mp (hD1ou_sub_Wra hv1)).2 (by rw [← h, hck_eq]; exact ctx.hS_cov bA hv1b)
          · intro h; exact (mem_sdiff.mp (mem_filter.mp hv1).2.2.2.2.1).2 (by rw [← h, hck_eq]; exact ctx.hS_cov bA hv1b)
        have hck_in : ck ∈ ({c0, c1, c2} : Finset (Fin 5)) := by
          have hmem : ck ∈ ({r1, r2, c0, c1, c2} : Finset (Fin 5)) := hpart.symm ▸ mem_univ ck
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h | h | h
          · exfalso; rcases hrarb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hck_not_r.1 h; exact hck_not_r.2 h
          · exfalso; rcases hrarb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hck_not_r.2 h; exact hck_not_r.1 h
          · exact h ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (h ▸ mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (h ▸ mem_singleton_self _))
        have hD_eq : D1ou = {v1, v2} := (eq_of_subset_of_card_le (insert_subset hv1 (singleton_subset_iff.mpr hv2))
          (by rw [card_pair hv12, hDc])).symm
        refine ⟨hT5u_em, by omega, Or.inr (Or.inr ⟨rfl, hBall0, ck, hck_in, fun v hv => ?_⟩)⟩
        rw [hD_eq] at hv; rw [hck_eq]
        rcases mem_insert.mp hv with rfl | h2
        · exact ctx.hS_cov bA hv1b
        · exact ctx.hS_cov bA (mem_singleton.mp h2 ▸ hv2b)
  -- Dispatch on (t5 ∩ W r1).card ≤ 2, (t5 ∩ W r2).card ≤ 2, or BOTH = 3!
  by_cases h1le : (t5 ∩ ctx.W r1.castSucc).card ≤ 2
  · obtain ⟨Mr1, Mr2, hMr1K, hMr1m, hMr2K, hMr2m, hc1, hc2, hT5, hBD, hreg⟩ :=
      hcase_le2 r1 r2 (Or.inl ⟨rfl, rfl⟩) h1le
    refine ⟨Mr1, Mr2, hMr1K, hMr1m, hMr2K, hMr2m, hc1, hc2, hBD, ?_⟩
    rcases hreg with ⟨hD, hB⟩ | ⟨hD, hB⟩ | ⟨hD, hB, ck, hck, hckS⟩
    · exact Or.inl ⟨hT5, hD, hB⟩
    · exact Or.inr (Or.inl ⟨hT5, hD, hB⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hT5, hD, hB, ck, hck, hckS⟩))
  · by_cases h2le : (t5 ∩ ctx.W r2.castSucc).card ≤ 2
    · obtain ⟨Mr2, Mr1, hMr2K, hMr2m, hMr1K, hMr1m, hc2, hc1, hT5, hBD, hreg⟩ :=
        hcase_le2 r2 r1 (Or.inr ⟨rfl, rfl⟩) h2le
      -- Swap (Mr2, Mr1) into (Mr1, Mr2): Mr1 ⊆ K r1 \ Mr2 ⇒ Mr1 ⊆ K r1 and Mr2 ⊆ K r2 \ Mr1!
      have hMr1K' : Mr1 ⊆ ctx.K r1.castSucc := hMr1K.trans sdiff_subset
      have hMr2K' : Mr2 ⊆ ctx.K r2.castSucc \ Mr1 := fun e he =>
        mem_sdiff.mpr ⟨hMr2K he, fun h1 => (mem_sdiff.mp (hMr1K h1)).2 he⟩
      have hUeq : Mr1 ∪ Mr2 = Mr2 ∪ Mr1 := union_comm _ _
      refine ⟨Mr1, Mr2, hMr1K', hMr1m, hMr2K', hMr2m, hc1, hc2, ?_, ?_⟩
      · have hB_eq : ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
            v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ (Mr1 ∪ Mr2).biUnion id) =
            ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
            v ∈ ctx.W r2.castSucc ∧ v ∈ ctx.W r1.castSucc ∧ v ∉ (Mr2 ∪ Mr1).biUnion id) := by
          ext v; simp only [mem_filter, hUeq]; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩⟩
        have hD_eq : ((ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
            v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ (Mr1 ∪ Mr2).biUnion id) =
            ((ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
            v ∈ ctx.W r2.castSucc ∧ v ∈ ctx.W r1.castSucc ∧ v ∉ (Mr2 ∪ Mr1).biUnion id) := by
          ext v; simp only [mem_filter, hUeq]; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩⟩
        rw [hB_eq, hD_eq]; exact hBD
      · have hT_eq : ((t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
            v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ (Mr1 ∪ Mr2).biUnion id) =
            ((t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
            v ∈ ctx.W r2.castSucc ∧ v ∈ ctx.W r1.castSucc ∧ v ∉ (Mr2 ∪ Mr1).biUnion id) := by
          ext v; simp only [mem_filter, hUeq]; exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h4, h3, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h4, h3, h5⟩⟩
        have hB_eq : ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
            v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ (Mr1 ∪ Mr2).biUnion id) =
            ((ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
            v ∈ ctx.W r2.castSucc ∧ v ∈ ctx.W r1.castSucc ∧ v ∉ (Mr2 ∪ Mr1).biUnion id) := by
          ext v; simp only [mem_filter, hUeq]; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩⟩
        have hD_eq : ((ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
            v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ (Mr1 ∪ Mr2).biUnion id) =
            ((ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
            v ∈ ctx.W r2.castSucc ∧ v ∈ ctx.W r1.castSucc ∧ v ∉ (Mr2 ∪ Mr1).biUnion id) := by
          ext v; simp only [mem_filter, hUeq]; exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h5, h4, h6⟩⟩
        rw [hT_eq, hB_eq, hD_eq]
        rcases hreg with ⟨hD, hB⟩ | ⟨hD, hB⟩ | ⟨hD, hB, ck, hck, hckS⟩
        · exact Or.inl ⟨hT5, hD, hB⟩
        · exact Or.inr (Or.inl ⟨hT5, hD, hB⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hT5, hD, hB, ck, hck, hckS⟩))
    · -- BOTH (t5 ∩ W r1).card = 3 and (t5 ∩ W r2).card = 3, i.e., t5 ⊆ W r1 ∩ W r2!
      have ht5_sub1 : t5 ⊆ ctx.W r1.castSucc := by
        have h3 : (t5 ∩ ctx.W r1.castSucc).card = 3 := by
          have := (card_le_card (inter_subset_left (s₁ := t5) (s₂ := ctx.W r1.castSucc))).trans (le_of_eq ht5_3); omega
        have heq : t5 ∩ ctx.W r1.castSucc = t5 := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact heq ▸ inter_subset_right
      have ht5_sub2 : t5 ⊆ ctx.W r2.castSucc := by
        have h3 : (t5 ∩ ctx.W r2.castSucc).card = 3 := by
          have := (card_le_card (inter_subset_left (s₁ := t5) (s₂ := ctx.W r2.castSucc))).trans (le_of_eq ht5_3); omega
        have heq : t5 ∩ ctx.W r2.castSucc = t5 := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact heq ▸ inter_subset_right
      have hsd1 : (ctx.W r1.castSucc \ t5).card = 1 := by rw [card_sdiff_of_subset ht5_sub1, hWr1_4, ht5_3]
      have hsd2 : (ctx.W r2.castSucc \ t5).card = 1 := by rw [card_sdiff_of_subset ht5_sub2, hWr2_4, ht5_3]
      obtain ⟨d1, hd1_eq⟩ := card_eq_one.mp hsd1
      obtain ⟨d2, hd2_eq⟩ := card_eq_one.mp hsd2
      have hd1_in : d1 ∈ ctx.W r1.castSucc \ t5 := hd1_eq.symm ▸ mem_singleton_self _
      have hd2_in : d2 ∈ ctx.W r2.castSucc \ t5 := hd2_eq.symm ▸ mem_singleton_self _
      have hd1W : d1 ∈ ctx.W r1.castSucc := (mem_sdiff.mp hd1_in).1
      have hd1nt5 : d1 ∉ t5 := (mem_sdiff.mp hd1_in).2
      have hd2W : d2 ∈ ctx.W r2.castSucc := (mem_sdiff.mp hd2_in).1
      have hd2nt5 : d2 ∉ t5 := (mem_sdiff.mp hd2_in).2
      have hW1_eq : ctx.W r1.castSucc = insert d1 t5 := by
        ext x; simp only [mem_insert]
        constructor
        · intro hx; by_cases hxt : x ∈ t5; exact Or.inr hxt
          exact Or.inl (mem_singleton.mp (hd1_eq ▸ mem_sdiff.mpr ⟨hx, hxt⟩))
        · rintro (rfl | hxt); exact hd1W; exact ht5_sub1 hxt
      have hW2_eq : ctx.W r2.castSucc = insert d2 t5 := by
        ext x; simp only [mem_insert]
        constructor
        · intro hx; by_cases hxt : x ∈ t5; exact Or.inr hxt
          exact Or.inl (mem_singleton.mp (hd2_eq ▸ mem_sdiff.mpr ⟨hx, hxt⟩))
        · rintro (rfl | hxt); exact hd2W; exact ht5_sub2 hxt
      -- Define T5_all = t5 ∩ Act ∩ (D1_out ∪ D2_vs). Any vertex d ∉ t5 in W r has ≤ 1 non-neighbor in T5_all (its star partner)!
      let T5all := (t5 ∩ ctx.Act).filter fun v => ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)
      have hT5_nb : ∀ (r : Fin 5) (d : Fin 13), d ∈ ctx.W r.castSucc → d ∉ t5 → t5 ⊆ ctx.W r.castSucc →
          (T5all.filter fun a => ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc).card ≤ 1 := by
        intro r d hdW hdnt5 ht5Wr
        have hdv0 : d ≠ ctx.v0 := fun h => (mem_sdiff.mp hdW).2 (by
          have := ctx.hS_cov ⟨ctx.sOf r, ctx.hsOf_mem r⟩ (ctx.hsOf_v0 r); rw [ctx.hsOf_c3 r] at this; exact h ▸ this)
        -- If a ∈ T5all has {d, a} ∉ K r, then a shares a star triple sOf c with d!
        have hstar_a : ∀ a ∈ T5all, ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc →
            ∃ c : Fin 5, d ∈ ctx.sOf c ∧ a ∈ ctx.sOf c := by
          intro a ha hnoK
          have hat5 := (mem_inter.mp (mem_filter.mp ha).1).1
          have hda : d ≠ a := fun h => hdnt5 (h ▸ hat5)
          obtain ⟨e, heL, hde, hae⟩ := ctx.hcov d a hda
          have he3 : 3 ≤ e.card := by
            by_contra hlt
            have he2 : e.card = 2 := by have := ctx.hsize e heL; omega
            have heq : e = {d, a} := (eq_of_subset_of_card_le (insert_subset hde (singleton_subset_iff.mpr hae))
              (by rw [he2, card_pair hda])).symm
            exact hnoK (mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hda⟩,
              disjoint_left.mpr fun z hzx hzS => by
                rcases mem_insert.mp hzx with rfl | hza
                · exact (mem_sdiff.mp hdW).2 hzS
                · exact (mem_sdiff.mp (ht5Wr hat5)).2 (mem_singleton.mp hza ▸ hzS)⟩)
          rcases ctx.only_tA_or_star_of_D1_D2vs ht5L hv0_t5 a hat5 (mem_filter.mp ha).2 e (mem_filter.mpr ⟨heL, he3⟩) hae with rfl | hv0e
          · exact absurd hde hdnt5
          · have he_in : e ∈ (ctx.L.filter fun b => 3 ≤ b.card).filter fun b => ctx.v0 ∈ b :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he3⟩, hv0e⟩
            rw [ctx.hStar_eq] at he_in
            obtain ⟨c, _, rfl⟩ := mem_image.mp he_in
            exact ⟨c, hde, hae⟩
        by_contra hgt
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < (T5all.filter fun a => ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc).card)
        obtain ⟨c1, hdc1, ha1c1⟩ := hstar_a a1 (mem_filter.mp ha1).1 (mem_filter.mp ha1).2
        obtain ⟨c2, hdc2, ha2c2⟩ := hstar_a a2 (mem_filter.mp ha2).1 (mem_filter.mp ha2).2
        have hc12 : c1 = c2 := by
          by_contra hne
          have hsub : ({ctx.v0, d} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ ctx.sOf c2 :=
            insert_subset (mem_inter.mpr ⟨ctx.hsOf_v0 c1, ctx.hsOf_v0 c2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hdc1, hdc2⟩))
          have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) _ (ctx.hsOf_mem c2) (fun h => hne (ctx.hsOf_inj h)))
          rw [card_pair hdv0.symm] at this; omega
        subst hc12
        have ha1t5 := (mem_inter.mp (mem_filter.mp (mem_filter.mp ha1).1).1).1
        have ha2t5 := (mem_inter.mp (mem_filter.mp (mem_filter.mp ha2).1).1).1
        have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ ctx.sOf c1 ∩ t5 :=
          insert_subset (mem_inter.mpr ⟨ha1c1, ha1t5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2c2, ha2t5⟩))
        have hne_st : ctx.sOf c1 ≠ t5 := fun h => hv0_t5 (h ▸ ctx.hsOf_v0 c1)
        have := (card_le_card hsub).trans (ctx.hlin3 _ (ctx.hsOf_mem c1) t5 ht5L hne_st)
        rw [card_pair ha12] at this; omega
      -- Also for d ∈ W r \ t5 with d3 d ≤ 1, d has ≥ 2 neighbors in t5 inside K r!
      have hd_deg_le1 : ∀ (r : Fin 5) (d : Fin 13), d ∈ ctx.W r.castSucc → d ∉ t5 → t5 ⊆ ctx.W r.castSucc →
          (ctx.S r.castSucc).card = 9 → ctx.d3 d ≤ 1 →
          2 ≤ (t5.filter fun a => ({d, a} : Finset (Fin 13)) ∈ ctx.K r.castSucc).card := by
        intro r d hdW hdnt5 ht5Wr _ hdd1
        have hbad_le1 : (t5.filter fun a => ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc).card ≤ 1 := by
          by_contra hgt
          obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < (t5.filter fun a => ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc).card)
          have htri : ∀ a ∈ t5, ({d, a} : Finset (Fin 13)) ∉ ctx.K r.castSucc → ∃ t ∈ ctx.L3, d ∈ t ∧ a ∈ t := by
            intro a hat5 hnoK
            have hda : d ≠ a := fun h => hdnt5 (h ▸ hat5)
            obtain ⟨e, heL, hde, hae⟩ := ctx.hcov d a hda
            have he3 : 3 ≤ e.card := by
              by_contra hlt
              have he2 : e.card = 2 := by have := ctx.hsize e heL; omega
              have heq : e = {d, a} := (eq_of_subset_of_card_le (insert_subset hde (singleton_subset_iff.mpr hae))
                (by rw [he2, card_pair hda])).symm
              exact hnoK (mem_filter.mpr ⟨mem_filter.mpr ⟨heq ▸ heL, card_pair hda⟩,
                disjoint_left.mpr fun z hzx hzS => by
                  rcases mem_insert.mp hzx with rfl | hza
                  · exact (mem_sdiff.mp hdW).2 hzS
                  · exact (mem_sdiff.mp (ht5Wr hat5)).2 (mem_singleton.mp hza ▸ hzS)⟩)
            exact ⟨e, mem_filter.mpr ⟨heL, he3⟩, hde, hae⟩
          obtain ⟨t1, ht1L, hdt1, ha1t1⟩ := htri a1 (mem_filter.mp ha1).1 (mem_filter.mp ha1).2
          obtain ⟨t2, ht2L, hdt2, ha2t2⟩ := htri a2 (mem_filter.mp ha2).1 (mem_filter.mp ha2).2
          have ht12 : t1 = t2 := card_le_one.mp hdd1 t1 (mem_filter.mpr ⟨ht1L, hdt1⟩) t2 (mem_filter.mpr ⟨ht2L, hdt2⟩)
          subst ht12
          have hne : t1 ≠ t5 := fun h => hdnt5 (h ▸ hdt1)
          have hsub : ({a1, a2} : Finset (Fin 13)) ⊆ t1 ∩ t5 :=
            insert_subset (mem_inter.mpr ⟨ha1t1, (mem_filter.mp ha1).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha2t2, (mem_filter.mp ha2).1⟩))
          have := (card_le_card hsub).trans (ctx.hlin3 t1 ht1L t5 ht5L hne)
          rw [card_pair ha12] at this; omega
        have hsp := card_filter_add_card_filter_not (s := t5) (p := fun a => ({d, a} : Finset (Fin 13)) ∈ ctx.K r.castSucc)
        omega
      -- Pick Mr1 (size ≤ 1): prefer edge {d1, a1} with a1 ∈ T5all; else any edge {d1, a1} ∈ K r1!
      have hMr1_ex : ∃ Mr1 ⊆ ctx.K r1.castSucc, (∀ e1 ∈ Mr1, ∀ e2 ∈ Mr1, e1 ≠ e2 → Disjoint e1 e2) ∧
          Mr1.card ≤ 1 ∧
          (ctx.d3 d1 ≤ 1 → d1 ∈ Mr1.biUnion id) ∧
          (2 ≤ T5all.card → (T5all ∩ Mr1.biUnion id).Nonempty) := by
        by_cases h1 : (T5all.filter fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc).Nonempty
        · obtain ⟨a1, ha1⟩ := h1
          have ha1T := (mem_filter.mp ha1).1; have heK := (mem_filter.mp ha1).2
          refine ⟨{{d1, a1}}, singleton_subset_iff.mpr heK,
            fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne,
            by rw [card_singleton], fun _ => by rw [singleton_biUnion, id_eq]; simp,
            fun _ => ⟨a1, mem_inter.mpr ⟨ha1T, by rw [singleton_biUnion, id_eq]; simp⟩⟩⟩
        · by_cases h2 : (t5.filter fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc).Nonempty
          · obtain ⟨a1, ha1⟩ := h2
            refine ⟨{{d1, a1}}, singleton_subset_iff.mpr (mem_filter.mp ha1).2,
              fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne,
              by rw [card_singleton], fun _ => by rw [singleton_biUnion, id_eq]; simp,
              fun hge2 => by
                exfalso
                have hsp := card_filter_add_card_filter_not (s := T5all) (p := fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc)
                have h0 : (T5all.filter fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc).card = 0 :=
                  card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
                have hle1 := hT5_nb r1 d1 hd1W hd1nt5 ht5_sub1
                omega⟩
          · refine ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), by simp, fun hd11 => ?_, fun hge2 => ?_⟩
            · exfalso
              have := hd_deg_le1 r1 d1 hd1W hd1nt5 ht5_sub1 hSr1 hd11
              rw [not_nonempty_iff_eq_empty] at h2; rw [h2, card_empty] at this; omega
            · exfalso
              have hsp := card_filter_add_card_filter_not (s := T5all) (p := fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc)
              have h0 : (T5all.filter fun a => ({d1, a} : Finset (Fin 13)) ∈ ctx.K r1.castSucc).card = 0 :=
                card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
              have hle1 := hT5_nb r1 d1 hd1W hd1nt5 ht5_sub1
              omega
      obtain ⟨Mr1, hMr1K, hMr1m, hMr1_le1, hMr1_d1, hMr1_T5⟩ := hMr1_ex
      -- Pick Mr2 (size ≤ 1) in K r2 \ Mr1: prefer edge {d2, a2} with a2 ∈ T5all \ V(Mr1); else any edge {d2, a2} ∈ K r2 \ Mr1!
      have hMr2_ex : ∃ Mr2 ⊆ ctx.K r2.castSucc \ Mr1, (∀ e1 ∈ Mr2, ∀ e2 ∈ Mr2, e1 ≠ e2 → Disjoint e1 e2) ∧
          (ctx.d3 d2 ≤ 1 → d2 ∈ Mr2.biUnion id) ∧
          (T5all \ (Mr1 ∪ Mr2).biUnion id).card ≤ 1 := by
        let T5rem := T5all \ Mr1.biUnion id
        by_cases h1 : (T5rem.filter fun a => ({d2, a} : Finset (Fin 13)) ∈ ctx.K r2.castSucc \ Mr1).Nonempty
        · obtain ⟨a2, ha2⟩ := h1
          have ha2R := (mem_filter.mp ha2).1; have heK2 := (mem_filter.mp ha2).2
          refine ⟨{{d2, a2}}, singleton_subset_iff.mpr heK2,
            fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne,
            fun _ => by rw [singleton_biUnion, id_eq]; simp, ?_⟩
          have hsub : T5all \ (Mr1 ∪ {{d2, a2}}).biUnion id ⊆ T5rem.erase a2 := fun x hx => by
            have hxT := (mem_sdiff.mp hx).1; have hxn := (mem_sdiff.mp hx).2
            refine mem_erase.mpr ⟨fun hxa => hxn (mem_biUnion.mpr ⟨{d2, a2}, mem_union_right _ (mem_singleton_self _), by rw [hxa]; simp⟩),
              mem_sdiff.mpr ⟨hxT, fun hx1 => by
                obtain ⟨e, he1, hxe⟩ := mem_biUnion.mp hx1
                exact hxn (mem_biUnion.mpr ⟨e, mem_union_left _ he1, hxe⟩)⟩⟩
          have hT5_le3 : T5all.card ≤ 3 := (card_le_card (fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1)).trans (le_of_eq ht5_3)
          have hrem_le2 : T5rem.card ≤ 2 := by
            by_cases hge2 : 2 ≤ T5all.card
            · obtain ⟨a1, ha1⟩ := hMr1_T5 hge2
              have hsp := card_sdiff_add_card_inter T5all (Mr1.biUnion id)
              change T5rem.card + (T5all ∩ Mr1.biUnion id).card = T5all.card at hsp
              have hpos : 1 ≤ (T5all ∩ Mr1.biUnion id).card := card_pos.mpr ⟨a1, ha1⟩
              omega
            · exact (card_le_card sdiff_subset).trans (by omega)
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem ha2R]; omega)
        · -- No edge from d2 to T5rem in K r2 \ Mr1 -> T5rem.card ≤ 1! (Because every a ∈ T5rem has a ∉ V(Mr1), so {d2, a} ∉ Mr1!)
          have hT5rem_le1 : T5rem.card ≤ 1 := by
            have hsub : T5rem ⊆ T5all.filter fun a => ({d2, a} : Finset (Fin 13)) ∉ ctx.K r2.castSucc := fun a ha => by
              have haT := (mem_sdiff.mp ha).1; have han1 := (mem_sdiff.mp ha).2
              refine mem_filter.mpr ⟨haT, fun hK2 => ?_⟩
              have hnMr1 : ({d2, a} : Finset (Fin 13)) ∉ Mr1 := fun hM => han1 (mem_biUnion.mpr ⟨{d2, a}, hM, by simp⟩)
              exact h1 ⟨a, mem_filter.mpr ⟨ha, mem_sdiff.mpr ⟨hK2, hnMr1⟩⟩⟩
            exact (card_le_card hsub).trans (hT5_nb r2 d2 hd2W hd2nt5 ht5_sub2)
          by_cases h2 : (t5.filter fun a => ({d2, a} : Finset (Fin 13)) ∈ ctx.K r2.castSucc \ Mr1).Nonempty
          · obtain ⟨a2, ha2⟩ := h2
            refine ⟨{{d2, a2}}, singleton_subset_iff.mpr (mem_filter.mp ha2).2,
              fun e1 h1 e2 h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne,
              fun _ => by rw [singleton_biUnion, id_eq]; simp, ?_⟩
            have hsub : T5all \ (Mr1 ∪ {{d2, a2}}).biUnion id ⊆ T5rem := fun x hx =>
              mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hx1 => by
                obtain ⟨e, he1, hxe⟩ := mem_biUnion.mp hx1
                exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨e, mem_union_left _ he1, hxe⟩)⟩
            exact (card_le_card hsub).trans hT5rem_le1
          · refine ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), fun hd21 => ?_, ?_⟩
            · exfalso
              have hge2 := hd_deg_le1 r2 d2 hd2W hd2nt5 ht5_sub2 hSr2 hd21
              -- At most 1 of the ≥ 2 edges {d2, a} ∈ K r2 can be in Mr1 (since Mr1.card ≤ 1)!
              have hsub_m : (t5.filter fun a => ({d2, a} : Finset (Fin 13)) ∈ ctx.K r2.castSucc).image (fun a => ({d2, a} : Finset (Fin 13))) ⊆ Mr1 := by
                intro e he; obtain ⟨a, ha, rfl⟩ := mem_image.mp he
                by_contra hnM; exact h2 ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, mem_sdiff.mpr ⟨(mem_filter.mp ha).2, hnM⟩⟩⟩
              have hinj : Set.InjOn (fun a => ({d2, a} : Finset (Fin 13))) (t5.filter fun a => ({d2, a} : Finset (Fin 13)) ∈ ctx.K r2.castSucc) := by
                intro a1 ha1 a2 ha2 heq
                dsimp only at heq
                have ha1d : a1 ≠ d2 := fun h => hd2nt5 (h ▸ (mem_filter.mp (mem_coe.mp ha1)).1)
                have hin : a1 ∈ ({d2, a2} : Finset (Fin 13)) := by rw [← heq]; simp
                rcases mem_insert.mp hin with h | h; exact absurd h ha1d; exact mem_singleton.mp h
              have hle := (card_image_of_injOn hinj).symm.le.trans ((card_le_card hsub_m).trans hMr1_le1)
              omega
            · have hsub : T5all \ (Mr1 ∪ ∅).biUnion id ⊆ T5rem := by simp [T5rem]
              exact (card_le_card hsub).trans hT5rem_le1
      obtain ⟨Mr2, hMr2K, hMr2m, hMr2_d2, hT5u_le1⟩ := hMr2_ex
      refine ⟨Mr1, Mr2, hMr1K, hMr1m, hMr2K, hMr2m, ?_, ?_, ?_⟩
      · intro v hv h01
        have hvA := (mem_inter.mp hv).1; have hvW := (mem_inter.mp hv).2
        have hdv1 : ctx.d3 v ≤ 1 := by rcases h01 with h | ⟨h, _⟩ <;> omega
        have hvnt5 : v ∉ t5 := fun hvt5 => by
          rcases h01 with h0 | ⟨h1, hvV⟩
          · have : 0 < ctx.d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5L, hvt5⟩⟩; omega
          · exact hv0_t5 (ctx.only_star_triples_of_D0_D1vs v (Or.inr ⟨h1, hvV⟩) t5 ht5L hvt5)
        have hvd1 : v = d1 := by rw [hW1_eq] at hvW; rcases mem_insert.mp hvW with rfl | h; rfl; exact absurd h hvnt5
        exact hvd1 ▸ hMr1_d1 (hvd1 ▸ hdv1)
      · intro v hv h01
        have hvA := (mem_inter.mp hv).1; have hvW := (mem_inter.mp hv).2
        have hdv1 : ctx.d3 v ≤ 1 := by rcases h01 with h | ⟨h, _⟩ <;> omega
        have hvnt5 : v ∉ t5 := fun hvt5 => by
          rcases h01 with h0 | ⟨h1, hvV⟩
          · have : 0 < ctx.d3 v := card_pos.mpr ⟨t5, mem_filter.mpr ⟨ht5L, hvt5⟩⟩; omega
          · exact hv0_t5 (ctx.only_star_triples_of_D0_D1vs v (Or.inr ⟨h1, hvV⟩) t5 ht5L hvt5)
        have hvd2 : v = d2 := by rw [hW2_eq] at hvW; rcases mem_insert.mp hvW with rfl | h; rfl; exact absurd h hvnt5
        exact hvd2 ▸ hMr2_d2 (hvd2 ▸ hdv1)
      · intro Used0 T5u D1ou Ball
        have hD1ou_em : D1ou = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by
          have hvW1 := (mem_filter.mp hv).2.2.2.1; have hvnt5 := (mem_filter.mp hv).2.2.1
          have hdv1 := (mem_filter.mp hv).2.1; have hvnU := (mem_filter.mp hv).2.2.2.2.2
          have hvd1 : v = d1 := by rw [hW1_eq] at hvW1; rcases mem_insert.mp hvW1 with rfl | h; rfl; exact absurd h hvnt5
          have hvM1 := hMr1_d1 (by rw [← hvd1, hdv1])
          obtain ⟨e, he1, hve⟩ := mem_biUnion.mp (hvd1.symm ▸ hvM1)
          exact hvnU (mem_biUnion.mpr ⟨e, mem_union_left _ he1, hve⟩)
        have hBall_le1 : Ball.card ≤ 1 := by
          have hsub : Ball ⊆ {d1} := fun v hv => by
            have hvW1 := (mem_filter.mp hv).2.2.2.1; have hvnt5 := (mem_filter.mp hv).2.2.1
            rw [hW1_eq] at hvW1; rcases mem_insert.mp hvW1 with rfl | h; exact mem_singleton_self _; exact absurd h hvnt5
          exact (card_le_card hsub).trans (le_of_eq (card_singleton _))
        have hT5u_sub : T5u ⊆ T5all \ Used0.biUnion id := fun v hv =>
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩, (mem_filter.mp hv).2.2.2.2⟩
        have hT5u_card_le1 : T5u.card ≤ 1 := (card_le_card hT5u_sub).trans hT5u_le1
        refine ⟨by rw [hD1ou_em, card_empty]; omega, ?_⟩
        by_cases hT0 : T5u.card = 0
        · exact Or.inl ⟨card_eq_zero.mp hT0, hD1ou_em, by omega⟩
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, hD1ou_em, hBall_le1, ht5_sub1, ht5_sub2, fun hge2 => ?_⟩))
          obtain ⟨a1, ha1⟩ := hMr1_T5 hge2
          obtain ⟨e, he1, ha1e⟩ := mem_biUnion.mp (mem_inter.mp ha1).2
          change a1 ∈ e at ha1e
          have hd1_in_e : d1 ∈ e := by
            have he2 := hE2K r1.castSucc e (hMr1K he1)
            obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha1e, he2]; omega : 0 < (e.erase a1).card)
            have hba1 := (mem_erase.mp hb).1; have hbe := (mem_erase.mp hb).2
            have hbW := hEW_K r1.castSucc e (hMr1K he1) hbe
            rw [hW1_eq] at hbW
            rcases mem_insert.mp hbW with rfl | hbt5
            · exact hbe
            · exfalso
              have ha1t5 := (mem_inter.mp (mem_filter.mp (mem_inter.mp ha1).1).1).1
              have heL := (mem_filter.mp (mem_filter.mp (hMr1K he1)).1).1
              have hne : e ≠ t5 := fun h => by rw [h, ht5_3] at he2; omega
              have hsub2 : ({a1, b} : Finset (Fin 13)) ⊆ e ∩ t5 :=
                insert_subset (mem_inter.mpr ⟨ha1e, ha1t5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbe, hbt5⟩))
              have := (card_le_card hsub2).trans (ctx.hlin e heL t5 (mem_filter.mp ht5L).1 hne)
              rw [card_pair hba1.symm] at this; omega
          have hd1_U : d1 ∈ Used0.biUnion id := mem_biUnion.mpr ⟨e, mem_union_left _ he1, hd1_in_e⟩
          exact eq_empty_iff_forall_notMem.mpr fun v hv => by
            have hvW1 := (mem_filter.mp hv).2.2.2.1; have hvnt5 := (mem_filter.mp hv).2.2.1
            rw [hW1_eq] at hvW1
            rcases mem_insert.mp hvW1 with rfl | h
            · exact (mem_filter.mp hv).2.2.2.2.2 hd1_U
            · exact hvnt5 h

/-- Unified T0-cover helper for small stars in Type 3:
    if `T0 ⊆ W c` has `|T0| ≤ 3`, every `v ∈ T0` has `deg_E(v) ≥ 2`, every `deg = 2` vertex of `T0` lies in `t5`
    (so no edge in `E ⊆ L2` joins two `deg = 2` vertices!), and when `|T0| = 3` at least one vertex has `deg_E ≥ 3`,
    then `T0` is coverable by a matching in `E`! -/
lemma T3_cover_T0_of_le3 (ctx : Star5K6Ctx)
    (c : Fin 5) (hSc6 : (ctx.S c.castSucc).card = 6)
    (t5 : Finset (Fin 13)) (ht5L : t5 ∈ ctx.L3)
    (E : Finset (Finset (Fin 13))) (hEK : E ⊆ ctx.K c.castSucc)
    (T0 : Finset (Fin 13)) (hT0W : T0 ⊆ ctx.W c.castSucc) (hT0_le3 : T0.card ≤ 3)
    (hdeg2 : ∀ v ∈ T0, 2 ≤ (E.filter fun e => v ∈ e).card)
    (hdeg2_t5 : ∀ v ∈ T0, (E.filter fun e => v ∈ e).card = 2 → v ∈ t5)
    (h3_has_deg3 : T0.card = 3 → ∃ b ∈ T0, 3 ≤ (E.filter fun e => b ∈ e).card) :
    ∃ M0 ⊆ E, (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧ T0 ⊆ M0.biUnion id := by
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (mem_filter.mp (hEK he)).1).2
  have hEW : ∀ e ∈ E, e ⊆ ctx.W c.castSucc := fun e he x hxe =>
    mem_sdiff.mpr ⟨mem_univ _, fun hxS => disjoint_left.mp (mem_filter.mp (hEK he)).2 hxe hxS⟩
  by_cases hle2 : T0.card ≤ 2
  · exact matching_cover_2_deg2 E hE2 T0 hle2 hdeg2
  · have hT0_3 : T0.card = 3 := by omega
    obtain ⟨b, hbT0, hdb3⟩ := h3_has_deg3 hT0_3
    let wt : Fin 13 → ℕ := fun x => if x ∈ T0 then 1 else 0
    obtain ⟨M0, hM0E, hM0m, hM0max⟩ := exists_max_weight_matching E wt
    have hT0_def : T0 = univ.filter fun x => 1 ≤ wt x := by
      ext x; simp only [wt, mem_filter, mem_univ, true_and]; split_ifs with h <;> simp [h]
    exact ⟨M0, hM0E, hM0m, matching_cover_3_with_deg3 E hE2 wt 1 le_rfl M0 hM0E hM0m hM0max T0 hT0_def hT0_3 hdeg2 ⟨b, hbT0, hdb3⟩⟩

set_option maxHeartbeats 400000 in
/-- Pure combinatorial ordering of `{c0, c1, c2}` into `(a0, a1, a2)` given opaque `(T5u, D1ou, Ball)` and `hreg`. -/
lemma T3_choose_order (ctx : Star5K6Ctx)
    (hSsum : ∑ c : Fin 6, (ctx.S c).card = 39)
    {tight2 : Finset (Fin 13)} (hOA : ctx.Out ∩ ctx.Act ⊆ tight2)
    (r1 r2 c0 c1 c2 : Fin 5)
    (h5_dist : r1 ≠ r2 ∧ r1 ≠ c0 ∧ r1 ≠ c1 ∧ r1 ≠ c2 ∧ r2 ≠ c0 ∧ r2 ≠ c1 ∧ r2 ≠ c2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (T5u D1ou Ball : Finset (Fin 13))
    (hBall_sub : Ball ⊆ (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2)
    (hBall_in_pair : ∀ (x0 x1 x2 : Fin 5), ({x0, x1, x2} : Finset (Fin 5)) = {c0, c1, c2} →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      ∀ v ∈ Ball, (v ∈ ctx.S x1.castSucc ∧ v ∈ ctx.S x2.castSucc ∧ v ∈ ctx.W x0.castSucc) ∨
        (v ∈ ctx.S x0.castSucc ∧ v ∈ ctx.S x2.castSucc ∧ v ∈ ctx.W x1.castSucc) ∨
        (v ∈ ctx.S x0.castSucc ∧ v ∈ ctx.S x1.castSucc ∧ v ∈ ctx.W x2.castSucc))
    (hreg : (T5u = ∅ ∧ D1ou = ∅ ∧ Ball.card ≤ 3) ∨
       (T5u = ∅ ∧ D1ou.card = 1 ∧ Ball.card ≤ 1) ∨
       (T5u = ∅ ∧ D1ou.card = 2 ∧ Ball = ∅ ∧ ∃ ck ∈ ({c0, c1, c2} : Finset (Fin 5)), ∀ v ∈ D1ou, v ∈ ctx.S ck.castSucc) ∨
       (T5u.card = 1 ∧ D1ou = ∅ ∧ Ball.card ≤ 1)) :
    ∃ a0 a1 a2 : Fin 5,
      ({a0, a1, a2} : Finset (Fin 5)) = {c0, c1, c2} ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
      (ctx.S a0.castSucc).card = 6 ∧ (ctx.S a1.castSucc).card = 6 ∧ (ctx.S a2.castSucc).card = 6 ∧
      ((Ball ∩ ctx.W a0.castSucc).card + (D1ou ∩ ctx.W a0.castSucc).card + (T5u ∩ ctx.W a0.castSucc).card ≤ 2) ∧
      ((Ball ∩ ctx.W a1.castSucc).card + (D1ou ∩ ctx.W a1.castSucc).card + (T5u ∩ ctx.W a1.castSucc).card ≤ 2) ∧
      ((Ball ∩ ctx.W a2.castSucc).card + (D1ou ∩ ctx.W a2.castSucc).card + (T5u ∩ ctx.W a2.castSucc).card ≤ 1) ∧
      (T5u.Nonempty → (Ball ∩ ctx.W a1.castSucc) = ∅ ∧ (Ball ∩ ctx.W a2.castSucc) = ∅ ∧ D1ou = ∅) := by
  have hB_le2 : ∀ (x y : Fin 5), x ≠ y → (ctx.S x.castSucc).card = 6 → (ctx.S y.castSucc).card = 6 →
      (Ball.filter fun v => v ∈ ctx.S x.castSucc ∧ v ∈ ctx.S y.castSucc).card ≤ 2 := fun x y hxy hSx hSy => by
    have hsub : Ball.filter (fun v => v ∈ ctx.S x.castSucc ∧ v ∈ ctx.S y.castSucc) ⊆
        (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∈ ctx.S x.castSucc ∧ v ∈ ctx.S y.castSucc := fun v hv => by
      have hb := hBall_sub (mem_filter.mp hv).1
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, (mem_filter.mp hv).2⟩
    exact (card_le_card hsub).trans (ctx.inter_two_small_d2_le2 hSsum hOA x y hxy hSx hSy)
  have hB_W_eq : ∀ (x0 x1 x2 : Fin 5), ({x0, x1, x2} : Finset (Fin 5)) = {c0, c1, c2} →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      Ball ∩ ctx.W x0.castSucc = Ball.filter (fun v => v ∈ ctx.S x1.castSucc ∧ v ∈ ctx.S x2.castSucc) := fun x0 x1 x2 hxeq hx01 hx02 hx12 => by
    ext v; simp only [mem_inter, mem_filter]
    constructor
    · rintro ⟨hvB, hvW0⟩
      rcases hBall_in_pair x0 x1 x2 hxeq hx01 hx02 hx12 v hvB with ⟨h1, h2, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact ⟨hvB, h1, h2⟩
      · exact absurd h0 (mem_sdiff.mp hvW0).2
      · exact absurd h0 (mem_sdiff.mp hvW0).2
    · rintro ⟨hvB, h1, h2⟩
      rcases hBall_in_pair x0 x1 x2 hxeq hx01 hx02 hx12 v hvB with ⟨_, _, hW0⟩ | ⟨_, _, hW1⟩ | ⟨_, _, hW2⟩
      · exact ⟨hvB, hW0⟩
      · exact absurd h1 (mem_sdiff.mp hW1).2
      · exact absurd h2 (mem_sdiff.mp hW2).2
  have hB_sum : (Ball ∩ ctx.W c0.castSucc).card + (Ball ∩ ctx.W c1.castSucc).card + (Ball ∩ ctx.W c2.castSucc).card = Ball.card := by
    have hd01 : Disjoint (Ball ∩ ctx.W c0.castSucc) (Ball ∩ ctx.W c1.castSucc) := disjoint_left.mpr fun v h0 h1 => by
      rcases hBall_in_pair c0 c1 c2 rfl h5_dist.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.2 v (mem_inter.mp h0).1 with ⟨hs1, _, _⟩ | ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩
      · exact (mem_sdiff.mp (mem_inter.mp h1).2).2 hs1
      · exact (mem_sdiff.mp (mem_inter.mp h0).2).2 hs0
      · exact (mem_sdiff.mp (mem_inter.mp h0).2).2 hs0
    have hd02 : Disjoint (Ball ∩ ctx.W c0.castSucc) (Ball ∩ ctx.W c2.castSucc) := disjoint_left.mpr fun v h0 h2 => by
      rcases hBall_in_pair c0 c1 c2 rfl h5_dist.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.2 v (mem_inter.mp h0).1 with ⟨_, hs2, _⟩ | ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩
      · exact (mem_sdiff.mp (mem_inter.mp h2).2).2 hs2
      · exact (mem_sdiff.mp (mem_inter.mp h0).2).2 hs0
      · exact (mem_sdiff.mp (mem_inter.mp h0).2).2 hs0
    have hd12 : Disjoint (Ball ∩ ctx.W c1.castSucc) (Ball ∩ ctx.W c2.castSucc) := disjoint_left.mpr fun v h1 h2 => by
      rcases hBall_in_pair c0 c1 c2 rfl h5_dist.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.2 v (mem_inter.mp h1).1 with ⟨hs1, _, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs1, _⟩
      · exact (mem_sdiff.mp (mem_inter.mp h1).2).2 hs1
      · exact (mem_sdiff.mp (mem_inter.mp h2).2).2 hs2
      · exact (mem_sdiff.mp (mem_inter.mp h1).2).2 hs1
    have hun : (Ball ∩ ctx.W c0.castSucc) ∪ (Ball ∩ ctx.W c1.castSucc) ∪ (Ball ∩ ctx.W c2.castSucc) = Ball := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hvB
        rcases hBall_in_pair c0 c1 c2 rfl h5_dist.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.2 v hvB with ⟨_, _, h0⟩ | ⟨_, _, h1⟩ | ⟨_, _, h2⟩
        · exact Or.inl (Or.inl ⟨hvB, h0⟩)
        · exact Or.inl (Or.inr ⟨hvB, h1⟩)
        · exact Or.inr ⟨hvB, h2⟩
    calc (Ball ∩ ctx.W c0.castSucc).card + (Ball ∩ ctx.W c1.castSucc).card + (Ball ∩ ctx.W c2.castSucc).card
        = ((Ball ∩ ctx.W c0.castSucc) ∪ (Ball ∩ ctx.W c1.castSucc) ∪ (Ball ∩ ctx.W c2.castSucc)).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩), card_union_of_disjoint hd01]
      _ = Ball.card := by rw [hun]
  have hB0_le2 : (Ball ∩ ctx.W c0.castSucc).card ≤ 2 := by
    rw [hB_W_eq c0 c1 c2 rfl h5_dist.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.1 h5_dist.2.2.2.2.2.2.2.2.2]
    exact hB_le2 c1 c2 h5_dist.2.2.2.2.2.2.2.2.2 hSc1 hSc2
  have hB1_le2 : (Ball ∩ ctx.W c1.castSucc).card ≤ 2 := by
    rw [hB_W_eq c1 c0 c2 (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩) h5_dist.2.2.2.2.2.2.2.1.symm h5_dist.2.2.2.2.2.2.2.2.2 h5_dist.2.2.2.2.2.2.2.2.1]
    exact hB_le2 c0 c2 h5_dist.2.2.2.2.2.2.2.2.1 hSc0 hSc2
  have hB2_le2 : (Ball ∩ ctx.W c2.castSucc).card ≤ 2 := by
    rw [hB_W_eq c2 c0 c1 (by ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩) h5_dist.2.2.2.2.2.2.2.2.1.symm h5_dist.2.2.2.2.2.2.2.2.2.symm h5_dist.2.2.2.2.2.2.2.1]
    exact hB_le2 c0 c1 h5_dist.2.2.2.2.2.2.2.1 hSc0 hSc1
  have hperm_021 : ({c0, c2, c1} : Finset (Fin 5)) = {c0, c1, c2} := by
    ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  have hperm_120 : ({c1, c2, c0} : Finset (Fin 5)) = {c0, c1, c2} := by
    ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  have hperm_102 : ({c1, c0, c2} : Finset (Fin 5)) = {c0, c1, c2} := by
    ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  have hperm_201 : ({c2, c0, c1} : Finset (Fin 5)) = {c0, c1, c2} := by
    ext z; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h], fun h => by rcases h with h | h | h <;> simp [h]⟩
  rcases hreg with ⟨hT0, hD0, hB3⟩ | ⟨hT0, hD1, hB1⟩ | ⟨hT0, hD2, hB0, ck, hck, hckS⟩ | ⟨hT1, hD0, hB1⟩
  · by_cases h2 : (Ball ∩ ctx.W c2.castSucc).card ≤ 1
    · exact ⟨c0, c1, c2, rfl, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2,
        hSc0, hSc1, hSc2, by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
        by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
        by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
        fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
    · by_cases h1 : (Ball ∩ ctx.W c1.castSucc).card ≤ 1
      · exact ⟨c0, c2, c1, hperm_021,
          h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2.symm,
          hSc0, hSc2, hSc1, by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
      · have h0 : (Ball ∩ ctx.W c0.castSucc).card ≤ 1 := by omega
        exact ⟨c1, c2, c0, hperm_120,
          h5_dist.2.2.2.2.2.2.2.2.2, h5_dist.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.1.symm,
          hSc1, hSc2, hSc0, by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          by rw [hD0, hT0]; simp only [empty_inter, card_empty, add_zero]; omega,
          fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
  · have hDle : ∀ c : Fin 5, (D1ou ∩ ctx.W c.castSucc).card ≤ 1 := fun c => (card_le_card inter_subset_left).trans (le_of_eq hD1)
    by_cases h10 : (Ball ∩ ctx.W c1.castSucc).card = 0 ∧ (Ball ∩ ctx.W c2.castSucc).card = 0
    · exact ⟨c0, c1, c2, rfl, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2,
        hSc0, hSc1, hSc2, by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c0; omega,
        by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c1; omega,
        by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c2; omega,
        fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
    · by_cases h02 : (Ball ∩ ctx.W c0.castSucc).card = 0 ∧ (Ball ∩ ctx.W c2.castSucc).card = 0
      · exact ⟨c1, c0, c2, hperm_102,
          h5_dist.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.2, h5_dist.2.2.2.2.2.2.2.2.1,
          hSc1, hSc0, hSc2, by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c1; omega,
          by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c0; omega,
          by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c2; omega,
          fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
      · have h01 : (Ball ∩ ctx.W c0.castSucc).card = 0 ∧ (Ball ∩ ctx.W c1.castSucc).card = 0 := by omega
        exact ⟨c2, c0, c1, hperm_201,
          h5_dist.2.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.2.symm, h5_dist.2.2.2.2.2.2.2.1,
          hSc2, hSc0, hSc1, by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c2; omega,
          by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c0; omega,
          by rw [hT0]; simp only [empty_inter, card_empty, add_zero]; have := hDle c1; omega,
          fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
  · have hDW_ck : D1ou ∩ ctx.W ck.castSucc = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv =>
      (mem_sdiff.mp (mem_inter.mp hv).2).2 (hckS v (mem_inter.mp hv).1)
    have hDle : ∀ c : Fin 5, (D1ou ∩ ctx.W c.castSucc).card ≤ 2 := fun c => (card_le_card inter_subset_left).trans (le_of_eq hD2)
    simp only [mem_insert, mem_singleton] at hck
    rcases hck with rfl | rfl | rfl
    · exact ⟨c1, c2, ck, hperm_120,
        h5_dist.2.2.2.2.2.2.2.2.2, h5_dist.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.1.symm,
        hSc1, hSc2, hSc0, by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c1,
        by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c2,
        by rw [hB0, hT0, hDW_ck]; simp only [empty_inter, card_empty, add_zero]; exact Nat.zero_le 1,
        fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
    · exact ⟨c0, c2, ck, hperm_021,
        h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2.symm,
        hSc0, hSc2, hSc1, by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c0,
        by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c2,
        by rw [hB0, hT0, hDW_ck]; simp only [empty_inter, card_empty, add_zero]; exact Nat.zero_le 1,
        fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
    · exact ⟨c0, c1, ck, rfl, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2,
        hSc0, hSc1, hSc2, by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c0,
        by rw [hB0, hT0]; simp only [empty_inter, card_empty, zero_add, add_zero]; exact hDle c1,
        by rw [hB0, hT0, hDW_ck]; simp only [empty_inter, card_empty, add_zero]; exact Nat.zero_le 1,
        fun h => absurd (hT0 ▸ h) Finset.not_nonempty_empty⟩
  · have hTle : ∀ c : Fin 5, (T5u ∩ ctx.W c.castSucc).card ≤ 1 := fun c => (card_le_card inter_subset_left).trans (le_of_eq hT1)
    by_cases h10 : (Ball ∩ ctx.W c1.castSucc).card = 0 ∧ (Ball ∩ ctx.W c2.castSucc).card = 0
    · exact ⟨c0, c1, c2, rfl, h5_dist.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.1, h5_dist.2.2.2.2.2.2.2.2.2,
        hSc0, hSc1, hSc2, by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c0; omega,
        by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c1; omega,
        by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c2; omega,
        fun _ => ⟨card_eq_zero.mp h10.1, card_eq_zero.mp h10.2, hD0⟩⟩
    · by_cases h02 : (Ball ∩ ctx.W c0.castSucc).card = 0 ∧ (Ball ∩ ctx.W c2.castSucc).card = 0
      · exact ⟨c1, c0, c2, hperm_102,
          h5_dist.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.2, h5_dist.2.2.2.2.2.2.2.2.1,
          hSc1, hSc0, hSc2, by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c1; omega,
          by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c0; omega,
          by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c2; omega,
          fun _ => ⟨card_eq_zero.mp h02.1, card_eq_zero.mp h02.2, hD0⟩⟩
      · have h01 : (Ball ∩ ctx.W c0.castSucc).card = 0 ∧ (Ball ∩ ctx.W c1.castSucc).card = 0 := by omega
        exact ⟨c2, c0, c1, hperm_201,
          h5_dist.2.2.2.2.2.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.2.2.2.symm, h5_dist.2.2.2.2.2.2.2.1,
          hSc2, hSc0, hSc1, by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c2; omega,
          by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c0; omega,
          by rw [hD0]; simp only [empty_inter, card_empty, add_zero]; have := hTle c1; omega,
          fun _ => ⟨card_eq_zero.mp h01.1, card_eq_zero.mp h01.2, hD0⟩⟩

set_option maxHeartbeats 1600000 in
/-- Complete closer for Type 3 (`|S r1| = |S r2| = 9`, `|S c0| = |S c1| = |S c2| = 6`, `|S 5| = 3`). -/
lemma close_of_star5_T3 (ctx : Star5K6Ctx)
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
    (r1 r2 c0 c1 c2 : Fin 5)
    (hpart : ({r1, r2, c0, c1, c2} : Finset (Fin 5)) = univ)
    (hSr1 : (ctx.S r1.castSucc).card = 9) (hSr2 : (ctx.S r2.castSucc).card = 9)
    (hSc0 : (ctx.S c0.castSucc).card = 6) (hSc1 : (ctx.S c1.castSucc).card = 6) (hSc2 : (ctx.S c2.castSucc).card = 6)
    (hS5 : (ctx.S 5).card = 3) : False := by
  have ⟨hSsum, ⟨t5, ht5L, hS5_eq, hv0_t5, ht5_3⟩, hW5_10, hv0_W5⟩ :=
    ctx.T3_extract_t5 r1 r2 c0 c1 c2 hpart hSr1 hSr2 hSc0 hSc1 hSc2 hS5
  have ⟨_, hSdeg⟩ := ctx.S_eq_biUnion_color_class hSsum
  -- Pairwise distinctness of {r1, r2, c0, c1, c2}
  have h5_dist : r1 ≠ r2 ∧ r1 ≠ c0 ∧ r1 ≠ c1 ∧ r1 ≠ c2 ∧ r2 ≠ c0 ∧ r2 ≠ c1 ∧ r2 ≠ c2 ∧ c0 ≠ c1 ∧ c0 ≠ c2 ∧ c1 ≠ c2 := by
    have hc5 : ({r1, r2, c0, c1, c2} : Finset (Fin 5)).card = 5 := by rw [hpart, card_univ, Fintype.card_fin]
    have hnot : ∀ (a : Fin 5) (s : Finset (Fin 5)), (insert a s).card = s.card + 1 → a ∉ s := fun a s heq h => by
      rw [insert_eq_of_mem h] at heq; omega
    have hle4 : ({r2, c0, c1, c2} : Finset (Fin 5)).card ≤ 4 :=
      (card_insert_le _ _).trans (by have := card_insert_le c0 {c1, c2}; have := card_le_two (a := c1) (b := c2); omega)
    have h1 := card_insert_le r1 {r2, c0, c1, c2}
    have hc4 : ({r2, c0, c1, c2} : Finset (Fin 5)).card = 4 := by omega
    have hr1_n : r1 ∉ ({r2, c0, c1, c2} : Finset (Fin 5)) := hnot r1 _ (by omega)
    have hle3 : ({c0, c1, c2} : Finset (Fin 5)).card ≤ 3 :=
      (card_insert_le _ _).trans (by have := card_le_two (a := c1) (b := c2); omega)
    have h2 := card_insert_le r2 {c0, c1, c2}
    have hc3 : ({c0, c1, c2} : Finset (Fin 5)).card = 3 := by omega
    have hr2_n : r2 ∉ ({c0, c1, c2} : Finset (Fin 5)) := hnot r2 _ (by omega)
    have hle2 : ({c1, c2} : Finset (Fin 5)).card ≤ 2 := card_le_two
    have h3 := card_insert_le c0 {c1, c2}
    have hc2 : ({c1, c2} : Finset (Fin 5)).card = 2 := by omega
    have hc0_n : c0 ∉ ({c1, c2} : Finset (Fin 5)) := hnot c0 _ (by omega)
    have hc12 : c1 ≠ c2 := fun h => by rw [h, pair_eq_singleton, card_singleton] at hc2; omega
    simp only [mem_insert, mem_singleton, not_or] at hr1_n hr2_n hc0_n
    exact ⟨hr1_n.1, hr1_n.2.1, hr1_n.2.2.1, hr1_n.2.2.2, hr2_n.1, hr2_n.2.1, hr2_n.2.2, hc0_n.1, hc0_n.2, hc12⟩
  let tight2 := ctx.Out ∩ ctx.Act
  have ht2_le2 : tight2.card ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq ctx.out_card_eq_two)
  have hOA : ctx.Out ∩ ctx.Act ⊆ tight2 := Subset.rfl
  obtain ⟨Mr1, Mr2, hMr1K, hMr1m, hMr2K, hMr2m, hMr1_cov, hMr2_cov, hBD_le3, hreg⟩ :=
    ctx.run_big_pair_T3 r1 r2 c0 c1 c2 hpart hSr1 hSr2 hSc0 hSc1 hSc2 hS5 t5 ht5L hS5_eq hv0_t5 ht5_3
  let Used0 := Mr1 ∪ Mr2
  let T5u := (t5 ∩ ctx.Act).filter fun v => (ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)) ∧
    v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
  let D1ou := (ctx.Act ∩ ctx.Out).filter fun v => ctx.d3 v = 1 ∧ v ∉ t5 ∧
    v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
  let Ball := (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 ∧ v ∉ t5 ∧
    v ∈ ctx.W r1.castSucc ∧ v ∈ ctx.W r2.castSucc ∧ v ∉ Used0.biUnion id
  have hBD_le3 : Ball.card + D1ou.card ≤ 3 := hBD_le3
  -- Helper: for any v ∈ Ball, v lies in S ci ∩ S cj for a UNIQUE pair of small stars {ci, cj} ⊆ {c0, c1, c2}!
  have hBall_in_pair : ∀ (x0 x1 x2 : Fin 5), ({x0, x1, x2} : Finset (Fin 5)) = {c0, c1, c2} →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      ∀ v ∈ Ball, (v ∈ ctx.S x1.castSucc ∧ v ∈ ctx.S x2.castSucc ∧ v ∈ ctx.W x0.castSucc) ∨
        (v ∈ ctx.S x0.castSucc ∧ v ∈ ctx.S x2.castSucc ∧ v ∈ ctx.W x1.castSucc) ∨
        (v ∈ ctx.S x0.castSucc ∧ v ∈ ctx.S x1.castSucc ∧ v ∈ ctx.W x2.castSucc) := by
    intro x0 x1 x2 hxeq hx01 hx02 hx12 v hv
    have hvA := (mem_sdiff.mp (mem_filter.mp hv).1).1
    have hdv2 := (mem_filter.mp hv).2.1
    have hvnt5 := (mem_filter.mp hv).2.2.1
    have hvWr1 := (mem_filter.mp hv).2.2.2.1
    have hvWr2 := (mem_filter.mp hv).2.2.2.2.1
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.v0_not_mem_Act (h ▸ hvA)
    have hScard2 : (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card = 2 := (hSdeg v hvv0).trans hdv2
    have hsub3 : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) ⊆ {x0.castSucc, x1.castSucc, x2.castSucc} := by
      intro c hc; have hvSc := (mem_filter.mp hc).2
      have hc5 : c = 5 ∨ ∃ j : Fin 5, c = j.castSucc :=
        Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) c
      rcases hc5 with rfl | ⟨j, rfl⟩
      · exact absurd (hS5_eq ▸ hvSc) hvnt5
      · have hj : j ∈ ({r1, r2, c0, c1, c2} : Finset (Fin 5)) := hpart.symm ▸ mem_univ j
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | h | h | h
        · exact absurd hvSc (mem_sdiff.mp hvWr1).2
        · exact absurd hvSc (mem_sdiff.mp hvWr2).2
        · have hjx : j ∈ ({x0, x1, x2} : Finset (Fin 5)) := hxeq.symm ▸ (by simp [h])
          simp only [mem_insert, mem_singleton] at hjx
          rcases hjx with rfl | rfl | rfl <;> simp
        · have hjx : j ∈ ({x0, x1, x2} : Finset (Fin 5)) := hxeq.symm ▸ (by simp [h])
          simp only [mem_insert, mem_singleton] at hjx
          rcases hjx with rfl | rfl | rfl <;> simp
        · have hjx : j ∈ ({x0, x1, x2} : Finset (Fin 5)) := hxeq.symm ▸ (by simp [h])
          simp only [mem_insert, mem_singleton] at hjx
          rcases hjx with rfl | rfl | rfl <;> simp
    by_cases h0 : v ∈ ctx.S x0.castSucc <;> by_cases h1 : v ∈ ctx.S x1.castSucc <;> by_cases h2 : v ∈ ctx.S x2.castSucc
    · exfalso
      have h3 : ({x0.castSucc, x1.castSucc, x2.castSucc} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, h0⟩) (insert_subset (mem_filter.mpr ⟨mem_univ _, h1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, h2⟩)))
      have hc := card_le_card h3
      rw [card_insert_of_notMem (by simp [Fin.castSucc_inj, hx01, hx02]), card_pair (by simpa [Fin.castSucc_inj] using hx12), hScard2] at hc; omega
    · exact Or.inr (Or.inr ⟨h0, h1, mem_sdiff.mpr ⟨mem_univ _, h2⟩⟩)
    · exact Or.inr (Or.inl ⟨h0, h2, mem_sdiff.mpr ⟨mem_univ _, h1⟩⟩)
    · exfalso
      have hsub1 : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) ⊆ {x0.castSucc} := fun c hc => by
        have h3 := hsub3 hc; simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl; exact mem_singleton_self _; exact absurd (mem_filter.mp hc).2 h1; exact absurd (mem_filter.mp hc).2 h2
      have := (card_le_card hsub1).trans (le_of_eq (card_singleton _)); omega
    · exact Or.inl ⟨h1, h2, mem_sdiff.mpr ⟨mem_univ _, h0⟩⟩
    · exfalso
      have hsub1 : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) ⊆ {x1.castSucc} := fun c hc => by
        have h3 := hsub3 hc; simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl; exact absurd (mem_filter.mp hc).2 h0; exact mem_singleton_self _; exact absurd (mem_filter.mp hc).2 h2
      have := (card_le_card hsub1).trans (le_of_eq (card_singleton _)); omega
    · exfalso
      have hsub1 : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) ⊆ {x2.castSucc} := fun c hc => by
        have h3 := hsub3 hc; simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl; exact absurd (mem_filter.mp hc).2 h0; exact absurd (mem_filter.mp hc).2 h1; exact mem_singleton_self _
      have := (card_le_card hsub1).trans (le_of_eq (card_singleton _)); omega
    · exfalso
      have hem : (univ.filter fun c : Fin 6 => v ∈ ctx.S c) = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc => by
        have h3 := hsub3 hc; simp only [mem_insert, mem_singleton] at h3
        rcases h3 with rfl | rfl | rfl; exact h0 (mem_filter.mp hc).2; exact h1 (mem_filter.mp hc).2; exact h2 (mem_filter.mp hc).2
      rw [hem, card_empty] at hScard2; omega
  -- Choose the optimal permutation (a0, a1, a2) of {c0, c1, c2}!
  have hBall_sub_2 : Ball ⊆ (ctx.Act \ tight2).filter fun v => ctx.d3 v = 2 := fun v hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hreg_short : (T5u = ∅ ∧ D1ou = ∅ ∧ Ball.card ≤ 3) ∨
      (T5u = ∅ ∧ D1ou.card = 1 ∧ Ball.card ≤ 1) ∨
      (T5u = ∅ ∧ D1ou.card = 2 ∧ Ball = ∅ ∧ ∃ ck ∈ ({c0, c1, c2} : Finset (Fin 5)), ∀ v ∈ D1ou, v ∈ ctx.S ck.castSucc) ∨
      (T5u.card = 1 ∧ D1ou = ∅ ∧ Ball.card ≤ 1) := by
    rcases hreg with h1 | h2 | h3 | ⟨hT1, hD0, hB1, _, _, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨hT1, hD0, hB1⟩))
  obtain ⟨a0, a1, a2, ha_eq, ha01, ha02, ha12, hSa0, hSa1, hSa2, hF0_le2, hF1_le2, hF2_le1, hRegD⟩ :=
    ctx.T3_choose_order hSsum hOA r1 r2 c0 c1 c2 h5_dist hSc0 hSc1 hSc2 T5u D1ou Ball hBall_sub_2 hBall_in_pair hreg_short
  have hpart_a : ({r1, r2, a0, a1, a2} : Finset (Fin 5)) = univ := by
    have : ({r1, r2, a0, a1, a2} : Finset (Fin 5)) = {r1, r2, c0, c1, c2} := by
      ext z; simp only [mem_insert, mem_singleton]
      have hz := Finset.ext_iff.mp ha_eq z; simp only [mem_insert, mem_singleton] at hz
      exact ⟨fun h => by rcases h with rfl | rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (hz.mp h)),
             fun h => by rcases h with rfl | rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (hz.mpr h))⟩
    rw [this, hpart]
  have h5_dist_a : r1 ≠ r2 ∧ r1 ≠ a0 ∧ r1 ≠ a1 ∧ r1 ≠ a2 ∧ r2 ≠ a0 ∧ r2 ≠ a1 ∧ r2 ≠ a2 := by
    have hm : ∀ x ∈ ({a0, a1, a2} : Finset (Fin 5)), x ≠ r1 ∧ x ≠ r2 := fun x hx => by
      have hx' : x ∈ ({c0, c1, c2} : Finset (Fin 5)) := ha_eq ▸ hx
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact ⟨h5_dist.2.1.symm, h5_dist.2.2.2.2.1.symm⟩
      · exact ⟨h5_dist.2.2.1.symm, h5_dist.2.2.2.2.2.1.symm⟩
      · exact ⟨h5_dist.2.2.2.1.symm, h5_dist.2.2.2.2.2.2.1.symm⟩
    exact ⟨h5_dist.1, (hm a0 (by simp)).1.symm, (hm a1 (by simp)).1.symm, (hm a2 (by simp)).1.symm,
      (hm a0 (by simp)).2.symm, (hm a1 (by simp)).2.symm, (hm a2 (by simp)).2.symm⟩
  -- Define need0, hits_big, rem0, and availability counts av0, av1, av2, av3!
  let need0 : Fin 13 → ℕ := fun v => 6 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0)
  let inW : Fin 6 → Fin 13 → ℕ := fun c v => if v ∈ ctx.W c then 1 else 0
  let av0 : Fin 13 → ℕ := fun v => inW a0.castSucc v + inW a1.castSucc v + inW a2.castSucc v + inW 5 v
  let av1 : Fin 13 → ℕ := fun v => inW a1.castSucc v + inW a2.castSucc v + inW 5 v
  let av2 : Fin 13 → ℕ := fun v => inW a2.castSucc v + inW 5 v
  let av3 : Fin 13 → ℕ := fun v => inW 5 v
  have hav_tot : ∀ v ∈ ctx.Act, inW r1.castSucc v + inW r2.castSucc v + av0 v = 6 - ctx.d3 v := fun v hvA => by
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.v0_not_mem_Act (h ▸ hvA)
    have hSc := hSdeg v hvv0
    have hW_card : (univ.filter fun c : Fin 6 => v ∈ ctx.W c).card = 6 - ctx.d3 v := by
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ ctx.S c)
      have hW_eq : (univ.filter fun c : Fin 6 => v ∈ ctx.W c) = univ.filter fun c : Fin 6 => v ∉ ctx.S c := by
        ext c; simp [Star5K6Ctx.W]
      rw [← hW_eq, card_univ, Fintype.card_fin, hSc] at hsp; omega
    have hsum6 : ∑ c : Fin 6, inW c v = (univ.filter fun c : Fin 6 => v ∈ ctx.W c).card := by
      rw [card_filter]
    rw [← hW_card, ← hsum6, Fin.sum_univ_castSucc]
    have hsum5 : ∑ c : Fin 5, inW c.castSucc v =
        inW r1.castSucc v + inW r2.castSucc v + inW a0.castSucc v + inW a1.castSucc v + inW a2.castSucc v := by
      rw [← hpart_a,
          sum_insert (by simp [h5_dist_a.1, h5_dist_a.2.1, h5_dist_a.2.2.1, h5_dist_a.2.2.2.1]),
          sum_insert (by simp [h5_dist_a.2.2.2.2.1, h5_dist_a.2.2.2.2.2.1, h5_dist_a.2.2.2.2.2.2]),
          sum_insert (by simp [ha01, ha02]), sum_pair ha12]
      omega
    have h5 : (Fin.last 5 : Fin 6) = 5 := rfl
    rw [hsum5, h5]; dsimp only [av0]; omega
  -- Helper: count Used edges hitting v when Used is a union of pairwise edge-disjoint matchings
  have hUsed0_cnt : ∀ v : Fin 13, (Used0.filter fun e => v ∈ e).card =
      (if v ∈ Mr1.biUnion id then 1 else 0) + (if v ∈ Mr2.biUnion id then 1 else 0) := fun v => by
    have hdj : Disjoint Mr1 Mr2 := disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (hMr2K h2)).2 h1
    have hM_cnt : ∀ (M : Finset (Finset (Fin 13))), (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) →
        (M.filter fun e => v ∈ e).card = if v ∈ M.biUnion id then 1 else 0 := fun M hMm => by
      by_cases hvM : v ∈ M.biUnion id
      · rw [if_pos hvM]
        obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hvM
        have hsing : M.filter (fun e' => v ∈ e') = {e} := by
          ext e'; simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨he'M, hve'⟩ => by by_contra hne; exact disjoint_left.mp (hMm e' he'M e heM hne) hve' hve,
                 fun h => h ▸ ⟨heM, hve⟩⟩
        rw [hsing, card_singleton]
      · rw [if_neg hvM, card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he; exact hvM (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
    have hsp : Used0.filter (fun e => v ∈ e) = (Mr1.filter fun e => v ∈ e) ∪ (Mr2.filter fun e => v ∈ e) := by
      dsimp only [Used0]; exact filter_union _ _ _
    rw [hsp, card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _)),
        hM_cnt Mr1 hMr1m, hM_cnt Mr2 hMr2m]
  let rem0 : Fin 13 → ℕ := fun v => need0 v - (Used0.filter fun e => v ∈ e).card
  -- Key invariant at step 0: for every v ∈ Act, rem0 v ≤ av0 v, AND (rem0 v = av0 v ∧ 1 ≤ rem0 v) → v ∈ Ball ∪ D1ou ∪ T5u!
  have hrem0_inv : ∀ v ∈ ctx.Act, rem0 v ≤ av0 v ∧
      (rem0 v = av0 v ∧ 1 ≤ rem0 v → v ∈ Ball ∪ D1ou ∪ T5u) := by
    intro v hvA
    have hdv2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    have hvv0 : v ≠ ctx.v0 := fun h => ctx.v0_not_mem_Act (h ▸ hvA)
    have htot := hav_tot v hvA
    have hcnt := hUsed0_cnt v
    have hhit_le_W : (if v ∈ Mr1.biUnion id then 1 else 0) ≤ inW r1.castSucc v ∧
        (if v ∈ Mr2.biUnion id then 1 else 0) ≤ inW r2.castSucc v := by
      constructor
      · dsimp only [inW]; split_ifs with hm hw
        · omega
        · exfalso; obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
          exact hw (mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (hMr1K he)).2 hve hS⟩)
        · omega
        · omega
      · dsimp only [inW]; split_ifs with hm hw
        · omega
        · exfalso; obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
          exact hw (mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMr2K he)).1).2 hve hS⟩)
        · omega
        · omega
    have hV_or_O : v ∈ ctx.Vstar ∨ v ∈ ctx.Out := by
      by_cases hV : v ∈ ctx.Vstar; exact Or.inl hV
      exact Or.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvv0, mem_univ _⟩, hV⟩)
    have ht2_iff : v ∈ tight2 ↔ v ∈ ctx.Out := ⟨fun h => (mem_inter.mp h).1, fun h => mem_inter.mpr ⟨h, hvA⟩⟩
    have hnotU_iff : (Used0.filter fun e => v ∈ e).card = 0 → v ∉ Used0.biUnion id := fun h0 hvU => by
      obtain ⟨e, heU, hve⟩ := mem_biUnion.mp hvU
      have : 0 < (Used0.filter fun e => v ∈ e).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heU, hve⟩⟩
      omega
    dsimp only [rem0, need0]
    interval_cases hd : ctx.d3 v
    · -- d3 v = 0: v ∈ Out ⊆ tight2, hits_big = av_big = 2!
      have hvO : v ∈ ctx.Out := by
        rcases hV_or_O with hV | hO
        · exfalso; obtain ⟨c, _, hvc⟩ := mem_biUnion.mp hV
          have : 0 < ctx.d3 v := card_pos.mpr ⟨ctx.sOf c, mem_filter.mpr ⟨ctx.hsOf_mem c, (mem_erase.mp hvc).2⟩⟩; omega
        · exact hO
      have hvt2 : v ∈ tight2 := ht2_iff.mpr hvO
      have hW1 : v ∈ ctx.W r1.castSucc := by
        by_contra hnW; have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card :=
          card_pos.mpr ⟨r1.castSucc, mem_filter.mpr ⟨mem_univ _, by by_contra h; exact hnW (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩⟩
        rw [hSdeg v hvv0, hd] at this; omega
      have hW2 : v ∈ ctx.W r2.castSucc := by
        by_contra hnW; have : 0 < (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card :=
          card_pos.mpr ⟨r2.castSucc, mem_filter.mpr ⟨mem_univ _, by by_contra h; exact hnW (mem_sdiff.mpr ⟨mem_univ _, h⟩)⟩⟩
        rw [hSdeg v hvv0, hd] at this; omega
      have hm1 := hMr1_cov v (mem_inter.mpr ⟨hvA, hW1⟩) (Or.inl hd)
      have hm2 := hMr2_cov v (mem_inter.mpr ⟨hvA, hW2⟩) (Or.inl hd)
      rw [if_pos hvt2, hcnt, if_pos hm1, if_pos hm2]
      dsimp only [inW] at htot; rw [if_pos hW1, if_pos hW2] at htot
      exact ⟨by omega, fun _ => by omega⟩
    · -- d3 v = 1: either v ∈ Vstar (hits_big = av_big) or v ∈ Out ⊆ tight2 (in D1ou or T5u if rem0 = av0)!
      rcases hV_or_O with hV | hO
      · have hnt2 : v ∉ tight2 := fun ht => (mem_sdiff.mp (ht2_iff.mp ht)).2 hV
        rw [if_neg hnt2]
        have h1 : (if v ∈ Mr1.biUnion id then 1 else 0) = inW r1.castSucc v := by
          dsimp only [inW]; by_cases hw : v ∈ ctx.W r1.castSucc
          · rw [if_pos hw, if_pos (hMr1_cov v (mem_inter.mpr ⟨hvA, hw⟩) (Or.inr ⟨hd, hV⟩))]
          · rw [if_neg hw, if_neg (fun hm => hw (by
              obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
              exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (hMr1K he)).2 hve hS⟩))]
        have h2 : (if v ∈ Mr2.biUnion id then 1 else 0) = inW r2.castSucc v := by
          dsimp only [inW]; by_cases hw : v ∈ ctx.W r2.castSucc
          · rw [if_pos hw, if_pos (hMr2_cov v (mem_inter.mpr ⟨hvA, hw⟩) (Or.inr ⟨hd, hV⟩))]
          · rw [if_neg hw, if_neg (fun hm => hw (by
              obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
              exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMr2K he)).1).2 hve hS⟩))]
        rw [hcnt, h1, h2]
        exact ⟨by omega, fun _ => by omega⟩
      · have hvt2 : v ∈ tight2 := ht2_iff.mpr hO
        rw [if_pos hvt2]
        refine ⟨by dsimp only [inW] at htot; split_ifs at htot <;> omega, fun ⟨heq, _⟩ => ?_⟩
        have hzero : (Used0.filter fun e => v ∈ e).card = 0 := by dsimp only [inW] at htot; split_ifs at htot <;> omega
        have hW1 : v ∈ ctx.W r1.castSucc := by by_contra hw; dsimp only [inW] at htot; rw [if_neg hw] at htot; split_ifs at htot <;> omega
        have hW2 : v ∈ ctx.W r2.castSucc := by by_contra hw; dsimp only [inW] at htot; rw [if_neg hw] at htot; split_ifs at htot <;> omega
        have hnotU := hnotU_iff hzero
        by_cases hvt5 : v ∈ t5
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hvt5, hvA⟩, Or.inl hd, hW1, hW2, hnotU⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hO⟩, hd, hvt5, hW1, hW2, hnotU⟩))
    · -- d3 v = 2: if v ∈ tight2, need0 = 1 ≤ av0; if v ∉ tight2, v ∈ Vstar, need0 = 2 ≤ av0, eq → Ball or T5u!
      by_cases hvt2 : v ∈ tight2
      · rw [if_pos hvt2]
        refine ⟨by dsimp only [inW] at htot; split_ifs at htot <;> omega, fun ⟨heq, hpos⟩ => ?_⟩
        dsimp only [inW] at htot; split_ifs at htot <;> omega
      · rw [if_neg hvt2]
        have hV : v ∈ ctx.Vstar := by
          rcases hV_or_O with hV | hO; exact hV; exact absurd (ht2_iff.mpr hO) hvt2
        refine ⟨by dsimp only [inW] at htot; split_ifs at htot <;> omega, fun ⟨heq, _⟩ => ?_⟩
        have hzero : (Used0.filter fun e => v ∈ e).card = 0 := by dsimp only [inW] at htot; split_ifs at htot <;> omega
        have hW1 : v ∈ ctx.W r1.castSucc := by by_contra hw; dsimp only [inW] at htot; rw [if_neg hw] at htot; split_ifs at htot <;> omega
        have hW2 : v ∈ ctx.W r2.castSucc := by by_contra hw; dsimp only [inW] at htot; rw [if_neg hw] at htot; split_ifs at htot <;> omega
        have hnotU := hnotU_iff hzero
        by_cases hvt5 : v ∈ t5
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hvt5, hvA⟩, Or.inr ⟨hd, hV⟩, hW1, hW2, hnotU⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvt2⟩, hd, hvt5, hW1, hW2, hnotU⟩))
  -- Also note: any v ∈ Ball ∪ D1ou has rem0 v ≥ 2!
  have hrem0_ge2_BD : ∀ v ∈ Ball ∪ D1ou, 2 ≤ rem0 v := fun v hv => by
    rcases mem_union.mp hv with hB | hD
    · have hdv2 := (mem_filter.mp hB).2.1; have hvnt := (mem_sdiff.mp (mem_filter.mp hB).1).2
      have hvnU := (mem_filter.mp hB).2.2.2.2.2
      have h0 : (Used0.filter fun e => v ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he =>
        hvnU (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩))
      dsimp only [rem0, need0]; rw [hdv2, if_neg hvnt, h0]
    · have hdv1 := (mem_filter.mp hD).2.1; have hvA := (mem_inter.mp (mem_filter.mp hD).1).1
      have hvO := (mem_inter.mp (mem_filter.mp hD).1).2
      have hvnU := (mem_filter.mp hD).2.2.2.2.2
      have h0 : (Used0.filter fun e => v ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he =>
        hvnU (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩))
      dsimp only [rem0, need0]; rw [hdv1, if_pos (mem_inter.mpr ⟨hvO, hvA⟩), h0]; omega
  -- Helper: count Used edges when adding a matching M disjoint from Used
  have hUsed_add : ∀ (Uset M : Finset (Finset (Fin 13))), Disjoint Uset M →
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) →
      ∀ v : Fin 13, ((Uset ∪ M).filter fun e => v ∈ e).card =
        (Uset.filter fun e => v ∈ e).card + (if v ∈ M.biUnion id then 1 else 0) := fun Uset M hdj hMm v => by
    have hsp : (Uset ∪ M).filter (fun e => v ∈ e) = (Uset.filter fun e => v ∈ e) ∪ (M.filter fun e => v ∈ e) :=
      filter_union _ _ _
    rw [hsp, card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    by_cases hvM : v ∈ M.biUnion id
    · rw [if_pos hvM]
      obtain ⟨e, heM, hve⟩ := mem_biUnion.mp hvM
      have hsing : M.filter (fun e' => v ∈ e') = {e} := by
        ext e'; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨he'M, hve'⟩ => by by_contra hne; exact disjoint_left.mp (hMm e' he'M e heM hne) hve' hve,
               fun h => h ▸ ⟨heM, hve⟩⟩
      rw [hsing, card_singleton]
    · rw [if_neg hvM, card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he; exact hvM (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩)
  -- Helper: any v ∈ Act ∩ W c with rem v = 1 and av_rem v = 1 MUST lie in t5 (since else v ∈ W 5 gives av_rem v ≥ 2)!
  have ht5_of_av1 : ∀ (c : Fin 5) (avf : Fin 13 → ℕ),
      (∀ v : Fin 13, inW c.castSucc v + inW 5 v ≤ avf v) →
      ∀ v ∈ ctx.Act ∩ ctx.W c.castSucc, avf v = 1 → v ∈ t5 := fun c avf hle v hvAW hav1 => by
    by_contra hnt5
    have hvW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hS5_eq ▸ hnt5⟩
    have h1 := hle v; dsimp only [inW] at h1
    rw [if_pos (mem_inter.mp hvAW).2, if_pos hvW5] at h1; omega
  -- Helper: degree lower bound in K c \ Used for any step
  have hdeg_step : ∀ (c : Fin 5) (hSc : (ctx.S c.castSucc).card = 6) (Uset : Finset (Finset (Fin 13)))
      (remf : Fin 13 → ℕ) (v : Fin 13), v ∈ ctx.Act ∩ ctx.W c.castSucc → 1 ≤ remf v →
      remf v + (Uset.filter fun e => v ∈ e).card = need0 v →
      remf v + 1 ≤ ((ctx.K c.castSucc \ Uset).filter fun e => v ∈ e).card := fun c hSc Uset remf v hvAW _ hreq => by
    have hvA := (mem_inter.mp hvAW).1; have hvW := (mem_inter.mp hvAW).2
    have hK := ctx.deg_K_small_ge_need0_add_one hOA c (le_of_eq hSc) v hvA (mem_sdiff.mp hvW).2
    have hsp : (ctx.K c.castSucc |>.filter fun e => v ∈ e) ⊆ ((ctx.K c.castSucc \ Uset).filter fun e => v ∈ e) ∪ (Uset.filter fun e => v ∈ e) := by
      intro e he; by_cases hu : e ∈ Uset
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hc := (card_le_card hsp).trans (card_union_le _ _)
    change need0 v + 1 ≤ _ at hK
    omega
  -- ==================== STEP 0: SMALL STAR a0 ====================
  let T0_0 := (ctx.Act ∩ ctx.W a0.castSucc).filter fun v => 1 ≤ rem0 v ∧ rem0 v = av0 v
  have hT0_0_sub : T0_0 ⊆ (Ball ∩ ctx.W a0.castSucc) ∪ (D1ou ∩ ctx.W a0.castSucc) ∪ (T5u ∩ ctx.W a0.castSucc) := by
    intro v hv
    have hvAW := (mem_filter.mp hv).1; have h1r := (mem_filter.mp hv).2.1; have hrav := (mem_filter.mp hv).2.2
    have hmem := (hrem0_inv v (mem_inter.mp hvAW).1).2 ⟨hrav, h1r⟩
    rcases mem_union.mp hmem with hBD | hT
    · rcases mem_union.mp hBD with hB | hD
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, (mem_inter.mp hvAW).2⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hD, (mem_inter.mp hvAW).2⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hT, (mem_inter.mp hvAW).2⟩)
  have hT0_0_le2 : T0_0.card ≤ 2 :=
    (card_le_card hT0_0_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _ |>.trans hF0_le2))
  have hUsed0_e2 : ∀ e ∈ Used0, e.card = 2 := fun e he => by
    rcases mem_union.mp he with h1 | h2
    · exact (mem_filter.mp (mem_filter.mp (hMr1K h1)).1).2
    · exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hMr2K h2)).1).1).2
  have hT0_0_cov : ∃ M0 ⊆ ctx.K a0.castSucc \ Used0,
      (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧ T0_0 ⊆ M0.biUnion id := by
    refine matching_cover_2_deg2 (ctx.K a0.castSucc \ Used0)
      (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2) T0_0 hT0_0_le2 fun v hv => ?_
    have h1r := (mem_filter.mp hv).2.1
    have h1 := hdeg_step a0 hSa0 Used0 rem0 v (mem_filter.mp hv).1 h1r (by dsimp only [rem0] at h1r ⊢; omega)
    omega
  obtain ⟨Ma0, hMa0E, hMa0m, hMa0_T0, hMa0_T01_le1, hMa0_Fut_le1, hMa0_cov2, hMa0_drop2⟩ :=
    ctx.T3_small_step hOA a0 hSa0 t5 ht5_3 hS5_eq Used0 hUsed0_e2 rem0
      (fun v _ h1 => by dsimp only [rem0, need0] at h1 ⊢; omega) av0 (fun v hv => (hrem0_inv v (mem_inter.mp hv).1).1)
      (ctx.W a1.castSucc ∪ ctx.W a2.castSucc)
      (fun v hvAW hvF hvnt5 => by
        have hvW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hS5_eq ▸ hvnt5⟩
        dsimp only [av0, inW]; rw [if_pos (mem_inter.mp hvAW).2, if_pos hvW5]
        rcases mem_union.mp hvF with h1 | h2
        · rw [if_pos h1]; omega
        · rw [if_pos h2]; omega)
      (fun v hvAW _ hav1 => ht5_of_av1 a0 av0 (fun x => by dsimp only [av0]; omega) v hvAW hav1)
      hT0_0_cov
  let Used1 := Used0 ∪ Ma0
  let rem1 : Fin 13 → ℕ := fun v => need0 v - (Used1.filter fun e => v ∈ e).card
  have hUsed0_disj_a0 : Disjoint Used0 Ma0 := disjoint_left.mpr fun e hU hM => (mem_sdiff.mp (hMa0E hM)).2 hU
  have hrem1_step : ∀ v : Fin 13, rem1 v = rem0 v - (if v ∈ Ma0.biUnion id then 1 else 0) := fun v => by
    dsimp only [rem1, rem0, Used1]; rw [hUsed_add Used0 Ma0 hUsed0_disj_a0 hMa0m v]; omega
  -- Define Miss0 = vertices in (T0_0 ∪ T1_0 ∪ T2_0) ∩ (W a1 ∪ W a2) missed by Ma0 (card ≤ 1)!
  let U_0 := (ctx.Act ∩ ctx.W a0.castSucc).filter fun v => 1 ≤ rem0 v
  let T1_0 := U_0.filter fun v => rem0 v + 1 = av0 v ∧ v ∈ t5
  let T2_0 := U_0.filter fun v => rem0 v + 1 = av0 v ∧ v ∉ t5
  let Miss0 := ((T0_0 ∪ T1_0 ∪ T2_0) ∩ (ctx.W a1.castSucc ∪ ctx.W a2.castSucc)) \ Ma0.biUnion id
  have hMiss0_le1 : Miss0.card ≤ 1 := by
    have heq : T0_0 = U_0.filter fun v => rem0 v = av0 v := by ext v; simp only [T0_0, U_0, mem_filter, and_assoc]
    simpa only [Miss0, heq] using hMa0_Fut_le1
  have hrem1_inv : ∀ v ∈ ctx.Act, rem1 v ≤ av1 v ∧
      (rem1 v = av1 v ∧ 1 ≤ rem1 v → v ∈ Ball ∪ D1ou ∪ T5u ∨ (v ∈ ctx.W a1.castSucc ∪ ctx.W a2.castSucc → v ∈ Miss0)) := by
    intro v hvA
    have h0 := (hrem0_inv v hvA).1
    have hst := hrem1_step v
    have hav_eq : av0 v = av1 v + inW a0.castSucc v := by dsimp only [av0, av1]; omega
    by_cases hvW0 : v ∈ ctx.W a0.castSucc
    · by_cases hvM0 : v ∈ Ma0.biUnion id
      · rw [if_pos hvM0] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW0] at hav_eq
        refine ⟨by omega, fun ⟨heq, hpos⟩ => Or.inl ((hrem0_inv v hvA).2 ⟨by omega, by omega⟩)⟩
      · rw [if_neg hvM0] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW0] at hav_eq
        have hne_T0 : ¬ (1 ≤ rem0 v ∧ rem0 v = av0 v) := fun ⟨h1, h2⟩ =>
          hvM0 (hMa0_T0 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW0⟩, h1⟩, h2⟩))
        refine ⟨by omega, fun ⟨heq, hpos⟩ => Or.inr fun hvF => ?_⟩
        have hrem0_1 : rem0 v + 1 = av0 v := by omega
        have hvU0 : v ∈ U_0 := mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW0⟩, by omega⟩
        refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_, hvF⟩, hvM0⟩
        by_cases hvt5 : v ∈ t5
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvU0, hrem0_1, hvt5⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hvU0, hrem0_1, hvt5⟩)
    · have hvM0 : v ∉ Ma0.biUnion id := fun hm => by
        obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
        exact hvW0 (mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa0E he)).1).2 hve hS⟩)
      rw [if_neg hvM0] at hst; dsimp only [inW] at hav_eq; rw [if_neg hvW0] at hav_eq
      refine ⟨by omega, fun ⟨heq, hpos⟩ => Or.inl ((hrem0_inv v hvA).2 ⟨by omega, by omega⟩)⟩
  -- ==================== STEP 1: SMALL STAR a1 ====================
  let T0_1 := (ctx.Act ∩ ctx.W a1.castSucc).filter fun v => 1 ≤ rem1 v ∧ rem1 v = av1 v
  have hT0_1_sub : T0_1 ⊆ ((Ball ∩ ctx.W a1.castSucc) ∪ (D1ou ∩ ctx.W a1.castSucc) ∪ (T5u ∩ ctx.W a1.castSucc)) ∪ Miss0 := by
    intro v hv
    have hvAW := (mem_filter.mp hv).1; have h1r := (mem_filter.mp hv).2.1; have hrav := (mem_filter.mp hv).2.2
    rcases (hrem1_inv v (mem_inter.mp hvAW).1).2 ⟨hrav, h1r⟩ with hmem | hmiss
    · apply mem_union_left
      rcases mem_union.mp hmem with hBD | hT
      · rcases mem_union.mp hBD with hB | hD
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, (mem_inter.mp hvAW).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hD, (mem_inter.mp hvAW).2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hT, (mem_inter.mp hvAW).2⟩)
    · exact mem_union_right _ (hmiss (mem_union_left _ (mem_inter.mp hvAW).2))
  have hT0_1_le3 : T0_1.card ≤ 3 :=
    (card_le_card hT0_1_sub).trans ((card_union_le _ _).trans (by
      have h1 := (card_union_le ((Ball ∩ ctx.W a1.castSucc) ∪ (D1ou ∩ ctx.W a1.castSucc)) (T5u ∩ ctx.W a1.castSucc)).trans
        (Nat.add_le_add_right (card_union_le _ _) _)
      omega))
  have hT0_1_cov : ∃ M0 ⊆ ctx.K a1.castSucc \ Used1,
      (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧ T0_1 ⊆ M0.biUnion id := by
    refine ctx.T3_cover_T0_of_le3 a1 hSa1 t5 ht5L (ctx.K a1.castSucc \ Used1) sdiff_subset T0_1
      (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2) hT0_1_le3 ?_ ?_ ?_
    · intro v hv
      have h1r := (mem_filter.mp hv).2.1
      have h1 := hdeg_step a1 hSa1 Used1 rem1 v (mem_filter.mp hv).1 h1r (by dsimp only [rem1] at h1r ⊢; omega)
      omega
    · intro v hv hd2
      have h1r := (mem_filter.mp hv).2.1; have hrav := (mem_filter.mp hv).2.2
      have h1 := hdeg_step a1 hSa1 Used1 rem1 v (mem_filter.mp hv).1 h1r (by dsimp only [rem1] at h1r ⊢; omega)
      exact ht5_of_av1 a1 av1 (fun x => by dsimp only [av1]; omega) v (mem_filter.mp hv).1 (by omega)
    · intro hcard3
      -- If T0_1.card = 3, since Miss0.card ≤ 1, T0_1 contains a vertex of (Ball ∪ D1ou) ∩ W a1 (because if T5u.Nonempty then T0_1.card ≤ 1 + 1 = 2!)
      have hT5u_em : T5u = ∅ := by
        by_contra hne
        have ⟨hB1, _, hD0⟩ := hRegD (nonempty_iff_ne_empty.mpr hne)
        have hTle : (T5u ∩ ctx.W a1.castSucc).card ≤ 1 := by
          have : (Ball ∩ ctx.W a1.castSucc).card = 0 := by rw [hB1, card_empty]
          have : (D1ou ∩ ctx.W a1.castSucc).card = 0 := by rw [hD0]; simp
          -- Actually T5u.card = 1 from hreg!
          rcases hreg with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _, _, _⟩ | ⟨h1, _, _, _, _, _⟩
          · exact absurd h0 hne
          · exact absurd h0 hne
          · exact absurd h0 hne
          · exact (card_le_card inter_subset_left).trans (le_of_eq h1)
        have hle2 : T0_1.card ≤ 2 := (card_le_card hT0_1_sub).trans ((card_union_le _ _).trans (by
          rw [hB1, hD0]; simp; omega))
        omega
      have hex_BD : (T0_1 \ Miss0).Nonempty := card_pos.mp (by
        have hsp := card_sdiff_add_card_inter T0_1 Miss0
        have hi : (T0_1 ∩ Miss0).card ≤ Miss0.card := card_le_card inter_subset_right
        omega)
      obtain ⟨b, hb⟩ := hex_BD
      have hbT := (mem_sdiff.mp hb).1; have hbnM := (mem_sdiff.mp hb).2
      have hbBD : b ∈ Ball ∪ D1ou := by
        have h := hT0_1_sub hbT
        rcases mem_union.mp h with h1 | h2
        · rcases mem_union.mp h1 with hBD | hT
          · rcases mem_union.mp hBD with hB | hD
            · exact mem_union_left _ (mem_inter.mp hB).1
            · exact mem_union_right _ (mem_inter.mp hD).1
          · exact absurd (hT5u_em ▸ (mem_inter.mp hT).1) (notMem_empty _)
        · exact absurd h2 hbnM
      have hrem1_b : 2 ≤ rem1 b := by
        rcases mem_union.mp hbBD with hB | hD
        · have hbW1 := (mem_inter.mp (mem_filter.mp hbT).1).2
          have hbn0 : b ∉ Ma0.biUnion id := fun hm => by
            have hbW0 : b ∈ ctx.W a0.castSucc := by
              obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hm
              exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa0E he)).1).2 hbe hS⟩
            rcases hBall_in_pair a0 a1 a2 ha_eq ha01 ha02 ha12 b hB with ⟨hs1, _, _⟩ | ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩
            · exact (mem_sdiff.mp hbW1).2 hs1
            · exact (mem_sdiff.mp hbW0).2 hs0
            · exact (mem_sdiff.mp hbW0).2 hs0
          rw [hrem1_step b, if_neg hbn0]; exact hrem0_ge2_BD b (mem_union_left _ hB)
        · have hdv1 := (mem_filter.mp hD).2.1; have hvA := (mem_inter.mp (mem_filter.mp hD).1).1
          have hvO := (mem_inter.mp (mem_filter.mp hD).1).2; have hvnU := (mem_filter.mp hD).2.2.2.2.2
          have h0 : (Used0.filter fun e => b ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he =>
            hvnU (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩))
          have hr0 : rem0 b = 3 := by dsimp only [rem0, need0]; rw [hdv1, if_pos (mem_inter.mpr ⟨hvO, hvA⟩), h0]
          rw [hrem1_step b, hr0]; split_ifs <;> omega
      have hdb := hdeg_step a1 hSa1 Used1 rem1 b (mem_filter.mp hbT).1 (by omega) (by dsimp only [rem1] at hrem1_b ⊢; omega)
      exact ⟨b, hbT, by omega⟩
  have hUsed1_e2 : ∀ e ∈ Used1, e.card = 2 := fun e he => by
    rcases mem_union.mp he with h0 | h1
    · exact hUsed0_e2 e h0
    · exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hMa0E h1)).1).1).2
  obtain ⟨Ma1, hMa1E, hMa1m, hMa1_T0, hMa1_T01_le1, hMa1_Fut_le1, hMa1_cov2, hMa1_drop2⟩ :=
    ctx.T3_small_step hOA a1 hSa1 t5 ht5_3 hS5_eq Used1 hUsed1_e2 rem1
      (fun v _ h1 => by dsimp only [rem1, need0] at h1 ⊢; omega) av1 (fun v hv => (hrem1_inv v (mem_inter.mp hv).1).1)
      (ctx.W a2.castSucc)
      (fun v hvAW hvF hvnt5 => by
        have hvW5 : v ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hS5_eq ▸ hvnt5⟩
        dsimp only [av1, inW]; rw [if_pos (mem_inter.mp hvAW).2, if_pos hvF, if_pos hvW5])
      (fun v hvAW _ hav1 => ht5_of_av1 a1 av1 (fun x => by dsimp only [av1]; omega) v hvAW hav1)
      hT0_1_cov
  let Used2 := Used1 ∪ Ma1
  let rem2 : Fin 13 → ℕ := fun v => need0 v - (Used2.filter fun e => v ∈ e).card
  have hUsed1_disj_a1 : Disjoint Used1 Ma1 := disjoint_left.mpr fun e hU hM => (mem_sdiff.mp (hMa1E hM)).2 hU
  have hrem2_step : ∀ v : Fin 13, rem2 v = rem1 v - (if v ∈ Ma1.biUnion id then 1 else 0) := fun v => by
    dsimp only [rem2, rem1, Used2]; rw [hUsed_add Used1 Ma1 hUsed1_disj_a1 hMa1m v]; omega
  let U_1 := (ctx.Act ∩ ctx.W a1.castSucc).filter fun v => 1 ≤ rem1 v
  let T1_1 := U_1.filter fun v => rem1 v + 1 = av1 v ∧ v ∈ t5
  let T2_1 := U_1.filter fun v => rem1 v + 1 = av1 v ∧ v ∉ t5
  let Miss1 := ((T0_1 ∪ T1_1 ∪ T2_1) ∩ ctx.W a2.castSucc) \ Ma1.biUnion id
  have hMiss1_le1 : Miss1.card ≤ 1 := by
    have heq : T0_1 = U_1.filter fun v => rem1 v = av1 v := by ext v; simp only [T0_1, U_1, mem_filter, and_assoc]
    simpa only [Miss1, heq] using hMa1_Fut_le1
  have hrem2_inv : ∀ v ∈ ctx.Act, rem2 v ≤ av2 v ∧
      (rem2 v = av2 v ∧ 1 ≤ rem2 v → v ∈ Ball ∪ D1ou ∪ T5u ∨ (v ∈ ctx.W a2.castSucc → v ∈ Miss0 ∪ Miss1)) := by
    intro v hvA
    have h1 := (hrem1_inv v hvA).1
    have hst := hrem2_step v
    have hav_eq : av1 v = av2 v + inW a1.castSucc v := by dsimp only [av1, av2]; omega
    by_cases hvW1 : v ∈ ctx.W a1.castSucc
    · by_cases hvM1 : v ∈ Ma1.biUnion id
      · rw [if_pos hvM1] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW1] at hav_eq
        refine ⟨by omega, fun ⟨heq, hpos⟩ => ?_⟩
        rcases (hrem1_inv v hvA).2 ⟨by omega, by omega⟩ with hmem | hmiss
        · exact Or.inl hmem
        · exact Or.inr fun hvW2 => mem_union_left _ (hmiss (mem_union_right _ hvW2))
      · rw [if_neg hvM1] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW1] at hav_eq
        have hne_T0 : ¬ (1 ≤ rem1 v ∧ rem1 v = av1 v) := fun ⟨h1', h2'⟩ =>
          hvM1 (hMa1_T0 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW1⟩, h1'⟩, h2'⟩))
        refine ⟨by omega, fun ⟨heq, hpos⟩ => Or.inr fun hvW2 => mem_union_right _ ?_⟩
        have hrem1_1 : rem1 v + 1 = av1 v := by omega
        have hvU1 : v ∈ U_1 := mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW1⟩, by omega⟩
        refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_, hvW2⟩, hvM1⟩
        by_cases hvt5 : v ∈ t5
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvU1, hrem1_1, hvt5⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hvU1, hrem1_1, hvt5⟩)
    · have hvM1 : v ∉ Ma1.biUnion id := fun hm => by
        obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
        exact hvW1 (mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa1E he)).1).2 hve hS⟩)
      rw [if_neg hvM1] at hst; dsimp only [inW] at hav_eq; rw [if_neg hvW1] at hav_eq
      refine ⟨by omega, fun ⟨heq, hpos⟩ => ?_⟩
      rcases (hrem1_inv v hvA).2 ⟨by omega, by omega⟩ with hmem | hmiss
      · exact Or.inl hmem
      · exact Or.inr fun hvW2 => mem_union_left _ (hmiss (mem_union_right _ hvW2))
  -- ==================== STEP 2: SMALL STAR a2 ====================
  let T0_2 := (ctx.Act ∩ ctx.W a2.castSucc).filter fun v => 1 ≤ rem2 v ∧ rem2 v = av2 v
  have hT0_2_sub : T0_2 ⊆ ((Ball ∩ ctx.W a2.castSucc) ∪ (D1ou ∩ ctx.W a2.castSucc) ∪ (T5u ∩ ctx.W a2.castSucc)) ∪ (Miss0 ∪ Miss1) := by
    intro v hv
    have hvAW := (mem_filter.mp hv).1; have h1r := (mem_filter.mp hv).2.1; have hrav := (mem_filter.mp hv).2.2
    rcases (hrem2_inv v (mem_inter.mp hvAW).1).2 ⟨hrav, h1r⟩ with hmem | hmiss
    · apply mem_union_left
      rcases mem_union.mp hmem with hBD | hT
      · rcases mem_union.mp hBD with hB | hD
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, (mem_inter.mp hvAW).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hD, (mem_inter.mp hvAW).2⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hT, (mem_inter.mp hvAW).2⟩)
    · exact mem_union_right _ (hmiss (mem_inter.mp hvAW).2)
  have hT0_2_le3 : T0_2.card ≤ 3 :=
    (card_le_card hT0_2_sub).trans ((card_union_le _ _).trans (by
      have h1 := (card_union_le ((Ball ∩ ctx.W a2.castSucc) ∪ (D1ou ∩ ctx.W a2.castSucc)) (T5u ∩ ctx.W a2.castSucc)).trans
        (Nat.add_le_add_right (card_union_le _ _) _)
      have h2 := card_union_le Miss0 Miss1
      omega))
  have hT0_2_cov : ∃ M0 ⊆ ctx.K a2.castSucc \ Used2,
      (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧ T0_2 ⊆ M0.biUnion id := by
    refine ctx.T3_cover_T0_of_le3 a2 hSa2 t5 ht5L (ctx.K a2.castSucc \ Used2) sdiff_subset T0_2
      (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2) hT0_2_le3 ?_ ?_ ?_
    · intro v hv
      have h1r := (mem_filter.mp hv).2.1
      have h1 := hdeg_step a2 hSa2 Used2 rem2 v (mem_filter.mp hv).1 h1r (by dsimp only [rem2] at h1r ⊢; omega)
      omega
    · intro v hv hd2
      have h1r := (mem_filter.mp hv).2.1; have hrav := (mem_filter.mp hv).2.2
      have h1 := hdeg_step a2 hSa2 Used2 rem2 v (mem_filter.mp hv).1 h1r (by dsimp only [rem2] at h1r ⊢; omega)
      exact ht5_of_av1 a2 av2 (fun x => by dsimp only [av2]; omega) v (mem_filter.mp hv).1 (by omega)
    · intro hcard3
      -- When T0_2.card = 3:
      -- If T5u = ∅, then T0_2 \ (Miss0 ∪ Miss1) is nonempty, containing b ∈ (Ball ∪ D1ou) ∩ W a2 with rem2 b ≥ 2 → deg ≥ 3!
      -- If T5u.Nonempty (Regime D: Ball ∩ W a1 = Ball ∩ W a2 = ∅, D1ou = ∅), then if ALL 3 vertices of T0_2 had deg = 2,
      -- all 3 would be in t5 with d3 = 2, v ∈ Vstar, so vB ∈ Miss0 has vB ∉ W a1, vC ∈ Miss1 has vC ∉ W a0, and c* ∈ T5u
      -- is outside W a0 or W a1, making |T0_0 ∪ T1_0| ≤ 2 or |T0_1 ∪ T1_1| ≤ 2, contradicting hMa0_cov2 / hMa1_cov2!
      by_cases hT5ne : T5u.Nonempty
      · by_contra hno3; push Not at hno3
        have hall_deg2 : ∀ v ∈ T0_2, ((ctx.K a2.castSucc \ Used2).filter fun e => v ∈ e).card = 2 := fun v hv => by
          have h2 := (mem_filter.mp hv).2.1
          have h1 := hdeg_step a2 hSa2 Used2 rem2 v (mem_filter.mp hv).1 h2 (by dsimp only [rem2] at h2 ⊢; omega)
          have h3 := hno3 v hv; omega
        have hall_t5 : T0_2 ⊆ t5 := fun v hv => by
          have h2 := (mem_filter.mp hv).2.1; have h3 := (mem_filter.mp hv).2.2; have h4 := hall_deg2 v hv
          have h1 := hdeg_step a2 hSa2 Used2 rem2 v (mem_filter.mp hv).1 h2 (by dsimp only [rem2] at h2 ⊢; omega)
          exact ht5_of_av1 a2 av2 (fun x => by dsimp only [av2]; omega) v (mem_filter.mp hv).1 (by omega)
        have hT02_eq_t5 : T0_2 = t5 := eq_of_subset_of_card_le hall_t5 (by rw [hcard3, ht5_3])
        have ⟨hB1, hB2, hD0⟩ := hRegD hT5ne
        have ⟨hT1, _, _, ht5_W1, ht5_W2, hBall_of_ge2⟩ : T5u.card = 1 ∧ D1ou = ∅ ∧ Ball.card ≤ 1 ∧
            t5 ⊆ ctx.W r1.castSucc ∧ t5 ⊆ ctx.W r2.castSucc ∧
            (2 ≤ ((t5 ∩ ctx.Act).filter fun v => ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar)).card → Ball = ∅) := by
          rcases hreg with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | h4
          · have h0 : T5u = ∅ := h0; exact absurd (h0 ▸ hT5ne) Finset.not_nonempty_empty
          · have h0 : T5u = ∅ := h0; exact absurd (h0 ▸ hT5ne) Finset.not_nonempty_empty
          · have h0 : T5u = ∅ := h0; exact absurd (h0 ▸ hT5ne) Finset.not_nonempty_empty
          · exact h4
        -- T0_2 = t5 (card 3) ⊆ (T5u ∩ W a2) ∪ Miss0 ∪ Miss1, each card ≤ 1, so each has card = 1 and they partition t5!
        have hsub3 : t5 ⊆ (T5u ∩ ctx.W a2.castSucc) ∪ Miss0 ∪ Miss1 := by
          rw [← hT02_eq_t5]
          intro v hv; have h := hT0_2_sub hv
          rw [hB2, hD0] at h; simp only [empty_inter, empty_union] at h
          rcases mem_union.mp h with h1 | h2
          · exact mem_union_left _ (mem_union_left _ h1)
          · rcases mem_union.mp h2 with hm0 | hm1
            · exact mem_union_left _ (mem_union_right _ hm0)
            · exact mem_union_right _ hm1
        have hT5_a2_le1 : (T5u ∩ ctx.W a2.castSucc).card ≤ 1 := (card_le_card inter_subset_left).trans (le_of_eq hT1)
        have h3_eq : (T5u ∩ ctx.W a2.castSucc).card = 1 ∧ Miss0.card = 1 ∧ Miss1.card = 1 := by
          have h1 := (card_le_card hsub3).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          omega
        obtain ⟨cS, hcS_eq⟩ := card_eq_one.mp h3_eq.1
        obtain ⟨vB, hvB_eq⟩ := card_eq_one.mp h3_eq.2.1
        obtain ⟨vC, hvC_eq⟩ := card_eq_one.mp h3_eq.2.2
        have hcS_in : cS ∈ T5u ∩ ctx.W a2.castSucc := hcS_eq.symm ▸ mem_singleton_self _
        have hvB_in : vB ∈ Miss0 := hvB_eq.symm ▸ mem_singleton_self _
        have hvC_in : vC ∈ Miss1 := hvC_eq.symm ▸ mem_singleton_self _
        have ht5_sub_trip : t5 ⊆ {cS, vB, vC} := fun v hv => by
          have h := hsub3 hv; rw [hcS_eq, hvB_eq, hvC_eq] at h
          simp only [mem_union, mem_singleton, mem_insert] at h ⊢
          rcases h with (rfl | rfl) | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have ht5_eq_trip : t5 = {cS, vB, vC} := eq_of_subset_of_card_le ht5_sub_trip (by
          have := (card_insert_le cS {vB, vC}).trans (Nat.add_le_add_right (card_le_two (a := vB) (b := vC)) 1); omega)
        have hdist3 : cS ≠ vB ∧ cS ≠ vC ∧ vB ≠ vC := by
          have hc : ({cS, vB, vC} : Finset (Fin 13)).card = 3 := by rw [← ht5_eq_trip, ht5_3]
          refine ⟨fun h => by rw [h, insert_eq_of_mem (by simp)] at hc; have := card_le_two (a := vB) (b := vC); omega,
                  fun h => by rw [h, insert_eq_of_mem (by simp)] at hc; have := card_le_two (a := vB) (b := vC); omega,
                  fun h => by rw [h, pair_eq_singleton] at hc; have := card_le_two (a := cS) (b := vC); omega⟩
        have hcS_T5u : cS ∈ T5u := (mem_inter.mp hcS_in).1
        have hT5u_eq : T5u = {cS} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcS_T5u) (by rw [card_singleton, hT1])).symm
        have hvB_nM0 : vB ∉ Ma0.biUnion id := (mem_sdiff.mp hvB_in).2
        have hvC_nM1 : vC ∉ Ma1.biUnion id := (mem_sdiff.mp hvC_in).2
        have hvB_t5 : vB ∈ t5 := by rw [ht5_eq_trip]; simp
        have hvC_t5 : vC ∈ t5 := by rw [ht5_eq_trip]; simp
        have hcS_t5 : cS ∈ t5 := by rw [ht5_eq_trip]; simp
        -- Step A: Show vC ∈ T1_1 and vB ∈ T1_0!
        have hvC_T11 : vC ∈ T1_1 := by
          have h1 := (mem_inter.mp (mem_sdiff.mp hvC_in).1).1
          rcases mem_union.mp h1 with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1'
            · exfalso; exact hvC_nM1 (hMa1_T0 (by simpa only [T0_1, U_1, mem_filter, and_assoc] using h0))
            · exact h1'
          · exact absurd hvC_t5 (mem_filter.mp h2).2.2
        have hvB_T10 : vB ∈ T1_0 := by
          have h1 := (mem_inter.mp (mem_sdiff.mp hvB_in).1).1
          rcases mem_union.mp h1 with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1'
            · exfalso; exact hvB_nM0 (hMa0_T0 (by simpa only [T0_0, U_0, mem_filter, and_assoc] using h0))
            · exact h1'
          · exact absurd hvB_t5 (mem_filter.mp h2).2.2
        -- Step B: Both cS ∈ W a1 AND vB ∈ W a1 (else |T0_1 ∪ T1_1| ≤ 2 → hMa1_cov2 covers vC!)
        have hT01_sub_t5 : T0_1 ∪ T1_1 ⊆ t5 ∩ ctx.W a1.castSucc := by
          intro v hv
          rcases mem_union.mp hv with h0 | h1
          · have hvW1 := (mem_inter.mp (mem_filter.mp h0).1).2
            have hs := hT0_1_sub h0
            rw [hB1, hD0, hT5u_eq, hvB_eq] at hs; simp only [empty_inter, empty_union] at hs
            rcases mem_union.mp hs with hcs | hvb
            · exact mem_inter.mpr ⟨(mem_singleton.mp (mem_inter.mp hcs).1) ▸ hcS_t5, hvW1⟩
            · exact mem_inter.mpr ⟨(mem_singleton.mp hvb) ▸ hvB_t5, hvW1⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_inter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2⟩
        have hW1_both : cS ∈ ctx.W a1.castSucc ∧ vB ∈ ctx.W a1.castSucc := by
          have hcard_ge3 : 3 ≤ (t5 ∩ ctx.W a1.castSucc).card := by
            by_contra hlt
            have hle2 : ((U_1.filter fun v => rem1 v = av1 v) ∪ T1_1).card ≤ 2 := by
              have heq : U_1.filter (fun v => rem1 v = av1 v) = T0_1 := by ext v; simp [T0_1, U_1, and_assoc]
              rw [heq]; exact (card_le_card hT01_sub_t5).trans (by omega)
            have hcov := hMa1_cov2 hle2
            exact hvC_nM1 (hcov (mem_union_right _ hvC_T11))
          have heq := eq_of_subset_of_card_le (inter_subset_left (s₁ := t5) (s₂ := ctx.W a1.castSucc)) (by omega)
          have hsubW1 : t5 ⊆ ctx.W a1.castSucc := heq ▸ inter_subset_right
          exact ⟨hsubW1 hcS_t5, hsubW1 hvB_t5⟩
        -- Step C: Since vB ∈ W a0 ∩ W a1 ∩ W a2 (and vB ∈ T1_0), rem0 vB = 2 ⇒ vB ∈ T5all ⇒ 2 ≤ T5all.card ⇒ Ball = ∅!
        have hvB_W0 : vB ∈ ctx.W a0.castSucc := (mem_inter.mp (mem_filter.mp (mem_filter.mp hvB_T10).1).1).2
        have hvB_W2 : vB ∈ ctx.W a2.castSucc := (mem_inter.mp (mem_filter.mp (hT02_eq_t5.symm ▸ hvB_t5)).1).2
        have hvB_A : vB ∈ ctx.Act := (mem_inter.mp (mem_filter.mp (mem_filter.mp hvB_T10).1).1).1
        have hvB_av0 : av0 vB = 3 := by
          have hW5 : vB ∉ ctx.W 5 := fun hw => (mem_sdiff.mp hw).2 (hS5_eq ▸ hvB_t5)
          dsimp only [av0, inW]; rw [if_pos hvB_W0, if_pos hW1_both.2, if_pos hvB_W2, if_neg hW5]
        have hvB_d3_1 : ctx.d3 vB = 1 := by
          have htot := hav_tot vB hvB_A
          have h1 : vB ∈ ctx.W r1.castSucc := ht5_W1 hvB_t5
          have h2 : vB ∈ ctx.W r2.castSucc := ht5_W2 hvB_t5
          dsimp only [inW] at htot; rw [if_pos h1, if_pos h2, hvB_av0] at htot; omega
        have hBall_em : Ball = ∅ := by
          apply hBall_of_ge2
          have hsub2 : ({cS, vB} : Finset (Fin 13)) ⊆ (t5 ∩ ctx.Act).filter fun v => ctx.d3 v = 1 ∨ (ctx.d3 v = 2 ∧ v ∈ ctx.Vstar) :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp hcS_T5u).1, (mem_filter.mp hcS_T5u).2.1⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_inter.mpr ⟨hvB_t5, hvB_A⟩, Or.inl hvB_d3_1⟩))
          exact (by rw [card_pair hdist3.1] : 2 ≤ ({cS, vB} : Finset (Fin 13)).card).trans (card_le_card hsub2)
        -- Step D: Since Ball = ∅ and D1ou = ∅, BOTH cS ∈ W a0 AND vC ∈ W a0 (else |T0_0 ∪ T1_0| ≤ 2 → hMa0_cov2 covers vB!)
        have hT00_sub_t5 : T0_0 ∪ T1_0 ⊆ t5 ∩ ctx.W a0.castSucc := by
          intro v hv
          rcases mem_union.mp hv with h0 | h1
          · have hvW0 := (mem_inter.mp (mem_filter.mp h0).1).2
            have hs := hT0_0_sub h0
            rw [hBall_em, hD0, hT5u_eq] at hs; simp only [empty_inter, empty_union] at hs
            exact mem_inter.mpr ⟨(mem_singleton.mp (mem_inter.mp hs).1) ▸ hcS_t5, hvW0⟩
          · exact mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_inter.mp (mem_filter.mp (mem_filter.mp h1).1).1).2⟩
        have hW0_both : cS ∈ ctx.W a0.castSucc ∧ vC ∈ ctx.W a0.castSucc := by
          have hcard_ge3 : 3 ≤ (t5 ∩ ctx.W a0.castSucc).card := by
            by_contra hlt
            have hle2 : ((U_0.filter fun v => rem0 v = av0 v) ∪ T1_0).card ≤ 2 := by
              have heq : U_0.filter (fun v => rem0 v = av0 v) = T0_0 := by ext v; simp [T0_0, U_0, and_assoc]
              rw [heq]; exact (card_le_card hT00_sub_t5).trans (by omega)
            have hcov := hMa0_cov2 hle2
            exact hvB_nM0 (hcov (mem_union_right _ hvB_T10))
          have heq := eq_of_subset_of_card_le (inter_subset_left (s₁ := t5) (s₂ := ctx.W a0.castSucc)) (by omega)
          have hsubW0 : t5 ⊆ ctx.W a0.castSucc := heq ▸ inter_subset_right
          exact ⟨hsubW0 hcS_t5, hsubW0 hvC_t5⟩
        -- Step E: Now ALL THREE vertices of t5 = {cS, vB, vC} lie in W r1 ∩ W r2 ∩ W a0 ∩ W a1 ∩ W a2,
        -- hence have d3 = 1 and ∉ Vstar (since v0 ∉ t5!), so t5 ⊆ ctx.Out (card 2), contradiction!
        have ht5_sub_Out : t5 ⊆ ctx.Out := by
          intro v hvt5
          have hvT2 : v ∈ T0_2 := hT02_eq_t5.symm ▸ hvt5
          have hvA := (mem_inter.mp (mem_filter.mp hvT2).1).1
          have hvW2 := (mem_inter.mp (mem_filter.mp hvT2).1).2
          have hvW0 : v ∈ ctx.W a0.castSucc := by
            rw [ht5_eq_trip] at hvt5; simp only [mem_insert, mem_singleton] at hvt5
            rcases hvt5 with rfl | rfl | rfl; exact hW0_both.1; exact hvB_W0; exact hW0_both.2
          have hvW1 : v ∈ ctx.W a1.castSucc := by
            rw [ht5_eq_trip] at hvt5; simp only [mem_insert, mem_singleton] at hvt5
            rcases hvt5 with rfl | rfl | rfl; exact hW1_both.1; exact hW1_both.2
            exact (mem_inter.mp (mem_filter.mp (mem_filter.mp hvC_T11).1).1).2
          have hvW5 : v ∉ ctx.W 5 := fun hw => (mem_sdiff.mp hw).2 (hS5_eq ▸ hvt5)
          have htot := hav_tot v hvA
          have hdv1 : ctx.d3 v = 1 := by
            dsimp only [av0, inW] at htot
            rw [if_pos (ht5_W1 hvt5), if_pos (ht5_W2 hvt5), if_pos hvW0, if_pos hvW1, if_pos hvW2, if_neg hvW5] at htot
            omega
          have hvv0 : v ≠ ctx.v0 := fun h => hv0_t5 (h ▸ hvt5)
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvv0, mem_univ _⟩, fun hvV => ?_⟩
          obtain ⟨cv, _, hvcv⟩ := mem_biUnion.mp hvV
          have hne_st : ctx.sOf cv ≠ t5 := fun h => hv0_t5 (h ▸ ctx.hsOf_v0 cv)
          have hsub2 : ({ctx.sOf cv, t5} : Finset (Finset (Fin 13))) ⊆ ctx.L3.filter fun b => v ∈ b :=
            insert_subset (mem_filter.mpr ⟨ctx.hsOf_mem cv, (mem_erase.mp hvcv).2⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht5L, hvt5⟩))
          have := card_le_card hsub2; rw [card_pair hne_st] at this
          change (ctx.L3.filter fun b => v ∈ b).card = 1 at hdv1; omega
        have := (card_le_card ht5_sub_Out).trans (le_of_eq ctx.out_card_eq_two)
        omega
      · have hT5em : T5u = ∅ := not_nonempty_iff_eq_empty.mp hT5ne
        have hex_BD : (T0_2 \ (Miss0 ∪ Miss1)).Nonempty := card_pos.mp (by
          have hsp := card_sdiff_add_card_inter T0_2 (Miss0 ∪ Miss1)
          have hi : (T0_2 ∩ (Miss0 ∪ Miss1)).card ≤ (Miss0 ∪ Miss1).card := card_le_card inter_subset_right
          have hu := card_union_le Miss0 Miss1; omega)
        obtain ⟨b, hb⟩ := hex_BD
        have hbT := (mem_sdiff.mp hb).1; have hbnM := (mem_sdiff.mp hb).2
        have hbBD : b ∈ Ball ∪ D1ou := by
          have h := hT0_2_sub hbT
          rcases mem_union.mp h with h1 | h2
          · rcases mem_union.mp h1 with hBD | hT
            · rcases mem_union.mp hBD with hB | hD
              · exact mem_union_left _ (mem_inter.mp hB).1
              · exact mem_union_right _ (mem_inter.mp hD).1
            · exact absurd (hT5em ▸ (mem_inter.mp hT).1) (notMem_empty _)
          · exact absurd h2 hbnM
        -- Since b ∈ Ball ∪ D1ou and b ∈ W a2:
        -- If b ∈ Ball: b ∉ W a0 and b ∉ W a1 -> b ∉ Ma0, Ma1 -> rem2 b = rem0 b = 2!
        -- If b ∈ D1ou: b has rem0 b = 3, and in Regime B (D1ou.card = 1), wait: could BOTH Ma0 AND Ma1 have hit b ∈ D1ou (dropping rem2 b from 3 to 1)?!
        -- WAIT A SECOND!! CHECK THAT!!
        -- If b ∈ D1ou (d3 b = 1, b ∈ Out ⊆ tight2): rem0 b = 3, av0 b = 3 (b ∈ W 5 and 2 of {W a0, W a1, W a2})!
        -- Because d3 b = 1 and b ∈ W r1 ∩ W r2 ∩ W 5, b lies in S_{ck} for ONE ck ∈ {a0, a1, a2}!
        -- Since b ∈ W a2, b lies in S a0 OR S a1 -> so b ∉ W a0 OR b ∉ W a1!
        -- Therefore AT MOST ONE of {Ma0, Ma1} can hit b!
        -- Hence rem2 b ≥ 3 - 1 = 2 -> deg_{K a2 \ Used2}(b) ≥ 2 + 1 = 3!!
        have hrem2_b : 2 ≤ rem2 b := by
          rcases mem_union.mp hbBD with hB | hD
          · have hbW2 := (mem_inter.mp (mem_filter.mp hbT).1).2
            have hbn0 : b ∉ Ma0.biUnion id := fun hm => by
              have hbW0 : b ∈ ctx.W a0.castSucc := by
                obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hm
                exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa0E he)).1).2 hbe hS⟩
              rcases hBall_in_pair a0 a1 a2 ha_eq ha01 ha02 ha12 b hB with ⟨_, hs2, _⟩ | ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩
              · exact (mem_sdiff.mp hbW2).2 hs2
              · exact (mem_sdiff.mp hbW0).2 hs0
              · exact (mem_sdiff.mp hbW0).2 hs0
            have hbn1 : b ∉ Ma1.biUnion id := fun hm => by
              have hbW1 : b ∈ ctx.W a1.castSucc := by
                obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hm
                exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa1E he)).1).2 hbe hS⟩
              rcases hBall_in_pair a0 a1 a2 ha_eq ha01 ha02 ha12 b hB with ⟨hs1, _, _⟩ | ⟨_, hs2, _⟩ | ⟨_, hs1, _⟩
              · exact (mem_sdiff.mp hbW1).2 hs1
              · exact (mem_sdiff.mp hbW2).2 hs2
              · exact (mem_sdiff.mp hbW1).2 hs1
            rw [hrem2_step b, if_neg hbn1, hrem1_step b, if_neg hbn0]
            exact hrem0_ge2_BD b (mem_union_left _ hB)
          · have hdv1 := (mem_filter.mp hD).2.1; have hvA := (mem_inter.mp (mem_filter.mp hD).1).1
            have hvO := (mem_inter.mp (mem_filter.mp hD).1).2; have hvnU := (mem_filter.mp hD).2.2.2.2.2
            have h0 : (Used0.filter fun e => b ∈ e).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he =>
              hvnU (mem_biUnion.mpr ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩))
            have hr0 : rem0 b = 3 := by dsimp only [rem0, need0]; rw [hdv1, if_pos (mem_inter.mpr ⟨hvO, hvA⟩), h0]
            have htot := hav_tot b hvA
            have hbW1r := (mem_filter.mp hD).2.2.2.1; have hbW2r := (mem_filter.mp hD).2.2.2.2.1
            have hbW5 : b ∈ ctx.W 5 := mem_sdiff.mpr ⟨mem_univ _, hS5_eq ▸ (mem_filter.mp hD).2.2.1⟩
            have hbW2 := (mem_inter.mp (mem_filter.mp hbT).1).2
            have hnot_both : b ∉ ctx.W a0.castSucc ∨ b ∉ ctx.W a1.castSucc := by
              by_contra hboth; push Not at hboth
              dsimp only [av0, inW] at htot
              rw [if_pos hbW1r, if_pos hbW2r, if_pos hboth.1, if_pos hboth.2, if_pos hbW2, if_pos hbW5, hdv1] at htot; omega
            rw [hrem2_step b, hrem1_step b, hr0]
            rcases hnot_both with hn0 | hn1
            · have hbn0 : b ∉ Ma0.biUnion id := fun hm => hn0 (by
                obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hm
                exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa0E he)).1).2 hbe hS⟩)
              rw [if_neg hbn0]; split_ifs <;> omega
            · have hbn1 : b ∉ Ma1.biUnion id := fun hm => hn1 (by
                obtain ⟨e, he, hbe⟩ := mem_biUnion.mp hm
                exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa1E he)).1).2 hbe hS⟩)
              rw [if_neg hbn1]; split_ifs <;> omega
        have hdb := hdeg_step a2 hSa2 Used2 rem2 b (mem_filter.mp hbT).1 (by omega) (by dsimp only [rem2] at hrem2_b ⊢; omega)
        exact ⟨b, hbT, by omega⟩
  -- Run step 2 (a2), step 3 (M5 via matching_cover_10_U6 + no_5_indep_and_no_K5_in_G5), and close_of_k6_precover_tight2!
  have hUsed2_e2 : ∀ e ∈ Used2, e.card = 2 := fun e he => by
    rcases mem_union.mp he with h1 | h2
    · exact hUsed1_e2 e h1
    · exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hMa1E h2)).1).1).2
  obtain ⟨Ma2, hMa2E, hMa2m, hMa2_T0, _, _, _, hMa2_drop2⟩ :=
    ctx.T3_small_step hOA a2 hSa2 t5 ht5_3 hS5_eq Used2 hUsed2_e2 rem2
      (fun v _ h1 => by dsimp only [rem2, need0] at h1 ⊢; omega) av2 (fun v hv => (hrem2_inv v (mem_inter.mp hv).1).1)
      ∅ (fun _ _ h => absurd h (notMem_empty _))
      (fun v hvAW _ hav1 => ht5_of_av1 a2 av2 (fun x => by dsimp only [av2]; omega) v hvAW hav1)
      hT0_2_cov
  let Used3 := Used2 ∪ Ma2
  let rem3 : Fin 13 → ℕ := fun v => need0 v - (Used3.filter fun e => v ∈ e).card
  have hUsed2_disj_a2 : Disjoint Used2 Ma2 := disjoint_left.mpr fun e hU hM => (mem_sdiff.mp (hMa2E hM)).2 hU
  have hrem3_step : ∀ v : Fin 13, rem3 v = rem2 v - (if v ∈ Ma2.biUnion id then 1 else 0) := fun v => by
    dsimp only [rem3, rem2, Used3]; rw [hUsed_add Used2 Ma2 hUsed2_disj_a2 hMa2m v]; omega
  have hrem3_le_av3 : ∀ v ∈ ctx.Act, rem3 v ≤ av3 v := fun v hvA => by
    have h2 := (hrem2_inv v hvA).1
    have hst := hrem3_step v
    have hav_eq : av2 v = av3 v + inW a2.castSucc v := by dsimp only [av2, av3]; omega
    by_cases hvW2 : v ∈ ctx.W a2.castSucc
    · by_cases hvM2 : v ∈ Ma2.biUnion id
      · rw [if_pos hvM2] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW2] at hav_eq; omega
      · rw [if_neg hvM2] at hst; dsimp only [inW] at hav_eq; rw [if_pos hvW2] at hav_eq
        have hne_T0 : ¬ (1 ≤ rem2 v ∧ rem2 v = av2 v) := fun ⟨h1', h2'⟩ =>
          hvM2 (hMa2_T0 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW2⟩, h1'⟩, h2'⟩))
        omega
    · have hvM2 : v ∉ Ma2.biUnion id := fun hm => by
        obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
        exact hvW2 (mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa2E he)).1).2 hve hS⟩)
      rw [if_neg hvM2] at hst; dsimp only [inW] at hav_eq; rw [if_neg hvW2] at hav_eq; omega
  -- ==================== STEP 3: COLOR 5 (10-VERTEX W 5) ====================
  let U5 := (ctx.Act ∩ ctx.W 5).filter fun v => 1 ≤ rem3 v
  have hU5_rem1 : ∀ v ∈ U5, rem3 v = 1 := fun v hv => by
    have hvA := (mem_inter.mp (mem_filter.mp hv).1).1; have hvW := (mem_inter.mp (mem_filter.mp hv).1).2
    have hle := hrem3_le_av3 v hvA; dsimp only [av3, inW] at hle; rw [if_pos hvW] at hle
    have hge := (mem_filter.mp hv).2; omega
  -- Prove U5.card ≤ 6 via K_0 + K_1 + K_2 ≤ |Act| - |U5| ≤ 8 - |U5| and m_0 + m_1 + m_2 ≥ |U5| - |Ball ∪ D1ou| ≥ |U5| - 3!
  have hU5_le6 : U5.card ≤ 6 := by
    by_contra hgt
    have hU5_ge7 : 7 ≤ U5.card := by omega
    let U_2 := (ctx.Act ∩ ctx.W a2.castSucc).filter fun v => 1 ≤ rem2 v
    let K0 := (U_0 ∩ Ma0.biUnion id).filter fun v => rem0 v = 1
    let K1 := (U_1 ∩ Ma1.biUnion id).filter fun v => rem1 v = 1
    let K2 := (U_2 ∩ Ma2.biUnion id).filter fun v => rem2 v = 1
    have hK_disj_01 : Disjoint K0 K1 := disjoint_left.mpr fun v h0 h1 => by
      have hr0 := (mem_filter.mp h0).2; have hm0 := (mem_inter.mp (mem_filter.mp h0).1).2
      have h1r := (mem_filter.mp (mem_inter.mp (mem_filter.mp h1).1).1).2
      rw [hrem1_step v, hr0, if_pos hm0] at h1r; omega
    have hK_disj_02 : Disjoint K0 K2 := disjoint_left.mpr fun v h0 h2 => by
      have hr0 := (mem_filter.mp h0).2; have hm0 := (mem_inter.mp (mem_filter.mp h0).1).2
      have h2r := (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2
      rw [hrem2_step v, hrem1_step v, hr0, if_pos hm0] at h2r; omega
    have hK_disj_12 : Disjoint K1 K2 := disjoint_left.mpr fun v h1 h2 => by
      have hr1 := (mem_filter.mp h1).2; have hm1 := (mem_inter.mp (mem_filter.mp h1).1).2
      have h2r := (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).1).2
      rw [hrem2_step v, hr1, if_pos hm1] at h2r; omega
    have hK_sub : K0 ∪ K1 ∪ K2 ⊆ ctx.Act \ U5 := by
      intro v hv
      rcases mem_union.mp hv with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1
        · have hvA := (mem_inter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp h0).1).1).1).1
          have hr0 := (mem_filter.mp h0).2; have hm0 := (mem_inter.mp (mem_filter.mp h0).1).2
          refine mem_sdiff.mpr ⟨hvA, fun hvU => ?_⟩
          have h1 := (mem_filter.mp hvU).2; rw [hrem3_step v, hrem2_step v, hrem1_step v, hr0, if_pos hm0] at h1; omega
        · have hvA := (mem_inter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp h1).1).1).1).1
          have hr1 := (mem_filter.mp h1).2; have hm1 := (mem_inter.mp (mem_filter.mp h1).1).2
          refine mem_sdiff.mpr ⟨hvA, fun hvU => ?_⟩
          have h1' := (mem_filter.mp hvU).2; rw [hrem3_step v, hrem2_step v, hr1, if_pos hm1] at h1'; omega
      · have hvA := (mem_inter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp h2).1).1).1).1
        have hr2 := (mem_filter.mp h2).2; have hm2 := (mem_inter.mp (mem_filter.mp h2).1).2
        refine mem_sdiff.mpr ⟨hvA, fun hvU => ?_⟩
        have h1' := (mem_filter.mp hvU).2; rw [hrem3_step v, hr2, if_pos hm2] at h1'; omega
    have hK_sum_le1 : K0.card + K1.card + K2.card ≤ 1 := by
      have hU5_subA : U5 ⊆ ctx.Act := fun v hv => (mem_inter.mp (mem_filter.mp hv).1).1
      have hsle : (ctx.Act \ U5).card ≤ 1 := by
        rw [card_sdiff_of_subset hU5_subA]; have := ctx.act_card_le8; omega
      have h1 := (card_le_card hK_sub).trans hsle
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hK_disj_02, hK_disj_12⟩), card_union_of_disjoint hK_disj_01] at h1
      exact h1
    -- Hence (U_t \ V(Ma_t)).card ≤ 1 for t = 0, 1, 2!
    have hm0_le1 : (U_0 \ Ma0.biUnion id).card ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ K0.card := hMa0_drop2 (by show 2 ≤ (U_0 \ Ma0.biUnion id).card; omega)
      omega
    have hm1_le1 : (U_1 \ Ma1.biUnion id).card ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ K1.card := hMa1_drop2 (by show 2 ≤ (U_1 \ Ma1.biUnion id).card; omega)
      omega
    have hm2_le1 : (U_2 \ Ma2.biUnion id).card ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ K2.card := hMa2_drop2 (by show 2 ≤ (U_2 \ Ma2.biUnion id).card; omega)
      omega
    -- Every v ∈ U5 \ (Ball ∪ D1ou) has rem0 v < av0 v, hence was missed in at least ONE of {a0, a1, a2}!
    have hU5_miss : U5 \ (Ball ∪ D1ou) ⊆ (U_0 \ Ma0.biUnion id) ∪ (U_1 \ Ma1.biUnion id) ∪ (U_2 \ Ma2.biUnion id) := by
      intro v hv
      have hvU5 := (mem_sdiff.mp hv).1; have hvnBD := (mem_sdiff.mp hv).2
      have hvA := (mem_inter.mp (mem_filter.mp hvU5).1).1
      have hvW5 := (mem_inter.mp (mem_filter.mp hvU5).1).2
      have hr3 := hU5_rem1 v hvU5
      have hrem_ge1 : 1 ≤ rem0 v ∧ 1 ≤ rem1 v ∧ 1 ≤ rem2 v := by
        have h3 := hrem3_step v; have h2 := hrem2_step v; have h1 := hrem1_step v; omega
      have hlt0 : rem0 v < av0 v := by
        have hle := (hrem0_inv v hvA).1
        by_contra hge
        have heq : rem0 v = av0 v := by omega
        have hmem := (hrem0_inv v hvA).2 ⟨heq, hrem_ge1.1⟩
        rcases mem_union.mp hmem with hBD | hT
        · exact hvnBD hBD
        · exact (mem_sdiff.mp hvW5).2 (hS5_eq ▸ (mem_inter.mp (mem_filter.mp hT).1).1)
      have hmiss_sum : (if v ∈ ctx.W a0.castSucc ∧ v ∉ Ma0.biUnion id then 1 else 0) +
          (if v ∈ ctx.W a1.castSucc ∧ v ∉ Ma1.biUnion id then 1 else 0) +
          (if v ∈ ctx.W a2.castSucc ∧ v ∉ Ma2.biUnion id then 1 else 0) ≥ 1 := by
        have h3 := hrem3_step v; have h2 := hrem2_step v; have h1 := hrem1_step v
        have hmW0 : v ∈ Ma0.biUnion id → v ∈ ctx.W a0.castSucc := fun hm => by
          obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
          exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa0E he)).1).2 hve hS⟩
        have hmW1 : v ∈ Ma1.biUnion id → v ∈ ctx.W a1.castSucc := fun hm => by
          obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
          exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa1E he)).1).2 hve hS⟩
        have hmW2 : v ∈ Ma2.biUnion id → v ∈ ctx.W a2.castSucc := fun hm => by
          obtain ⟨e, he, hve⟩ := mem_biUnion.mp hm
          exact mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp (hMa2E he)).1).2 hve hS⟩
        dsimp only [av0, inW] at hlt0; rw [if_pos hvW5] at hlt0
        have hsp0 : (if v ∈ ctx.W a0.castSucc then 1 else 0) =
            (if v ∈ Ma0.biUnion id then 1 else 0) + (if v ∈ ctx.W a0.castSucc ∧ v ∉ Ma0.biUnion id then 1 else 0) := by
          by_cases hW : v ∈ ctx.W a0.castSucc <;> by_cases hM : v ∈ Ma0.biUnion id
          · simp [hW, hM]
          · simp [hW, hM]
          · exact absurd (hmW0 hM) hW
          · simp [hW, hM]
        have hsp1 : (if v ∈ ctx.W a1.castSucc then 1 else 0) =
            (if v ∈ Ma1.biUnion id then 1 else 0) + (if v ∈ ctx.W a1.castSucc ∧ v ∉ Ma1.biUnion id then 1 else 0) := by
          by_cases hW : v ∈ ctx.W a1.castSucc <;> by_cases hM : v ∈ Ma1.biUnion id
          · simp [hW, hM]
          · simp [hW, hM]
          · exact absurd (hmW1 hM) hW
          · simp [hW, hM]
        have hsp2 : (if v ∈ ctx.W a2.castSucc then 1 else 0) =
            (if v ∈ Ma2.biUnion id then 1 else 0) + (if v ∈ ctx.W a2.castSucc ∧ v ∉ Ma2.biUnion id then 1 else 0) := by
          by_cases hW : v ∈ ctx.W a2.castSucc <;> by_cases hM : v ∈ Ma2.biUnion id
          · simp [hW, hM]
          · simp [hW, hM]
          · exact absurd (hmW2 hM) hW
          · simp [hW, hM]
        omega
      by_cases h0 : v ∈ ctx.W a0.castSucc ∧ v ∉ Ma0.biUnion id
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, h0.1⟩, hrem_ge1.1⟩, h0.2⟩))
      · by_cases h1 : v ∈ ctx.W a1.castSucc ∧ v ∉ Ma1.biUnion id
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, h1.1⟩, hrem_ge1.2.1⟩, h1.2⟩))
        · have h2 : v ∈ ctx.W a2.castSucc ∧ v ∉ Ma2.biUnion id := by by_contra h2'; simp only [h0, h1, h2', if_false] at hmiss_sum; omega
          exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, h2.1⟩, hrem_ge1.2.2⟩, h2.2⟩)
    have h4_le : 4 ≤ (U5 \ (Ball ∪ D1ou)).card := by
      have hsp := card_sdiff_add_card_inter U5 (Ball ∪ D1ou)
      have hi : (U5 ∩ (Ball ∪ D1ou)).card ≤ (Ball ∪ D1ou).card := card_le_card inter_subset_right
      have hu := card_union_le Ball D1ou
      omega
    have hle3 := (card_le_card hU5_miss).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  -- Now apply matching_cover_10_U6 + no_5_indep_and_no_K5_in_G5 on K 5 \ Used3!
  have hUsed3_e2 : ∀ e ∈ Used3, e.card = 2 := fun e he => by
    rcases mem_union.mp he with h2 | h3
    · exact hUsed2_e2 e h2
    · exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hMa2E h3)).1).1).2
  have hUsed3_deg : ∀ v ∈ U5, (Used3.filter fun e => v ∈ e).card ≤ 5 - 2 * ctx.d3 v - (if v ∈ tight2 then 1 else 0) := fun v hv => by
    have hr3 := hU5_rem1 v hv
    dsimp only [rem3, need0] at hr3; omega
  have ⟨hno5i, hnoK5⟩ := ctx.no_5_indep_and_no_K5_in_G5 hOA hW5_10 hv0_W5 (filter_subset _ _) Used3 hUsed3_e2 hUsed3_deg
  have hdeg4_U5 : ∀ v ∈ U5, 4 ≤ ((ctx.K 5 \ Used3).filter fun e => v ∈ e).card := fun v hv => by
    have hvA := (mem_inter.mp (mem_filter.mp hv).1).1; have hvW := (mem_inter.mp (mem_filter.mp hv).1).2
    have hdv2 : ctx.d3 v ≤ 2 := (mem_filter.mp hvA).2
    have hK := ctx.deg_K_ge_W_sub 5 v hvW; rw [hW5_10] at hK
    have hsp : ((ctx.K 5).filter fun e => v ∈ e) ⊆ ((ctx.K 5 \ Used3).filter fun e => v ∈ e) ∪ (Used3.filter fun e => v ∈ e) := by
      intro e he; by_cases hu : e ∈ Used3
      · exact mem_union_right _ (mem_filter.mpr ⟨hu, (mem_filter.mp he).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1, hu⟩, (mem_filter.mp he).2⟩)
    have hc := (card_le_card hsp).trans (card_union_le _ _)
    have hu := hUsed3_deg v hv
    split_ifs at hu <;> omega
  obtain ⟨M5, hM5E, hM5m, hM5_U5⟩ := matching_cover_10_U6 (ctx.W 5) U5
    (fun v hv => (mem_inter.mp (mem_filter.mp hv).1).2) hW5_10 hU5_le6
    (ctx.K 5 \ Used3) (fun e he => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2)
    (fun e he x hxe => mem_sdiff.mpr ⟨mem_univ _, fun hS => disjoint_left.mp (mem_filter.mp (mem_sdiff.mp he).1).2 hxe hS⟩)
    hdeg4_U5 hno5i hnoK5
  -- ==================== ASSEMBLE N : Fin 6 → Finset (Finset (Fin 13)) AND CLOSE! ====================
  let N : Fin 6 → Finset (Finset (Fin 13)) := fun c =>
    if c = r1.castSucc then Mr1
    else if c = r2.castSucc then Mr2
    else if c = a0.castSucc then Ma0
    else if c = a1.castSucc then Ma1
    else if c = a2.castSucc then Ma2
    else M5
  have hN_vals : N r1.castSucc = Mr1 ∧ N r2.castSucc = Mr2 ∧ N a0.castSucc = Ma0 ∧
      N a1.castSucc = Ma1 ∧ N a2.castSucc = Ma2 ∧ N 5 = M5 := by
    refine ⟨by simp [N],
      by simp [N, Fin.castSucc_inj, h5_dist_a.1.symm],
      by simp [N, Fin.castSucc_inj, h5_dist_a.2.1.symm, h5_dist_a.2.2.2.2.1.symm],
      by simp [N, Fin.castSucc_inj, h5_dist_a.2.2.1.symm, h5_dist_a.2.2.2.2.2.1.symm, ha01.symm],
      by simp [N, Fin.castSucc_inj, h5_dist_a.2.2.2.1.symm, h5_dist_a.2.2.2.2.2.2.symm, ha02.symm, ha12.symm],
      by simp only [N, show (5 : Fin 6) = Fin.last 5 from rfl, (Fin.castSucc_ne_last _).symm, ↓reduceIte]⟩
  have hN_K : ∀ c : Fin 6, N c ⊆ ctx.K c := fun c => by
    have hc5 : c = 5 ∨ ∃ j : Fin 5, c = j.castSucc :=
      Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) c
    rcases hc5 with rfl | ⟨j, rfl⟩
    · rw [hN_vals.2.2.2.2.2]; exact hM5E.trans sdiff_subset
    · have hj : j ∈ ({r1, r2, a0, a1, a2} : Finset (Fin 5)) := hpart_a.symm ▸ mem_univ j
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · rw [hN_vals.1]; exact hMr1K
      · rw [hN_vals.2.1]; exact hMr2K.trans sdiff_subset
      · rw [hN_vals.2.2.1]; exact hMa0E.trans sdiff_subset
      · rw [hN_vals.2.2.2.1]; exact hMa1E.trans sdiff_subset
      · rw [hN_vals.2.2.2.2.1]; exact hMa2E.trans sdiff_subset
  have hN_match : ∀ c, ∀ e1 ∈ N c, ∀ e2 ∈ N c, e1 ≠ e2 → Disjoint e1 e2 := fun c => by
    have hc5 : c = 5 ∨ ∃ j : Fin 5, c = j.castSucc :=
      Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) c
    rcases hc5 with rfl | ⟨j, rfl⟩
    · rw [hN_vals.2.2.2.2.2]; exact hM5m
    · have hj : j ∈ ({r1, r2, a0, a1, a2} : Finset (Fin 5)) := hpart_a.symm ▸ mem_univ j
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · rw [hN_vals.1]; exact hMr1m
      · rw [hN_vals.2.1]; exact hMr2m
      · rw [hN_vals.2.2.1]; exact hMa0m
      · rw [hN_vals.2.2.2.1]; exact hMa1m
      · rw [hN_vals.2.2.2.2.1]; exact hMa2m
  have hN_disjB : ∀ B : ↑ctx.L3, ∀ e ∈ N (ctx.c3 B), Disjoint B.1 e := fun B e he =>
    (mem_filter.mp (hN_K (ctx.c3 B) he)).2.symm.mono_left (fun x hx => ctx.hS_cov B hx)
  have hU_eq_bi : Used3 ∪ M5 = (univ : Finset (Fin 6)).biUnion N := by
    ext e; simp only [Used3, Used2, Used1, Used0, mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro (((((h | h) | h) | h) | h) | h)
      · exact ⟨r1.castSucc, hN_vals.1.symm ▸ h⟩
      · exact ⟨r2.castSucc, hN_vals.2.1.symm ▸ h⟩
      · exact ⟨a0.castSucc, hN_vals.2.2.1.symm ▸ h⟩
      · exact ⟨a1.castSucc, hN_vals.2.2.2.1.symm ▸ h⟩
      · exact ⟨a2.castSucc, hN_vals.2.2.2.2.1.symm ▸ h⟩
      · exact ⟨5, hN_vals.2.2.2.2.2.symm ▸ h⟩
    · rintro ⟨c, hc⟩
      have hc5 : c = 5 ∨ ∃ j : Fin 5, c = j.castSucc :=
        Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) c
      rcases hc5 with rfl | ⟨j, rfl⟩
      · rw [hN_vals.2.2.2.2.2] at hc; exact Or.inr hc
      · have hj : j ∈ ({r1, r2, a0, a1, a2} : Finset (Fin 5)) := hpart_a.symm ▸ mem_univ j
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl
        · rw [hN_vals.1] at hc; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
        · rw [hN_vals.2.1] at hc; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
        · rw [hN_vals.2.2.1] at hc; exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
        · rw [hN_vals.2.2.2.1] at hc; exact Or.inl (Or.inl (Or.inr hc))
        · rw [hN_vals.2.2.2.2.1] at hc; exact Or.inl (Or.inr hc)
  have hUsed3_disj_M5 : Disjoint Used3 M5 := disjoint_left.mpr fun e hU hM => (mem_sdiff.mp (hM5E hM)).2 hU
  refine ctx.close_of_k6_precover_tight2 hMcore ht2_le2 N hN_match hN_disjB fun v hvA => ?_
  have hsub_L2 : (Used3 ∪ M5).filter (fun e => v ∈ e) ⊆ (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (univ : Finset (Fin 6)).biUnion N := by
    intro e he
    have heU := (mem_filter.mp he).1; have hve := (mem_filter.mp he).2
    have hebi : e ∈ (univ : Finset (Fin 6)).biUnion N := hU_eq_bi ▸ heU
    obtain ⟨c, _, heNc⟩ := mem_biUnion.mp hebi
    have heK := hN_K c heNc
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp heK).1).1, (mem_filter.mp (mem_filter.mp heK).1).2, hve⟩, hebi⟩
  have hcnt := hUsed_add Used3 M5 hUsed3_disj_M5 hM5m v
  have hle_card := card_le_card hsub_L2
  by_cases hr3 : rem3 v = 0
  · dsimp only [rem3, need0] at hr3; omega
  · have hvW5 : v ∈ ctx.W 5 := by
      have hle := hrem3_le_av3 v hvA; dsimp only [av3, inW] at hle
      by_contra hnw; rw [if_neg hnw] at hle; omega
    have hvU5 : v ∈ U5 := mem_filter.mpr ⟨mem_inter.mpr ⟨hvA, hvW5⟩, by omega⟩
    have hvM5 : v ∈ M5.biUnion id := hM5_U5 hvU5
    have hr3_1 := hU5_rem1 v hvU5
    dsimp only [rem3, need0] at hr3_1
    rw [if_pos hvM5] at hcnt
    omega

end Star5K6Ctx


lemma solution_aux : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro L L3 hsize hlin hcov hb3 hMcore hL13 hd5 v0 sOf hsOf_mem hsOf_v0 hsOf_inj hStar_eq hHas
  obtain ⟨c3, S, hc3, hS_cov, hS_star, hv0S5, r1, r2, hr12, hSr1, hSr2, hSsmall, hS5⟩ := hHas
  have hc3_ne5 : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ ≠ Fin.last 5 := fun c heq => by
    have hv0S : v0 ∈ S (c3 ⟨sOf c, hsOf_mem c⟩) := hS_cov ⟨sOf c, hsOf_mem c⟩ (hsOf_v0 c)
    rw [heq] at hv0S
    exact hv0S5 hv0S
  let g : Fin 5 → Fin 5 := fun c => (c3 ⟨sOf c, hsOf_mem c⟩).castPred (hc3_ne5 c)
  have hg_inj : Function.Injective g := fun c1 c2 h => by
    have hval : c3 ⟨sOf c1, hsOf_mem c1⟩ = c3 ⟨sOf c2, hsOf_mem c2⟩ := by
      have h1 := congrArg Fin.castSucc h
      simpa [g, Fin.castSucc_castPred] using h1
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
    have h1 : g (geq.symm c) = c := geq.apply_symm_apply c
    have h2 := congrArg Fin.castSucc h1
    simpa [g, sOf', Fin.castSucc_castPred] using h2
  let ctx : Star5K6Ctx :=
    { L := L, hsize := hsize, hlin := hlin, hcov := hcov, hb3 := hb3, hL13 := hL13, hd5 := hd5,
       v0 := v0, sOf := sOf', hsOf_mem := hsOf'_mem, hsOf_v0 := hsOf'_v0, hsOf_inj := hsOf'_inj,
       hStar_eq := hStar'_eq, c3 := c3, S := S, hc3 := hc3, hS_cov := hS_cov,
       hv0_in := fun c => hS_star c (hsOf_v0 c), hv0_not5 := hv0S5, hsOf_c3 := hsOf'_c3 }
  have hrem3 : ((univ : Finset (Fin 5)) \ {r1, r2}).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hr12]
  obtain ⟨c0, c1, c2, _, _, _, hrem_eq⟩ := card_eq_three.mp hrem3
  have hmem_rem : ∀ x ∈ ({c0, c1, c2} : Finset (Fin 5)), x ≠ r1 ∧ x ≠ r2 := fun x hx => by
    rw [← hrem_eq] at hx
    have hnot := (mem_sdiff.mp hx).2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact hnot
  have hpart : ({r1, r2, c0, c1, c2} : Finset (Fin 5)) = univ := by
    ext x; simp only [mem_univ, iff_true]
    by_cases h1 : x = r1
    · exact h1 ▸ mem_insert_self _ _
    · by_cases h2 : x = r2
      · exact h2 ▸ mem_insert_of_mem (mem_insert_self _ _)
      · have hx : x ∈ (univ : Finset (Fin 5)) \ {r1, r2} :=
          mem_sdiff.mpr ⟨mem_univ _, by simp [h1, h2]⟩
        rw [hrem_eq] at hx
        exact mem_insert_of_mem (mem_insert_of_mem hx)
  exact ctx.close_of_star5_T3 hMcore r1 r2 c0 c1 c2 hpart hSr1 hSr2
    (hSsmall c0 (hmem_rem c0 (by simp)).1 (hmem_rem c0 (by simp)).2)
    (hSsmall c1 (hmem_rem c1 (by simp)).1 (hmem_rem c1 (by simp)).2)
    (hSsmall c2 (hmem_rem c2 (by simp)).1 (hmem_rem c2 (by simp)).2)
    (by simpa using hS5)


end E19Leaf2H3T3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := E19Leaf2H3T3.solution_aux
