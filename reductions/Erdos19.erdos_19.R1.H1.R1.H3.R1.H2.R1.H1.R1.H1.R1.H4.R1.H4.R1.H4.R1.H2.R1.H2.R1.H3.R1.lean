import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3.R1` (`n = 13`, `n_4 = 1`, `Δ_{L_3} = 4`)

Let `T = L_3.erase b₁` (`10 ≤ |T| ≤ 12` triples, `Δ_T ≤ 4`). We apply Tutte's theorem
(`SimpleGraph.exists_isTutteViolator`) to the disjointness graph `G(T)^c` padded with
`p = 12 - |T| ∈ {0, 1, 2}` apex vertices (total `12` vertices).

A perfect matching immediately yields a balanced `6`-coloring of `T` (`H3`).
Otherwise, a Tutte violator `u` forces one of two exceptional structures:
- `H1`: a `7`-clique `K_7 ⊆ T` of pairwise intersecting triples;
- `H2`: an `STS(9)`-type subsystem `R ⊆ T` (`10 ≤ |R|`) contained in a `9`-point set `U`,
  together with a proper `4`-coloring `cR : ↑R → Fin 4` of class sizes `[3, 3, 3, |R| - 9]`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 4`, with a `7`-clique `K_7 ⊆ L_3.erase b₁`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (∃ K7 ⊆ L3.erase b₁, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) →
  False

/-- H2: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 4`, with an `STS(9)`-type `4`-colored subsystem `R ⊆ T` on `9` points. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (∃ (U : Finset (Fin 13)) (R : Finset (Finset (Fin 13))) (cR : ↑R → Fin 4),
    U.card = 9 ∧ R ⊆ L3.erase b₁ ∧ 10 ≤ R.card ∧ (∀ t ∈ R, t ⊆ U) ∧
    (∀ A B : ↑R, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B) ∧
    (∀ c : Fin 4, (Finset.univ.filter fun A : ↑R => cR A = c).card =
      if c.1 < 3 then 3 else R.card - 9)) →
  False

/-- H3: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 4`, with a balanced `6`-coloring of `T = L_3.erase b₁`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (∃ c3 : ↑(L3.erase b₁) → Fin 6,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card ≤ 2)) →
  False

section

private lemma inter_cnt_le_9 (T : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ T, b.card = 3)
    (hd4 : ∀ v : Fin 13, (T.filter fun b => v ∈ b).card ≤ 4)
    (a : Finset (Fin 13)) (ha : a ∈ T) :
    ((T.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ 9 := by
  have hsub : (T.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion fun v => (T.filter fun b => v ∈ b).erase a := by
    intro b hb
    have hba := (mem_erase.mp (mem_filter.mp hb).1).1
    have hbT := (mem_erase.mp (mem_filter.mp hb).1).2
    obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_erase.mpr ⟨hba, mem_filter.mpr ⟨hbT, (mem_inter.mp hv).2⟩⟩⟩
  calc ((T.erase a).filter fun b => (a ∩ b).Nonempty).card
      ≤ (a.biUnion fun v => (T.filter fun b => v ∈ b).erase a).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((T.filter fun b => v ∈ b).erase a).card := card_biUnion_le
    _ ≤ ∑ _v ∈ a, 3 := sum_le_sum fun v hv => by
          rw [card_erase_of_mem (mem_filter.mpr ⟨ha, hv⟩)]
          have := hd4 v; omega
    _ = 9 := by rw [sum_const, smul_eq_mul, hc3 a ha]

private lemma disj_cnt_ge (T : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ T, b.card = 3)
    (hd4 : ∀ v : Fin 13, (T.filter fun b => v ∈ b).card ≤ 4)
    (a : Finset (Fin 13)) (ha : a ∈ T) :
    T.card - 10 ≤ (T.filter fun b => Disjoint a b).card := by
  have hnot : a ∉ T.filter (fun b => Disjoint a b) := fun h => by
    have hd := (mem_filter.mp h).2
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a ha]; omega : 0 < a.card)
    exact Finset.disjoint_left.mp hd hv hv
  have hdisj : Disjoint (T.filter fun b => Disjoint a b) ((T.erase a).filter fun b => (a ∩ b).Nonempty) :=
    Finset.disjoint_left.mpr fun b h1 h2 => by
      obtain ⟨v, hv⟩ := (mem_filter.mp h2).2
      exact Finset.disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have hunion : (T.filter fun b => Disjoint a b) ∪ ((T.erase a).filter fun b => (a ∩ b).Nonempty) = T.erase a := by
    ext b; simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hbT, hd⟩ | ⟨⟨hba, hbT⟩, _⟩)
      · exact ⟨fun h => by subst h; exact hnot (mem_filter.mpr ⟨hbT, hd⟩), hbT⟩
      · exact ⟨hba, hbT⟩
    · rintro ⟨hba, hbT⟩
      by_cases hi : (a ∩ b).Nonempty
      · exact Or.inr ⟨⟨hba, hbT⟩, hi⟩
      · exact Or.inl ⟨hbT, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi)⟩
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, card_erase_of_mem ha] at hcard
  have h9 := inter_cnt_le_9 T hc3 hd4 a ha
  omega

/-- Any two distinct intersecting triples `b, c ∈ R` (`|t| = 3`, `Δ_R ≤ 4`, linear) have at most `6`
other triples in `R` meeting both `b` and `c`. -/
private lemma ext_hit_pair_le_6 (R : Finset (Finset (Fin 13)))
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4)
    (b c : Finset (Fin 13)) (hb : b ∈ R) (hc : c ∈ R) (hbc : b ≠ c) (hinter : (b ∩ c).Nonempty) :
    (R.filter fun t => t ≠ b ∧ t ≠ c ∧ (t ∩ b).Nonempty ∧ (t ∩ c).Nonempty).card ≤ 6 := by
  obtain ⟨v, hv⟩ := hinter
  have hvb : v ∈ b := (mem_inter.mp hv).1
  have hvc : v ∈ c := (mem_inter.mp hv).2
  let E := R.filter fun t => t ≠ b ∧ t ≠ c ∧ (t ∩ b).Nonempty ∧ (t ∩ c).Nonempty
  let Ev := E.filter fun t => v ∈ t
  let En := E.filter fun t => v ∉ t
  have hsplit : E.card = Ev.card + En.card := (card_filter_add_card_filter_not (s := E) (p := fun t => v ∈ t)).symm
  have hEv_le : Ev.card ≤ 2 := by
    have hsub : Ev ⊆ ((R.filter fun t => v ∈ t).erase b).erase c := fun t ht => by
      have htE := (mem_filter.mp ht).1
      have hvt := (mem_filter.mp ht).2
      exact mem_erase.mpr ⟨(mem_filter.mp htE).2.2.1,
        mem_erase.mpr ⟨(mem_filter.mp htE).2.1, mem_filter.mpr ⟨(mem_filter.mp htE).1, hvt⟩⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_filter.mpr ⟨hc, hvc⟩⟩),
        card_erase_of_mem (mem_filter.mpr ⟨hb, hvb⟩)] at hle
    have := hd4 v; omega
  have hEn_le : En.card ≤ 4 := by
    have hpick : ∀ t ∈ En, ∃ p ∈ (b.erase v) ×ˢ (c.erase v), p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
      have htE := (mem_filter.mp ht).1
      have hnv : v ∉ t := (mem_filter.mp ht).2
      obtain ⟨x, hx⟩ := (mem_filter.mp htE).2.2.2.1
      obtain ⟨y, hy⟩ := (mem_filter.mp htE).2.2.2.2
      have hxv : x ≠ v := fun h => hnv (h ▸ (mem_inter.mp hx).1)
      have hyv : y ≠ v := fun h => hnv (h ▸ (mem_inter.mp hy).1)
      exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨hxv, (mem_inter.mp hx).2⟩,
        mem_erase.mpr ⟨hyv, (mem_inter.mp hy).2⟩⟩, (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
    have hne_pair : ∀ x ∈ b.erase v, ∀ y ∈ c.erase v, x ≠ y := fun x hx y hy hxy => by
      subst hxy
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ b ∩ c :=
        insert_subset (mem_inter.mpr ⟨hvb, hvc⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩))
      have hle := (card_le_card hsub).trans (hlin b hb c hc hbc)
      rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
    let f : Finset (Fin 13) → Fin 13 × Fin 13 := fun t => if h : t ∈ En then (hpick t h).choose else (v, v)
    have hinj : Set.InjOn f (En : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      set p := (hpick t1 h1').choose
      have hp1 := (hpick t1 h1').choose_spec
      have hp2 := (hpick t2 h2').choose_spec
      rw [← heq] at hp2
      by_contra hne
      have hxy := hne_pair p.1 (mem_product.mp hp1.1).1 p.2 (mem_product.mp hp1.1).2
      have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨hp1.2.1, hp2.2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, hp2.2.2⟩))
      have hle := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp h1').1).1
        t2 (mem_filter.mp (mem_filter.mp h2').1).1 hne)
      rw [card_pair hxy] at hle; omega
    calc En.card ≤ ((b.erase v) ×ˢ (c.erase v)).card :=
          card_le_card_of_injOn f (fun t ht => by
            dsimp only [f]; rw [dif_pos (mem_coe.mp ht)]; exact mem_coe.mpr (hpick t (mem_coe.mp ht)).choose_spec.1) hinj
      _ = (b.erase v).card * (c.erase v).card := card_product _ _
      _ = 2 * 2 := by rw [card_erase_of_mem hvb, card_erase_of_mem hvc, hc3 b hb, hc3 c hc]
      _ = 4 := rfl
  change E.card ≤ 6; omega

/-- Three pairwise intersecting triples in `R` (`Δ_R ≤ 4`, linear) have at most `5` external triples
in `R` meeting all three. -/
private lemma three_inter_ext_le_5 (R : Finset (Finset (Fin 13)))
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4)
    (s1 s2 s3 : Finset (Fin 13)) (hs1 : s1 ∈ R) (hs2 : s2 ∈ R) (hs3 : s3 ∈ R)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hi12 : (s1 ∩ s2).Nonempty) (hi13 : (s1 ∩ s3).Nonempty) (hi23 : (s2 ∩ s3).Nonempty) :
    (R.filter fun t => t ≠ s1 ∧ t ≠ s2 ∧ t ≠ s3 ∧
      (t ∩ s1).Nonempty ∧ (t ∩ s2).Nonempty ∧ (t ∩ s3).Nonempty).card ≤ 5 := by
  let E := R.filter fun t => t ≠ s1 ∧ t ≠ s2 ∧ t ≠ s3 ∧
    (t ∩ s1).Nonempty ∧ (t ∩ s2).Nonempty ∧ (t ∩ s3).Nonempty
  obtain ⟨v12, hv12⟩ := hi12
  have hv12_1 : v12 ∈ s1 := (mem_inter.mp hv12).1
  have hv12_2 : v12 ∈ s2 := (mem_inter.mp hv12).2
  by_cases hstar : v12 ∈ s3
  · -- Star at v12: at most 1 ext triple through v12, at most 4 missing v12!
    let Ev := E.filter fun t => v12 ∈ t
    let En := E.filter fun t => v12 ∉ t
    have hsplit : E.card = Ev.card + En.card := (card_filter_add_card_filter_not (s := E) (p := fun t => v12 ∈ t)).symm
    have hEv_le : Ev.card ≤ 1 := by
      have hsub : Ev ⊆ (((R.filter fun t => v12 ∈ t).erase s1).erase s2).erase s3 := fun t ht => by
        have htE := (mem_filter.mp ht).1
        exact mem_erase.mpr ⟨(mem_filter.mp htE).2.2.2.1,
          mem_erase.mpr ⟨(mem_filter.mp htE).2.2.1,
            mem_erase.mpr ⟨(mem_filter.mp htE).2.1, mem_filter.mpr ⟨(mem_filter.mp htE).1, (mem_filter.mp ht).2⟩⟩⟩⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨h23.symm, mem_erase.mpr ⟨h13.symm, mem_filter.mpr ⟨hs3, hstar⟩⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨h12.symm, mem_filter.mpr ⟨hs2, hv12_2⟩⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hs1, hv12_1⟩)] at hle
      have := hd4 v12; omega
    have hEn_le : En.card ≤ 4 := by
      have hpick : ∀ t ∈ En, ∃ p ∈ (s1.erase v12) ×ˢ (s2.erase v12), p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
        have htE := (mem_filter.mp ht).1
        have hnv : v12 ∉ t := (mem_filter.mp ht).2
        obtain ⟨x, hx⟩ := (mem_filter.mp htE).2.2.2.2.1
        obtain ⟨y, hy⟩ := (mem_filter.mp htE).2.2.2.2.2.1
        exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hnv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩,
          mem_erase.mpr ⟨fun h => hnv (h ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩⟩,
          (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
      have hne_p : ∀ x ∈ s1.erase v12, ∀ y ∈ s2.erase v12, x ≠ y := fun x hx y hy hxy => by
        subst hxy
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hv12_1, hv12_2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩)))).trans
          (hlin s1 hs1 s2 hs2 h12)
        rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
      let f : Finset (Fin 13) → Fin 13 × Fin 13 := fun t => if h : t ∈ En then (hpick t h).choose else (v12, v12)
      have hinj : Set.InjOn f (En : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set p := (hpick t1 h1').choose
        have hp1 := (hpick t1 h1').choose_spec; have hp2 := (hpick t2 h2').choose_spec; rw [← heq] at hp2
        by_contra hne
        have hxy := hne_p p.1 (mem_product.mp hp1.1).1 p.2 (mem_product.mp hp1.1).2
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hp1.2.1, hp2.2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, hp2.2.2⟩)))).trans
          (hlin t1 (mem_filter.mp (mem_filter.mp h1').1).1 t2 (mem_filter.mp (mem_filter.mp h2').1).1 hne)
        rw [card_pair hxy] at hle; omega
      calc En.card ≤ ((s1.erase v12) ×ˢ (s2.erase v12)).card :=
            card_le_card_of_injOn f (fun t ht => by
              dsimp only [f]; rw [dif_pos (mem_coe.mp ht)]; exact mem_coe.mpr (hpick t (mem_coe.mp ht)).choose_spec.1) hinj
        _ = 4 := by rw [card_product, card_erase_of_mem hv12_1, card_erase_of_mem hv12_2, hc3 s1 hs1, hc3 s2 hs2]
    change E.card ≤ 5; omega
  · -- Triangle: v12 ∈ s1 ∩ s2 \ s3, v13 ∈ s1 ∩ s3 \ s2, v23 ∈ s2 ∩ s3 \ s1!
    obtain ⟨v13, hv13⟩ := hi13
    obtain ⟨v23, hv23⟩ := hi23
    have hv13_1 : v13 ∈ s1 := (mem_inter.mp hv13).1
    have hv13_3 : v13 ∈ s3 := (mem_inter.mp hv13).2
    have hv23_2 : v23 ∈ s2 := (mem_inter.mp hv23).1
    have hv23_3 : v23 ∈ s3 := (mem_inter.mp hv23).2
    have hne_12_13 : v12 ≠ v13 := fun h => hstar (h ▸ hv13_3)
    have hne_12_23 : v12 ≠ v23 := fun h => hstar (h ▸ hv23_3)
    have hne_13_23 : v13 ≠ v23 := fun h => by
      have hv13_2 : v13 ∈ s2 := h ▸ hv23_2
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hv12_1, hv12_2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv13_1, hv13_2⟩)))).trans (hlin s1 hs1 s2 hs2 h12)
      rw [card_pair hne_12_13] at hle; omega
    -- Remaining unique point of each side: x1 ∈ s1, x2 ∈ s2, x3 ∈ s3
    obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne_12_13.symm, hv13_1⟩),
      card_erase_of_mem hv12_1, hc3 s1 hs1]; omega : 0 < ((s1.erase v12).erase v13).card)
    obtain ⟨x2, hx2⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne_12_23.symm, hv23_2⟩),
      card_erase_of_mem hv12_2, hc3 s2 hs2]; omega : 0 < ((s2.erase v12).erase v23).card)
    obtain ⟨x3, hx3⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne_13_23.symm, hv23_3⟩),
      card_erase_of_mem hv13_3, hc3 s3 hs3]; omega : 0 < ((s3.erase v13).erase v23).card)
    have hs1_eq : s1 = {v12, v13, x1} := (eq_of_subset_of_card_le
      (insert_subset hv12_1 (insert_subset hv13_1 (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hx1)))))
      (by rw [card_insert_of_notMem (by simp [hne_12_13, (mem_erase.mp (mem_of_mem_erase hx1)).1.symm]),
              card_pair (mem_erase.mp hx1).1.symm, hc3 s1 hs1])).symm
    have hs2_eq : s2 = {v12, v23, x2} := (eq_of_subset_of_card_le
      (insert_subset hv12_2 (insert_subset hv23_2 (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hx2)))))
      (by rw [card_insert_of_notMem (by simp [hne_12_23, (mem_erase.mp (mem_of_mem_erase hx2)).1.symm]),
              card_pair (mem_erase.mp hx2).1.symm, hc3 s2 hs2])).symm
    have hs3_eq : s3 = {v13, v23, x3} := (eq_of_subset_of_card_le
      (insert_subset hv13_3 (insert_subset hv23_3 (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hx3)))))
      (by rw [card_insert_of_notMem (by simp [hne_13_23, (mem_erase.mp (mem_of_mem_erase hx3)).1.symm]),
              card_pair (mem_erase.mp hx3).1.symm, hc3 s3 hs3])).symm
    -- Each t ∈ E maps to Fin 4: 0 if v12∈t (forces x3∈t), 1 if v13∈t (forces x2∈t), 2 if v23∈t (forces x1∈t), 3 otherwise (forces {x1,x2,x3}⊆t)!
    have hno2 : ∀ t ∈ E, ¬ (v12 ∈ t ∧ v13 ∈ t) ∧ ¬ (v12 ∈ t ∧ v23 ∈ t) ∧ ¬ (v13 ∈ t ∧ v23 ∈ t) := fun t ht => by
      have htR := (mem_filter.mp ht).1
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨h1, hv12_1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hv13_1⟩)))).trans
          (hlin t htR s1 hs1 (mem_filter.mp ht).2.1)
        rw [card_pair hne_12_13] at hle; omega
      · have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨h1, hv12_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hv23_2⟩)))).trans
          (hlin t htR s2 hs2 (mem_filter.mp ht).2.2.1)
        rw [card_pair hne_12_23] at hle; omega
      · have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨h1, hv13_3⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, hv23_3⟩)))).trans
          (hlin t htR s3 hs3 (mem_filter.mp ht).2.2.2.1)
        rw [card_pair hne_13_23] at hle; omega
    have hx3_ne_v12 : v12 ≠ x3 := fun h => hstar (h ▸ mem_of_mem_erase (mem_of_mem_erase hx3))
    have hx2_ne_v13 : v13 ≠ x2 := fun h => by
      have hv13_2 : v13 ∈ s2 := h ▸ mem_of_mem_erase (mem_of_mem_erase hx2)
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hv12_1, hv12_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv13_1, hv13_2⟩)))).trans
        (hlin s1 hs1 s2 hs2 h12)
      rw [card_pair hne_12_13] at hle; omega
    have hx1_ne_v23 : v23 ≠ x1 := fun h => by
      have hv23_1 : v23 ∈ s1 := h ▸ mem_of_mem_erase (mem_of_mem_erase hx1)
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hv12_1, hv12_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv23_1, hv23_2⟩)))).trans
        (hlin s1 hs1 s2 hs2 h12)
      rw [card_pair hne_12_23] at hle; omega
    have hx1_ne_x2 : x1 ≠ x2 := fun h => by
      have hx1_2 : x1 ∈ s2 := h ▸ mem_of_mem_erase (mem_of_mem_erase hx2)
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hv12_1, hv12_2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hx1), hx1_2⟩)))).trans
        (hlin s1 hs1 s2 hs2 h12)
      rw [card_pair (mem_erase.mp (mem_of_mem_erase hx1)).1.symm] at hle; omega
    let g : Finset (Fin 13) → Fin 4 := fun t =>
      if v12 ∈ t then 0 else if v13 ∈ t then 1 else if v23 ∈ t then 2 else 3
    have hinj : Set.InjOn g (E : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      have ht1R := (mem_filter.mp h1').1; have ht2R := (mem_filter.mp h2').1
      by_contra hne
      have hpair : ∀ a b, a ≠ b → a ∈ t1 → b ∈ t1 → a ∈ t2 → b ∈ t2 → False := fun a b hab ha1 hb1 ha2 hb2 => by
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨ha1, ha2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1, hb2⟩)))).trans (hlin t1 ht1R t2 ht2R hne)
        rw [card_pair hab] at hle; omega
      dsimp only [g] at heq
      by_cases h1_12 : v12 ∈ t1 <;> by_cases h2_12 : v12 ∈ t2
      · have hx3_of : ∀ t ∈ E, v12 ∈ t → x3 ∈ t := fun t ht hv => by
          obtain ⟨u, hu⟩ := (mem_filter.mp ht).2.2.2.2.2.2
          have hu3 := (mem_inter.mp hu).2; rw [hs3_eq] at hu3; simp only [mem_insert, mem_singleton] at hu3
          rcases hu3 with rfl | rfl | rfl
          · exact absurd ⟨hv, (mem_inter.mp hu).1⟩ (hno2 t ht).1
          · exact absurd ⟨hv, (mem_inter.mp hu).1⟩ (hno2 t ht).2.1
          · exact (mem_inter.mp hu).1
        exact hpair v12 x3 hx3_ne_v12 h1_12 (hx3_of t1 h1' h1_12) h2_12 (hx3_of t2 h2' h2_12)
      · rw [if_pos h1_12, if_neg h2_12] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · rw [if_neg h1_12, if_pos h2_12] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · rw [if_neg h1_12, if_neg h2_12] at heq
        by_cases h1_13 : v13 ∈ t1 <;> by_cases h2_13 : v13 ∈ t2
        · have hx2_of : ∀ t ∈ E, v13 ∈ t → x2 ∈ t := fun t ht hv => by
            obtain ⟨u, hu⟩ := (mem_filter.mp ht).2.2.2.2.2.1
            have hu2 := (mem_inter.mp hu).2; rw [hs2_eq] at hu2; simp only [mem_insert, mem_singleton] at hu2
            rcases hu2 with rfl | rfl | rfl
            · exact absurd ⟨(mem_inter.mp hu).1, hv⟩ (hno2 t ht).1
            · exact absurd ⟨hv, (mem_inter.mp hu).1⟩ (hno2 t ht).2.2
            · exact (mem_inter.mp hu).1
          exact hpair v13 x2 hx2_ne_v13 h1_13 (hx2_of t1 h1' h1_13) h2_13 (hx2_of t2 h2' h2_13)
        · rw [if_pos h1_13, if_neg h2_13] at heq; split_ifs at heq <;> exact absurd heq (by decide)
        · rw [if_neg h1_13, if_pos h2_13] at heq; split_ifs at heq <;> exact absurd heq (by decide)
        · rw [if_neg h1_13, if_neg h2_13] at heq
          by_cases h1_23 : v23 ∈ t1 <;> by_cases h2_23 : v23 ∈ t2
          · have hx1_of : ∀ t ∈ E, v23 ∈ t → x1 ∈ t := fun t ht hv => by
              obtain ⟨u, hu⟩ := (mem_filter.mp ht).2.2.2.2.1
              have hu1 := (mem_inter.mp hu).2; rw [hs1_eq] at hu1; simp only [mem_insert, mem_singleton] at hu1
              rcases hu1 with rfl | rfl | rfl
              · exact absurd ⟨(mem_inter.mp hu).1, hv⟩ (hno2 t ht).2.1
              · exact absurd ⟨(mem_inter.mp hu).1, hv⟩ (hno2 t ht).2.2
              · exact (mem_inter.mp hu).1
            exact hpair v23 x1 hx1_ne_v23 h1_23 (hx1_of t1 h1' h1_23) h2_23 (hx1_of t2 h2' h2_23)
          · rw [if_pos h1_23, if_neg h2_23] at heq; exact absurd heq (by decide)
          · rw [if_neg h1_23, if_pos h2_23] at heq; exact absurd heq (by decide)
          · have hx12_of : ∀ t ∈ E, v12 ∉ t → v13 ∉ t → v23 ∉ t → x1 ∈ t ∧ x2 ∈ t := fun t ht h12' h13' h23' => by
              obtain ⟨u1, hu1⟩ := (mem_filter.mp ht).2.2.2.2.1
              obtain ⟨u2, hu2⟩ := (mem_filter.mp ht).2.2.2.2.2.1
              have hu1s := (mem_inter.mp hu1).2; rw [hs1_eq] at hu1s; simp only [mem_insert, mem_singleton] at hu1s
              have hu2s := (mem_inter.mp hu2).2; rw [hs2_eq] at hu2s; simp only [mem_insert, mem_singleton] at hu2s
              constructor
              · rcases hu1s with rfl | rfl | rfl
                · exact absurd (mem_inter.mp hu1).1 h12'
                · exact absurd (mem_inter.mp hu1).1 h13'
                · exact (mem_inter.mp hu1).1
              · rcases hu2s with rfl | rfl | rfl
                · exact absurd (mem_inter.mp hu2).1 h12'
                · exact absurd (mem_inter.mp hu2).1 h23'
                · exact (mem_inter.mp hu2).1
            have ht1x := hx12_of t1 h1' h1_12 h1_13 h1_23
            have ht2x := hx12_of t2 h2' h2_12 h2_13 h2_23
            exact hpair x1 x2 hx1_ne_x2 ht1x.1 ht1x.2 ht2x.1 ht2x.2
    have h4 : E.card ≤ 4 := by
      calc E.card ≤ (Finset.univ : Finset (Fin 4)).card :=
            card_le_card_of_injOn g (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
        _ = 4 := by simp
    change E.card ≤ 5; omega

/-- Five pairwise intersecting triples `A ⊆ R` (`Δ_R ≤ 4`, linear) have at most `2` external triples
in `R \ A` meeting all `5` triples of `A`. -/
private lemma five_inter_ext_le_2 (R A : Finset (Finset (Fin 13)))
    (hAR : A ⊆ R) (hA5 : A.card = 5)
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4)
    (hAinter : ∀ a ∈ A, ∀ b ∈ A, (a ∩ b).Nonempty) :
    (R.filter fun t => t ∉ A ∧ ∀ a ∈ A, (t ∩ a).Nonempty).card ≤ 2 := by
  -- Step 1: Some vertex v has degree ≥ 3 in A!
  have hex3 : ∃ v : Fin 13, 3 ≤ (A.filter fun a => v ∈ a).card := by
    by_contra hall; push Not at hall
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
    have hsub : A.erase a0 ⊆ a0.biUnion fun v => (A.filter fun a => v ∈ a).erase a0 := fun b hb => by
      obtain ⟨v, hv⟩ := hAinter a0 ha0 b (mem_of_mem_erase hb)
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_erase.mpr ⟨(mem_erase.mp hb).1, mem_filter.mpr ⟨(mem_of_mem_erase hb), (mem_inter.mp hv).2⟩⟩⟩
    have hle : (A.erase a0).card ≤ 3 := calc
      (A.erase a0).card ≤ (a0.biUnion fun v => (A.filter fun a => v ∈ a).erase a0).card := card_le_card hsub
      _ ≤ ∑ v ∈ a0, ((A.filter fun a => v ∈ a).erase a0).card := card_biUnion_le
      _ ≤ ∑ _v ∈ a0, 1 := sum_le_sum fun v hv => by
            rw [card_erase_of_mem (mem_filter.mpr ⟨ha0, hv⟩)]
            have := hall v; omega
      _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hc3 a0 (hAR ha0)]
    rw [card_erase_of_mem ha0, hA5] at hle; omega
  obtain ⟨v, hv3⟩ := hex3
  let Av := A.filter fun a => v ∈ a
  have hv3' : 3 ≤ Av.card := hv3
  have hAv_le3 : Av.card ≤ 3 := by
    by_contra hgt; push Not at hgt
    have hAv4 : Av.card = 4 := by
      have : Av.card ≤ (R.filter fun t => v ∈ t).card := card_le_card (filter_subset_filter _ hAR)
      have := hd4 v; omega
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_sdiff_of_subset (filter_subset _ _), hA5, hAv4]; omega : 0 < (A \ Av).card)
    have hbA := (mem_sdiff.mp hb).1
    have hnv : v ∉ b := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbA, h⟩)
    -- b misses v and meets all 4 triples of Av at 4 distinct points, contradicting |b| = 3!
    have hpick : ∀ a ∈ Av, ∃ x ∈ b, x ∈ a := fun a ha => by
      obtain ⟨x, hx⟩ := hAinter b hbA a (mem_filter.mp ha).1
      exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    let f : Finset (Fin 13) → Fin 13 := fun a => if h : a ∈ Av then (hpick a h).choose else v
    have hinj : Set.InjOn f (Av : Set (Finset (Fin 13))) := fun a1 h1 a2 h2 heq => by
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      set x := (hpick a1 h1').choose
      have hx1 := (hpick a1 h1').choose_spec; have hx2 := (hpick a2 h2').choose_spec; rw [← heq] at hx2
      have hxv : x ≠ v := fun h => hnv (h ▸ hx1.1)
      by_contra hne
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx1.2, hx2.2⟩)))).trans
        (hlin a1 (hAR (mem_filter.mp h1').1) a2 (hAR (mem_filter.mp h2').1) hne)
      rw [card_pair hxv.symm] at hle; omega
    have hle := card_le_card_of_injOn f (fun a ha => by
      dsimp only [f]; rw [dif_pos (mem_coe.mp ha)]; exact mem_coe.mpr (hpick a (mem_coe.mp ha)).choose_spec.1) hinj
    rw [hAv4, hc3 b (hAR hbA)] at hle; omega
  have hAv3 : Av.card = 3 := by omega
  -- Extract a1, a2, a3 in Av and a4 ∈ A \ Av
  obtain ⟨a1, ha1, hrest2⟩ : ∃ a1 ∈ Av, (Av.erase a1).card = 2 := by
    obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < Av.card)
    exact ⟨a1, ha1, by rw [card_erase_of_mem ha1, hAv3]⟩
  obtain ⟨a2, a3, h23, hAv_er⟩ := card_eq_two.mp hrest2
  have ha2 : a2 ∈ Av := mem_of_mem_erase (hAv_er.symm ▸ mem_insert_self a2 {a3})
  have ha3 : a3 ∈ Av := mem_of_mem_erase (hAv_er.symm ▸ mem_insert_of_mem (mem_singleton_self a3))
  have h12 : a1 ≠ a2 := (mem_erase.mp (hAv_er.symm ▸ mem_insert_self a2 {a3})).1.symm
  have h13 : a1 ≠ a3 := (mem_erase.mp (hAv_er.symm ▸ mem_insert_of_mem (mem_singleton_self a3))).1.symm
  have hAv_eq : Av = {a1, a2, a3} := (eq_of_subset_of_card_le
    (insert_subset ha1 (insert_subset ha2 (singleton_subset_iff.mpr ha3)))
    (by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23, hAv3])).symm
  have hrem2 : (A \ Av).card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hA5, hAv3]
  obtain ⟨a4, ha4⟩ := card_pos.mp (by omega : 0 < (A \ Av).card)
  have ha4A : a4 ∈ A := (mem_sdiff.mp ha4).1
  have ha4nv : v ∉ a4 := fun h => (mem_sdiff.mp ha4).2 (mem_filter.mpr ⟨ha4A, h⟩)
  -- Every point x ∈ a4 lies in a1 ∪ a2 ∪ a3 (since a4 meets a1, a2, a3 at 3 distinct points)!
  have ha4_sub : a4 ⊆ a1 ∪ a2 ∪ a3 := by
    obtain ⟨x1, hx1⟩ := hAinter a4 ha4A a1 (mem_filter.mp ha1).1
    obtain ⟨x2, hx2⟩ := hAinter a4 ha4A a2 (mem_filter.mp ha2).1
    obtain ⟨x3, hx3⟩ := hAinter a4 ha4A a3 (mem_filter.mp ha3).1
    have hneq : ∀ (ai aj : Finset (Fin 13)), ai ∈ Av → aj ∈ Av → ai ≠ aj → ∀ x, x ∈ a4 → x ∈ ai → x ∈ aj → False :=
      fun ai aj hai haj hij x hxa4 hxai hxaj => by
        have hxv : x ≠ v := fun h => ha4nv (h ▸ hxa4)
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp hai).2, (mem_filter.mp haj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxai, hxaj⟩)))).trans
          (hlin ai (hAR (mem_filter.mp hai).1) aj (hAR (mem_filter.mp haj).1) hij)
        rw [card_pair hxv.symm] at hle; omega
    have hx12 : x1 ≠ x2 := fun h => hneq a1 a2 ha1 ha2 h12 x1 (mem_inter.mp hx1).1 (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hx2).2)
    have hx13 : x1 ≠ x3 := fun h => hneq a1 a3 ha1 ha3 h13 x1 (mem_inter.mp hx1).1 (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hx3).2)
    have hx23 : x2 ≠ x3 := fun h => hneq a2 a3 ha2 ha3 h23 x2 (mem_inter.mp hx2).1 (mem_inter.mp hx2).2 (h ▸ (mem_inter.mp hx3).2)
    have ha4_eq : a4 = {x1, x2, x3} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mp hx1).1 (insert_subset (mem_inter.mp hx2).1 (singleton_subset_iff.mpr (mem_inter.mp hx3).1)))
      (by rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23, hc3 a4 (hAR ha4A)])).symm
    rw [ha4_eq]; intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mp hx1).2)
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mp hx2).2)
    · exact mem_union_right _ (mem_inter.mp hx3).2
  -- No external triple t ∈ E can contain v (it meets a4 at x ∈ a1 ∪ a2 ∪ a3, forcing {v, x} ⊆ t ∩ a_i)!
  let E := R.filter fun t => t ∉ A ∧ ∀ a ∈ A, (t ∩ a).Nonempty
  have hE_nv : ∀ t ∈ E, v ∉ t := fun t ht hvt => by
    have htR := (mem_filter.mp ht).1
    have htA := (mem_filter.mp ht).2.1
    obtain ⟨x, hx⟩ := (mem_filter.mp ht).2.2 a4 ha4A
    have hxt := (mem_inter.mp hx).1; have hxa4 := (mem_inter.mp hx).2
    have hxv : x ≠ v := fun h => ha4nv (h ▸ hxa4)
    have hxu := ha4_sub hxa4
    simp only [mem_union] at hxu
    have hcon : ∀ ai ∈ Av, x ∈ ai → False := fun ai hai hxai => by
      have hne : t ≠ ai := fun h => htA (h ▸ (mem_filter.mp hai).1)
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hvt, (mem_filter.mp hai).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxt, hxai⟩)))).trans
        (hlin t htR ai (hAR (mem_filter.mp hai).1) hne)
      rw [card_pair hxv.symm] at hle; omega
    rcases hxu with (h1 | h2) | h3
    · exact hcon a1 ha1 h1
    · exact hcon a2 ha2 h2
    · exact hcon a3 ha3 h3
  -- Now EVERY t ∈ E ∪ (A \ Av) misses v and meets a1 and a2 -> injective into (a1.erase v) ×ˢ (a2.erase v) (size 4)!
  let W := E ∪ (A \ Av)
  have hdisjW : Disjoint E (A \ Av) := Finset.disjoint_left.mpr fun t h1 h2 => (mem_filter.mp h1).2.1 (mem_sdiff.mp h2).1
  have hpick : ∀ t ∈ W, ∃ p ∈ (a1.erase v) ×ˢ (a2.erase v), p.1 ∈ t ∧ p.2 ∈ t := fun t ht => by
    have hnv : v ∉ t := by
      rcases mem_union.mp ht with hE | hAA
      · exact hE_nv t hE
      · exact fun hv => (mem_sdiff.mp hAA).2 (mem_filter.mpr ⟨(mem_sdiff.mp hAA).1, hv⟩)
    have hm1 : (t ∩ a1).Nonempty := by
      rcases mem_union.mp ht with hE | hAA
      · exact (mem_filter.mp hE).2.2 a1 (mem_filter.mp ha1).1
      · exact hAinter t (mem_sdiff.mp hAA).1 a1 (mem_filter.mp ha1).1
    have hm2 : (t ∩ a2).Nonempty := by
      rcases mem_union.mp ht with hE | hAA
      · exact (mem_filter.mp hE).2.2 a2 (mem_filter.mp ha2).1
      · exact hAinter t (mem_sdiff.mp hAA).1 a2 (mem_filter.mp ha2).1
    obtain ⟨x, hx⟩ := hm1; obtain ⟨y, hy⟩ := hm2
    exact ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hnv (h ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩,
      mem_erase.mpr ⟨fun h => hnv (h ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩⟩,
      (mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
  have hne_p : ∀ x ∈ a1.erase v, ∀ y ∈ a2.erase v, x ≠ y := fun x hx y hy hxy => by
    subst hxy
    have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha1).2, (mem_filter.mp ha2).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hy).2⟩)))).trans
      (hlin a1 (hAR (mem_filter.mp ha1).1) a2 (hAR (mem_filter.mp ha2).1) h12)
    rw [card_pair (mem_erase.mp hx).1.symm] at hle; omega
  let f : Finset (Fin 13) → Fin 13 × Fin 13 := fun t => if h : t ∈ W then (hpick t h).choose else (v, v)
  have hWR : W ⊆ R := union_subset (filter_subset _ _) (sdiff_subset.trans hAR)
  have hinj : Set.InjOn f (W : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
    have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
    dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    set p := (hpick t1 h1').choose
    have hp1 := (hpick t1 h1').choose_spec; have hp2 := (hpick t2 h2').choose_spec; rw [← heq] at hp2
    by_contra hne
    have hxy := hne_p p.1 (mem_product.mp hp1.1).1 p.2 (mem_product.mp hp1.1).2
    have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hp1.2.1, hp2.2.1⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, hp2.2.2⟩)))).trans
      (hlin t1 (hWR h1') t2 (hWR h2') hne)
    rw [card_pair hxy] at hle; omega
  have hW_le4 : W.card ≤ 4 := calc
    W.card ≤ ((a1.erase v) ×ˢ (a2.erase v)).card :=
      card_le_card_of_injOn f (fun t ht => by
        dsimp only [f]; rw [dif_pos (mem_coe.mp ht)]; exact mem_coe.mpr (hpick t (mem_coe.mp ht)).choose_spec.1) hinj
    _ = 4 := by rw [card_product, card_erase_of_mem (mem_filter.mp ha1).2, card_erase_of_mem (mem_filter.mp ha2).2,
                    hc3 a1 (hAR (mem_filter.mp ha1).1), hc3 a2 (hAR (mem_filter.mp ha2).1)]
  rw [card_union_of_disjoint hdisjW, hrem2] at hW_le4
  change E.card ≤ 2; omega

/-- Two distinct singletons `s1, s2` cannot coexist with a `3`-triple parallel class `C` inside a
`10`-triple subsystem `R` on `9` points. -/
private lemma two_sing_with_C3_impossible (R C : Finset (Finset (Fin 13))) (U : Finset (Fin 13))
    (hCR : C ⊆ R) (hC3 : C.card = 3) (hR10 : R.card = 10)
    (hCdisj : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b)
    (hUeq : U = C.biUnion id) (hRU : ∀ t ∈ R, t ⊆ U)
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4)
    (s1 s2 : Finset (Fin 13)) (hs1 : s1 ∈ R \ C) (hs2 : s2 ∈ R \ C) (hs12 : s1 ≠ s2)
    (hhit1 : ∀ t ∈ R, (t ∩ s1).Nonempty) (hhit2 : ∀ t ∈ R, (t ∩ s2).Nonempty) :
    False := by
  have hs1R := (mem_sdiff.mp hs1).1; have hs2R := (mem_sdiff.mp hs2).1
  obtain ⟨x, hx⟩ := hhit2 s1 hs1R
  have hxs1 : x ∈ s1 := (mem_inter.mp hx).1; have hxs2 : x ∈ s2 := (mem_inter.mp hx).2
  have hxU : x ∈ U := hRU s1 hs1R hxs1
  rw [hUeq] at hxU
  obtain ⟨a1, ha1C, hxa1⟩ := mem_biUnion.mp hxU
  have hCer : (C.erase a1).card = 2 := by rw [card_erase_of_mem ha1C, hC3]
  obtain ⟨a2, a3, ha23, hCer_eq⟩ := card_eq_two.mp hCer
  have ha2C : a2 ∈ C := mem_of_mem_erase (hCer_eq.symm ▸ mem_insert_self a2 {a3})
  have ha3C : a3 ∈ C := mem_of_mem_erase (hCer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a3))
  have ha12 : a1 ≠ a2 := (mem_erase.mp (hCer_eq.symm ▸ mem_insert_self a2 {a3})).1.symm
  have ha13 : a1 ≠ a3 := (mem_erase.mp (hCer_eq.symm ▸ mem_insert_of_mem (mem_singleton_self a3))).1.symm
  have hCeq : C = {a1, a2, a3} := (eq_of_subset_of_card_le
    (insert_subset ha1C (insert_subset ha2C (singleton_subset_iff.mpr ha3C)))
    (by rw [card_insert_of_notMem (by simp [ha12, ha13]), card_pair ha23, hC3])).symm
  -- Every t ∈ R \ C meets each of a1, a2, a3 in at most 1 point (by linearity), hence in exactly 1 point!
  have huniq_a : ∀ t ∈ R \ C, ∀ a ∈ C, ∀ u v, u ∈ t → u ∈ a → v ∈ t → v ∈ a → u = v := fun t ht a ha u v hu1 hu2 hv1 hv2 => by
    by_contra huv
    have hne : t ≠ a := fun h => (mem_sdiff.mp ht).2 (h ▸ ha)
    have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hu1, hu2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩)))).trans (hlin t (mem_sdiff.mp ht).1 a (hCR ha) hne)
    rw [card_pair huv] at hle; omega
  -- Extract y1 ∈ s1 ∩ a2, z1 ∈ s1 ∩ a3, y2 ∈ s2 ∩ a2, z2 ∈ s2 ∩ a3
  obtain ⟨y1, hy1⟩ := hhit1 a2 (hCR ha2C); obtain ⟨z1, hz1⟩ := hhit1 a3 (hCR ha3C)
  obtain ⟨y2, hy2⟩ := hhit2 a2 (hCR ha2C); obtain ⟨z2, hz2⟩ := hhit2 a3 (hCR ha3C)
  have hy12 : y1 ≠ y2 := fun h => by
    have hxy1 : x ≠ y1 := fun h' => Finset.disjoint_left.mp (hCdisj a1 ha1C a2 ha2C ha12) hxa1 (h' ▸ (mem_inter.mp hy1).1)
    have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hxs1, hxs2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy1).2, h ▸ (mem_inter.mp hy2).2⟩)))).trans
      (hlin s1 hs1R s2 hs2R hs12)
    rw [card_pair hxy1] at hle; omega
  have hz12 : z1 ≠ z2 := fun h => by
    have hxz1 : x ≠ z1 := fun h' => Finset.disjoint_left.mp (hCdisj a1 ha1C a3 ha3C ha13) hxa1 (h' ▸ (mem_inter.mp hz1).1)
    have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hxs1, hxs2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hz1).2, h ▸ (mem_inter.mp hz2).2⟩)))).trans
      (hlin s1 hs1R s2 hs2R hs12)
    rw [card_pair hxz1] at hle; omega
  have hs1_eq : s1 = {x, y1, z1} := by
    have hxy1 : x ≠ y1 := fun h => Finset.disjoint_left.mp (hCdisj a1 ha1C a2 ha2C ha12) hxa1 (h ▸ (mem_inter.mp hy1).1)
    have hxz1 : x ≠ z1 := fun h => Finset.disjoint_left.mp (hCdisj a1 ha1C a3 ha3C ha13) hxa1 (h ▸ (mem_inter.mp hz1).1)
    have hyz1 : y1 ≠ z1 := fun h => Finset.disjoint_left.mp (hCdisj a2 ha2C a3 ha3C ha23) (mem_inter.mp hy1).1 (h ▸ (mem_inter.mp hz1).1)
    exact (eq_of_subset_of_card_le
      (insert_subset hxs1 (insert_subset (mem_inter.mp hy1).2 (singleton_subset_iff.mpr (mem_inter.mp hz1).2)))
      (by rw [card_insert_of_notMem (by simp [hxy1, hxz1]), card_pair hyz1, hc3 s1 hs1R])).symm
  have hs2_eq : s2 = {x, y2, z2} := by
    have hxy2 : x ≠ y2 := fun h => Finset.disjoint_left.mp (hCdisj a1 ha1C a2 ha2C ha12) hxa1 (h ▸ (mem_inter.mp hy2).1)
    have hxz2 : x ≠ z2 := fun h => Finset.disjoint_left.mp (hCdisj a1 ha1C a3 ha3C ha13) hxa1 (h ▸ (mem_inter.mp hz2).1)
    have hyz2 : y2 ≠ z2 := fun h => Finset.disjoint_left.mp (hCdisj a2 ha2C a3 ha3C ha23) (mem_inter.mp hy2).1 (h ▸ (mem_inter.mp hz2).1)
    exact (eq_of_subset_of_card_le
      (insert_subset hxs2 (insert_subset (mem_inter.mp hy2).2 (singleton_subset_iff.mpr (mem_inter.mp hz2).2)))
      (by rw [card_insert_of_notMem (by simp [hxy2, hxz2]), card_pair hyz2, hc3 s2 hs2R])).symm
  -- Let E = (R \ C) \ {s1, s2}: |E| = 5!
  let E := (R \ C) \ {s1, s2}
  have hE5 : E.card = 5 := by
    have hsub : ({s1, s2} : Finset (Finset (Fin 13))) ⊆ R \ C := insert_subset hs1 (singleton_subset_iff.mpr hs2)
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset hCR, hR10, hC3, card_pair hs12]
  -- Partition E into Ex (x ∈ t), E12 (x ∉ t, y1 ∈ t -> z2 ∈ t), E21 (x ∉ t, y1 ∉ t -> z1 ∈ t ∧ y2 ∈ t)!
  have hEx_le1 : (E.filter fun t => x ∈ t).card ≤ 1 := by
    have hsub : E.filter (fun t => x ∈ t) ⊆ (((R.filter fun t => x ∈ t).erase a1).erase s1).erase s2 := fun t ht => by
      have htE := (mem_filter.mp ht).1
      have hts := (mem_sdiff.mp htE).2; simp only [mem_insert, mem_singleton] at hts; push Not at hts
      have htRC := (mem_sdiff.mp htE).1
      exact mem_erase.mpr ⟨hts.2, mem_erase.mpr ⟨hts.1, mem_erase.mpr ⟨fun h => (mem_sdiff.mp htRC).2 (h ▸ ha1C),
        mem_filter.mpr ⟨(mem_sdiff.mp htRC).1, (mem_filter.mp ht).2⟩⟩⟩⟩
    have ha1s1 : s1 ≠ a1 := fun h => (mem_sdiff.mp hs1).2 (h ▸ ha1C)
    have ha1s2 : s2 ≠ a1 := fun h => (mem_sdiff.mp hs2).2 (h ▸ ha1C)
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hs12.symm, mem_erase.mpr ⟨ha1s2, mem_filter.mpr ⟨hs2R, hxs2⟩⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨ha1s1, mem_filter.mpr ⟨hs1R, hxs1⟩⟩),
        card_erase_of_mem (mem_filter.mpr ⟨hCR ha1C, hxa1⟩)] at hle
    have := hd4 x; omega
  have hEn_le2 : (E.filter fun t => x ∉ t).card ≤ 2 := by
    let En := E.filter fun t => x ∉ t
    let g : Finset (Fin 13) → Bool := fun t => decide (y1 ∈ t)
    have hinj : Set.InjOn g (En : Set (Finset (Fin 13))) := fun t1 h1 t2 h2 heq => by
      have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
      have ht1RC := (mem_sdiff.mp (mem_filter.mp h1').1).1
      have ht2RC := (mem_sdiff.mp (mem_filter.mp h2').1).1
      have hnx1 := (mem_filter.mp h1').2; have hnx2 := (mem_filter.mp h2').2
      by_contra hne
      have hpair : ∀ u v, u ≠ v → u ∈ t1 → v ∈ t1 → u ∈ t2 → v ∈ t2 → False := fun u v huv hu1 hv1 hu2 hv2 => by
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hu1, hu2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩)))).trans
          (hlin t1 (mem_sdiff.mp ht1RC).1 t2 (mem_sdiff.mp ht2RC).1 hne)
        rw [card_pair huv] at hle; omega
      have hcase : ∀ t ∈ En, (y1 ∈ t → z2 ∈ t) ∧ (y1 ∉ t → z1 ∈ t ∧ y2 ∈ t) := fun t ht => by
        have htRC := (mem_sdiff.mp (mem_filter.mp ht).1).1
        have htR := (mem_sdiff.mp htRC).1
        have hnx := (mem_filter.mp ht).2
        obtain ⟨u1, hu1⟩ := hhit1 t htR; obtain ⟨u2, hu2⟩ := hhit2 t htR
        have hu1s := (mem_inter.mp hu1).2; rw [hs1_eq] at hu1s; simp only [mem_insert, mem_singleton] at hu1s
        have hu2s := (mem_inter.mp hu2).2; rw [hs2_eq] at hu2s; simp only [mem_insert, mem_singleton] at hu2s
        have hu1_t := (mem_inter.mp hu1).1; have hu2_t := (mem_inter.mp hu2).1
        constructor
        · intro hy1t
          rcases hu2s with h | h | h <;> rw [h] at hu2_t
          · exact absurd hu2_t hnx
          · exact absurd (huniq_a t htRC a2 ha2C y1 y2 hy1t (mem_inter.mp hy1).1 hu2_t (mem_inter.mp hy2).1) hy12
          · exact hu2_t
        · intro hny1
          have hz1t : z1 ∈ t := by
            rcases hu1s with h | h | h <;> rw [h] at hu1_t
            · exact absurd hu1_t hnx
            · exact absurd hu1_t hny1
            · exact hu1_t
          refine ⟨hz1t, ?_⟩
          rcases hu2s with h | h | h <;> rw [h] at hu2_t
          · exact absurd hu2_t hnx
          · exact hu2_t
          · exact absurd (huniq_a t htRC a3 ha3C z1 z2 hz1t (mem_inter.mp hz1).1 hu2_t (mem_inter.mp hz2).1) hz12
      dsimp only [g] at heq
      by_cases hy : y1 ∈ t1
      · have hy2' : y1 ∈ t2 := by simpa [hy] using heq.symm
        have hy1z2 : y1 ≠ z2 := fun h => Finset.disjoint_left.mp (hCdisj a2 ha2C a3 ha3C ha23) (mem_inter.mp hy1).1 (h ▸ (mem_inter.mp hz2).1)
        exact hpair y1 z2 hy1z2 hy ((hcase t1 h1').1 hy) hy2' ((hcase t2 h2').1 hy2')
      · have hny2' : y1 ∉ t2 := by simpa [hy] using heq.symm
        have hz1y2 : z1 ≠ y2 := fun h => Finset.disjoint_left.mp (hCdisj a2 ha2C a3 ha3C ha23) (mem_inter.mp hy2).1 (h ▸ (mem_inter.mp hz1).1)
        exact hpair z1 y2 hz1y2 ((hcase t1 h1').2 hy).1 ((hcase t1 h1').2 hy).2
          ((hcase t2 h2').2 hny2').1 ((hcase t2 h2').2 hny2').2
    calc En.card ≤ (Finset.univ : Finset Bool).card :=
          card_le_card_of_injOn g (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
      _ = 2 := by simp
  have hsp := card_filter_add_card_filter_not (s := E) (p := fun t => x ∈ t)
  omega

/-- Every `12`-triple linear system `R` on a `9`-point set `U` (`Δ_R ≤ 4`) is `AG(2, 3)`:
`Disjoint` + equality partitions `R` into `4` parallel classes of size `3`. -/
private lemma sts9_of_card12 (R : Finset (Finset (Fin 13))) (U : Finset (Fin 13))
    (hU9 : U.card = 9) (hR12 : R.card = 12) (hRU : ∀ t ∈ R, t ⊆ U)
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4) :
    ∃ cR : ↑R → Fin 4,
      (∀ A B : ↑R, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B) ∧
      (∀ c : Fin 4, (Finset.univ.filter fun A : ↑R => cR A = c).card = 3) := by
  -- Every v ∈ U has d_R(v) = 4
  have hsum36 : ∑ v ∈ U, (R.filter fun t => v ∈ t).card = 36 := by
    calc ∑ v ∈ U, (R.filter fun t => v ∈ t).card
        = ∑ v ∈ U, ∑ t ∈ R, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => card_filter _ _
      _ = ∑ t ∈ R, ∑ v ∈ U, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ R, t.card := sum_congr rfl fun t ht => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hRU t ht hv
      _ = ∑ _t ∈ R, 3 := sum_congr rfl hc3
      _ = 36 := by rw [sum_const, smul_eq_mul, hR12]
  have hd_eq4 : ∀ v ∈ U, (R.filter fun t => v ∈ t).card = 4 := fun v hv => by
    by_contra hne
    have hlt : (R.filter fun t => v ∈ t).card ≤ 3 := by have := hd4 v; omega
    have hrest : ∑ x ∈ U.erase v, (R.filter fun t => x ∈ t).card ≤ 32 := by
      calc _ ≤ ∑ _x ∈ U.erase v, 4 := sum_le_sum fun x _ => hd4 x
        _ = 32 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hU9]
    rw [← add_sum_erase U _ hv] at hsum36; omega
  -- Every pair {x, y} ⊆ U (x ≠ y) lies in some t ∈ R!
  have hcovU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ t ∈ R, x ∈ t ∧ y ∈ t := fun x hx y hy hxy => by
    let Bx := R.filter fun t => x ∈ t
    have hpw : (Bx : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase x) := fun a ha b hb hne =>
      Finset.disjoint_left.mpr fun z hza hzb => by
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)))).trans
          (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair (mem_erase.mp hza).1.symm] at hle; omega
    have hsub : Bx.biUnion (fun t => t.erase x) ⊆ U.erase x := biUnion_subset.mpr fun t ht =>
      erase_subset_erase x (hRU t (mem_filter.mp ht).1)
    have hcard : (Bx.biUnion (fun t => t.erase x)).card = 8 := by
      rw [card_biUnion hpw, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hc3 t (mem_filter.mp ht).1],
          sum_const, smul_eq_mul, hd_eq4 x hx]
    have heq : Bx.biUnion (fun t => t.erase x) = U.erase x :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hx, hU9, hcard])
    have hym : y ∈ Bx.biUnion (fun t => t.erase x) := heq.symm ▸ mem_erase.mpr ⟨hxy.symm, hy⟩
    obtain ⟨t, htBx, hyt⟩ := mem_biUnion.mp hym
    exact ⟨t, (mem_filter.mp htBx).1, (mem_filter.mp htBx).2, (mem_erase.mp hyt).2⟩
  -- Key property of STS(9): for any disjoint a, b ∈ R, U \ (a ∪ b) ∈ R!
  have hthird : ∀ a ∈ R, ∀ b ∈ R, Disjoint a b → U \ (a ∪ b) ∈ R := fun a ha b hb hab => by
    let wset := U \ (a ∪ b)
    have hw3 : wset.card = 3 := by
      rw [card_sdiff_of_subset (union_subset (hRU a ha) (hRU b hb)), card_union_of_disjoint hab, hU9, hc3 a ha, hc3 b hb]
    obtain ⟨u, hu, hw2⟩ : ∃ u ∈ wset, (wset.erase u).card = 2 := by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < wset.card)
      exact ⟨u, hu, by rw [card_erase_of_mem hu, hw3]⟩
    obtain ⟨v, _, huv, hwer⟩ := card_eq_two.mp hw2
    have hv : v ∈ wset := mem_of_mem_erase (hwer.symm ▸ mem_insert_self v _)
    have huv_ne : u ≠ v := (mem_erase.mp (hwer.symm ▸ mem_insert_self v _)).1.symm
    obtain ⟨c, hcR, huc, hvc⟩ := hcovU u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv_ne
    -- Third point z of c cannot lie in a (nor in b)!
    obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, hvc⟩),
      card_erase_of_mem huc, hc3 c hcR]; omega : 0 < ((c.erase u).erase v).card)
    have hzc : z ∈ c := mem_of_mem_erase (mem_of_mem_erase hz)
    have hzu : z ≠ u := (mem_erase.mp (mem_of_mem_erase hz)).1
    have hzv : z ≠ v := (mem_erase.mp hz).1
    have hnot_in : ∀ p ∈ R, ∀ q ∈ R, Disjoint p q → p ∪ q = a ∪ b → z ∉ p := fun p hp q hq hpq hpq_eq hzp => by
      -- The 2 triples of (R.filter (z ∈ ·)) other than p and c must cover q (size 3) inside their 4 non-z points -> pigeonhole!
      have hpc : c ≠ p := fun h => by
        have hup : u ∈ a ∪ b := hpq_eq ▸ mem_union_left q (h ▸ huc)
        exact (mem_sdiff.mp hu).2 hup
      let Bz := ((R.filter fun t => z ∈ t).erase p).erase c
      have hBz2 : Bz.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hpc, mem_filter.mpr ⟨hcR, hzc⟩⟩),
            card_erase_of_mem (mem_filter.mpr ⟨hp, hzp⟩), hd_eq4 z (hRU c hcR hzc)]
      -- Every y ∈ q lies in some t ∈ Bz (since y ≠ z, and pair {z, y} cannot be in p or c!)
      have hcov_q : ∀ y ∈ q, ∃ t ∈ Bz, y ∈ t := fun y hyq => by
        have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hpq hzp (h ▸ hyq)
        obtain ⟨t, htR, hzt, hyt⟩ := hcovU z (hRU c hcR hzc) y (hRU q hq hyq) hyz.symm
        have htp : t ≠ p := fun h => Finset.disjoint_left.mp hpq (h ▸ hyt) hyq
        have htc : t ≠ c := fun h => by
          have hyc : y ∈ c := h ▸ hyt
          have hceq : c = {u, v, z} := (eq_of_subset_of_card_le
            (insert_subset huc (insert_subset hvc (singleton_subset_iff.mpr hzc)))
            (by rw [card_insert_of_notMem (by simp [huv_ne, hzu.symm]), card_pair hzv.symm, hc3 c hcR])).symm
          rw [hceq] at hyc; simp only [mem_insert, mem_singleton] at hyc
          rcases hyc with rfl | rfl | rfl
          · exact (mem_sdiff.mp hu).2 (hpq_eq ▸ mem_union_right p hyq)
          · exact (mem_sdiff.mp hv).2 (hpq_eq ▸ mem_union_right p hyq)
          · exact hyz rfl
        exact ⟨t, mem_erase.mpr ⟨htc, mem_erase.mpr ⟨htp, mem_filter.mpr ⟨htR, hzt⟩⟩⟩, hyt⟩
      -- Map each y ∈ q to some t ∈ Bz containing y -> by linearity, injective! Contradicts 3 ≤ 2!
      let f : Fin 13 → Finset (Fin 13) := fun y => if h : y ∈ q then (hcov_q y h).choose else ∅
      have hinj : Set.InjOn f (q : Set (Fin 13)) := fun y1 h1 y2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        set t := (hcov_q y1 h1').choose
        have ht1 := (hcov_q y1 h1').choose_spec; have ht2 := (hcov_q y2 h2').choose_spec; rw [← heq] at ht2
        by_contra hne
        have htq : t ≠ q := fun h => Finset.disjoint_left.mp hpq hzp (h ▸ (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase ht1.1))).2)
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨ht1.2, h1'⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ht2.2, h2'⟩)))).trans
          (hlin t (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase ht1.1))).1 q hq htq)
        rw [card_pair hne] at hle; omega
      have hle := card_le_card_of_injOn f (fun y hy => by
        dsimp only [f]; rw [dif_pos (mem_coe.mp hy)]; exact mem_coe.mpr (hcov_q y (mem_coe.mp hy)).choose_spec.1) hinj
      rw [hc3 q hq, hBz2] at hle; omega
    have hzna : z ∉ a := hnot_in a ha b hb hab rfl
    have hznb : z ∉ b := hnot_in b hb a ha hab.symm (union_comm b a)
    have hzw : z ∈ wset := mem_sdiff.mpr ⟨hRU c hcR hzc, fun h => by rcases mem_union.mp h with h1 | h2; exact hzna h1; exact hznb h2⟩
    have hceq : c = wset := eq_of_subset_of_card_le (by
      have hc3eq : c = {u, v, z} := (eq_of_subset_of_card_le
        (insert_subset huc (insert_subset hvc (singleton_subset_iff.mpr hzc)))
        (by rw [card_insert_of_notMem (by simp [huv_ne, hzu.symm]), card_pair hzv.symm, hc3 c hcR])).symm
      rw [hc3eq]; exact insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hzw)))
      (by rw [hc3 c hcR, hw3])
    change wset ∈ R; exact hceq ▸ hcR
  -- Define parallel class of a ∈ R: cls a = {b ∈ R | b = a ∨ Disjoint a b}, ALWAYS size 3 and pairwise disjoint!
  let cls (a : Finset (Fin 13)) : Finset (Finset (Fin 13)) := R.filter fun b => b = a ∨ Disjoint a b
  have hcls_card3 : ∀ a ∈ R, (cls a).card = 3 := fun a ha => by
    have hdj : (R.filter fun b => Disjoint a b).card = 2 := by
      -- Each of the 3 points of a has 3 other triples, all 9 distinct by linearity!
      have hdisj_all : ((R.erase a).filter fun b => (a ∩ b).Nonempty).card = 9 := by
        have hbi : (R.erase a).filter (fun b => (a ∩ b).Nonempty) = a.biUnion fun v => (R.filter fun b => v ∈ b).erase a := by
          ext b; simp only [mem_filter, mem_erase, mem_biUnion]
          constructor
          · rintro ⟨⟨hba, hbR⟩, ⟨v, hv⟩⟩; exact ⟨v, (mem_inter.mp hv).1, hba, hbR, (mem_inter.mp hv).2⟩
          · rintro ⟨v, hva, hba, hbR, hvb⟩; exact ⟨⟨hba, hbR⟩, ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩⟩
        have hpw : (a : Set (Fin 13)).PairwiseDisjoint (fun v => (R.filter fun b => v ∈ b).erase a) := fun x hx y hy hxy =>
          Finset.disjoint_left.mpr fun b hbx hby => by
            have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hbx)).2, mem_coe.mp hx⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hby)).2, mem_coe.mp hy⟩)))).trans
              (hlin b (mem_filter.mp (mem_of_mem_erase hbx)).1 a ha (mem_erase.mp hbx).1)
            rw [card_pair hxy] at hle; omega
        rw [hbi, card_biUnion hpw, sum_congr rfl fun v hv => by rw [card_erase_of_mem (mem_filter.mpr ⟨ha, hv⟩), hd_eq4 v (hRU a ha hv)],
            sum_const, smul_eq_mul, hc3 a ha]
      have hunion : (R.filter fun b => Disjoint a b) ∪ ((R.erase a).filter fun b => (a ∩ b).Nonempty) = R.erase a := by
        ext b; simp only [mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hbR, hd⟩ | ⟨⟨hba, hbR⟩, _⟩)
          · exact ⟨fun h => by subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 b hbR]; omega : 0 < b.card); exact Finset.disjoint_left.mp hd hv hv, hbR⟩
          · exact ⟨hba, hbR⟩
        · rintro ⟨hba, hbR⟩
          by_cases hi : (a ∩ b).Nonempty
          · exact Or.inr ⟨⟨hba, hbR⟩, hi⟩
          · exact Or.inl ⟨hbR, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi)⟩
      have hd_dj : Disjoint (R.filter fun b => Disjoint a b) ((R.erase a).filter fun b => (a ∩ b).Nonempty) :=
        Finset.disjoint_left.mpr fun b h1 h2 => by
          obtain ⟨v, hv⟩ := (mem_filter.mp h2).2
          exact Finset.disjoint_left.mp (mem_filter.mp h1).2 (mem_inter.mp hv).1 (mem_inter.mp hv).2
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hd_dj, card_erase_of_mem ha, hR12, hdisj_all] at hc; omega
    have hceq : cls a = insert a (R.filter fun b => Disjoint a b) := by
      ext b; simp only [cls, mem_filter, mem_insert]
      exact ⟨fun ⟨hbR, h⟩ => by rcases h with rfl | hd; exact Or.inl rfl; exact Or.inr ⟨hbR, hd⟩,
        fun h => by rcases h with rfl | ⟨hbR, hd⟩; exact ⟨ha, Or.inl rfl⟩; exact ⟨hbR, Or.inr hd⟩⟩
    have hnot : a ∉ R.filter fun b => Disjoint a b := fun h => by
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a ha]; omega : 0 < a.card)
      exact Finset.disjoint_left.mp (mem_filter.mp h).2 hv hv
    rw [hceq, card_insert_of_notMem hnot, hdj]
  -- If b ∈ cls a, then cls b = cls a (since cls a = {a, b, U \ (a ∪ b)} are pairwise disjoint)!
  have hcls_eq : ∀ a ∈ R, ∀ b ∈ cls a, cls b = cls a := fun a ha b hb => by
    have hbR := (mem_filter.mp hb).1
    rcases (mem_filter.mp hb).2 with rfl | hab
    · rfl
    · let c := U \ (a ∪ b)
      have hcR : c ∈ R := hthird a ha b hbR hab
      have hac : Disjoint a c := Finset.disjoint_left.mpr fun x hxa hxc => (mem_sdiff.mp hxc).2 (mem_union_left b hxa)
      have hbc : Disjoint b c := Finset.disjoint_left.mpr fun x hxb hxc => (mem_sdiff.mp hxc).2 (mem_union_right a hxb)
      have hba : a ≠ b := fun h => by
        subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a ha]; omega : 0 < a.card)
        exact Finset.disjoint_left.mp hab hv hv
      have hca : a ≠ c := fun h => by
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a ha]; omega : 0 < a.card)
        exact Finset.disjoint_left.mp hac hv (h ▸ hv)
      have hcb : b ≠ c := fun h => by
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 b hbR]; omega : 0 < b.card)
        exact Finset.disjoint_left.mp hbc hv (h ▸ hv)
      have hsub_a : ({a, b, c} : Finset (Finset (Fin 13))) ⊆ cls a :=
        insert_subset (mem_filter.mpr ⟨ha, Or.inl rfl⟩)
          (insert_subset hb (singleton_subset_iff.mpr (mem_filter.mpr ⟨hcR, Or.inr hac⟩)))
      have hsub_b : ({a, b, c} : Finset (Finset (Fin 13))) ⊆ cls b :=
        insert_subset (mem_filter.mpr ⟨ha, Or.inr hab.symm⟩)
          (insert_subset (mem_filter.mpr ⟨hbR, Or.inl rfl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hcR, Or.inr hbc⟩)))
      have h3 : ({a, b, c} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hba, hca]), card_pair hcb]
      have ha_eq := eq_of_subset_of_card_le hsub_a (by rw [hcls_card3 a ha, h3])
      have hb_eq := eq_of_subset_of_card_le hsub_b (by rw [hcls_card3 b hbR, h3])
      exact hb_eq.symm.trans ha_eq
  -- The image Q = R.image cls partitions R into 4 classes of size 3!
  let Q := R.image cls
  have hQ_disj : ∀ C1 ∈ Q, ∀ C2 ∈ Q, C1 ≠ C2 → Disjoint C1 C2 := fun C1 h1 C2 h2 hne => by
    obtain ⟨a1, ha1, rfl⟩ := mem_image.mp h1
    obtain ⟨a2, ha2, rfl⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mpr fun b hb1 hb2 => hne ((hcls_eq a1 ha1 b hb1).symm.trans (hcls_eq a2 ha2 b hb2))
  have hQ_union : Q.biUnion id = R := by
    ext b; simp only [mem_biUnion, id, mem_image, Q]
    exact ⟨fun ⟨_, ⟨a, _, rfl⟩, hb⟩ => (mem_filter.mp hb).1,
      fun hb => ⟨cls b, ⟨b, hb, rfl⟩, mem_filter.mpr ⟨hb, Or.inl rfl⟩⟩⟩
  have hQ4 : Q.card = 4 := by
    have h12 := congrArg Finset.card hQ_union
    rw [card_biUnion (s := Q) (t := id) (fun C1 h1 C2 h2 hne => hQ_disj C1 h1 C2 h2 hne), hR12] at h12
    simp only [id] at h12
    have hsumQ : ∑ C ∈ Q, C.card = ∑ _C ∈ Q, 3 :=
      sum_congr rfl fun C hC => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hC; exact hcls_card3 a ha
    rw [hsumQ, sum_const, smul_eq_mul] at h12
    omega
  let e4 : ↑Q ≃ Fin 4 := Finset.equivFinOfCardEq hQ4
  let cR : ↑R → Fin 4 := fun A => e4 ⟨cls A.1, mem_image.mpr ⟨A.1, A.2, rfl⟩⟩
  refine ⟨cR, fun A B hAB hinter heq => ?_, fun c => ?_⟩
  · have hclsAB : cls A.1 = cls B.1 := congrArg Subtype.val (e4.injective heq)
    have hBinA : B.1 ∈ cls A.1 := hclsAB ▸ mem_filter.mpr ⟨B.2, Or.inl rfl⟩
    rcases (mem_filter.mp hBinA).2 with hEq | hDisj
    · exact hAB (Subtype.ext hEq.symm)
    · obtain ⟨v, hv⟩ := hinter
      exact Finset.disjoint_left.mp hDisj (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · set C := (e4.symm c).1
    have hCQ : C ∈ Q := (e4.symm c).2
    obtain ⟨a, haR, hCeq⟩ := mem_image.mp hCQ
    have hbij : (Finset.univ.filter fun A : ↑R => cR A = c).card = C.card :=
      card_bij (fun A _ => A.1)
        (fun A hA => by
          have hcA : cls A.1 = C := by
            have := congrArg e4.symm (mem_filter.mp hA).2
            rw [Equiv.symm_apply_apply] at this
            exact congrArg Subtype.val this
          exact hcA ▸ mem_filter.mpr ⟨A.2, Or.inl rfl⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (mem_filter.mp (hCeq ▸ hb)).1⟩, mem_filter.mpr ⟨mem_univ _, by
          dsimp only [cR]
          have : cls b = C := hCeq ▸ hcls_eq a haR b (hCeq ▸ hb)
          have hsub : (⟨cls b, mem_image.mpr ⟨b, (mem_filter.mp (hCeq ▸ hb)).1, rfl⟩⟩ : ↑Q) = e4.symm c := Subtype.ext this
          rw [hsub, Equiv.apply_symm_apply]⟩, rfl⟩)
    rw [hbij, ← hCeq, hcls_card3 a haR]

/-- Every `11`-triple linear system `R` on a `9`-point set `U` (`Δ_R ≤ 4`) extends to `AG(2, 3)`
and has a proper `4`-coloring of class sizes `[3, 3, 3, 2]`. -/
private lemma sts9_of_card11 (R : Finset (Finset (Fin 13))) (U : Finset (Fin 13))
    (hU9 : U.card = 9) (hR11 : R.card = 11) (hRU : ∀ t ∈ R, t ⊆ U)
    (hc3 : ∀ t ∈ R, t.card = 3)
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (R.filter fun t => v ∈ t).card ≤ 4) :
    ∃ cR : ↑R → Fin 4,
      (∀ A B : ↑R, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B) ∧
      (∀ c : Fin 4, (Finset.univ.filter fun A : ↑R => cR A = c).card = if c.1 < 3 then 3 else 2) := by
  -- Count pairs covered by R inside U.powersetCard 2 (33 out of 36, so 3 uncovered pairs!)
  let Pcov : Finset (Finset (Fin 13)) := R.biUnion fun t => t.powersetCard 2
  have hPcov_sub : Pcov ⊆ U.powersetCard 2 := biUnion_subset.mpr fun t ht => powersetCard_mono (hRU t ht)
  have hPcov_pw : (R : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.powersetCard 2) := fun a ha b hb hne =>
    Finset.disjoint_left.mpr fun p hpa hpb => by
      have hp2 := (mem_powersetCard.mp hpa).2
      have hsub : p ⊆ a ∩ b := subset_inter (mem_powersetCard.mp hpa).1 (mem_powersetCard.mp hpb).1
      have hle := (card_le_card hsub).trans (hlin a (mem_coe.mp ha) b (mem_coe.mp hb) hne)
      omega
  have hPcov_33 : Pcov.card = 33 := by
    rw [card_biUnion hPcov_pw, sum_congr rfl fun t ht => by rw [card_powersetCard, hc3 t ht],
        sum_const, smul_eq_mul, hR11]; rfl
  let Punc := U.powersetCard 2 \ Pcov
  have hPunc_3 : Punc.card = 3 := by
    rw [card_sdiff_of_subset hPcov_sub, card_powersetCard, hU9, hPcov_33]; rfl
  -- For any v ∈ U, the number of uncovered pairs containing v is 8 - 2 * d_R(v) ≤ 3, so d_R(v) ≥ 3!
  have hd_ge3 : ∀ v ∈ U, 3 ≤ (R.filter fun t => v ∈ t).card := fun v hv => by
    let Bv := R.filter fun t => v ∈ t
    have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase v) := fun a ha b hb hne =>
      Finset.disjoint_left.mpr fun z hza hzb => by
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)))).trans
          (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
        rw [card_pair (mem_erase.mp hza).1.symm] at hle; omega
    let Nv := Bv.biUnion fun t => t.erase v
    have hNv_sub : Nv ⊆ U.erase v := biUnion_subset.mpr fun t ht => erase_subset_erase v (hRU t (mem_filter.mp ht).1)
    have hNv_card : Nv.card = 2 * Bv.card := by
      rw [card_biUnion hpw, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hc3 t (mem_filter.mp ht).1],
          sum_const, smul_eq_mul, mul_comm]
    let Miss := (U.erase v) \ Nv
    have hMiss_sub : Miss.image (fun y => ({v, y} : Finset (Fin 13))) ⊆ Punc := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      have hyv : y ≠ v := (mem_erase.mp (mem_sdiff.mp hy).1).1
      have hyU : y ∈ U := (mem_erase.mp (mem_sdiff.mp hy).1).2
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv (singleton_subset_iff.mpr hyU), card_pair hyv.symm⟩, fun h => ?_⟩
      obtain ⟨t, htR, hsub⟩ := mem_biUnion.mp h
      have hvt : v ∈ t := (mem_powersetCard.mp hsub).1 (mem_insert_self v {y})
      have hyt : y ∈ t := (mem_powersetCard.mp hsub).1 (mem_insert_of_mem (mem_singleton_self y))
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htR, hvt⟩, mem_erase.mpr ⟨hyv, hyt⟩⟩)
    have hinj : Set.InjOn (fun y => ({v, y} : Finset (Fin 13))) (Miss : Set (Fin 13)) := fun y1 h1 y2 h2 heq => by
      dsimp only at heq
      have h1v : y1 ≠ v := (mem_erase.mp (mem_sdiff.mp (mem_coe.mp h1)).1).1
      have hm : y1 ∈ ({v, y2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self y1)
      simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl h1v; rfl
    have hle : Miss.card ≤ 3 := by
      rw [← hPunc_3, ← card_image_of_injOn hinj]; exact card_le_card hMiss_sub
    rw [card_sdiff_of_subset hNv_sub, card_erase_of_mem hv, hU9, hNv_card] at hle
    change 3 ≤ Bv.card; omega
  -- So M = {v ∈ U | d_R(v) = 3} has card 3, and M ∉ R, and R' = insert M R is an STS(9)!
  let M := U.filter fun v => (R.filter fun t => v ∈ t).card = 3
  have hsum33 : ∑ v ∈ U, (R.filter fun t => v ∈ t).card = 33 := by
    calc ∑ v ∈ U, (R.filter fun t => v ∈ t).card
        = ∑ v ∈ U, ∑ t ∈ R, if v ∈ t then 1 else 0 := sum_congr rfl fun v _ => card_filter _ _
      _ = ∑ t ∈ R, ∑ v ∈ U, if v ∈ t then 1 else 0 := sum_comm
      _ = ∑ t ∈ R, t.card := sum_congr rfl fun t ht => by
            rw [← card_filter]; congr 1; ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hRU t ht hv
      _ = ∑ _t ∈ R, 3 := sum_congr rfl hc3
      _ = 33 := by rw [sum_const, smul_eq_mul, hR11]
  have hM3 : M.card = 3 := by
    have hsplit : ∑ v ∈ U, (R.filter fun t => v ∈ t).card =
        (∑ v ∈ M, (R.filter fun t => v ∈ t).card) + ∑ v ∈ U \ M, (R.filter fun t => v ∈ t).card :=
      (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
    have h1 : ∑ v ∈ M, (R.filter fun t => v ∈ t).card = 3 * M.card := by
      rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ v ∈ U \ M, (R.filter fun t => v ∈ t).card = 4 * (U \ M).card := by
      rw [sum_congr rfl fun v hv => show (R.filter fun t => v ∈ t).card = 4 by
            have hge := hd_ge3 v (mem_sdiff.mp hv).1; have hle := hd4 v
            have hne : (R.filter fun t => v ∈ t).card ≠ 3 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, h⟩)
            omega, sum_const, smul_eq_mul, mul_comm]
    rw [card_sdiff_of_subset (filter_subset _ _), hU9] at h2
    have hMle : M.card ≤ 9 := hU9 ▸ card_le_card (filter_subset _ _)
    have h33eq : 33 = 3 * M.card + 4 * (9 - M.card) := by rw [← hsum33, hsplit, h1, h2]
    omega
  -- Every pair inside Punc is a subset of M! Since |Punc| = 3 = C(3, 2) = |M.powersetCard 2|, Punc = M.powersetCard 2!
  have hPunc_eq : Punc = M.powersetCard 2 := by
    have hsub : Punc ⊆ M.powersetCard 2 := fun p hp => by
      have hpU := (mem_powersetCard.mp (mem_sdiff.mp hp).1).1
      have hp2 := (mem_powersetCard.mp (mem_sdiff.mp hp).1).2
      have hnp := (mem_sdiff.mp hp).2
      refine mem_powersetCard.mpr ⟨fun x hxp => mem_filter.mpr ⟨hpU hxp, ?_⟩, hp2⟩
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hxp, hp2]; omega : 0 < (p.erase x).card)
      have hyx : y ≠ x := (mem_erase.mp hy).1; have hyp : y ∈ p := (mem_erase.mp hy).2
      have hpeq : p = {x, y} := (eq_of_subset_of_card_le (insert_subset hxp (singleton_subset_iff.mpr hyp))
        (by rw [card_pair hyx.symm, hp2])).symm
      -- If d_R(x) = 4, then x is covered with all 8 other points of U, contradicting p ∉ Pcov!
      by_contra hne3
      have hx4 : (R.filter fun t => x ∈ t).card = 4 := by have := hd_ge3 x (hpU hxp); have := hd4 x; omega
      let Bx := R.filter fun t => x ∈ t
      have hpw : (Bx : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase x) := fun a ha b hb hne =>
        Finset.disjoint_left.mpr fun z hza hzb => by
          have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hza).2, (mem_erase.mp hzb).2⟩)))).trans
            (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
          rw [card_pair (mem_erase.mp hza).1.symm] at hle; omega
      have heq : Bx.biUnion (fun t => t.erase x) = U.erase x := eq_of_subset_of_card_le
        (biUnion_subset.mpr fun t ht => erase_subset_erase x (hRU t (mem_filter.mp ht).1))
        (by rw [card_biUnion hpw, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hc3 t (mem_filter.mp ht).1],
                sum_const, smul_eq_mul, hx4, card_erase_of_mem (hpU hxp), hU9])
      obtain ⟨t, htBx, hyt⟩ := mem_biUnion.mp (heq.symm ▸ mem_erase.mpr ⟨hyx, hpU hyp⟩)
      exact hnp (mem_biUnion.mpr ⟨t, (mem_filter.mp htBx).1,
        mem_powersetCard.mpr ⟨hpeq ▸ insert_subset (mem_filter.mp htBx).2 (singleton_subset_iff.mpr (mem_erase.mp hyt).2), hp2⟩⟩)
    exact eq_of_subset_of_card_le hsub (by rw [card_powersetCard, hM3, hPunc_3]; rfl)
  -- Hence M has |M ∩ t| ≤ 1 for all t ∈ R (and M ∉ R), so R' = insert M R satisfies sts9_of_card12!
  have hMlin : ∀ t ∈ R, (M ∩ t).card ≤ 1 := fun t ht => by
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
    have hp_in : ({x, y} : Finset (Fin 13)) ∈ Punc := by
      rw [hPunc_eq]; exact mem_powersetCard.mpr ⟨insert_subset (mem_inter.mp hx).1 (singleton_subset_iff.mpr (mem_inter.mp hy).1), card_pair hxy⟩
    exact (mem_sdiff.mp hp_in).2 (mem_biUnion.mpr ⟨t, ht,
      mem_powersetCard.mpr ⟨insert_subset (mem_inter.mp hx).2 (singleton_subset_iff.mpr (mem_inter.mp hy).2), card_pair hxy⟩⟩)
  have hMnotR : M ∉ R := fun h => by have := hMlin M h; rw [inter_self, hM3] at this; omega
  let R' := insert M R
  have hR'12 : R'.card = 12 := by rw [card_insert_of_notMem hMnotR, hR11]
  have hR'U : ∀ t ∈ R', t ⊆ U := fun t ht => by rcases mem_insert.mp ht with rfl | h; exact filter_subset _ _; exact hRU t h
  have hR'c3 : ∀ t ∈ R', t.card = 3 := fun t ht => by rcases mem_insert.mp ht with rfl | h; exact hM3; exact hc3 t h
  have hR'lin : ∀ a ∈ R', ∀ b ∈ R', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb hne => by
    rcases mem_insert.mp ha with rfl | haR <;> rcases mem_insert.mp hb with rfl | hbR
    · exact absurd rfl hne
    · exact hMlin b hbR
    · rw [inter_comm]; exact hMlin a haR
    · exact hlin a haR b hbR hne
  have hR'd4 : ∀ v : Fin 13, (R'.filter fun t => v ∈ t).card ≤ 4 := fun v => by
    by_cases hvM : v ∈ M
    · have hsub : R'.filter (fun t => v ∈ t) ⊆ insert M (R.filter fun t => v ∈ t) := fun t ht => by
        rcases mem_insert.mp (mem_filter.mp ht).1 with rfl | h; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_filter.mpr ⟨h, (mem_filter.mp ht).2⟩)
      have h3 := (mem_filter.mp hvM).2
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · have heq : R'.filter (fun t => v ∈ t) = R.filter (fun t => v ∈ t) := by
        ext t; simp only [R', mem_filter, mem_insert]
        exact ⟨fun ⟨h, hvt⟩ => ⟨h.resolve_left (fun h' => hvM (h' ▸ hvt)), hvt⟩, fun ⟨ht, hvt⟩ => ⟨Or.inr ht, hvt⟩⟩
      rw [heq]; exact hd4 v
  obtain ⟨c', hc'_prop, hc'_3⟩ := sts9_of_card12 R' U hU9 hR'12 hR'U hR'c3 hR'lin hR'd4
  -- Swap color of M with 3 so colors 0,1,2 have size 3 and color 3 has size 2 in R!
  let cM : Fin 4 := c' ⟨M, mem_insert_self M R⟩
  let sw : Fin 4 → Fin 4 := fun c => if c = cM then 3 else if c = 3 then cM else c
  have hsw_inv : ∀ c, sw (sw c) = c := fun c => by dsimp only [sw]; split_ifs <;> simp_all
  have hsw_inj : Function.Injective sw := Function.LeftInverse.injective hsw_inv
  let cR : ↑R → Fin 4 := fun A => sw (c' ⟨A.1, mem_insert_of_mem A.2⟩)
  refine ⟨cR, fun A B hAB hinter heq => ?_, fun c => ?_⟩
  · exact hc'_prop ⟨A.1, mem_insert_of_mem A.2⟩ ⟨B.1, mem_insert_of_mem B.2⟩
      (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑R' → Finset (Fin 13)) h)))
      hinter (hsw_inj heq)
  · -- Preimage in R' has size 3, and M has sw (c' M) = 3!
    let S' := Finset.univ.filter fun A : ↑R' => sw (c' A) = c
    have hS'3 : S'.card = 3 := by
      have heq : S' = Finset.univ.filter fun A : ↑R' => c' A = sw c := by
        ext A; simp only [S', mem_filter, mem_univ, true_and]
        exact ⟨fun h => by rw [← h, hsw_inv], fun h => by rw [h, hsw_inv]⟩
      rw [heq]; exact hc'_3 (sw c)
    let emb : ↑R → ↑R' := fun A => ⟨A.1, mem_insert_of_mem A.2⟩
    have hemb_inj : Function.Injective emb := fun A B h =>
      Subtype.ext (congrArg (Subtype.val : ↑R' → Finset (Fin 13)) h)
    have himg : (Finset.univ.filter fun A : ↑R => cR A = c).image emb = S'.erase ⟨M, mem_insert_self M R⟩ := by
      ext X; simp only [mem_image, mem_filter, mem_univ, true_and, mem_erase, S', cR, emb]
      constructor
      · rintro ⟨A, hcA, rfl⟩
        exact ⟨fun h => hMnotR (show M ∈ R from (show A.1 = M from congrArg Subtype.val h) ▸ A.2), hcA⟩
      · rintro ⟨hXM, hcX⟩
        have hXR : X.1 ∈ R := (mem_insert.mp X.2).resolve_left (fun h => hXM (Subtype.ext h))
        exact ⟨⟨X.1, hXR⟩, hcX, Subtype.ext rfl⟩
    have hc_eq := congrArg Finset.card himg
    rw [card_image_of_injective _ hemb_inj] at hc_eq
    have hMinS' : (⟨M, mem_insert_self M R⟩ : ↑R') ∈ S' ↔ c = 3 := by
      simp only [S', mem_filter, mem_univ, true_and, sw, cM, if_true]; exact eq_comm
    by_cases hc3lt : c.1 < 3
    · rw [if_pos hc3lt, hc_eq, erase_eq_of_notMem (fun h => by have := hMinS'.mp h; subst this; omega), hS'3]
    · have hc_is3 : c = 3 := Fin.ext (by omega)
      rw [if_neg hc3lt, hc_eq, card_erase_of_mem (hMinS'.mpr hc_is3), hS'3]

/-- In any connected simple graph, two distinct non-adjacent reachable vertices yield an induced `P_3`
(`a` adjacent to `b` and `c`, with `b ≠ c` non-adjacent) along the walk. -/
private lemma walk_exists_p3 {α : Type*} {G : SimpleGraph α} {x y : α}
    (p : G.Walk x y) (hne : x ≠ y) (hnot : ¬ G.Adj x y) :
    ∃ a b c : α, G.Reachable x b ∧ G.Reachable x c ∧ G.Adj a b ∧ G.Adj a c ∧ b ≠ c ∧ ¬ G.Adj b c := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons u v w huv p' ih =>
    by_cases hvw : v = w
    · subst hvw; exact absurd huv hnot
    · by_cases hadj : G.Adj v w
      · exact ⟨v, u, w, SimpleGraph.Reachable.refl u, (SimpleGraph.Walk.cons huv p').reachable,
          huv.symm, hadj, hne, hnot⟩
      · obtain ⟨a, b, c, hrb, hrc, hab, hac, hbc, hnbc⟩ := ih hvw hadj
        exact ⟨a, b, c, huv.reachable.trans hrb, huv.reachable.trans hrc, hab, hac, hbc, hnbc⟩

set_option maxHeartbeats 1200000 in
/-- Core Tutte dichotomy on `T = L_3.erase b₁` (`10 ≤ |T| ≤ 12`, `Δ_T ≤ 4`):
either `K_7 ⊆ T`, or `STS(9)`-type `4`-colored `R ⊆ T` on `9` points, or balanced `6`-coloring of `T`. -/
private lemma tutte_dichotomy_T (T : Finset (Finset (Fin 13)))
    (hc3 : ∀ t ∈ T, t.card = 3)
    (hlin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (hd4 : ∀ v : Fin 13, (T.filter fun t => v ∈ t).card ≤ 4)
    (hT_lo : 10 ≤ T.card) (hT_hi : T.card ≤ 12) :
    (∃ K7 ⊆ T, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty) ∨
    (∃ (U : Finset (Fin 13)) (R : Finset (Finset (Fin 13))) (cR : ↑R → Fin 4),
      U.card = 9 ∧ R ⊆ T ∧ 10 ≤ R.card ∧ (∀ t ∈ R, t ⊆ U) ∧
      (∀ A B : ↑R, A ≠ B → (A.1 ∩ B.1).Nonempty → cR A ≠ cR B) ∧
      (∀ c : Fin 4, (Finset.univ.filter fun A : ↑R => cR A = c).card =
        if c.1 < 3 then 3 else R.card - 9)) ∨
    (∃ c3 : ↑T → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card ≤ 2)) := by
  by_cases hK7 : ∃ K7 ⊆ T, K7.card = 7 ∧ ∀ a ∈ K7, ∀ b ∈ K7, (a ∩ b).Nonempty
  · exact Or.inl hK7
  let p : ℕ := 12 - T.card
  let V := ↑T ⊕ Fin p
  let G : SimpleGraph V :=
    { Adj := fun x y => match x, y with
        | Sum.inl a, Sum.inl b => Disjoint a.1 b.1
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | Sum.inr i, Sum.inr j => i ≠ j
      symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h.symm | trivial⟩
      loopless := ⟨fun x => by
        cases x with
        | inl a =>
          intro h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 a.1 a.2]; omega : 0 < a.1.card)
          exact Finset.disjoint_left.mp h hv hv
        | inr i => exact fun h => h rfl⟩ }
  have hcardV : Nat.card V = 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
  by_cases hPM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · right; right
    obtain ⟨M, hM⟩ := hPM
    have hmate : ∀ x : V, ∃! y : V, M.Adj x y := fun x => hM.1 (hM.2 x)
    let mate : V → V := fun x => (hmate x).choose
    have hmate_adj : ∀ x, M.Adj x (mate x) := fun x => (hmate x).choose_spec.1
    have hmate_inv : ∀ x, mate (mate x) = x := fun x =>
      ((hmate (mate x)).choose_spec.2 x (M.adj_symm (hmate_adj x))).symm
    have hmate_ne : ∀ x, mate x ≠ x := fun x h => by
      have hxx : M.Adj x x := by have h' := hmate_adj x; rwa [h] at h'
      exact G.loopless.irrefl x (M.adj_sub hxx)
    -- Every edge of M is a pair {x, mate x} in V: there are 6 disjoint pairs covering V!
    -- Project each pair to ↑T (size 0, 1, or 2): gives ≤ 6 classes covering ↑T, each size ≤ 2!
    let pairV (x : V) : Finset V := {x, mate x}
    let Eset : Finset (Finset V) := Finset.univ.image pairV
    have hpair_card2 : ∀ e ∈ Eset, e.card = 2 := fun e he => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp he; exact card_pair (hmate_ne x).symm
    have hEset_disj : ∀ e1 ∈ Eset, ∀ e2 ∈ Eset, e1 ≠ e2 → Disjoint e1 e2 := fun e1 h1 e2 h2 hne => by
      obtain ⟨x1, _, rfl⟩ := mem_image.mp h1; obtain ⟨x2, _, rfl⟩ := mem_image.mp h2
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => hne ?_
      simp only [pairV, mem_insert, mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · subst h; rfl
      · dsimp only [pairV]; rw [h, hmate_inv, pair_comm]
      · dsimp only [pairV]; rw [← h, hmate_inv, pair_comm]
      · have : x1 = x2 := by rw [← hmate_inv x1, ← hmate_inv x2, h]
        subst this; rfl
    have hEset_union : Eset.biUnion id = Finset.univ := by
      ext x; simp only [mem_biUnion, id, mem_image, mem_univ, true_and, Eset]
      exact ⟨fun _ => trivial, fun _ => ⟨pairV x, ⟨x, rfl⟩, mem_insert_self _ _⟩⟩
    have hEset6 : Eset.card = 6 := by
      have h12 := congrArg Finset.card hEset_union
      rw [card_biUnion (s := Eset) (t := id) (fun e1 h1 e2 h2 hne => hEset_disj e1 h1 e2 h2 hne)] at h12
      simp only [id] at h12
      rw [sum_congr rfl hpair_card2, sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, hcardV] at h12
      omega
    let e6 : ↑Eset ≃ Fin 6 := Finset.equivFinOfCardEq hEset6
    let c3 : ↑T → Fin 6 := fun A => e6 ⟨pairV (Sum.inl A), mem_image.mpr ⟨Sum.inl A, mem_univ _, rfl⟩⟩
    refine ⟨c3, fun A B hAB hinter heq => ?_, fun c => ?_⟩
    · have hpeq : pairV (Sum.inl A) = pairV (Sum.inl B) := congrArg Subtype.val (e6.injective heq)
      have hBmem : (Sum.inl B : V) ∈ pairV (Sum.inl A) := hpeq ▸ mem_insert_self _ _
      simp only [pairV, mem_insert, mem_singleton] at hBmem
      rcases hBmem with h | h
      · exact hAB (Sum.inl.inj h).symm
      · have hadj : Disjoint A.1 B.1 := M.adj_sub (h ▸ hmate_adj (Sum.inl A))
        obtain ⟨v, hv⟩ := hinter
        exact Finset.disjoint_left.mp hadj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · set e := (e6.symm c).1
      have hinj : Set.InjOn (fun A : ↑T => (Sum.inl A : V)) ((Finset.univ.filter fun A : ↑T => c3 A = c) : Set ↑T) :=
        fun _ _ _ _ h => Sum.inl.inj h
      have hsub : (Finset.univ.filter fun A : ↑T => c3 A = c).image (fun A : ↑T => (Sum.inl A : V)) ⊆ e := fun x hx => by
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
        have heq : pairV (Sum.inl A) = e := by
          have := congrArg e6.symm (mem_filter.mp hA).2
          rw [Equiv.symm_apply_apply] at this
          exact congrArg Subtype.val this
        exact heq ▸ mem_insert_self _ _
      calc (Finset.univ.filter fun A : ↑T => c3 A = c).card
          = ((Finset.univ.filter fun A : ↑T => c3 A = c).image (fun A : ↑T => (Sum.inl A : V))).card := (card_image_of_injOn hinj).symm
        _ ≤ e.card := card_le_card hsub
        _ = 2 := hpair_card2 e (e6.symm c).2
  · -- No perfect matching -> Tutte violator u!
    right; left
    push Not at hPM
    obtain ⟨u, hu⟩ := SimpleGraph.exists_isTutteViolator hPM (by rw [hcardV]; exact ⟨6, rfl⟩)
    have hall_apex : ∀ i : Fin p, (Sum.inr i : V) ∈ u := fun i => by
      by_contra hnot
      let H := (⊤ : G.Subgraph).deleteVerts u
      have hconn : ∀ x : H.verts, H.coe.Reachable ⟨Sum.inr i, ⟨trivial, hnot⟩⟩ x := fun x => by
        by_cases hx : x = ⟨Sum.inr i, ⟨trivial, hnot⟩⟩
        · rw [hx]
        · refine SimpleGraph.Adj.reachable ?_
          rw [SimpleGraph.Subgraph.coe_adj]; refine ⟨⟨trivial, hnot⟩, x.2, ?_⟩
          change G.Adj (Sum.inr i) x.1
          cases hxv : x.1 with
          | inl _ => trivial
          | inr j => exact fun h => hx (Subtype.ext (by dsimp only; rw [hxv, h]))
      have h1 : H.coe.oddComponents.ncard ≤ 1 := by
        have hsub : H.coe.oddComponents ⊆ {H.coe.connectedComponentMk ⟨Sum.inr i, ⟨trivial, hnot⟩⟩} := fun C _ => by
          obtain ⟨x, rfl⟩ := C.exists_rep
          exact Set.mem_singleton_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm)
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
      have hu0 : u.ncard = 0 := by have hu' : u.ncard < H.coe.oddComponents.ncard := hu; omega
      have huemp : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).mp hu0
      have hcard_H : Nat.card H.verts = 12 := by
        have hbij : H.verts = Set.univ := by ext x; simp [H, huemp]
        rw [hbij, Nat.card_coe_set_eq, Set.ncard_univ, hcardV]
      have hodd0 : H.coe.oddComponents = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun C hC => by
        have hCeq : C = H.coe.connectedComponentMk ⟨Sum.inr i, ⟨trivial, hnot⟩⟩ := by
          obtain ⟨x, rfl⟩ := C.exists_rep
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm
        have hsupp : C.supp = Set.univ := by
          ext x; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true, hCeq]
          exact SimpleGraph.ConnectedComponent.eq.mpr (hconn x).symm
        have hodd : Odd C.supp.ncard := hC
        rw [hsupp, Set.ncard_univ, hcard_H] at hodd
        obtain ⟨k, hk⟩ := hodd; omega
      dsimp only [SimpleGraph.IsTutteViolator] at hu
      rw [hodd0, Set.ncard_empty] at hu; omega
    let S : Finset (Finset (Fin 13)) := T.filter fun b => ∃ hb : b ∈ T, (Sum.inl ⟨b, hb⟩ : V) ∈ u
    have hST : S ⊆ T := filter_subset _ _
    let R : Finset (Finset (Fin 13)) := T \ S
    have hRT : R ⊆ T := sdiff_subset
    have hu_card : u.ncard = S.card + p := by
      let uT : Finset ↑T := Finset.univ.filter fun a => (Sum.inl a : V) ∈ u
      have hu_eq : u.toFinset = uT.image Sum.inl ∪ (Finset.univ : Finset (Fin p)).image Sum.inr := by
        ext x; simp only [Set.mem_toFinset, mem_union, mem_image, mem_filter, mem_univ, true_and, uT]
        cases x with
        | inl a =>
          exact ⟨fun h => Or.inl ⟨a, h, rfl⟩, fun h => by
            rcases h with ⟨a1, h1, h2⟩ | ⟨_, hi⟩; exact Sum.inl.inj h2 ▸ h1; exact absurd hi Sum.inr_ne_inl⟩
        | inr i => simp [hall_apex i]
      have hdj : Disjoint (uT.image Sum.inl) ((Finset.univ : Finset (Fin p)).image Sum.inr) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hi⟩ := mem_image.mp h2; exact Sum.inr_ne_inl hi
      have huT_eq : uT.card = S.card := card_bij (fun a _ => a.1)
        (fun a ha => mem_filter.mpr ⟨a.2, a.2, (mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.choose_spec⟩, rfl⟩)
      rw [Set.ncard_eq_toFinset_card', hu_eq, card_union_of_disjoint hdj,
          card_image_of_injective _ Sum.inl_injective, card_image_of_injective _ Sum.inr_injective,
          huT_eq, card_univ, Fintype.card_fin]
    let H := (⊤ : G.Subgraph).deleteVerts u
    let oddC : Finset (SimpleGraph.ConnectedComponent H.coe) := H.coe.oddComponents.toFinset
    have hodd_gt : S.card + p < oddC.card := by
      rw [← hu_card, ← Set.ncard_eq_toFinset_card']; exact hu
    let proj : H.verts → Finset (Fin 13) := fun x => match x.1 with | Sum.inl a => a.1 | Sum.inr _ => ∅
    have hproj_mem : ∀ x : H.verts, proj x ∈ R := fun x => by
      cases hx : x.1 with
      | inr i => exact absurd (hall_apex i) (hx ▸ x.2.2)
      | inl a =>
        dsimp only [proj]; rw [hx]
        exact mem_sdiff.mpr ⟨a.2, fun h => (hx ▸ x.2.2) (mem_filter.mp h).2.choose_spec⟩
    have hproj_inj : Function.Injective proj := fun x y hxy => by
      cases hx : x.1 with
      | inr i => exact absurd (hall_apex i) (hx ▸ x.2.2)
      | inl a =>
        cases hy : y.1 with
        | inr j => exact absurd (hall_apex j) (hy ▸ y.2.2)
        | inl b =>
          dsimp only [proj] at hxy; rw [hx, hy] at hxy; dsimp only at hxy
          exact Subtype.ext (by rw [hx, hy]; exact congrArg Sum.inl (Subtype.ext hxy))
    let compSet (C : SimpleGraph.ConnectedComponent H.coe) : Finset (Finset (Fin 13)) :=
      C.supp.toFinset.image proj
    have hcomp_card : ∀ C, (compSet C).card = C.supp.ncard := fun C => by
      rw [card_image_of_injective _ hproj_inj, Set.ncard_eq_toFinset_card']
    have hcomp_odd : ∀ C ∈ oddC, Odd (compSet C).card := fun C hC => by
      rw [hcomp_card]
      have hC' : C ∈ H.coe.oddComponents := Set.mem_toFinset.mp hC
      exact hC'
    have hcomp_sub : ∀ C, compSet C ⊆ R := fun C _ hb => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hb; exact hproj_mem x
    have hcomp_disj : ∀ C1 C2, C1 ≠ C2 → Disjoint (compSet C1) (compSet C2) := fun C1 C2 hne =>
      Finset.disjoint_left.mpr fun _ h1 h2 => by
        obtain ⟨x1, hx1, rfl⟩ := mem_image.mp h1; obtain ⟨x2, hx2, hxeq⟩ := mem_image.mp h2
        have hx12 : x1 = x2 := hproj_inj hxeq.symm; subst hx12
        have hC1 : H.coe.connectedComponentMk x1 = C1 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1
        have hC2 : H.coe.connectedComponentMk x1 = C2 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx2
        exact hne (hC1.symm.trans hC2)
    have hcomp_hit : ∀ C1 C2, C1 ≠ C2 → ∀ a ∈ compSet C1, ∀ b ∈ compSet C2, (a ∩ b).Nonempty := fun C1 C2 hne _ ha _ hb => by
      obtain ⟨x1, hx1, rfl⟩ := mem_image.mp ha; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb
      by_contra hnot
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hnot
      have hadj : H.coe.Adj x1 x2 := by
        rw [SimpleGraph.Subgraph.coe_adj]; refine ⟨x1.2, x2.2, ?_⟩
        change G.Adj x1.1 x2.1
        cases h1 : x1.1 with
        | inr i => exact absurd (hall_apex i) (h1 ▸ x1.2.2)
        | inl a1 =>
          cases h2 : x2.1 with
          | inr j => exact absurd (hall_apex j) (h2 ▸ x2.2.2)
          | inl a2 => dsimp only [proj] at hnot; rw [h1, h2] at hnot; dsimp only at hnot; exact hnot
      have hC1 : H.coe.connectedComponentMk x1 = C1 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1
      have hC2 : H.coe.connectedComponentMk x2 = C2 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx2
      exact hne (hC1.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hC2))
    have hR_card : R.card + S.card + p = 12 := by
      have hSle : S.card ≤ T.card := card_le_card hST
      rw [card_sdiff_of_subset hST]; omega
    -- Parity: oddC.card + (S.card + p) is even, so S.card + p + 2 ≤ oddC.card!
    have hodd_parity : (oddC.card + (S.card + p)) % 2 = 0 := by
      let allC : Finset (SimpleGraph.ConnectedComponent H.coe) := Finset.univ
      have hsum_all : ∑ C ∈ allC, (compSet C).card = R.card := by
        rw [← card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
        congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, allC]
        constructor
        · rintro ⟨C, hb⟩; exact hcomp_sub C hb
        · intro hb
          have hbT := (mem_sdiff.mp hb).1; have hbS := (mem_sdiff.mp hb).2
          have hnotu : (Sum.inl ⟨b, hbT⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbT, hbT, h⟩)
          let x : H.verts := ⟨Sum.inl ⟨b, hbT⟩, ⟨trivial, hnotu⟩⟩
          exact ⟨H.coe.connectedComponentMk x, mem_image.mpr ⟨x, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff], rfl⟩⟩
      have hmod : (∑ C ∈ allC, (compSet C).card) % 2 = oddC.card % 2 := by
        have hstep : ∀ C ∈ allC, (compSet C).card % 2 = if C ∈ oddC then 1 else 0 := fun C _ => by
          by_cases hC : C ∈ oddC
          · rw [if_pos hC]; obtain ⟨k, hk⟩ := hcomp_odd C hC; omega
          · rw [if_neg hC]
            have hev : ¬ Odd (compSet C).card := fun h => hC (Set.mem_toFinset.mpr (by
              change Odd C.supp.ncard; rw [← hcomp_card]; exact h))
            rw [Nat.not_odd_iff_even] at hev; obtain ⟨k, hk⟩ := hev; omega
        calc (∑ C ∈ allC, (compSet C).card) % 2
            = (∑ C ∈ allC, (compSet C).card % 2) % 2 := Finset.sum_nat_mod _ _ _
          _ = (∑ C ∈ allC, if C ∈ oddC then 1 else 0) % 2 := by rw [sum_congr rfl hstep]
          _ = oddC.card % 2 := by rw [← card_filter]; congr 2; ext C; simp [allC]
      omega
    have hodd_ge : S.card + p + 2 ≤ oddC.card := by omega
    -- ¬ K7 implies oddC.card ≤ 6!
    have hodd_le6 : oddC.card ≤ 6 := by
      by_contra hgt; push Not at hgt
      obtain ⟨O7, hO7sub, hO7card⟩ := exists_subset_card_eq (show 7 ≤ oddC.card by omega)
      have hrep : ∀ C ∈ O7, ∃ b ∈ compSet C, True := fun C hC => by
        obtain ⟨k, hk⟩ := hcomp_odd C (hO7sub hC)
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (compSet C).card); exact ⟨b, hb, trivial⟩
      let f : SimpleGraph.ConnectedComponent H.coe → Finset (Fin 13) := fun C =>
        if h : C ∈ O7 then (hrep C h).choose else ∅
      have hfinj : Set.InjOn f (O7 : Set _) := fun C1 h1 C2 h2 heq => by
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        exact Finset.disjoint_left.mp (hcomp_disj C1 C2 hne) (hrep C1 h1').choose_spec.1 (heq ▸ (hrep C2 h2').choose_spec.1)
      let K7 := O7.image f
      refine hK7 ⟨K7, fun b hb => ?_, by rw [card_image_of_injOn hfinj, hO7card], fun a ha b hb => ?_⟩
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hb; dsimp only [f]; rw [dif_pos hC]
        exact hRT (hcomp_sub C (hrep C hC).choose_spec.1)
      · obtain ⟨C1, hC1, rfl⟩ := mem_image.mp ha; obtain ⟨C2, hC2, rfl⟩ := mem_image.mp hb
        dsimp only [f]; rw [dif_pos hC1, dif_pos hC2]
        by_cases h12 : C1 = C2
        · subst h12; rw [inter_self]
          exact card_pos.mp (by rw [hc3 _ (hRT (hcomp_sub C1 (hrep C1 hC1).choose_spec.1))]; omega)
        · exact hcomp_hit C1 C2 h12 _ (hrep C1 hC1).choose_spec.1 _ (hrep C2 hC2).choose_spec.1
    -- Key helper: any component C with |compSet C| ≥ 3 and |R \ compSet C| ≥ 7 is pairwise disjoint!
    have hcomp_pwdisj : ∀ C, 3 ≤ (compSet C).card → 7 ≤ (R \ compSet C).card →
        ∀ a ∈ compSet C, ∀ b ∈ compSet C, a ≠ b → Disjoint a b := fun C _ h7 a ha b hb hab => by
      by_contra hnd
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, not_not] at hnd
      obtain ⟨xa, hxa, rfl⟩ := mem_image.mp ha; obtain ⟨xb, hxb, rfl⟩ := mem_image.mp hb
      have hreach : H.coe.Reachable xa xb := SimpleGraph.ConnectedComponent.eq.mp
        ((by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hxa : H.coe.connectedComponentMk xa = C).trans
          (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hxb : H.coe.connectedComponentMk xb = C).symm)
      have hnotadj : ¬ H.coe.Adj xa xb := fun hadj => by
        have hG : G.Adj xa.1 xb.1 := hadj.2.2
        cases h1 : xa.1 with
        | inr i => exact absurd (hall_apex i) (h1 ▸ xa.2.2)
        | inl a1 =>
          cases h2 : xb.1 with
          | inr j => exact absurd (hall_apex j) (h2 ▸ xb.2.2)
          | inl b1 =>
            rw [h1, h2] at hG; dsimp only [proj] at hnd; rw [h1, h2] at hnd; dsimp only at hnd
            obtain ⟨v, hv⟩ := hnd
            exact Finset.disjoint_left.mp hG (mem_inter.mp hv).1 (mem_inter.mp hv).2
      obtain ⟨_, y1, y2, hry1, hry2, _, _, hy12, hny12⟩ := walk_exists_p3 hreach.some (fun h => hab (congrArg proj h)) hnotadj
      have hy1C : proj y1 ∈ compSet C := mem_image.mpr ⟨y1, by
        have hC1 : H.coe.connectedComponentMk xa = C := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hxa
        have : H.coe.connectedComponentMk y1 = C := (SimpleGraph.ConnectedComponent.eq.mpr hry1.symm).trans hC1
        simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using this, rfl⟩
      have hy2C : proj y2 ∈ compSet C := mem_image.mpr ⟨y2, by
        have hC1 : H.coe.connectedComponentMk xa = C := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hxa
        have : H.coe.connectedComponentMk y2 = C := (SimpleGraph.ConnectedComponent.eq.mpr hry2.symm).trans hC1
        simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using this, rfl⟩
      have hp12 : proj y1 ≠ proj y2 := fun h => hy12 (hproj_inj h)
      have hpi : (proj y1 ∩ proj y2).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
        refine hny12 ?_
        rw [SimpleGraph.Subgraph.coe_adj]; refine ⟨y1.2, y2.2, ?_⟩
        change G.Adj y1.1 y2.1
        cases h1 : y1.1 with
        | inr i => exact absurd (hall_apex i) (h1 ▸ y1.2.2)
        | inl a1 =>
          cases h2 : y2.1 with
          | inr j => exact absurd (hall_apex j) (h2 ▸ y2.2.2)
          | inl a2 => dsimp only [proj] at hne; rw [h1, h2] at hne; dsimp only at hne; exact hne
      have hsub : R \ compSet C ⊆ R.filter fun t => t ≠ proj y1 ∧ t ≠ proj y2 ∧
          (t ∩ proj y1).Nonempty ∧ (t ∩ proj y2).Nonempty := fun t ht => by
        have htR := (mem_sdiff.mp ht).1; have htnC := (mem_sdiff.mp ht).2
        have htT := (mem_sdiff.mp htR).1; have htS := (mem_sdiff.mp htR).2
        have hnotu : (Sum.inl ⟨t, htT⟩ : V) ∉ u := fun h => htS (mem_filter.mpr ⟨htT, htT, h⟩)
        let xt : H.verts := ⟨Sum.inl ⟨t, htT⟩, ⟨trivial, hnotu⟩⟩
        let Ct := H.coe.connectedComponentMk xt
        have hCne : Ct ≠ C := fun h => htnC (h ▸ mem_image.mpr ⟨xt, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Ct], rfl⟩)
        have htm : t ∈ compSet Ct := mem_image.mpr ⟨xt, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Ct], rfl⟩
        exact mem_filter.mpr ⟨htR, fun h => htnC (h ▸ hy1C), fun h => htnC (h ▸ hy2C),
          hcomp_hit Ct C hCne t htm (proj y1) hy1C, hcomp_hit Ct C hCne t htm (proj y2) hy2C⟩
      have hle := (card_le_card hsub).trans (ext_hit_pair_le_6 R (fun t ht => hc3 t (hRT ht))
        (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
        (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v))
        (proj y1) (proj y2) (hproj_mem y1) (hproj_mem y2) hp12 hpi)
      omega
    -- Helper: if C is a component of size 3 with |R \ compSet C| ≥ 7, then U = (compSet C).biUnion id has size 9 and ∀ t ∈ R, t ⊆ U!
    have hU_of_C3 : ∀ C, (compSet C).card = 3 → 7 ≤ (R \ compSet C).card →
        ((compSet C).biUnion id).card = 9 ∧ ∀ t ∈ R, t ⊆ (compSet C).biUnion id := fun C hC3 h7 => by
      have hpw := hcomp_pwdisj C (by omega) h7
      have hU9 : ((compSet C).biUnion id).card = 9 := by
        rw [card_biUnion (s := compSet C) (t := id) (fun a ha b hb hne => hpw a ha b hb hne)]
        simp only [id]
        rw [sum_congr rfl fun a ha => hc3 a (hRT (hcomp_sub C ha)), sum_const, smul_eq_mul, hC3]
      refine ⟨hU9, fun t ht => ?_⟩
      by_cases htC : t ∈ compSet C
      · exact subset_biUnion_of_mem id htC
      · have htT := (mem_sdiff.mp ht).1; have htS := (mem_sdiff.mp ht).2
        have hnotu : (Sum.inl ⟨t, htT⟩ : V) ∉ u := fun h => htS (mem_filter.mpr ⟨htT, htT, h⟩)
        let xt : H.verts := ⟨Sum.inl ⟨t, htT⟩, ⟨trivial, hnotu⟩⟩
        let Ct := H.coe.connectedComponentMk xt
        have hCne : Ct ≠ C := fun h => htC (h ▸ mem_image.mpr ⟨xt, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Ct], rfl⟩)
        have htm : t ∈ compSet Ct := mem_image.mpr ⟨xt, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Ct], rfl⟩
        have hhitC : ∀ a ∈ compSet C, (t ∩ a).Nonempty := fun a ha => hcomp_hit Ct C hCne t htm a ha
        -- t meets all 3 disjoint triples of compSet C -> |t ∩ U| ≥ 3 = |t| -> t ⊆ U!
        have hpick : ∀ a ∈ compSet C, ∃ x ∈ t ∩ ((compSet C).biUnion id), x ∈ a := fun a ha => by
          obtain ⟨x, hx⟩ := hhitC a ha
          exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_biUnion.mpr ⟨a, ha, (mem_inter.mp hx).2⟩⟩, (mem_inter.mp hx).2⟩
        let f : Finset (Fin 13) → Fin 13 := fun a => if h : a ∈ compSet C then (hpick a h).choose else 0
        have hinj : Set.InjOn f ((compSet C) : Set (Finset (Fin 13))) := fun a1 h1 a2 h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
          dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hpw a1 h1' a2 h2' hne) (hpick a1 h1').choose_spec.2 (heq ▸ (hpick a2 h2').choose_spec.2)
        have hge3 : 3 ≤ (t ∩ (compSet C).biUnion id).card := by
          rw [← hC3]; exact card_le_card_of_injOn f (fun a ha => by
            dsimp only [f]; rw [dif_pos (mem_coe.mp ha)]; exact mem_coe.mpr (hpick a (mem_coe.mp ha)).choose_spec.1) hinj
        have heq : t ∩ (compSet C).biUnion id = t := eq_of_subset_of_card_le inter_subset_left (by rw [hc3 t (hRT ht)]; exact hge3)
        exact heq ▸ inter_subset_right
    -- Component size lower bound from disj_cnt_ge
    have hcomp_lb : ∀ C ∈ oddC, (T.card - 10) - S.card + 1 ≤ (compSet C).card := fun C hC => by
      obtain ⟨k, hk⟩ := hcomp_odd C hC
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (compSet C).card)
      have haT : a ∈ T := hRT (hcomp_sub C ha)
      have hd := disj_cnt_ge T hc3 hd4 a haT
      have hdj_sub : (T.filter fun b => Disjoint a b) \ S ⊆ (compSet C).erase a := fun b hb => by
        have hbT := (mem_filter.mp (mem_sdiff.mp hb).1).1
        have hba := (mem_filter.mp (mem_sdiff.mp hb).1).2
        have hbS := (mem_sdiff.mp hb).2
        have hbne : b ≠ a := fun h => by
          subst h; obtain ⟨v, hv⟩ := card_pos.mp (by rw [hc3 b hbT]; omega : 0 < b.card)
          exact Finset.disjoint_left.mp hba hv hv
        refine mem_erase.mpr ⟨hbne, ?_⟩
        obtain ⟨x1, hx1, hxa⟩ := mem_image.mp ha
        have hnotu : (Sum.inl ⟨b, hbT⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbT, hbT, h⟩)
        let x2 : H.verts := ⟨Sum.inl ⟨b, hbT⟩, ⟨trivial, hnotu⟩⟩
        have hadj : H.coe.Adj x1 x2 := by
          rw [SimpleGraph.Subgraph.coe_adj]; refine ⟨x1.2, x2.2, ?_⟩
          change G.Adj x1.1 x2.1
          cases h1 : x1.1 with
          | inr i => exact absurd (hall_apex i) (h1 ▸ x1.2.2)
          | inl a1 => dsimp only [proj] at hxa; rw [h1] at hxa; dsimp only at hxa; dsimp only [G, x2]; rw [hxa]; exact hba
        have hC2 : H.coe.connectedComponentMk x2 = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans (by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hx1)
        exact mem_image.mpr ⟨x2, by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hC2, rfl⟩
      have hle := card_le_card hdj_sub
      rw [card_erase_of_mem ha] at hle
      have hsd := card_sdiff_add_card_inter (T.filter fun b => Disjoint a b) S
      have hin : ((T.filter fun b => Disjoint a b) ∩ S).card ≤ S.card := card_le_card inter_subset_right
      omega
    have hsum_odd_le : ∑ C ∈ oddC, (compSet C).card ≤ R.card := by
      rw [← card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne)]
      exact card_le_card (biUnion_subset.mpr fun C _ => hcomp_sub C)
    -- Helper: extract k distinct singleton elements from oddC
    let singC := oddC.filter fun C => (compSet C).card = 1
    have hsing_hit : ∀ C ∈ singC, ∀ a ∈ compSet C, ∀ b ∈ R, b ≠ a → (b ∩ a).Nonempty := fun C hC a ha b hb hba => by
      have hCa : compSet C = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
        (by rw [card_singleton, (mem_filter.mp hC).2])).symm
      have hbT := (mem_sdiff.mp hb).1; have hbS := (mem_sdiff.mp hb).2
      have hnotu : (Sum.inl ⟨b, hbT⟩ : V) ∉ u := fun h => hbS (mem_filter.mpr ⟨hbT, hbT, h⟩)
      let xb : H.verts := ⟨Sum.inl ⟨b, hbT⟩, ⟨trivial, hnotu⟩⟩
      let Cb := H.coe.connectedComponentMk xb
      have hCne : Cb ≠ C := fun h => hba (mem_singleton.mp (hCa ▸ h ▸ mem_image.mpr ⟨xb, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Cb], rfl⟩))
      exact hcomp_hit Cb C hCne b (mem_image.mpr ⟨xb, by simp [SimpleGraph.ConnectedComponent.mem_supp_iff, Cb], rfl⟩) a ha
    have hsing_not3 : R.card ≥ 9 → singC.card < 3 := fun hR9 => by
      by_contra hge; push Not at hge
      obtain ⟨O3, hO3sub, hO3card⟩ := exists_subset_card_eq hge
      obtain ⟨C1, hC1, hO2⟩ : ∃ C1 ∈ O3, (O3.erase C1).card = 2 := by
        obtain ⟨C1, hC1⟩ := card_pos.mp (by omega : 0 < O3.card)
        exact ⟨C1, hC1, by rw [card_erase_of_mem hC1, hO3card]⟩
      obtain ⟨C2, C3, h23, hOer⟩ := card_eq_two.mp hO2
      have hC2 : C2 ∈ O3 := mem_of_mem_erase (hOer.symm ▸ mem_insert_self C2 {C3})
      have hC3 : C3 ∈ O3 := mem_of_mem_erase (hOer.symm ▸ mem_insert_of_mem (mem_singleton_self C3))
      have h12 : C1 ≠ C2 := (mem_erase.mp (hOer.symm ▸ mem_insert_self C2 {C3})).1.symm
      have h13 : C1 ≠ C3 := (mem_erase.mp (hOer.symm ▸ mem_insert_of_mem (mem_singleton_self C3))).1.symm
      obtain ⟨s1, hs1⟩ := card_eq_one.mp (mem_filter.mp (hO3sub hC1)).2
      obtain ⟨s2, hs2⟩ := card_eq_one.mp (mem_filter.mp (hO3sub hC2)).2
      obtain ⟨s3, hs3⟩ := card_eq_one.mp (mem_filter.mp (hO3sub hC3)).2
      have hs1C : s1 ∈ compSet C1 := hs1.symm ▸ mem_singleton_self s1
      have hs2C : s2 ∈ compSet C2 := hs2.symm ▸ mem_singleton_self s2
      have hs3C : s3 ∈ compSet C3 := hs3.symm ▸ mem_singleton_self s3
      have hs12 : s1 ≠ s2 := fun h => Finset.disjoint_left.mp (hcomp_disj C1 C2 h12) hs1C (h ▸ hs2C)
      have hs13 : s1 ≠ s3 := fun h => Finset.disjoint_left.mp (hcomp_disj C1 C3 h13) hs1C (h ▸ hs3C)
      have hs23 : s2 ≠ s3 := fun h => Finset.disjoint_left.mp (hcomp_disj C2 C3 h23) hs2C (h ▸ hs3C)
      have hsub : R \ {s1, s2, s3} ⊆ R.filter fun t => t ≠ s1 ∧ t ≠ s2 ∧ t ≠ s3 ∧
          (t ∩ s1).Nonempty ∧ (t ∩ s2).Nonempty ∧ (t ∩ s3).Nonempty := fun t ht => by
        have htR := (mem_sdiff.mp ht).1
        have hnt := (mem_sdiff.mp ht).2; simp only [mem_insert, mem_singleton] at hnt; push Not at hnt
        exact mem_filter.mpr ⟨htR, hnt.1, hnt.2.1, hnt.2.2,
          hsing_hit C1 (hO3sub hC1) s1 hs1C t htR hnt.1,
          hsing_hit C2 (hO3sub hC2) s2 hs2C t htR hnt.2.1,
          hsing_hit C3 (hO3sub hC3) s3 hs3C t htR hnt.2.2⟩
      have hle := (card_le_card hsub).trans (three_inter_ext_le_5 R (fun t ht => hc3 t (hRT ht))
        (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
        (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v))
        s1 s2 s3 (hcomp_sub C1 hs1C) (hcomp_sub C2 hs2C) (hcomp_sub C3 hs3C) hs12 hs13 hs23
        (hcomp_hit C1 C2 h12 s1 hs1C s2 hs2C) (hcomp_hit C1 C3 h13 s1 hs1C s3 hs3C)
        (hcomp_hit C2 C3 h23 s2 hs2C s3 hs3C))
      have hsub3 : ({s1, s2, s3} : Finset (Finset (Fin 13))) ⊆ R :=
        insert_subset (hcomp_sub C1 hs1C) (insert_subset (hcomp_sub C2 hs2C) (singleton_subset_iff.mpr (hcomp_sub C3 hs3C)))
      rw [card_sdiff_of_subset hsub3, card_insert_of_notMem (by simp [hs12, hs13]), card_pair hs23] at hle
      omega
    -- Now split on R.card ∈ {12, 11, 10, 9, 8} (since S.card + p ≤ 4 -> R.card ≥ 8)!
    have hR_ge8 : 8 ≤ R.card := by omega
    by_cases hR12 : R.card = 12
    · -- R.card = 12: every odd comp has size ≥ 3, smallest odd comp C has size ≤ 5 and |R \ C| ≥ 7 -> |C| = 3 -> sts9_of_card12!
      have hge3 : ∀ C ∈ oddC, 3 ≤ (compSet C).card := fun C hC => by have := hcomp_lb C hC; omega
      have hneO : oddC.Nonempty := card_pos.mp (by omega)
      obtain ⟨C0, hC0, hC0min⟩ := exists_min_image oddC (fun C => (compSet C).card) hneO
      have hC0_le6 : (compSet C0).card ≤ 6 := by
        have hmul : 2 * (compSet C0).card ≤ ∑ C ∈ oddC, (compSet C).card := by
          calc 2 * (compSet C0).card ≤ oddC.card * (compSet C0).card := Nat.mul_le_mul_right _ (by omega)
            _ = ∑ _C ∈ oddC, (compSet C0).card := by rw [sum_const, smul_eq_mul]
            _ ≤ _ := sum_le_sum fun C hC => hC0min C hC
        omega
      obtain ⟨k0, hk0⟩ := hcomp_odd C0 hC0
      have h7 : 7 ≤ (R \ compSet C0).card := by rw [card_sdiff_of_subset (hcomp_sub C0)]; omega
      have hpw := hcomp_pwdisj C0 (hge3 C0 hC0) h7
      have hC0_3 : (compSet C0).card = 3 := by
        have h13 : 3 * (compSet C0).card ≤ 13 := by
          calc 3 * (compSet C0).card = ∑ a ∈ compSet C0, a.card := by
                rw [sum_congr rfl fun a ha => hc3 a (hRT (hcomp_sub C0 ha)), sum_const, smul_eq_mul, mul_comm]
            _ = ((compSet C0).biUnion id).card := by rw [card_biUnion (s := compSet C0) (t := id) (fun a ha b hb hne => hpw a ha b hb hne)]; rfl
            _ ≤ (Finset.univ : Finset (Fin 13)).card := card_le_card (subset_univ _)
            _ = 13 := by simp
        have := hge3 C0 hC0; omega
      obtain ⟨hU9, hRU⟩ := hU_of_C3 C0 hC0_3 h7
      obtain ⟨cR, hcR_p, hcR_c⟩ := sts9_of_card12 R ((compSet C0).biUnion id) hU9 hR12 hRU
        (fun t ht => hc3 t (hRT ht)) (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
        (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v))
      exact ⟨(compSet C0).biUnion id, R, cR, hU9, hRT, by omega, hRU, hcR_p, fun c => by rw [hcR_c c, hR12]; split_ifs <;> rfl⟩
    · by_cases hR11 : R.card = 11
      · -- R.card = 11: oddC.card ≥ 3, every odd comp has size ≥ 3 -> oddC.card = 3, min comp C0 has size 3 -> sts9_of_card11!
        have hge3 : ∀ C ∈ oddC, 3 ≤ (compSet C).card := fun C hC => by
          have := hcomp_lb C hC; obtain ⟨k, hk⟩ := hcomp_odd C hC; omega
        have hneO : oddC.Nonempty := card_pos.mp (by omega)
        obtain ⟨C0, hC0, hC0min⟩ := exists_min_image oddC (fun C => (compSet C).card) hneO
        have hC0_3 : (compSet C0).card = 3 := by
          have hmul : 3 * (compSet C0).card ≤ ∑ C ∈ oddC, (compSet C).card := by
            calc 3 * (compSet C0).card ≤ oddC.card * (compSet C0).card := Nat.mul_le_mul_right _ (by omega)
              _ = ∑ _C ∈ oddC, (compSet C0).card := by rw [sum_const, smul_eq_mul]
              _ ≤ _ := sum_le_sum fun C hC => hC0min C hC
          have := hge3 C0 hC0; omega
        have h7 : 7 ≤ (R \ compSet C0).card := by rw [card_sdiff_of_subset (hcomp_sub C0)]; omega
        obtain ⟨hU9, hRU⟩ := hU_of_C3 C0 hC0_3 h7
        obtain ⟨cR, hcR_p, hcR_c⟩ := sts9_of_card11 R ((compSet C0).biUnion id) hU9 hR11 hRU
          (fun t ht => hc3 t (hRT ht)) (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
          (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v))
        exact ⟨(compSet C0).biUnion id, R, cR, hU9, hRT, by omega, hRU, hcR_p, fun c => by rw [hcR_c c, hR11]⟩
      · by_cases hR10 : R.card = 10
        · -- R.card = 10: oddC.card ≥ 4, singC.card ≤ 2 (by hsing_not3).
          -- First: there MUST be a component C0 of size 3 (else non-singletons have size ≥ 5 -> s + 5*(o-s) ≤ 10 -> s ≥ 3!).
          have hs_le2 : singC.card ≤ 2 := by have := hsing_not3 (by omega); omega
          let C3set := oddC.filter fun C => (compSet C).card = 3
          have hC3_ne : C3set.Nonempty := by
            by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
            have hge5 : ∀ C ∈ oddC \ singC, 5 ≤ (compSet C).card := fun C hC => by
              have hCo := (mem_sdiff.mp hC).1
              obtain ⟨k, hk⟩ := hcomp_odd C hCo
              have hne1 : (compSet C).card ≠ 1 := fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨hCo, h⟩)
              have hne3 : (compSet C).card ≠ 3 := fun h => by
                have : C ∈ C3set := mem_filter.mpr ⟨hCo, h⟩; rw [hemp] at this; exact notMem_empty C this
              omega
            have hsplit : ∑ C ∈ oddC, (compSet C).card =
                (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ oddC \ singC, (compSet C).card :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have h1 : ∑ C ∈ singC, (compSet C).card = singC.card := by
              rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
            have h2 : 5 * (oddC \ singC).card ≤ ∑ C ∈ oddC \ singC, (compSet C).card := by
              calc 5 * (oddC \ singC).card = ∑ _C ∈ oddC \ singC, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum hge5
            have hsd : (oddC \ singC).card = oddC.card - singC.card := card_sdiff_of_subset (filter_subset _ _)
            have hsle : singC.card ≤ oddC.card := card_le_card (filter_subset _ _)
            omega
          obtain ⟨C0, hC0⟩ := hC3_ne
          have hC0_3 : (compSet C0).card = 3 := (mem_filter.mp hC0).2
          have h7_0 : 7 ≤ (R \ compSet C0).card := by rw [card_sdiff_of_subset (hcomp_sub C0)]; omega
          obtain ⟨hU9, hRU⟩ := hU_of_C3 C0 hC0_3 h7_0
          -- By two_sing_with_C3_impossible, singC.card ≤ 1!
          have hs_le1 : singC.card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨Cs1, hCs1, Cs2, hCs2, hne12⟩ := one_lt_card.mp hgt
            obtain ⟨s1, hs1eq⟩ := card_eq_one.mp (mem_filter.mp hCs1).2
            obtain ⟨s2, hs2eq⟩ := card_eq_one.mp (mem_filter.mp hCs2).2
            have hs1m : s1 ∈ compSet Cs1 := hs1eq.symm ▸ mem_singleton_self s1
            have hs2m : s2 ∈ compSet Cs2 := hs2eq.symm ▸ mem_singleton_self s2
            have hCs1_ne0 : Cs1 ≠ C0 := fun h => by have := congrArg Finset.card hs1eq; rw [h, hC0_3, card_singleton] at this; omega
            have hCs2_ne0 : Cs2 ≠ C0 := fun h => by have := congrArg Finset.card hs2eq; rw [h, hC0_3, card_singleton] at this; omega
            have hs1RC : s1 ∈ R \ compSet C0 := mem_sdiff.mpr ⟨hcomp_sub Cs1 hs1m, fun h => Finset.disjoint_left.mp (hcomp_disj Cs1 C0 hCs1_ne0) hs1m h⟩
            have hs2RC : s2 ∈ R \ compSet C0 := mem_sdiff.mpr ⟨hcomp_sub Cs2 hs2m, fun h => Finset.disjoint_left.mp (hcomp_disj Cs2 C0 hCs2_ne0) hs2m h⟩
            have hs12 : s1 ≠ s2 := fun h => Finset.disjoint_left.mp (hcomp_disj Cs1 Cs2 hne12) hs1m (h ▸ hs2m)
            exact two_sing_with_C3_impossible R (compSet C0) ((compSet C0).biUnion id)
              (hcomp_sub C0) hC0_3 hR10 (hcomp_pwdisj C0 (by omega) h7_0) rfl hRU
              (fun t ht => hc3 t (hRT ht)) (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
              (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v))
              s1 s2 hs1RC hs2RC hs12
              (fun t ht => by by_cases hts : t = s1; · subst hts; rw [inter_self]; exact card_pos.mp (by rw [hc3 t (hRT ht)]; omega)
                              · exact hsing_hit Cs1 hCs1 s1 hs1m t ht hts)
              (fun t ht => by by_cases hts : t = s2; · subst hts; rw [inter_self]; exact card_pos.mp (by rw [hc3 t (hRT ht)]; omega)
                              · exact hsing_hit Cs2 hCs2 s2 hs2m t ht hts)
          -- With oddC.card ≥ 4 and singC.card ≤ 1, sum ≤ 10 forces oddC.card = 4, singC.card = 1, and C3set.card = 3!
          have hodd4 : oddC.card = 4 ∧ singC.card = 1 ∧ C3set.card = 3 := by
            have hge3 : ∀ C ∈ oddC \ singC, 3 ≤ (compSet C).card := fun C hC => by
              obtain ⟨k, hk⟩ := hcomp_odd C (mem_sdiff.mp hC).1
              have hne1 : (compSet C).card ≠ 1 := fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩)
              omega
            have hsplit : ∑ C ∈ oddC, (compSet C).card =
                (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ oddC \ singC, (compSet C).card :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have h1 : ∑ C ∈ singC, (compSet C).card = singC.card := by
              rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
            have h2 : 3 * (oddC \ singC).card ≤ ∑ C ∈ oddC \ singC, (compSet C).card := by
              calc 3 * (oddC \ singC).card = ∑ _C ∈ oddC \ singC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum hge3
            have hsd : (oddC \ singC).card = oddC.card - singC.card := card_sdiff_of_subset (filter_subset _ _)
            have hsle : singC.card ≤ oddC.card := card_le_card (filter_subset _ _)
            have ho4 : oddC.card = 4 := by omega
            have hs1 : singC.card = 1 := by omega
            have hall3 : ∀ C ∈ oddC \ singC, (compSet C).card = 3 := fun C hC => by
              by_contra hne
              have hge5 : 5 ≤ (compSet C).card := by obtain ⟨k, hk⟩ := hcomp_odd C (mem_sdiff.mp hC).1; have := hge3 C hC; omega
              have hrest : 3 * ((oddC \ singC).erase C).card ≤ ∑ C' ∈ (oddC \ singC).erase C, (compSet C').card := by
                calc 3 * ((oddC \ singC).erase C).card = ∑ _C' ∈ (oddC \ singC).erase C, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := sum_le_sum fun C' hC' => hge3 C' (mem_of_mem_erase hC')
              rw [card_erase_of_mem hC, hsd, ho4, hs1] at hrest
              rw [← add_sum_erase (oddC \ singC) _ hC] at hsplit; omega
            have hC3eq : C3set = oddC \ singC := by
              ext C; simp only [C3set, mem_filter, mem_sdiff]
              exact ⟨fun ⟨hCo, h3⟩ => ⟨hCo, fun h => by have := (mem_filter.mp h).2; omega⟩,
                fun h => ⟨h.1, hall3 C (mem_sdiff.mpr h)⟩⟩
            exact ⟨ho4, hs1, by rw [hC3eq, hsd, ho4, hs1]⟩
          -- All 4 odd components cover ALL 10 triples of R, and the 3 size-3 components are pairwise disjoint triples!
          have hsum10 : ∑ C ∈ oddC, (compSet C).card = 10 := by
            have hsplit : ∑ C ∈ oddC, (compSet C).card =
                (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ C3set, (compSet C).card := by
              have hdisjSC : Disjoint singC C3set := Finset.disjoint_left.mpr fun C h1 h2 => by
                have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
              have hunionSC : singC ∪ C3set = oddC := eq_of_subset_of_card_le
                (union_subset (filter_subset _ _) (filter_subset _ _))
                (by rw [card_union_of_disjoint hdisjSC, hodd4.2.1, hodd4.2.2, hodd4.1])
              rw [← hunionSC, sum_union hdisjSC]
            rw [hsplit, sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_congr rfl fun C hC => (mem_filter.mp hC).2,
                sum_const, sum_const, smul_eq_mul, smul_eq_mul, hodd4.2.1, hodd4.2.2]
          have hodd_union : oddC.biUnion compSet = R := eq_of_subset_of_card_le
            (biUnion_subset.mpr fun C _ => hcomp_sub C)
            (by rw [card_biUnion (fun C1 _ C2 _ hne => hcomp_disj C1 C2 hne), hsum10, hR10])
          -- Enumerate C3set by Fin 3 and singC as color 3!
          let e3 : ↑C3set ≃ Fin 3 := Finset.equivFinOfCardEq hodd4.2.2
          obtain ⟨Cs, hCs_eq⟩ := card_eq_one.mp hodd4.2.1
          have hCs_in : Cs ∈ singC := hCs_eq.symm ▸ mem_singleton_self Cs
          have hCs_mem : Cs ∈ oddC := (mem_filter.mp hCs_in).1
          have hCs_card : (compSet Cs).card = 1 := (mem_filter.mp hCs_in).2
          let cls4 : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
            if hc : c.1 < 3 then compSet (e3.symm ⟨c.1, hc⟩).1 else compSet Cs
          have hcls4_disj : ∀ c : Fin 4, ∀ a ∈ cls4 c, ∀ b ∈ cls4 c, a ≠ b → Disjoint a b := fun c a ha b hb hne => by
            dsimp only [cls4] at ha hb
            split_ifs at ha hb with hc
            · set Ci := (e3.symm ⟨c.1, hc⟩).1
              have hCi3 : (compSet Ci).card = 3 := (mem_filter.mp (e3.symm ⟨c.1, hc⟩).2).2
              have h7i : 7 ≤ (R \ compSet Ci).card := by rw [card_sdiff_of_subset (hcomp_sub Ci), hR10, hCi3]
              exact hcomp_pwdisj Ci (by omega) h7i a ha b hb hne
            · obtain ⟨s, hseq⟩ := card_eq_one.mp hCs_card
              rw [hseq, mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne
          have hcls4_part : ∀ t ∈ R, ∃! c : Fin 4, t ∈ cls4 c := fun t ht => by
            rw [← hodd_union] at ht
            obtain ⟨C, hCo, htC⟩ := mem_biUnion.mp ht
            by_cases hC3m : C ∈ C3set
            · let idx := e3 ⟨C, hC3m⟩
              refine ⟨⟨idx.1, by omega⟩, ?_, ?_⟩
              · dsimp only [cls4]; rw [dif_pos idx.2]
                have : (⟨idx.1, idx.2⟩ : Fin 3) = e3 ⟨C, hC3m⟩ := rfl
                rw [this, Equiv.symm_apply_apply]; exact htC
              · intro c' hc'; dsimp only [cls4] at hc'; split_ifs at hc' with hc'lt
                · have hCeq : (e3.symm ⟨c'.1, hc'lt⟩).1 = C := by
                    by_contra hne; exact Finset.disjoint_left.mp (hcomp_disj _ C hne) hc' htC
                  have h1 : e3.symm ⟨c'.1, hc'lt⟩ = ⟨C, hC3m⟩ := Subtype.ext hCeq
                  have h2 := congrArg e3 h1; rw [Equiv.apply_symm_apply] at h2
                  exact Fin.ext (show c'.1 = idx.1 from congrArg Fin.val h2)
                · have hCeq : Cs = C := by
                    by_contra hne; exact Finset.disjoint_left.mp (hcomp_disj Cs C hne) hc' htC
                  have := (mem_filter.mp hC3m).2; rw [← hCeq, hCs_card] at this; omega
            · have hCeq : C = Cs := by
                have hdisjSC : Disjoint singC C3set := Finset.disjoint_left.mpr fun X h1 h2 => by
                  have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
                have hunionSC : singC ∪ C3set = oddC := eq_of_subset_of_card_le
                  (union_subset (filter_subset _ _) (filter_subset _ _))
                  (by rw [card_union_of_disjoint hdisjSC, hodd4.2.1, hodd4.2.2, hodd4.1])
                rw [← hunionSC] at hCo
                exact mem_singleton.mp (hCs_eq ▸ (mem_union.mp hCo).resolve_right hC3m)
              rw [hCeq] at htC
              refine ⟨3, by dsimp only [cls4]; rw [dif_neg (by decide)]; exact htC, fun c' hc' => ?_⟩
              dsimp only [cls4] at hc'; split_ifs at hc' with hc'lt
              · have hCeq : (e3.symm ⟨c'.1, hc'lt⟩).1 = Cs := by
                  by_contra hne; exact Finset.disjoint_left.mp (hcomp_disj _ Cs hne) hc' htC
                have := (mem_filter.mp (e3.symm ⟨c'.1, hc'lt⟩).2).2; rw [hCeq, hCs_card] at this; omega
              · exact Fin.ext (by omega)
          let cR : ↑R → Fin 4 := fun A => (hcls4_part A.1 A.2).choose
          refine ⟨(compSet C0).biUnion id, R, cR, hU9, hRT, by omega, hRU, fun A B hAB hinter heq => ?_, fun c => ?_⟩
          · have hA := (hcls4_part A.1 A.2).choose_spec.1
            have hB : B.1 ∈ cls4 (cR A) := heq ▸ (hcls4_part B.1 B.2).choose_spec.1
            obtain ⟨v, hv⟩ := hinter
            exact Finset.disjoint_left.mp (hcls4_disj (cR A) A.1 hA B.1 hB (fun h => hAB (Subtype.ext h)))
              (mem_inter.mp hv).1 (mem_inter.mp hv).2
          · have hbij : (Finset.univ.filter fun A : ↑R => cR A = c).card = (cls4 c).card :=
              card_bij (fun A _ => A.1)
                (fun A hA => (mem_filter.mp hA).2 ▸ (hcls4_part A.1 A.2).choose_spec.1)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun t ht => by
                  have htR : t ∈ R := by
                    dsimp only [cls4] at ht; split_ifs at ht with hc
                    · exact hcomp_sub _ ht
                    · exact hcomp_sub Cs ht
                  exact ⟨⟨t, htR⟩, mem_filter.mpr ⟨mem_univ _, ((hcls4_part t htR).choose_spec.2 c ht).symm⟩, rfl⟩)
            rw [hbij, hR10]; dsimp only [cls4]; split_ifs with hc
            · exact (mem_filter.mp (e3.symm ⟨c.1, hc⟩).2).2
            · exact hCs_card
        · by_cases hR9 : R.card = 9
          · -- R.card = 9 -> oddC.card = 5, singC.card ≤ 2 -> sum ≥ 2 + 3*3 = 11 > 9!
            exfalso
            have hs_le2 : singC.card ≤ 2 := by have := hsing_not3 (by omega); omega
            have hge3 : ∀ C ∈ oddC \ singC, 3 ≤ (compSet C).card := fun C hC => by
              obtain ⟨k, hk⟩ := hcomp_odd C (mem_sdiff.mp hC).1
              have hne1 : (compSet C).card ≠ 1 := fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩)
              omega
            have hsplit : ∑ C ∈ oddC, (compSet C).card =
                (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ oddC \ singC, (compSet C).card :=
              (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
            have h1 : ∑ C ∈ singC, (compSet C).card = singC.card := by
              rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
            have h2 : 3 * (oddC \ singC).card ≤ ∑ C ∈ oddC \ singC, (compSet C).card := by
              calc 3 * (oddC \ singC).card = ∑ _C ∈ oddC \ singC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum hge3
            have hsd : (oddC \ singC).card = oddC.card - singC.card := card_sdiff_of_subset (filter_subset _ _)
            have hsle : singC.card ≤ oddC.card := card_le_card (filter_subset _ _)
            omega
          · -- R.card = 8 -> oddC.card = 6, singC.card ≥ 5 -> five_inter_ext_le_2 gives 3 ≤ 2!
            exfalso
            have hR8 : R.card = 8 := by omega
            have ho6 : oddC.card = 6 := by omega
            have hsing_ge5 : 5 ≤ singC.card := by
              by_contra hlt; push Not at hlt
              have hge3 : ∀ C ∈ oddC \ singC, 3 ≤ (compSet C).card := fun C hC => by
                obtain ⟨k, hk⟩ := hcomp_odd C (mem_sdiff.mp hC).1
                have hne1 : (compSet C).card ≠ 1 := fun h => (mem_sdiff.mp hC).2 (mem_filter.mpr ⟨(mem_sdiff.mp hC).1, h⟩)
                omega
              have hsplit : ∑ C ∈ oddC, (compSet C).card =
                  (∑ C ∈ singC, (compSet C).card) + ∑ C ∈ oddC \ singC, (compSet C).card :=
                (sum_sdiff (filter_subset _ _)).symm.trans (add_comm _ _)
              have h1 : ∑ C ∈ singC, (compSet C).card = singC.card := by
                rw [sum_congr rfl fun C hC => (mem_filter.mp hC).2, sum_const, smul_eq_mul, mul_one]
              have h2 : 3 * (oddC \ singC).card ≤ ∑ C ∈ oddC \ singC, (compSet C).card := by
                calc 3 * (oddC \ singC).card = ∑ _C ∈ oddC \ singC, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := sum_le_sum hge3
              have hsd : (oddC \ singC).card = 6 - singC.card := by rw [card_sdiff_of_subset (filter_subset _ _), ho6]
              omega
            obtain ⟨O5, hO5sub, hO5card⟩ := exists_subset_card_eq hsing_ge5
            have hrep : ∀ C ∈ O5, ∃ a, compSet C = {a} := fun C hC => card_eq_one.mp (mem_filter.mp (hO5sub hC)).2
            have hrep_m : ∀ C (hC : C ∈ O5), (hrep C hC).choose ∈ compSet C := fun C hC =>
              (Finset.ext_iff.mp (hrep C hC).choose_spec _).mpr (mem_singleton_self _)
            let g : SimpleGraph.ConnectedComponent H.coe → Finset (Fin 13) := fun C =>
              if h : C ∈ O5 then (hrep C h).choose else ∅
            have hginj : Set.InjOn g (O5 : Set _) := fun C1 h1 C2 h2 heq => by
              have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
              dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
              by_contra hne
              exact Finset.disjoint_left.mp (hcomp_disj C1 C2 hne) (hrep_m C1 h1') (heq ▸ hrep_m C2 h2')
            let A := O5.image g
            have hA5 : A.card = 5 := by rw [card_image_of_injOn hginj, hO5card]
            have hAR : A ⊆ R := fun a ha => by
              obtain ⟨C, hC, rfl⟩ := mem_image.mp ha; dsimp only [g]; rw [dif_pos hC]
              exact hcomp_sub C (hrep_m C hC)
            have hAinter : ∀ a ∈ A, ∀ b ∈ A, (a ∩ b).Nonempty := fun a ha b hb => by
              obtain ⟨C1, hC1, rfl⟩ := mem_image.mp ha; obtain ⟨C2, hC2, rfl⟩ := mem_image.mp hb
              dsimp only [g]; rw [dif_pos hC1, dif_pos hC2]
              by_cases h12 : C1 = C2
              · subst h12; rw [inter_self]
                exact card_pos.mp (by rw [hc3 _ (hRT (hcomp_sub C1 (hrep_m C1 hC1)))]; omega)
              · exact hcomp_hit C1 C2 h12 _ (hrep_m C1 hC1) _ (hrep_m C2 hC2)
            have hsub : R \ A ⊆ R.filter fun t => t ∉ A ∧ ∀ a ∈ A, (t ∩ a).Nonempty := fun t ht => by
              have htR := (mem_sdiff.mp ht).1; have htA := (mem_sdiff.mp ht).2
              refine mem_filter.mpr ⟨htR, htA, fun a ha => ?_⟩
              obtain ⟨C, hC, rfl⟩ := mem_image.mp ha; dsimp only [g] at htA ⊢; rw [dif_pos hC]
              exact hsing_hit C (hO5sub hC) _ (hrep_m C hC) t htR (fun h => htA (h ▸ mem_image.mpr ⟨C, hC, by dsimp only [g]; rw [dif_pos hC]⟩))
            have hle := (card_le_card hsub).trans (five_inter_ext_le_2 R A hAR hA5
              (fun t ht => hc3 t (hRT ht)) (fun a ha b hb => hlin a (hRT ha) b (hRT hb))
              (fun v => (card_le_card (filter_subset_filter _ hRT)).trans (hd4 v)) hAinter)
            rw [card_sdiff_of_subset hAR, hR8, hA5] at hle; omega

end

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb₁ex hd4ex hd4
  exfalso
  obtain ⟨b₁, hb₁L, hb₁4, hb3⟩ := hb₁ex
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  let T := L3.erase b₁
  have hT_c3 : ∀ t ∈ T, t.card = 3 := fun t ht => by
    have hne := (mem_erase.mp ht).1
    have htL := (mem_filter.mp (mem_erase.mp ht).2).1
    have hge3 := (mem_filter.mp (mem_erase.mp ht).2).2
    have hle3 := hb3 t htL hne
    omega
  have hT_lin : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (mem_filter.mp (mem_erase.mp ha).2).1 b (mem_filter.mp (mem_erase.mp hb).2).1
  have hT_d4 : ∀ v : Fin 13, (T.filter fun t => v ∈ t).card ≤ 4 := fun v =>
    (card_le_card (filter_subset_filter _ (erase_subset b₁ L3))).trans (hd4 v)
  have hT_card : T.card = L3.card - 1 := card_erase_of_mem hb₁L3
  rcases tutte_dichotomy_T T hT_c3 hT_lin hT_d4 (by omega) (by omega) with hK7 | hSTS | hBal6
  · exact h1 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 hK7
  · exact h2 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 hSTS
  · exact h3 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 b₁ hb₁L hb₁4 hb3 hd4ex hd4 hBal6

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
