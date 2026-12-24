import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1` (`n = 13`, `n_4 = 0`, `Δ_3 = 6`)

Provides the self-contained Batch A matching/absorption engine, global balanced-schedule
lemmas, and exact `k = 6, 7` schedule closers (all pure lemmas, zero extra definitions),
and splits `H1` (`Δ_3 = 6`, `|T| ∈ {6, 7}`) into 4 exhaustive star-invariant branches:
- `H1`: Case C3 (Pasch `4`-clone `P4 ⊆ T` sharing a `3`-star hit set `S3 ⊆ Star`);
- `H2`: Outcome A (`¬ C2 ∧ ¬ C3`, `|T| = 7`, `|P| ≤ 5`);
- `H3`: Case C2 (`C2 ∧ ¬ C3`, `|T| ∈ {6, 7}`);
- `H4`: Balanced `k = 6` (`¬ C2 ∧ ¬ C3`, `|T| = 6 ∨ (|T| = 7 ∧ 6 ≤ |P|)`).
-/

/-
# Batch A Core Matching & Absorption Engine (`n = 13`, `n_4 = 0`)

Self-contained, Tutte-free matching absorption engine:
1. `staircase_matching`: if `v_0, ..., v_{r-1}` have degrees `>= 1, 2, ..., r`, a matching covers all `r`.
2. `build_precover_dynamic_future`: dynamic sequential matching over `m` colors with `future_in_A` slack.
3. `close_of_k6_precover`: closes `hMcore` from a `k = 6` precover leaving at most 2 tight vertices (`rem = 7`).
4. `close_of_k7_precover`: closes `hMcore` from a `k = 7` precover on `P = {d_3 <= 2}` leaving at most 1 tight vertex `s`, via `|biUnion N|` maximization + `4 + 4 > 7` pigeonhole + `star_acyclic`.
-/

namespace E19BatchAEngine

open Finset
open scoped Classical


lemma deg_eq_12_n4_zero (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      have h3 := hb3 b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card := by
    calc _ = ∑ _b ∈ B3, 2 := sum_congr rfl fun b hb => by
            have hge := (mem_filter.mp (mem_filter.mp hb).1).2
            have hle := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
      _ = 2 * B3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hs2, hs3] at h12
  exact h12

/-- Staircase matching theorem: if `f : Fin r → Fin 13` is injective and `deg_E(f i) ≥ i + 1`
for every `i : Fin r`, then `E` contains a matching covering every `f i`. -/
lemma staircase_matching (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij =>
      Fin.ext (Fin.mk.inj (hfinj hij))
    have hdeg' : ∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f' i ∈ e).card := fun i =>
      hdeg ⟨i.1, by omega⟩
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj hdeg'
    let A' : Finset (Fin 13) := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset (Finset (Fin 13)) := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    have hvnotA' : v ∉ A' := fun hv => by
      obtain ⟨i, _, hi⟩ := mem_image.mp hv
      have hEq : (⟨i.1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := hfinj hi
      have := Fin.mk.inj hEq; omega
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · have hfeq : f i = f' ⟨i.1, hi⟩ := rfl
        rw [hfeq]; exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      -- Define BAD = vertices in internal edges of M' plus outside endpoints of external edges of M'
      let badPart (e : (Finset (Fin 13))) : (Finset (Fin 13)) := if e ⊆ A' then e else e \ A'
      let BAD : Finset (Fin 13) := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hne : (e ∩ A').Nonempty := (mem_filter.mp he).2
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr hne
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      -- Neighbors of v in E
      let Ev := E.filter fun e => v ∈ e
      let Nv : Finset (Fin 13) := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 : e₁.card = 2 := hE2 e₁ (mem_filter.mp h1).1
            have he2 : e₂.card = 2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : (Finset (Fin 13))) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : (Finset (Fin 13))) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩

/-- Dynamic sequential precover with `future_in_A` slack and `staircase_matching`. -/
lemma build_precover_dynamic_future (L : Finset (Finset (Fin 13)))
    {k m : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Finset (Fin 13))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset (Finset (Fin 13)),
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩
        dsimp only [N0] at hc
        split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩
        exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he
      dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne
      dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun h => hne (h1.choose_spec.symm.trans (congrArg cols h |>.trans h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v
      rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t' ht'; have := (mem_filter.mp ht').2.1; omega
      have hv := hcov v; rw [h0, Nat.sub_zero] at hv; exact hv
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by
      ext t'; simp
    rw [hfilt]; have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (by omega)
    let t : Fin m := ⟨s, by omega⟩
    let usedE : Finset (Finset (Fin 13)) := Finset.univ.biUnion M
    let mdegPrev : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    -- Bound mdegPrev v ≤ pf(t, v)
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : (Finset (Fin 13)) → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2 (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    -- Restrict f to active indices I_act = {i : Fin r | mdegPrev (f i) + fut (f i) < need (f i)}
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_deg : ∀ j : Fin Iact.card, j.1 + 1 ≤ (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
      have hj_le : j.1 ≤ (emb j).1 := by
        have hmono : ∀ n : ℕ, ∀ (a : Fin Iact.card), a.1 = n → a.1 ≤ (emb a).1 := by
          intro n
          induction n with
          | zero => intro a ha; omega
          | succ n ihn =>
            intro a ha
            let a' : Fin Iact.card := ⟨n, by omega⟩
            have hlt : a' < a := by change n < a.1; omega
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono hlt
            change n ≤ (emb a').1 at h1
            have h3 : (emb a').1 < (emb a).1 := h2
            omega
        exact hmono j.1 j rfl
      have hmemI : emb j ∈ Iact := orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mem_filter.mp hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨he2v, hdj⟩ := mem_filter.mp heA
        obtain ⟨heL, hec2, hve⟩ := mem_filter.mp he2v
        have hnotUsed : e ∉ usedE := fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, hnotUsed⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert card_le_card hsub_av using 2
      change (emb j).1 + 1 + min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj hfAct_deg
    -- Extend M to Fin (s + 1)
    let M' : Fin (s + 1) → Finset (Finset (Fin 13)) := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M' = usedE ∪ Mnew := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
        · exact Or.inr hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact ⟨⟨s, by omega⟩, by simp [M', hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE := disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with h
      · exact hsub ⟨i.1, h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i; dsimp only [M']; split_ifs with h
      · exact hmatch ⟨i.1, h⟩
      · exact hMnew_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with h
      · exact hdisjS ⟨i.1, h⟩ e he
      · have hti : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hti]; exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card =
          (if v ∈ A t then 1 else 0) + fut v := by
        have hdisj_f : Disjoint (if v ∈ A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2 => ?_
            rw [mem_singleton.mp h1] at h2; have := (mem_filter.mp h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAf ▸ hvA)
          have hiI : i ∈ Iact := mem_filter.mpr ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i) + 1 ≤ _ at hinc
          change need (f i) - fut (f i) ≤ _
          change need (f i) - (1 + fut (f i)) ≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0 + fut v) ≤ mdegPrev v at hcov_prev
        omega

/-- Helper: any set `T` of size `≤ 2` is acyclic. -/
lemma acyclic_of_card_le_two (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (hT : T.card ≤ 2) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT
  refine ⟨x, hxB, ?_⟩
  by_contra hgt
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < (E.filter fun e => x ∈ e ∧ e ⊆ B).card)
  have h1 := mem_filter.mp he1; have h2 := mem_filter.mp he2
  have he1_eq : e1 = B := eq_of_subset_of_card_le h1.2.2 (by rw [hE2 e1 h1.1]; exact hB2)
  have he2_eq : e2 = B := eq_of_subset_of_card_le h2.2.2 (by rw [hE2 e2 h2.1]; exact hB2)
  exact h12 (he1_eq.trans he2_eq.symm)

/-- Close `hMcore` from a `k = 6` precover leaving at most 2 tight vertices (`rem = 7`). -/
lemma close_of_k6_precover (L : Finset (Finset (Fin 13)))
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e)
    (s₁ s₂ : Fin 13)
    (hrem7 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 7)
    (hrem6 : ∀ v : Fin 13, v ≠ s₁ → v ≠ s₂ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6) :
    False := by
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨6, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem7 v; omega
  · have hT_sub : (Finset.univ.filter fun v : Fin 13 =>
        6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) ⊆ {s₁, s₂} := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      by_contra hnot
      have h1 : v ≠ s₁ := fun h => hnot (h ▸ mem_insert_self v {s₂})
      have h2 : v ≠ s₂ := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self v))
      have := hM_le v; have := hrem6 v h1 h2; omega
    exact acyclic_of_card_le_two _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) _
      ((card_le_card hT_sub).trans (card_insert_le _ _))

/-- Star acyclicity: if every edge of `E` inside `T` contains `s`, then `T` is acyclic. -/
lemma star_acyclic (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

/-- Close `hMcore` from a `k = 7` precover on `P = {v | d_3(v) ≤ 2}` leaving at most 1 tight vertex `s`.
Maximizes `|univ.biUnion N|` directly — no `Phi` or 1-edge swaps needed! -/
lemma close_of_k7_precover (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let rem (F : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let Valid (F : Fin 7 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem F v ≤ rem N0 v)
  have hL2_le78 : L2.card ≤ 78 := by
    have hsub : L2 ⊆ (univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ e, (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q (m : ℕ) : Prop := ∃ F, Valid F ∧ 78 - (Finset.univ.biUnion F).card = m
  have hQex : ∃ m, Q m := ⟨78 - (Finset.univ.biUnion N0).card, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmax : ∀ F, Valid F → (Finset.univ.biUnion F).card ≤ (Finset.univ.biUnion N).card := by
    intro F hVF
    have hF78 : (Finset.univ.biUnion F).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVF.1 c)).trans hL2_le78
    have hN78 : (Finset.univ.biUnion N).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVN.1 c)).trans hL2_le78
    have hle : 78 - (Finset.univ.biUnion N).card ≤ 78 - (Finset.univ.biUnion F).card := by
      rw [hNkey]; exact Nat.find_min' hQex ⟨F, hVF, rfl⟩
    omega
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hle : rem N v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
      omega
  -- Exact free color count: |freeC v| + d3 v + mdeg v = 7
  have hfree_card : ∀ v : Fin 13,
      let freeC := Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
      freeC.card + d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v freeC
    let Cb := Finset.univ.filter fun c : Fin 7 => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin 7 => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisj_fbm : Disjoint freeC (Cb ∪ Cm) := disjoint_left.mpr fun c hf hu => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hf).2
      rcases mem_union.mp hu with h1 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h1).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hpart : freeC.card + Cb.card + Cm.card = 7 := by
      have hun : freeC ∪ (Cb ∪ Cm) = univ := by
        ext c; simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact Or.inr (Or.inr h2)
          · push Not at h1 h2; exact Or.inl ⟨h1, h2⟩
      have hc := congrArg Finset.card hun
      rw [card_union_of_disjoint hdisj_fbm, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hc
      omega
    have hCb_eq : Cb.card = d3 v := by
      refine card_bij (fun c hc => ((mem_filter.mp hc).2.choose).1)
        (fun c hc => mem_filter.mpr ⟨((mem_filter.mp hc).2.choose).2, ((mem_filter.mp hc).2.choose_spec).2⟩)
        (fun c₁ h1 c₂ h2 heq => by
          have hsub : ((mem_filter.mp h1).2.choose) = ((mem_filter.mp h2).2.choose) := Subtype.ext heq
          rw [← ((mem_filter.mp h1).2.choose_spec).1, ← ((mem_filter.mp h2).2.choose_spec).1, hsub])
        (fun b hb => by
          obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
          refine ⟨c3 ⟨b, hbL3⟩, mem_filter.mpr ⟨mem_univ _, ⟨⟨b, hbL3⟩, rfl, hvb⟩⟩, ?_⟩
          let A' := (mem_filter.mp (show c3 ⟨b, hbL3⟩ ∈ Cb from mem_filter.mpr ⟨mem_univ _, ⟨⟨b, hbL3⟩, rfl, hvb⟩⟩)).2.choose
          have hspec := (mem_filter.mp (show c3 ⟨b, hbL3⟩ ∈ Cb from mem_filter.mpr ⟨mem_univ _, ⟨⟨b, hbL3⟩, rfl, hvb⟩⟩)).2.choose_spec
          by_contra hne
          exact hc3 A' ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩ hspec.1)
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      refine card_bij (fun c hc => (mem_filter.mp hc).2.choose)
        (fun c hc => by
          have hspec := (mem_filter.mp hc).2.choose_spec
          have heL2 := hN_sub c hspec.1
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hspec.2⟩,
            mem_biUnion.mpr ⟨c, mem_univ c, hspec.1⟩⟩)
        (fun c₁ h1 c₂ h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_pdisj c₁ c₂ hne) (mem_filter.mp h1).2.choose_spec.1 (heq ▸ (mem_filter.mp h2).2.choose_spec.1))
        (fun e he => by
          obtain ⟨he2v, hebi⟩ := mem_inter.mp he
          obtain ⟨c, _, heNc⟩ := mem_biUnion.mp hebi
          have hcCm : c ∈ Cm := mem_filter.mpr ⟨mem_univ c, ⟨e, heNc, (mem_filter.mp he2v).2.2⟩⟩
          refine ⟨c, hcCm, ?_⟩
          have hspec := (mem_filter.mp hcCm).2.choose_spec
          by_contra hne
          exact disjoint_left.mp (hN_match c _ hspec.1 e heNc hne) hspec.2 (mem_filter.mp he2v).2.2)
    omega
  -- No edge in L2 \ biUnion N can connect two tight vertices outside {s}!
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v : Fin 13 => rem N v = 6) → s ∈ e := by
    intro e he hesub
    by_contra hsnot
    obtain ⟨heL2, henotN⟩ := mem_sdiff.mp he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have hu6 : rem N u = 6 := (mem_filter.mp (hesub (mem_insert_self u {w}))).2
    have hw6 : rem N w = 6 := (mem_filter.mp (hesub (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have hdu3 : 3 ≤ d3 u := by
      by_contra hlt
      have hdu2 : d3 u ≤ 2 := by omega
      have := (hN_P u hdu2).trans (hP5 u hdu2 hus); omega
    have hdw3 : 3 ≤ d3 w := by
      by_contra hlt
      have hdw2 : d3 w ≤ 2 := by omega
      have := (hN_P w hdw2).trans (hP5 w hdw2 hws); omega
    let Fu := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fw := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e' ∈ N c, w ∉ e')
    have hfu : 4 ≤ Fu.card := by
      have hfc := hfree_card u; dsimp only at hfc
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 u
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * d3 u = 12 at h12
      change _ + rem N u = _ at hsp
      change Fu.card + d3 u + _ = 7 at hfc; omega
    have hfw : 4 ≤ Fw.card := by
      have hfc := hfree_card w; dsimp only at hfc
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 w
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * d3 w = 12 at h12
      change _ + rem N w = _ at hsp
      change Fw.card + d3 w + _ = 7 at hfc; omega
    have hinter_pos : (Fu ∩ Fw).Nonempty := by
      have hu_add := card_union_add_card_inter Fu Fw
      have hle7 : (Fu ∪ Fw).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      exact card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hinter_pos
    obtain ⟨hcu, hcw⟩ := mem_inter.mp hc0
    obtain ⟨huA, huE⟩ := (mem_filter.mp hcu).2
    obtain ⟨hwA, hwE⟩ := (mem_filter.mp hcw).2
    let N' : Fin 7 → Finset (Finset (Fin 13)) := fun c => if c = c0 then insert ({u, w} : (Finset (Fin 13))) (N c0) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : (Finset (Fin 13))) (Finset.univ.biUnion N) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp⟩
        · by_cases h : c = c0
          · subst h; exact ⟨c, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h
        · exact insert_subset heL2 (hN_sub c0)
        · exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match c0 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e he; dsimp only [N'] at he; split_ifs at he with h
        · rcases mem_insert.mp he with rfl | he'
          · exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huA A h hxA; exact hwA A h hxA
          · exact hN_disjB A e (h ▸ he')
        · exact hN_disjB A e he
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          exact disjoint_insert_left.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h3
          exact disjoint_insert_right.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
        exact (card_le_card hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle
    omega
  -- Contradict hMcore!
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2
      have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

end E19BatchAEngine

/-
# H1 Infrastructure: Global Balanced Schedules, Star Partition, and Hall-6 (`n = 13`, `n_4 = 0`, `Δ_3 = 6`)
-/

namespace E19H1Infra

open Finset E19BatchAEngine
open scoped Classical

lemma exists_antitone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e j) ≤ f (e i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let f' : Fin k → ℕ := fun i => f (cmax.succAbove i)
    obtain ⟨e', he'⟩ := exists_antitone_perm k f'
    let toFun : Fin (k + 1) → Fin (k + 1) :=
      Fin.cases cmax (fun i => cmax.succAbove (e' i))
    have hinj : Function.Injective toFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne cmax (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne cmax (e' i))
        | succ j =>
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_zero]
      exact hmax (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_succ]
        exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let f' : Fin k → ℕ := fun i => f (cmin.succAbove i)
    obtain ⟨e', he'⟩ := exists_monotone_perm k f'
    let toFun : Fin (k + 1) → Fin (k + 1) :=
      Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j =>
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_zero]
      exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_succ]
        exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

/-- Sort a finite set `At` ascending by `score : Fin 13 → ℕ` and check the staircase condition
`∀ t_val, (At.filter (score · < t_val)).card < t_val` (Wait: equivalently, for every `k ≥ 1`,
`|(At.filter (score · < k))| < k`, i.e., `∀ x ∈ At, ...` — even simpler, `∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b`!). -/
lemma exists_staircase_enum (At : Finset (Fin 13)) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij =>
    perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    constructor
    · intro hv
      refine ⟨perm.symm (e0.symm ⟨v, hv⟩), ?_⟩
      simp
    · rintro ⟨i, rfl⟩; exact (e0 (perm i)).2
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Finset (Fin 13) := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hji : j ≤ i := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i hji).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    have hbij : (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).card = i.1 + 1 := by
      refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
        (by rw [card_univ, Fintype.card_fin])
    exact hbij
  have := (card_le_card hsub_le).trans (hcnt i.1)
  omega

/-- Shortest-path step for global energy minimization on bipartite schedules. -/
private lemma shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, (Finset.univ.filter fun i => c ∈ S i).card ^ 2 ≤
        ∑ c : Fin k, (Finset.univ.filter fun i => c ∈ S' i).card ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : (Finset.univ.filter fun i => c_lo ∈ S i).card + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  -- Extract a list path of minimum length from c_hi to some c_end with |A c_end| + 2 <= |A c_hi|.
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]
          exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          have h1 : t.1 ≤ len := by omega
          have h2 : ¬ (t.1 + 1 ≤ len) := by omega
          simp only [dif_pos h1, dif_neg h2]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le h1⟩ = b := by
            rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hl0 : len = 0 := by omega
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi :=
      (congrArg p (Fin.ext hl0)).trans hp0
    rw [hpeq] at hpend; omega
  -- Pick a witness vertex v_t for each edge t : Fin len.
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  -- Vertices v t are pairwise distinct by minimality of len!
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    -- Shortcut: p(a) -> p(b+1) via v a = v b!
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]
      exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', ?_, ?_, ?_⟩
      · simp only [p', Fin.val_zero, Nat.zero_le]
        exact hp0
      · dsimp only [p']
        have hnot : ¬ (len' ≤ a.1) := by have := b.2; dsimp only [len']; omega
        rw [dif_neg hnot]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · intro t
        dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]
          exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · have h1 : t.1 ≤ a.1 := by omega
            have h2 : ¬ (t.1 + 1 ≤ a.1) := by omega
            rw [dif_pos h1, dif_neg h2]
            have heq1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have heq2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact hshort_step
          · have h1 : ¬ (t.1 ≤ a.1) := by omega
            have h2 : ¬ (t.1 + 1 ≤ a.1) := by omega
            rw [dif_neg h1, dif_neg h2]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have heq2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [heq2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  -- Also p is injective (by minimality of len!).
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', ?_, ?_, ?_⟩
      · simp only [p', Fin.val_zero, Nat.zero_le]
        exact hp0
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          have hle_eq : len' = a.1 := by omega
          rw [dif_pos hle]
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ := by
            calc p ⟨len', by have := a.2; omega⟩ = p a := congrArg p (Fin.ext hle_eq)
              _ = p b := hab
              _ = p ⟨len, Nat.lt_succ_self len⟩ := congrArg p (Fin.ext hbe)
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · intro t
        dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]
          exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · have h1 : t.1 ≤ a.1 := by omega
            have h2 : ¬ (t.1 + 1 ≤ a.1) := by omega
            rw [dif_pos h1, dif_neg h2]
            have hpeq : p ⟨t.1, by have := a.2; omega⟩ = p b := by
              rw [← hab]; exact congrArg p (Fin.ext hteq)
            rw [hpeq]
            have hblt : b.1 < len := by
              have := t.2; have := b.2; omega
            have heq1 : p b = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ := congrArg p (Fin.ext rfl)
            have heq2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [heq1, heq2]; exact hpstep ⟨b.1, hblt⟩
          · have h1 : ¬ (t.1 ≤ a.1) := by omega
            have h2 : ¬ (t.1 + 1 ≤ a.1) := by omega
            rw [dif_neg h1, dif_neg h2]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have heq2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [heq2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  -- Apply simultaneous shift along all t : Fin len!
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := by
    intro t
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex]
    have hteq : hex.choose = t := hv_inj hex.choose_spec
    rw [hteq]
  have hS'c : ∀ i, (S' i).card = need i := by
    intro i
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h
      rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_erase.mp hm).2
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := by
    intro i
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h
      rw [hS'_spec t, disjoint_insert_left]
      exact ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  -- Compute new loads for every color c : Fin k!
  let c_end := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun h => by
    have := hp_inj (hp0.trans h)
    have : (0 : ℕ) = len := congrArg Fin.val this
    omega
  have hload' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
      if c = c_hi then load c_hi - 1 else if c = c_end then load c_end + 1 else load c := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := by rw [← hp0]; exact congrArg p (Fin.ext hj0)
        rw [hjeq, if_pos rfl]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => c_hi ∈ S' i) =
            (Finset.univ.filter fun i => c_hi ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            have hne_succ : c_hi ≠ p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ := fun heq => by
              have := hp_inj (hp0.trans heq)
              have : (0 : ℕ) = t.1 + 1 := congrArg Fin.val this; omega
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · exact absurd h1 hne_succ
              · refine ⟨fun heq => h2 ?_, h3⟩
                have ht0 : t = t0 := hv_inj heq
                subst ht0; exact hp0.symm
            · rintro ⟨h1, h2⟩
              refine Or.inr ⟨fun heq => h1 ?_, h2⟩
              have ht0 : t = t0 := Fin.ext (by
                have := congrArg Fin.val (hp_inj (hp0.trans heq)); exact this.symm)
              rw [ht0]
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩)]
      · by_cases hjlen : j.1 = len
        · have hjeq : p j = c_end := congrArg p (Fin.ext hjlen)
          rw [hjeq, if_neg hne_end.symm, if_pos rfl]
          let tlast : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => c_end ∈ S' i) =
              insert (v tlast) (Finset.univ.filter fun i => c_end ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              have hne_pred : c_end ≠ p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ := fun heq => by
                have hv := congrArg Fin.val (hp_inj heq)
                dsimp only at hv; have := t.2; omega
              constructor
              · rintro (h1 | ⟨_, h2⟩)
                · left
                  have hteq : t = tlast := Fin.ext (by
                    have hv := congrArg Fin.val (hp_inj h1)
                    dsimp only [tlast] at hv ⊢; omega)
                  rw [hteq]
                · exact Or.inr h2
              · rintro (h1 | h2)
                · left
                  have hteq : t = tlast := hv_inj h1
                  subst hteq; exact congrArg p (Fin.ext (by dsimp only [tlast]; omega))
                · exact Or.inr ⟨hne_pred, h2⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tlast, heq.symm⟩ h) id⟩
          have hnotmem : v tlast ∉ Finset.univ.filter fun i => c_end ∈ S i := by
            simp only [mem_filter, mem_univ, true_and]
            have hpeq : c_end = p ⟨tlast.1 + 1, Nat.succ_lt_succ tlast.2⟩ :=
              congrArg p (Fin.ext (by dsimp only [tlast]; omega))
            rw [hpeq]; exact hv_notin tlast
          rw [hfilt, card_insert_of_notMem hnotmem]
        · -- Interior node: 0 < j.1 < len! One vertex enters (v ⟨j-1⟩), one leaves (v ⟨j⟩)!
          have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjlen (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left
                  have hteq : t = t_in := Fin.ext (by
                    have hv := congrArg Fin.val (hp_inj h1)
                    dsimp only [t_in] at hv ⊢; omega)
                  rw [hteq]
                · right
                  refine ⟨fun heq => h2 ?_, h3⟩
                  have hteq : t = t_out := hv_inj heq
                  subst hteq; exact congrArg p (Fin.ext rfl)
              · rintro (h1 | ⟨h2, h3⟩)
                · left
                  have hteq : t = t_in := hv_inj h1
                  subst hteq; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right
                  refine ⟨fun heq => h2 ?_, h3⟩
                  have hteq : t = t_out := Fin.ext (by
                    have := congrArg Fin.val (hp_inj heq); exact this.symm)
                  rw [hteq]
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm
            have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ :=
              congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < load (p j) := card_pos.mpr ⟨v t_out, hmem_out⟩
          dsimp only [load] at hpos ⊢; omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  -- Now compare energies!
  let f := fun c : Fin k => (Finset.univ.filter fun i => c ∈ S i).card ^ 2
  let f' := fun c : Fin k => (Finset.univ.filter fun i => c ∈ S' i).card ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]
    ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]
    ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload' c, if_neg hne1, if_neg hne2]; rfl
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by dsimp only [f']; rw [hload' c_hi, if_pos rfl]
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by dsimp only [f']; rw [hload' c_end, if_neg hne_end.symm, if_pos rfl]
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle
  omega

/-- Global energy-minimized balanced schedule with BOTH 1-step balance and shortest-augmenting-path cut! -/
lemma exists_global_balanced_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ (S : Fin m → Finset (Fin k)) (ord : Fin k ≃ Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ t₁ t₂ : Fin k, t₁ ≤ t₂ →
        (Finset.univ.filter fun i => ord t₂ ∈ S i).card ≤
          (Finset.univ.filter fun i => ord t₁ ∈ S i).card) ∧
      (∀ c_hi c_lo : Fin k,
        (Finset.univ.filter fun i => c_lo ∈ S i).card + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, (Finset.univ.filter fun i => c_hi ∈ S i).card - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let energy := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, (Finset.univ.filter fun i => c ∈ S i).card ^ 2
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := by
      intro i
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P : ℕ → Prop := fun E => ∃ S, Valid S ∧ energy S = E
  have hPex : ∃ E, P E := by obtain ⟨S, hS⟩ := hex0; exact ⟨energy S, S, hS, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hSE⟩ := Nat.find_spec hPex
  have hmin : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      energy S ≤ energy S' := fun S' h1 h2 => by
    rw [hSE]; exact Nat.find_min' hPex ⟨S', ⟨h1, h2⟩, rfl⟩
  obtain ⟨ord, hord⟩ := exists_antitone_perm k (fun c => (Finset.univ.filter fun i => c ∈ S i).card)
  refine ⟨S, ord, hSc, hSd, hord, fun c_hi c_lo hgap => ?_⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact shift_along_path forbid need S hSc hSd step (fun _ _ => Iff.rfl) hmin c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : (Finset.univ.filter fun i => c ∈ S i).card + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card := by omega
    exact shift_along_path forbid need S hSc hSd step (fun _ _ => Iff.rfl) hmin c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    have hreach : Relation.ReflTransGen step c_hi c' :=
      Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, hreach⟩)

/-- Analytical lower bound on `L2`-edges incident to `v` disjoint from `Sc` when `v0 ∈ Sc` and `v ≠ v0`
(so `{v, v0}` is covered by a star triple, NOT an `L2`-edge!). -/
lemma avail_lb_of_mem_v0 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (v0 : Fin 13) (hv0_star : ∃ b ∈ L, 3 ≤ b.card ∧ v0 ∈ b ∧ ∀ x : Fin 13, x ≠ v0 →
      ∃ s ∈ L, 3 ≤ s.card ∧ v0 ∈ s ∧ x ∈ s)
    (Sc : Finset (Fin 13)) (hv0Sc : v0 ∈ Sc)
    (v : Fin 13) (hvne : v ≠ v0) (hvnotSc : v ∉ Sc) :
    12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - (Sc.card - 1) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  have hEv_card : Ev.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 12 := h12
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  -- Inject Ebad into Sc.erase v0!
  have hbad_le : Ebad.card ≤ (Sc.erase v0).card := by
    have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc.erase v0, e = {v, w} := by
      intro e he
      have heEv : e ∈ Ev := (mem_filter.mp he).1
      have hnd : ¬ Disjoint e Sc := (mem_filter.mp he).2
      obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp hnd
      have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
      have he_eq : e = {v, w} := (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
      have hwne_v0 : w ≠ v0 := by
        intro hw0
        obtain ⟨_, _, _, _, hall⟩ := hv0_star
        obtain ⟨s, hsL, hs3, hv0s, hvs⟩ := hall v hvne
        have hene : e ≠ s := fun h => by
          have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
        have hsub : ({v, w} : (Finset (Fin 13))) ⊆ e ∩ s :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvs⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hw0.symm ▸ hv0s⟩))
        have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 s hsL hene)
        rw [card_pair hwne_v.symm] at hle; omega
      exact ⟨w, mem_erase.mpr ⟨hwne_v0, hwSc⟩, he_eq⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v0)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  rw [card_erase_of_mem hv0Sc] at hbad_le
  change 12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - (Sc.card - 1) ≤
    (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- Analytical lower bound on `L2`-edges incident to `v` disjoint from ANY `Sc` (`v ∉ Sc`). -/
lemma avail_lb_general (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13))
    (v : Fin 13) (hvnotSc : v ∉ Sc) :
    12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - Sc.card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  have hEv_card : Ev.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 12 := h12
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hbad_le : Ebad.card ≤ Sc.card := by
    have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc, e = {v, w} := by
      intro e he
      have heEv : e ∈ Ev := (mem_filter.mp he).1
      obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
      exact ⟨w, hwSc, (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  change 12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - Sc.card ≤
    (Ev.filter fun e => Disjoint e Sc).card
  omega

end E19H1Infra

/-
# H1 Schedule Closers Part 1: Exact Schedule Bridges and Case C2 (`k = 6`)
-/

namespace E19H1Closers1

open Finset E19BatchAEngine E19H1Infra
open scoped Classical

lemma pf_eq_need_sub_one_sub_fut {m : ℕ} (A : Fin m → Finset (Fin 13))
    (need : Fin 13 → ℕ) (v : Fin 13)
    (hcnt : (Finset.univ.filter fun t : Fin m => v ∈ A t).card = need v)
    (t : Fin m) (hvt : v ∈ A t) :
    need v - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card =
      (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t').card := by
  let S := Finset.univ.filter fun t' : Fin m => v ∈ A t'
  let Slt := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t'
  let Sgt := Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t'
  have hdisj1 : Disjoint Slt Sgt := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  have hnot : t ∉ Slt ∪ Sgt := by
    simp only [mem_union, Slt, Sgt, mem_filter, mem_univ, true_and]; omega
  have heq : S = insert t (Slt ∪ Sgt) := by
    ext x
    simp only [S, Slt, Sgt, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hxv
      rcases lt_trichotomy x.1 t.1 with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hlt, hxv⟩)
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr (Or.inr ⟨hgt, hxv⟩)
    · rintro (rfl | ⟨_, hxv⟩ | ⟨_, hxv⟩)
      · exact hvt
      · exact hxv
      · exact hxv
  have hc : S.card = 1 + Slt.card + Sgt.card := by
    rw [heq, card_insert_of_notMem hnot, card_union_of_disjoint hdisj1]; omega
  change need v - 1 - Sgt.card = Slt.card
  rw [← hcnt, hc]; omega

lemma close_of_k6_exact_sched (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    {m : ℕ} (cols : Fin m → Fin 6) (hcols_inj : Function.Injective cols)
    (tight2 : Finset (Fin 13)) (htight2 : tight2.card ≤ 2)
    (A : Fin m → Finset (Fin 13))
    (hneed_eq : ∀ v : Fin 13,
      let d3v := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 6 - 2 * d3v - (if v ∈ tight2 then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin m => v ∈ A t).card = needv)
    (score : Fin m → Fin 13 → ℕ)
    (hscore_le : ∀ t : Fin m, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (hscore_cnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0
  obtain ⟨N0, _hN0_sub, hN0_match, hN0_disjS, _hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L S cols hcols_inj need A
      (fun v => le_of_eq (hneed_eq v).symm)
      (fun t => by
        obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (score t) (hscore_cnt t)
        refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
        have hfi_mem : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
        have hpf := pf_eq_need_sub_one_sub_fut A need (f i) (hneed_eq (f i)) t hfi_mem
        have hmin_le : min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
            (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A t').card := by
          rw [hpf]; exact min_le_right _ _
        have h1 := hfi i
        have h2 := hscore_le t (f i) hfi_mem
        omega)
  have hex_pair : ∃ s₁ s₂ : Fin 13, ∀ v ∈ tight2, v = s₁ ∨ v = s₂ := by
    by_cases h0 : tight2.card = 0
    · exact ⟨0, 0, fun v hv => absurd (card_pos.mpr ⟨v, hv⟩) (by omega)⟩
    · by_cases h1 : tight2.card = 1
      · obtain ⟨s₁, hs₁⟩ := card_eq_one.mp h1
        exact ⟨s₁, s₁, fun v hv => Or.inl (mem_singleton.mp (hs₁ ▸ hv))⟩
      · have h2 : tight2.card = 2 := by omega
        obtain ⟨s₁, s₂, _, h12⟩ := card_eq_two.mp h2
        exact ⟨s₁, s₂, fun v hv => by
          have := h12 ▸ hv; simp only [mem_insert, mem_singleton] at this; exact this⟩
  obtain ⟨s₁, s₂, hs12⟩ := hex_pair
  exact close_of_k6_precover L hMcore c3 hc3 N0 hN0_match
    (fun B e he => (hN0_disjS (c3 B) e he).symm.mono_left (hS_cov B))
    s₁ s₂
    (fun v => by
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
      dsimp only [need] at hcv
      by_cases hd : d3 v ≤ 2
      · rw [if_pos hd] at hcv; split_ifs at hcv <;> omega
      · omega)
    (fun v hvs1 hvs2 => by
      have hvnot : v ∉ tight2 := fun h => (hs12 v h).elim hvs1 hvs2
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
      dsimp only [need] at hcv
      by_cases hd : d3 v ≤ 2
      · rw [if_pos hd, if_neg hvnot] at hcv; omega
      · omega)

lemma close_of_k7_exact_sched (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    {m : ℕ} (cols : Fin m → Fin 7) (hcols_inj : Function.Injective cols)
    (s : Fin 13)
    (A : Fin m → Finset (Fin 13))
    (hneed_eq : ∀ v : Fin 13,
      let d3v := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = s then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin m => v ∈ A t).card = needv)
    (score : Fin m → Fin 13 → ℕ)
    (hscore_le : ∀ t : Fin m, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (hscore_cnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s then 1 else 0) else 0
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L S cols hcols_inj need A
      (fun v => le_of_eq (hneed_eq v).symm)
      (fun t => by
        obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (score t) (hscore_cnt t)
        refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
        have hfi_mem : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
        have hpf := pf_eq_need_sub_one_sub_fut A need (f i) (hneed_eq (f i)) t hfi_mem
        have hmin_le : min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
            (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A t').card := by
          rw [hpf]; exact min_le_right _ _
        have h1 := hfi i
        have h2 := hscore_le t (f i) hfi_mem
        omega)
  exact close_of_k7_precover L hsize hlin hcov hb3 hMcore c3 hc3 N0 hN0_sub hN0_match
    (fun B e he => (hN0_disjS (c3 B) e he).symm.mono_left (hS_cov B)) hN0_pdisj
    s
    (fun v hv => by
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
      dsimp only [need] at hcv; rw [if_pos hv] at hcv
      split_ifs at hcv <;> omega)
    (fun v hv hvs => by
      have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
      dsimp only [need] at hcv; rw [if_pos hv, if_neg hvs] at hcv; omega)


lemma sum_load_eq_sum_need {r : ℕ} (Sch : Fin 13 → Finset (Fin r)) (need_rem : Fin 13 → ℕ)
    (hSch_c : ∀ v, (Sch v).card = need_rem v) :
    ∑ c : Fin r, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
      ∑ v : Fin 13, need_rem v := by
  calc ∑ c : Fin r, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
      = ∑ c : Fin r, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
    _ = ∑ v : Fin 13, ∑ c : Fin r, if c ∈ Sch v then 1 else 0 := sum_comm
    _ = ∑ v : Fin 13, (Sch v).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext c; simp
    _ = ∑ v : Fin 13, need_rem v := sum_congr rfl fun v _ => hSch_c v

lemma sum_load_over_sub {r : ℕ} (Sch : Fin 13 → Finset (Fin r)) (R : Finset (Fin r)) :
    ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card =
      ∑ v : Fin 13, (Sch v ∩ R).card := by
  calc ∑ c ∈ R, (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card
      = ∑ c ∈ R, ∑ v : Fin 13, if c ∈ Sch v then 1 else 0 := sum_congr rfl fun c _ => by rw [card_filter]
    _ = ∑ v : Fin 13, ∑ c ∈ R, if c ∈ Sch v then 1 else 0 := sum_comm
    _ = ∑ v : Fin 13, (Sch v ∩ R).card := sum_congr rfl fun v _ => by
          rw [← card_filter]; congr 1; ext c; simp only [mem_filter, mem_inter, and_comm]

end E19H1Closers1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- H1: Case C3 (Pasch `4`-clone `P4 ⊆ T` hitting the same `3` star triples `S3 ⊆ Star`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  (T.card = 6 ∨ T.card = 7) →
  (∃ S3 ⊆ Star, S3.card = 3 ∧ 4 ≤ (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card) →
  False

/-- H2: Outcome A (`¬ C2 ∧ ¬ C3`, `|T| = 7`, `|P| ≤ 5`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  T.card = 7 →
  (∀ s ∈ Star, ∃ t ∈ T, Disjoint t s) →
  (∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3) →
  (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 5 →
  False

/-- H3: Case C2 (`C2 ∧ ¬ C3`, `|T| ∈ {6, 7}`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  (T.card = 6 ∨ T.card = 7) →
  (∃ s ∈ Star, ∀ t ∈ T, (t ∩ s).Nonempty) →
  (∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3) →
  False

/-- H4: Balanced `k = 6` (`¬ C2 ∧ ¬ C3`, `|T| = 6 ∨ (|T| = 7 ∧ 6 ≤ |P|)`). -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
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
  ∀ (v0 : Fin 13), (L3.filter fun b => v0 ∈ b).card = 6 →
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  (T.card = 6 ∨ (T.card = 7 ∧ 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card)) →
  (∀ s ∈ Star, ∃ t ∈ T, Disjoint t s) →
  (∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3) →
  False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge12 hle13 _hLlo _hLhi hb3 hv0_ex
  obtain ⟨v0, hv0⟩ := hv0_ex
  let Star := L3.filter fun b => v0 ∈ b
  let T := L3.filter fun b => v0 ∉ b
  have hT_add : Star.card + T.card = L3.card := by
    have hdisj : Disjoint Star T := disjoint_left.mpr fun b hb1 hb2 => (mem_filter.mp hb2).2 (mem_filter.mp hb1).2
    have hun : Star ∪ T = L3 := by ext b; simp only [Star, T, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hun]
  have hT67 : T.card = 6 ∨ T.card = 7 := by change Star.card = 6 at hv0; omega
  have hStar_cover : ∀ x : Fin 13, x ≠ v0 → ∃ s ∈ Star, x ∈ s := by
    have hpw : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v0) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v0, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hbi : Star.biUnion (fun b => b.erase v0) = Finset.univ.erase v0 := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
      · rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
        have hsum : ∑ b ∈ Star, (b.erase v0).card = 12 := by
          calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => by
                  have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
                  have h2 := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1
                  rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
            _ = 12 := by rw [sum_const, smul_eq_mul, hv0]
        omega
    intro x hxne
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp (hbi ▸ mem_erase.mpr ⟨hxne, mem_univ x⟩)
    exact ⟨s, hs, (mem_erase.mp hxs).2⟩
  have hhit_card3 : ∀ t ∈ T, (Star.filter fun s => (t ∩ s).Nonempty).card = 3 := fun t ht => by
    have htL3 := (mem_filter.mp ht).1; have hv0t := (mem_filter.mp ht).2
    have htL := (mem_filter.mp htL3).1
    have ht3 : t.card = 3 := by have := (mem_filter.mp htL3).2; have := hb3 t htL; omega
    have hbij : (Star.filter fun s => (t ∩ s).Nonempty).card = t.card := by
      refine (card_bij (fun x (hx : x ∈ t) => (hStar_cover x (fun h => hv0t (h ▸ hx))).choose)
        (fun x hx => mem_filter.mpr ⟨(hStar_cover x (fun h => hv0t (h ▸ hx))).choose_spec.1,
          ⟨x, mem_inter.mpr ⟨hx, (hStar_cover x (fun h => hv0t (h ▸ hx))).choose_spec.2⟩⟩⟩)
        (fun x1 h1 x2 h2 heq => by
          by_contra hne
          have hs1 := (hStar_cover x1 (fun h => hv0t (h ▸ h1))).choose_spec
          have hs2 := (hStar_cover x2 (fun h => hv0t (h ▸ h2))).choose_spec
          set s := (hStar_cover x1 (fun h => hv0t (h ▸ h1))).choose
          have hsL : s ∈ L := (mem_filter.mp (mem_filter.mp hs1.1).1).1
          have hts : t ≠ s := fun h => hv0t (h ▸ (mem_filter.mp hs1.1).2)
          have hsub : ({x1, x2} : Finset (Fin 13)) ⊆ t ∩ s :=
            insert_subset (mem_inter.mpr ⟨h1, hs1.2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, heq.symm ▸ hs2.2⟩))
          have hle := (card_le_card hsub).trans (hlin t htL s hsL hts)
          rw [card_pair hne] at hle; omega)
        (fun s hs => by
          have hsStar := (mem_filter.mp hs).1
          obtain ⟨x, hx⟩ := (mem_filter.mp hs).2
          have hxt := (mem_inter.mp hx).1; have hxs := (mem_inter.mp hx).2
          have hxne : x ≠ v0 := fun h => hv0t (h ▸ hxt)
          refine ⟨x, hxt, ?_⟩
          set s' := (hStar_cover x hxne).choose
          by_contra hne
          have hsub : ({v0, x} : Finset (Fin 13)) ⊆ s' ∩ s :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp (hStar_cover x hxne).choose_spec.1).2, (mem_filter.mp hsStar).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hStar_cover x hxne).choose_spec.2, hxs⟩))
          have hle := (card_le_card hsub).trans (hlin s' (mem_filter.mp (mem_filter.mp (hStar_cover x hxne).choose_spec.1).1).1
            s (mem_filter.mp (mem_filter.mp hsStar).1).1 hne)
          rw [card_pair hxne.symm] at hle; omega)).symm
    omega
  by_cases hC3 : ∃ S3 ⊆ Star, 4 ≤ (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card
  · obtain ⟨S3, hS3_sub, hS3_ge4⟩ := hC3
    obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card)
    have hS3_card : S3.card = 3 := (mem_filter.mp ht0).2 ▸ hhit_card3 t0 (mem_filter.mp ht0).1
    exact (h1 L hsize hlin hcov hb3 hMcore v0 hv0 hT67 ⟨S3, hS3_sub, hS3_card, hS3_ge4⟩).elim
  · push Not at hC3
    have hnoC3 : ∀ S3 ⊆ Star, (T.filter fun t => Star.filter (fun s => (t ∩ s).Nonempty) = S3).card ≤ 3 := fun S3 hS3 => by
      have := hC3 S3 hS3; omega
    by_cases hC2 : ∃ s ∈ Star, ∀ t ∈ T, (t ∩ s).Nonempty
    · exact (h3 L hsize hlin hcov hb3 hMcore v0 hv0 hT67 hC2 hnoC3).elim
    · push Not at hC2
      have hnoC2 : ∀ s ∈ Star, ∃ t ∈ T, Disjoint t s := fun s hs => by
        obtain ⟨t, htT, hem⟩ := hC2 s hs
        exact ⟨t, htT, disjoint_iff_inter_eq_empty.mpr hem⟩
      rcases hT67 with hT6 | hT7
      · exact (h4 L hsize hlin hcov hb3 hMcore v0 hv0 (Or.inl hT6) hnoC2 hnoC3).elim
      · by_cases hP5 : (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 5
        · exact (h2 L hsize hlin hcov hb3 hMcore v0 hv0 hT7 hnoC2 hnoC3 hP5).elim
        · have hP6 : 6 ≤ (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2).card := by omega
          exact (h4 L hsize hlin hcov hb3 hMcore v0 hv0 (Or.inr ⟨hT7, hP6⟩) hnoC2 hnoC3).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
