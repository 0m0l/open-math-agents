import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Proof `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2` (`STS(9)`-type subsystem)

We are given a `9`-point set `U`, a subsystem `R ⊆ T = L_3.erase b₁` with `10 ≤ |R| ≤ 12`
and `∀ t ∈ R, t ⊆ U`, and a proper `4`-coloring `cR : ↑R → Fin 4` of class sizes `[3, 3, 3, |R| - 9]`.
Let `Q = univ \ U` (`|Q| = 4`) and `E_ext = L_3 \ R` (`1 ≤ |E_ext| ≤ 3`).

- If `b₁ = Q`: `b₁` is disjoint from all of `R`, so we place `b₁` in color `0` with the first
  parallel class of `R`, giving a proper `k`-coloring with `k = 4 + |T \ R| ≤ 6`, no `L_2`-edges
  inside `Q`, and `U` strictly non-tight (`d_2(v) ≤ 6 < 13 - k`). Match `Q \ s_i` into `U \ s_i`
  in each extra triple color.
- If `b₁ ≠ Q`: we use `k = 4 + |E_ext| ∈ {5, 6, 7}` colors, absorb all `L_2`-edges inside `Q`
  using the three perfect matchings of `K_4` on `Q` in colors `0, 1, 2`, and run constant-bound
  staircase matching (`avail ≥ |A_c|`) in round `3` (color `3` of `R`) followed by each round
  `b ∈ E_ext`, leaving every `v ∈ U` strictly non-tight (`rem ≤ 12 - k`) and every `v ∈ Q` at
  most tight (`rem ≤ 13 - k`) with zero remaining `L_2`-edges inside `Q`.
-/

namespace E19H2H3STS9

open Finset
open scoped Classical

private lemma deg_eq_12_n4_one (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := fun a ha b hb hne =>
    Finset.disjoint_left.mpr fun x hxa hxb => by
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x; simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun ⟨_, _, hne, _⟩ => hne, fun hne => by
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm; exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc; exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := Finset.disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1; have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    exact ⟨fun ⟨hbL, hvb⟩ => by
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩,
      fun h => by rcases h with ⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩ <;> exact ⟨hbL, hvb⟩⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + (if v ∈ b₁ then 1 else 0) := by
    by_cases hvb₁ : v ∈ b₁
    · rw [if_pos hvb₁]
      have hb₁B3 : b₁ ∈ B3 := mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hvb₁⟩
      rw [← add_sum_erase B3 (fun b => (b.erase v).card) hb₁B3, card_erase_of_mem hvb₁, hb₁4]
      have hrest : ∑ b ∈ B3.erase b₁, (b.erase v).card = 2 * (B3.erase b₁).card := by
        calc _ = ∑ _b ∈ B3.erase b₁, 2 := sum_congr rfl fun b hb => by
              have hne := (mem_erase.mp hb).1
              have hb3m := mem_erase.mp hb |>.2
              have hge := (mem_filter.mp (mem_filter.mp hb3m).1).2
              have hle := hb3 b (mem_filter.mp (mem_filter.mp hb3m).1).1 hne
              rw [card_erase_of_mem (mem_filter.mp hb3m).2]; omega
          _ = 2 * (B3.erase b₁).card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hrest, card_erase_of_mem hb₁B3]
      have hpos : 1 ≤ B3.card := card_pos.mpr ⟨b₁, hb₁B3⟩
      omega
    · rw [if_neg hvb₁]
      calc _ = ∑ _b ∈ B3, 2 := sum_congr rfl fun b hb => by
            have hne : b ≠ b₁ := fun h => hvb₁ (h ▸ (mem_filter.mp hb).2)
            have hge := (mem_filter.mp (mem_filter.mp hb).1).2
            have hle := hb3 b (mem_filter.mp (mem_filter.mp hb).1).1 hne
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
        _ = 2 * B3.card := by rw [sum_const, smul_eq_mul, mul_comm]
  change B2.card + 2 * B3.card + (if v ∈ b₁ then 1 else 0) = 12; omega

/-- Constant-bound staircase matching: if every vertex in `A` has degree `≥ A.card` in `E`,
then `E` contains a matching covering all of `A`. -/
private lemma const_matching (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (A : Finset (Fin 13)) (hdeg : ∀ v ∈ A, A.card ≤ (E.filter fun e => v ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ v ∈ A, ∃ e ∈ M, v ∈ e := by
  have hstair : ∀ (r : ℕ) (f : Fin r → Fin 13), Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧ ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
    intro r; induction r with
    | zero => intro _ _ _; exact ⟨∅, empty_subset _, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
    | succ r ih =>
      intro f hfinj hdi
      let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
      have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M0, hM0E, hM0m, hM0c⟩ := ih f' hf'inj fun i => hdi ⟨i.1, by omega⟩
      let A' : Finset (Fin 13) := univ.image f'
      have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
      let M' : Finset (Finset (Fin 13)) := M0.filter fun e => (e ∩ A').Nonempty
      have hM'E : M' ⊆ E := (filter_subset _ _).trans hM0E
      have hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
        hM0m e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
      have hM'c : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hu; obtain ⟨e, he, hfe⟩ := hM0c i
        exact ⟨e, mem_filter.mpr ⟨he, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
      let v : Fin 13 := f ⟨r, by omega⟩
      have hvnotA' : v ∉ A' := fun hv => by
        obtain ⟨i, _, hi⟩ := mem_image.mp hv
        have := Fin.mk.inj (hfinj hi); omega
      by_cases hvc : ∃ e ∈ M', v ∈ e
      · refine ⟨M', hM'E, hM'm, fun i => ?_⟩
        by_cases hi : i.1 < r
        · exact hM'c (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
        · have heq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          rw [heq]; exact hvc
      · push Not at hvc
        let badPart (e : Finset (Fin 13)) : Finset (Fin 13) := if e ⊆ A' then e else e \ A'
        let BAD : Finset (Fin 13) := M'.biUnion badPart
        have hbad_le : BAD.card ≤ r := by
          have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
          have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := sum_congr rfl fun e he => by
            have he2 := hE2 e (hM'E he)
            have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
            have hsp := card_inter_add_card_sdiff e A'
            dsimp only [badPart]; split_ifs with hsub
            · rw [inter_eq_left.mpr hsub]
            · have hlt : (e ∩ A').card < 2 := by
                by_contra hge
                have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
                exact hsub (heq ▸ inter_subset_right)
              omega
          have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
            (hM'm e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
          have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
            rw [← card_biUnion hpw]
            exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans (le_of_eq hA'card)
          omega
        let Ev := E.filter fun e => v ∈ e
        let Nv : Finset (Fin 13) := Ev.biUnion fun e => e.erase v
        have hNv_card : Nv.card = Ev.card := by
          have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
            Finset.disjoint_left.mpr fun w hw1 hw2 => by
              have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
              have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
                (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
                (by rw [card_pair hvw, hE2 e₁ (mem_filter.mp h1).1])).symm
              have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
                (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
                (by rw [card_pair hvw, hE2 e₂ (mem_filter.mp h2).1])).symm
              exact hne (h1eq.trans h2eq.symm)
          rw [card_biUnion hpw]
          calc ∑ e ∈ Ev, (e.erase v).card = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
            _ = Ev.card := by simp
        have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdi ⟨r, by omega⟩
        obtain ⟨w, hwNv, hwnotBAD⟩ : ∃ w ∈ Nv, w ∉ BAD := by
          by_contra hall; push Not at hall; have := card_le_card (show Nv ⊆ BAD from hall); omega
        obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
        have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
          (insert_subset (mem_filter.mp hevw_Ev).2 (singleton_subset_iff.mpr (mem_erase.mp hw_er).2))
          (by rw [card_pair (mem_erase.mp hw_er).1.symm, hE2 evw (mem_filter.mp hevw_Ev).1])).symm
        have hvw_E : ({v, w} : Finset (Fin 13)) ∈ E := hevw_eq ▸ (mem_filter.mp hevw_Ev).1
        by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
        · obtain ⟨e0, he0M', hwe0⟩ := hwM'
          have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
            hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
          have hwA' : w ∈ A' := by
            by_contra hna; exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
              dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hna⟩⟩)
          let M : Finset (Finset (Fin 13)) := insert ({v, w} : Finset (Fin 13)) (M'.erase e0)
          have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Finset (Fin 13)) e := fun e he =>
            Finset.disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hvc e (mem_of_mem_erase he) hxe
              · exact Finset.disjoint_left.mp (hM'm e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
          refine ⟨M, insert_subset hvw_E ((erase_subset _ _).trans hM'E), fun e₁ h1 e₂ h2 hne => ?_, fun i => ?_⟩
          · simp only [M, mem_insert] at h1 h2
            rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
            · exact absurd rfl hne
            · exact hdisj_new e₂ h2'
            · exact (hdisj_new e₁ h1').symm
            · exact hM'm e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
          · by_cases hi : i.1 < r
            · set u := f' ⟨i.1, hi⟩
              have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
              by_cases huw : u = w
              · exact ⟨{v, w}, mem_insert_self _ _, show f i ∈ ({v, w} : Finset (Fin 13)) from by
                  change u ∈ ({v, w} : Finset (Fin 13)); rw [huw]; exact mem_insert_of_mem (mem_singleton_self w)⟩
              · obtain ⟨e, heM', hue⟩ := hM'c u huA'
                have hene : e ≠ e0 := fun h => by
                  rw [h] at hue
                  have hsub : ({w, u} : Finset (Fin 13)) ⊆ e0 := insert_subset hwe0 (singleton_subset_iff.mpr hue)
                  have he0eq : e0 = {w, u} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm huw), hE2 e0 (hM'E he0M')])).symm
                  exact hnot_sub (he0eq ▸ insert_subset hwA' (singleton_subset_iff.mpr huA'))
                exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene, heM'⟩), hue⟩
            · have heq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
              exact ⟨{v, w}, mem_insert_self _ _, heq ▸ mem_insert_self v {w}⟩
        · push Not at hwM'
          let M : Finset (Finset (Fin 13)) := insert ({v, w} : Finset (Fin 13)) M'
          have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Finset (Fin 13)) e := fun e he =>
            Finset.disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvc e he hxe; exact hwM' e he hxe
          refine ⟨M, insert_subset hvw_E hM'E, fun e₁ h1 e₂ h2 hne => ?_, fun i => ?_⟩
          · simp only [M, mem_insert] at h1 h2
            rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
            · exact absurd rfl hne
            · exact hdisj_new e₂ h2'
            · exact (hdisj_new e₁ h1').symm
            · exact hM'm e₁ h1' e₂ h2' hne
          · by_cases hi : i.1 < r
            · obtain ⟨e, heM', hfe⟩ := hM'c (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
              exact ⟨e, mem_insert_of_mem heM', hfe⟩
            · have heq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
              exact ⟨{v, w}, mem_insert_self _ _, heq ▸ mem_insert_self v {w}⟩
  let eA : ↑A ≃ Fin A.card := Finset.equivFinOfCardEq rfl
  let f : Fin A.card → Fin 13 := fun i => (eA.symm i).1
  have hfinj : Function.Injective f := fun i j hij => eA.symm.injective (Subtype.ext hij)
  obtain ⟨M, hME, hMm, hMc⟩ := hstair A.card f hfinj fun i => by
    have h1 := hdeg (f i) (eA.symm i).2; have h2 := i.2; omega
  exact ⟨M, hME, hMm, fun v hv => by
    obtain ⟨e, heM, hfe⟩ := hMc (eA ⟨v, hv⟩)
    dsimp only [f] at hfe; rw [Equiv.symm_apply_apply] at hfe; exact ⟨e, heM, hfe⟩⟩

/-- Helper: close `hMcore` whenever every tight vertex lies in `Q` and no remaining `L2`-edge lies inside `Q`. -/
private lemma close_of_Q_indep (L : Finset (Finset (Fin 13)))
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
    (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (N : Fin k → Finset (Finset (Fin 13)))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hNm : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNd : ∀ A e, e ∈ N (c3 A) → Disjoint A.1 e)
    (Q : Finset (Fin 13))
    (hQ_le : ∀ v ∈ Q, k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13)
    (hU_lt : ∀ v, v ∉ Q → k + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card < 13)
    (hnoQ : ∀ e ∈ (L.filter fun e => e.card = 2) \ Finset.univ.biUnion N, ¬ e ⊆ Q) :
    False := by
  obtain ⟨M, hML, _, _, hMno⟩ := hMcore
  have hMle : ∀ v, ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  refine hMno ⟨k, c3, N, hc3, hNm, hNd, fun v => ?_, fun B hB hBne => ?_⟩
  · have := hMle v
    by_cases hvQ : v ∈ Q
    · have := hQ_le v hvQ; omega
    · have := hU_lt v hvQ; omega
  · obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    suffices hemp : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) = ∅ by
      rw [hemp, card_empty]; omega
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have heM := (mem_filter.mp he).1
    have heB := (mem_filter.mp he).2.2
    have hBQ : B ⊆ Q := fun v hv => by
      by_contra hnv
      have h13 := (mem_filter.mp (hB hv)).2
      have := hMle v; have := hU_lt v hnv; omega
    exact hnoQ e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl heM) (heB.trans hBQ)

/-- Three edge-disjoint matchings `M0, M1, M2` covering all pairs inside a `4`-element set `Q`. -/
private lemma k4_matchings (Q : Finset (Fin 13)) (hQ4 : Q.card = 4) :
    ∃ M : Fin 3 → Finset (Finset (Fin 13)),
      (∀ i, ∀ e ∈ M i, e.card = 2 ∧ e ⊆ Q) ∧
      (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ e : Finset (Fin 13), e.card = 2 → e ⊆ Q → e ∈ (Finset.univ : Finset (Fin 3)).biUnion M) := by
  let eq4 : ↑Q ≃ Fin 4 := Finset.equivFinOfCardEq hQ4
  let q : Fin 4 → Fin 13 := fun i => (eq4.symm i).1
  have hq_inj : Function.Injective q := fun i j h => eq4.symm.injective (Subtype.ext h)
  have hq_mem : ∀ i, q i ∈ Q := fun i => (eq4.symm i).2
  have hq_ne : ∀ i j : Fin 4, i ≠ j → q i ≠ q j := fun i j hij h => hij (hq_inj h)
  let M : Fin 3 → Finset (Finset (Fin 13)) := fun i =>
    match i.1 with
    | 0 => {{q 0, q 1}, {q 2, q 3}}
    | 1 => {{q 0, q 2}, {q 1, q 3}}
    | _ => {{q 0, q 3}, {q 1, q 2}}
  have hdp : ∀ a b c d : Fin 4, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      Disjoint ({q a, q b} : Finset (Fin 13)) {q c, q d} := fun a b c d h1 h2 h3 h4 =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      simp only [mem_insert, mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hq_ne a c h1 h
      · exact hq_ne a d h2 h
      · exact hq_ne b c h3 h
      · exact hq_ne b d h4 h
  have hne_pair : ∀ a b c d : Fin 4, ({a, b} : Finset (Fin 4)) ≠ {c, d} →
      ({q a, q b} : Finset (Fin 13)) ≠ {q c, q d} := fun a b c d hne heq => hne (by
    ext i; simp only [mem_insert, mem_singleton]
    have hm : q i ∈ ({q a, q b} : Finset (Fin 13)) ↔ q i ∈ ({q c, q d} : Finset (Fin 13)) := by rw [heq]
    simp only [mem_insert, mem_singleton, hq_inj.eq_iff] at hm; exact hm)
  refine ⟨M, fun i e he => ?_, fun i e₁ h1 e₂ h2 hne => ?_, fun i j hij => ?_, fun e he2 heQ => ?_⟩
  · fin_cases i <;> simp only [M, mem_insert, mem_singleton] at he <;>
      rcases he with rfl | rfl <;>
      exact ⟨card_pair (hq_ne _ _ (by decide)), insert_subset (hq_mem _) (singleton_subset_iff.mpr (hq_mem _))⟩
  · fin_cases i <;> simp only [M, mem_insert, mem_singleton] at h1 h2 <;>
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first | exact absurd rfl hne | exact hdp _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (
      simp only [M, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        exact hne_pair _ _ _ _ (by decide) h)
  · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2
    let i := eq4 ⟨x, heQ (mem_insert_self x {y})⟩
    let j := eq4 ⟨y, heQ (mem_insert_of_mem (mem_singleton_self y))⟩
    have hx : x = q i := by dsimp only [q, i]; rw [Equiv.symm_apply_apply]
    have hy : y = q j := by dsimp only [q, j]; rw [Equiv.symm_apply_apply]
    have hij : i ≠ j := fun h => hxy (hx.trans ((congrArg q h).trans hy.symm))
    rw [hx, hy]
    revert hij; generalize i = i'; generalize j = j'; intro hij
    fin_cases i' <;> fin_cases j'
    · exact absurd rfl hij
    · exact mem_biUnion.mpr ⟨0, mem_univ 0, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨1, mem_univ 1, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨2, mem_univ 2, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨0, mem_univ 0, by rw [pair_comm]; exact mem_insert_self _ _⟩
    · exact absurd rfl hij
    · exact mem_biUnion.mpr ⟨2, mem_univ 2, mem_insert_of_mem (mem_singleton_self _)⟩
    · exact mem_biUnion.mpr ⟨1, mem_univ 1, mem_insert_of_mem (mem_singleton_self _)⟩
    · exact mem_biUnion.mpr ⟨1, mem_univ 1, by rw [pair_comm]; exact mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨2, mem_univ 2, by rw [pair_comm]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    · exact absurd rfl hij
    · exact mem_biUnion.mpr ⟨0, mem_univ 0, mem_insert_of_mem (mem_singleton_self _)⟩
    · exact mem_biUnion.mpr ⟨2, mem_univ 2, by rw [pair_comm]; exact mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨1, mem_univ 1, by rw [pair_comm]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    · exact mem_biUnion.mpr ⟨0, mem_univ 0, by rw [pair_comm]; exact mem_insert_of_mem (mem_singleton_self _)⟩
    · exact absurd rfl hij

set_option maxHeartbeats 1200000 in
theorem h2_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi _ _ _ b₁ hb₁L hb₁4 hb3 _ hd4 hSTS
  obtain ⟨U, R, cR, hU9, hRT, hR10, hRU, hcR_prop, hcR_card⟩ := hSTS
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hRL3 : R ⊆ L3 := hRT.trans (erase_subset b₁ L3)
  have hb₁notR : b₁ ∉ R := fun h => (mem_erase.mp (hRT h)).1 rfl
  have hRc3 : ∀ t ∈ R, t.card = 3 := fun t ht => by
    have hne := (mem_erase.mp (hRT ht)).1
    have htL := (mem_filter.mp (mem_erase.mp (hRT ht)).2).1
    have hge := (mem_filter.mp (mem_erase.mp (hRT ht)).2).2
    have hle := hb3 t htL hne; omega
  have hRle12 : R.card ≤ 12 := by
    have := card_le_card hRT; rw [card_erase_of_mem hb₁L3] at this; omega
  let L2 := L.filter fun e => e.card = 2
  let Q : Finset (Fin 13) := Finset.univ \ U
  have hQ4 : Q.card = 4 := by rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU9]
  -- Helper: color c ∈ {0, 1, 2} covers ALL 9 points of U!
  have hcov_cls : ∀ c : Fin 4, c.1 < 3 → ∀ v ∈ U, ∃ A : ↑R, cR A = c ∧ v ∈ A.1 := fun c hc v hv => by
    let Fc : Finset ↑R := Finset.univ.filter fun A => cR A = c
    have hFc3 : Fc.card = 3 := by rw [hcR_card c, if_pos hc]
    have hpw : (Fc : Set ↑R).PairwiseDisjoint (fun A => A.1) := fun A hA B hB hne =>
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun hi =>
        hcR_prop A B hne hi ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm))
    have hsub : Fc.biUnion (fun A => A.1) ⊆ U := biUnion_subset.mpr fun A _ => hRU A.1 A.2
    have hcard : (Fc.biUnion (fun A => A.1)).card = 9 := by
      rw [card_biUnion hpw, sum_congr rfl fun A _ => hRc3 A.1 A.2, sum_const, smul_eq_mul, hFc3]
    have heq := eq_of_subset_of_card_le hsub (by rw [hU9, hcard])
    obtain ⟨A, hAFc, hvA⟩ := mem_biUnion.mp (heq.symm ▸ hv)
    exact ⟨A, (mem_filter.mp hAFc).2, hvA⟩
  -- Hence every v ∈ U has d_R(v) ≥ 3, and every v ∈ S3 (= color 3 union) has d_R(v) = 4!
  let S3 : Finset (Fin 13) := (Finset.univ.filter fun A : ↑R => cR A = 3).biUnion fun A => A.1
  have hS3_sub : S3 ⊆ U := biUnion_subset.mpr fun A _ => hRU A.1 A.2
  have hS3_card : S3.card = 3 * (R.card - 9) := by
    let F3 : Finset ↑R := Finset.univ.filter fun A => cR A = 3
    have hpw : (F3 : Set ↑R).PairwiseDisjoint (fun A => A.1) := fun A hA B hB hne =>
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun hi =>
        hcR_prop A B hne hi ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm))
    rw [card_biUnion hpw, sum_congr rfl fun A _ => hRc3 A.1 A.2, sum_const, smul_eq_mul, mul_comm, hcR_card 3, if_neg (by decide)]
  have hdR_ge3 : ∀ v ∈ U, 3 ≤ (R.filter fun t => v ∈ t).card := fun v hv => by
    let pick : Fin 3 → Finset (Fin 13) := fun c => (hcov_cls ⟨c.1, by omega⟩ c.2 v hv).choose.1
    have hinj : Function.Injective pick := fun c1 c2 heq => by
      have h1 := (hcov_cls ⟨c1.1, by omega⟩ c1.2 v hv).choose_spec.1
      have h2 := (hcov_cls ⟨c2.1, by omega⟩ c2.2 v hv).choose_spec.1
      have hsub : (hcov_cls ⟨c1.1, by omega⟩ c1.2 v hv).choose = (hcov_cls ⟨c2.1, by omega⟩ c2.2 v hv).choose := Subtype.ext heq
      rw [hsub] at h1; exact Fin.ext (by have := congrArg Fin.val (h1.symm.trans h2); simpa using this)
    have hsub : (Finset.univ : Finset (Fin 3)).image pick ⊆ R.filter fun t => v ∈ t := fun t ht => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(hcov_cls ⟨c.1, by omega⟩ c.2 v hv).choose.2, (hcov_cls ⟨c.1, by omega⟩ c.2 v hv).choose_spec.2⟩
    calc 3 = ((Finset.univ : Finset (Fin 3)).image pick).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card hsub
  have hdR_S3 : ∀ v ∈ S3, (R.filter fun t => v ∈ t).card = 4 := fun v hv => by
    obtain ⟨A3, hA3f, hvA3⟩ := mem_biUnion.mp hv
    have hvU : v ∈ U := hS3_sub hv
    let pick : Fin 4 → Finset (Fin 13) := fun c =>
      if hc : c.1 < 3 then (hcov_cls c hc v hvU).choose.1 else A3.1
    have hcol_pick : ∀ c : Fin 4, ∃ A : ↑R, A.1 = pick c ∧ cR A = c ∧ v ∈ A.1 := fun c => by
      dsimp only [pick]; split_ifs with hc
      · exact ⟨(hcov_cls c hc v hvU).choose, rfl, (hcov_cls c hc v hvU).choose_spec⟩
      · exact ⟨A3, rfl, (mem_filter.mp hA3f).2.trans (Fin.ext (by omega)), hvA3⟩
    have hinj : Function.Injective pick := fun c1 c2 heq => by
      obtain ⟨A1, hA1, hc1, _⟩ := hcol_pick c1; obtain ⟨A2, hA2, hc2, _⟩ := hcol_pick c2
      have : A1 = A2 := Subtype.ext (hA1.trans (heq.trans hA2.symm))
      rw [this] at hc1; exact hc1.symm.trans hc2
    have hsub : (Finset.univ : Finset (Fin 4)).image pick ⊆ R.filter fun t => v ∈ t := fun t ht => by
      obtain ⟨c, _, rfl⟩ := mem_image.mp ht
      obtain ⟨A, hA, _, hvA⟩ := hcol_pick c
      exact hA ▸ mem_filter.mpr ⟨A.2, hvA⟩
    have hge4 : 4 ≤ (R.filter fun t => v ∈ t).card := by
      calc 4 = ((Finset.univ : Finset (Fin 4)).image pick).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card hsub
    have hle4 : (R.filter fun t => v ∈ t).card ≤ 4 := (card_le_card (filter_subset_filter _ hRL3)).trans (hd4 v)
    omega
  -- Helper: any v ∈ U has d_3(v) ≥ 3, hence d_2(v) ≤ 6 (and ≤ 4 if d_3(v) = 4)!
  have hd2_U : ∀ v ∈ U, (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * (L3.filter fun b => v ∈ b).card + (if v ∈ b₁ then 1 else 0) = 12 := fun v _ =>
    deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
  have hd3_U_ge3 : ∀ v ∈ U, 3 ≤ (L3.filter fun b => v ∈ b).card := fun v hv =>
    (hdR_ge3 v hv).trans (card_le_card (filter_subset_filter _ hRL3))
  -- Helper: NO block b ∈ L3 \ R can intersect S3 (every v ∈ S3 already has d_R(v) = 4 = Δ)!
  have hEext_disj_S3 : ∀ b ∈ L3 \ R, Disjoint b S3 := fun b hb =>
    Finset.disjoint_left.mpr fun v hvb hvS3 => by
      have h4 := hdR_S3 v hvS3
      have hnot : b ∉ R.filter fun t => v ∈ t := fun h => (mem_sdiff.mp hb).2 (mem_filter.mp h).1
      have hsub : insert b (R.filter fun t => v ∈ t) ⊆ L3.filter fun t => v ∈ t :=
        insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hvb⟩) (filter_subset_filter _ hRL3)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hnot, h4] at hle
      have := hd4 v; omega
  -- Helper: EVERY block b ∈ L3 \ R has |b ∩ U| ≤ 3 (each x ∈ b ∩ U has ≥ 6 neighbors in U covered by R)!
  have hEext_inter_U_le3 : ∀ b ∈ L3 \ R, (b ∩ U).card ≤ 3 := fun b hb => by
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (b ∩ U).card)
    have hxb := (mem_inter.mp hx).1; have hxU := (mem_inter.mp hx).2
    let Bx := R.filter fun t => x ∈ t
    have hpw : (Bx : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase x) := fun t1 h1 t2 h2 hne =>
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩)))).trans
          (hlin t1 (mem_filter.mp (hRL3 (mem_filter.mp h1).1)).1 t2 (mem_filter.mp (hRL3 (mem_filter.mp h2).1)).1 hne)
        rw [card_pair (mem_erase.mp hz1).1.symm] at hle; omega
    let Nx := Bx.biUnion fun t => t.erase x
    have hNx_sub : Nx ⊆ U.erase x := biUnion_subset.mpr fun t ht => erase_subset_erase x (hRU t (mem_filter.mp ht).1)
    have hNx_ge6 : 6 ≤ Nx.card := by
      rw [card_biUnion hpw, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hRc3 t (mem_filter.mp ht).1],
          sum_const, smul_eq_mul]
      have : 3 ≤ Bx.card := hdR_ge3 x hxU; omega
    have hdisj_Nb : Disjoint Nx ((b ∩ U).erase x) := Finset.disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨t, htBx, hyt⟩ := mem_biUnion.mp h1
      have hbt : b ≠ t := fun h => (mem_sdiff.mp hb).2 (h ▸ (mem_filter.mp htBx).1)
      have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hxb, (mem_filter.mp htBx).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp h2).2).1, (mem_erase.mp hyt).2⟩)))).trans
        (hlin b (mem_filter.mp (mem_sdiff.mp hb).1).1 t (mem_filter.mp (hRL3 (mem_filter.mp htBx).1)).1 hbt)
      rw [card_pair (mem_erase.mp hyt).1.symm] at hle; omega
    have hunion_sub : Nx ∪ ((b ∩ U).erase x) ⊆ U.erase x := union_subset hNx_sub (erase_subset_erase x inter_subset_right)
    have hle := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj_Nb, card_erase_of_mem hx, card_erase_of_mem hxU, hU9] at hle; omega
  -- Helper: any pair {x, y} with x ∈ Q and y ∈ U is in L2 iff no block of L3 \ R contains both x and y!
  have hpair_QU_L2 : ∀ x ∈ Q, ∀ y ∈ U, (∀ b ∈ L3 \ R, ¬ (x ∈ b ∧ y ∈ b)) → ({x, y} : Finset (Fin 13)) ∈ L2 := fun x hx y hy hno => by
    have hxy : x ≠ y := fun h => (mem_sdiff.mp hx).2 (h ▸ hy)
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    by_cases he3 : 3 ≤ e.card
    · have heL3 : e ∈ L3 := mem_filter.mpr ⟨heL, he3⟩
      have henR : e ∉ R := fun h => (mem_sdiff.mp hx).2 (hRU e h hxe)
      exact absurd ⟨hxe, hye⟩ (hno e (mem_sdiff.mpr ⟨heL3, henR⟩))
    · have he2 : e.card = 2 := by have := hsize e heL; omega
      have heq : ({x, y} : Finset (Fin 13)) = e := eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hye)) (by rw [card_pair hxy, he2])
      exact mem_filter.mpr ⟨heq ▸ heL, card_pair hxy⟩
  -- Split into Case 1: b₁ = Q, and Case 2: b₁ ≠ Q!
  by_cases hbQ : b₁ = Q
  · -- Case 1: b₁ = Q! Put b₁ in color 0 with C0, R in colors 0..3, and T \ R in colors 4..3+|T\R|!
    let Text := (L3.erase b₁) \ R
    have hText_le2 : Text.card ≤ 2 := by
      have hsub : R ⊆ L3.erase b₁ := hRT
      rw [card_sdiff_of_subset hsub, card_erase_of_mem hb₁L3]; omega
    let k : ℕ := 4 + Text.card
    have hk_le6 : k ≤ 6 := by omega
    let eT : ↑Text ≃ Fin Text.card := Finset.equivFinOfCardEq rfl
    let c3 : ↑L3 → Fin k := fun A =>
      if hA : A.1 ∈ R then ⟨(cR ⟨A.1, hA⟩).1, by omega⟩
      else if hAb : A.1 = b₁ then ⟨0, by omega⟩
      else ⟨4 + (eT ⟨A.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hAb, A.2⟩, hA⟩⟩).1, by
        have := (eT ⟨A.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hAb, A.2⟩, hA⟩⟩).2; omega⟩
    have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter heq => by
      dsimp only [c3] at heq
      have hval := congrArg Fin.val heq
      by_cases hAR : A.1 ∈ R <;> by_cases hBR : B.1 ∈ R
      · simp only [dif_pos hAR, dif_pos hBR] at hval
        exact hcR_prop ⟨A.1, hAR⟩ ⟨B.1, hBR⟩ (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑R → _) h))) hinter (Fin.ext hval)
      · simp only [dif_pos hAR, dif_neg hBR] at hval
        by_cases hBb : B.1 = b₁
        · obtain ⟨v, hv⟩ := hinter
          exact (mem_sdiff.mp (hbQ ▸ (hBb ▸ (mem_inter.mp hv).2))).2 (hRU A.1 hAR (mem_inter.mp hv).1)
        · simp only [dif_neg hBb] at hval; have := (cR ⟨A.1, hAR⟩).2; omega
      · simp only [dif_neg hAR, dif_pos hBR] at hval
        by_cases hAb : A.1 = b₁
        · obtain ⟨v, hv⟩ := hinter
          exact (mem_sdiff.mp (hbQ ▸ (hAb ▸ (mem_inter.mp hv).1))).2 (hRU B.1 hBR (mem_inter.mp hv).2)
        · simp only [dif_neg hAb] at hval; have := (cR ⟨B.1, hBR⟩).2; omega
      · simp only [dif_neg hAR, dif_neg hBR] at hval
        by_cases hAb : A.1 = b₁ <;> by_cases hBb : B.1 = b₁
        · exact hAB (Subtype.ext (hAb.trans hBb.symm))
        · simp only [dif_pos hAb, dif_neg hBb] at hval; omega
        · simp only [dif_neg hAb, dif_pos hBb] at hval; omega
        · simp only [dif_neg hAb, dif_neg hBb] at hval
          have h1 : eT ⟨A.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hAb, A.2⟩, hAR⟩⟩ =
              eT ⟨B.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hBb, B.2⟩, hBR⟩⟩ := Fin.ext (by omega)
          exact hAB (Subtype.ext (congrArg (Subtype.val : ↑Text → _) (eT.injective h1)))
    -- Build N: N 0..3 = ∅; for each extra triple s_i ∈ Text (color 4 + i), match Q \ s_i into U \ s_i (avoiding previous round)!
    -- Actually even simpler: for each i : Fin Text.card, match Q \ (biUnion Text) (those needing Text.card edges!) into U \ s_i!
    -- Wait: if Text.card = 0 -> N = ∅! If Text.card = 1 -> match Q \ s0 into U \ s0! If Text.card = 2 -> match Q \ (s0 ∪ s1) in BOTH colors 4, 5!
    -- Wait: EVERY v ∈ Q has d_2(v) = 12 - 2 d_3(v) - 1 = 9 - 2 * #{s ∈ Text | v ∈ s}!
    -- We want k + rem v ≤ 13, i.e., rem v ≤ 9 - Text.card!
    -- If v ∈ s for ANY s ∈ Text: d_2(v) ≤ 7 ≤ 9 - Text.card (since Text.card ≤ 2) -> needs 0 edges!
    -- If v ∉ s for ALL s ∈ Text: d_2(v) = 9 -> needs Text.card edges, and v is FREE in ALL Text.card colors 4..3+Text.card,
    -- AND v is connected by an L2-edge to ALL 9 points of U!
    let Qfree := Q.filter fun v => ∀ s ∈ Text, v ∉ s
    have hQfree_le4 : Qfree.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ4)
    have hQfree_L2 : ∀ v ∈ Qfree, ∀ u ∈ U, ({v, u} : Finset (Fin 13)) ∈ L2 := fun v hv u hu =>
      hpair_QU_L2 v (mem_filter.mp hv).1 u hu fun b hb ⟨hvb, hub⟩ => by
        by_cases hbb : b = b₁
        · exact (mem_sdiff.mp (hbQ ▸ (hbb ▸ hub))).2 hu
        · exact (mem_filter.mp hv).2 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbb, (mem_sdiff.mp hb).1⟩, (mem_sdiff.mp hb).2⟩) hvb
    -- Build matchings M : Fin Text.card → Finset (Finset (Fin 13)) sequentially by induction on r ≤ Text.card!
    have hexM : ∀ r (hr : r ≤ Text.card), ∃ M : Fin r → Finset (Finset (Fin 13)),
        (∀ i : Fin r, M i ⊆ L2) ∧
        (∀ i : Fin r, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin r, ∀ e ∈ M i, Disjoint (eT.symm ⟨i.1, by have := i.2; omega⟩).1 e) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ i : Fin r, ∀ v ∈ Qfree, ∃ e ∈ M i, v ∈ e) := by
      intro r hr; induction r with
      | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ r ih =>
        obtain ⟨Mprev, hMp_sub, hMp_m, hMp_d, hMp_pd, hMp_cov⟩ := ih (by omega)
        let s : Finset (Fin 13) := (eT.symm ⟨r, hr⟩).1
        have hsT : s ∈ Text := (eT.symm ⟨r, hr⟩).2
        have hs3 : s.card = 3 := by
          have hne := (mem_erase.mp (mem_sdiff.mp hsT).1).1
          have hsL := (mem_filter.mp (mem_erase.mp (mem_sdiff.mp hsT).1).2).1
          have hge := (mem_filter.mp (mem_erase.mp (mem_sdiff.mp hsT).1).2).2
          have hle := hb3 s hsL hne; omega
        let Used : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Fin r)).biUnion Mprev
        let Eavail : Finset (Finset (Fin 13)) := (L2 \ Used).filter fun e => Disjoint s e
        -- Every v ∈ Qfree has ≥ 9 - 3 - r ≥ 5 ≥ 4 ≥ Qfree.card edges in Eavail!
        have hdegE : ∀ v ∈ Qfree, Qfree.card ≤ (Eavail.filter fun e => v ∈ e).card := fun v hv => by
          have hvQ := (mem_filter.mp hv).1
          have hUs_ge6 : 6 ≤ (U \ s).card := by
            have h1 := card_sdiff_add_card_inter U s
            have h2 : (U ∩ s).card ≤ 3 := (card_le_card inter_subset_right).trans (le_of_eq hs3)
            omega
          let EvU := (U \ s).image fun u => ({v, u} : Finset (Fin 13))
          have hinjU : Set.InjOn (fun u => ({v, u} : Finset (Fin 13))) ↑(U \ s) := fun u1 h1 u2 h2 heq => by
            dsimp only at heq
            have h1v : u1 ≠ v := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_sdiff.mp (mem_coe.mp h1)).1)
            have hm : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self u1)
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl h1v; rfl
          have hEvU_ge6 : 6 ≤ EvU.card := by dsimp only [EvU]; rw [card_image_of_injOn hinjU]; exact hUs_ge6
          have hUsed_v : (EvU ∩ Used).card ≤ r := by
            have hsub : EvU ∩ Used ⊆ (Finset.univ : Finset (Fin r)).biUnion fun i => (Mprev i).filter fun e => v ∈ e := fun e he => by
              obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_inter.mp he).1
              obtain ⟨i, _, hei⟩ := mem_biUnion.mp (mem_inter.mp he).2
              exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hei, mem_insert_self v {u}⟩⟩
            calc (EvU ∩ Used).card ≤ ((Finset.univ : Finset (Fin r)).biUnion fun i => (Mprev i).filter fun e => v ∈ e).card := card_le_card hsub
              _ ≤ ∑ i : Fin r, ((Mprev i).filter fun e => v ∈ e).card := card_biUnion_le
              _ ≤ ∑ _i : Fin r, 1 := sum_le_sum fun i _ => by
                    by_contra hgt; push Not at hgt
                    obtain ⟨e1, h1, e2, h2, h12⟩ := one_lt_card.mp hgt
                    exact Finset.disjoint_left.mp (hMp_m i e1 (mem_filter.mp h1).1 e2 (mem_filter.mp h2).1 h12)
                      (mem_filter.mp h1).2 (mem_filter.mp h2).2
              _ = r := by simp
          have hsubE : EvU \ Used ⊆ Eavail.filter fun e => v ∈ e := fun e he => by
            obtain ⟨u, hu, rfl⟩ := mem_image.mp (mem_sdiff.mp he).1
            have hvu : v ≠ u := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_sdiff.mp hu).1)
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hQfree_L2 v hv u (mem_sdiff.mp hu).1, (mem_sdiff.mp he).2⟩,
              Finset.disjoint_left.mpr fun z hzs hze => ?_⟩, mem_insert_self v {u}⟩
            simp only [mem_insert, mem_singleton] at hze
            rcases hze with rfl | rfl; exact (mem_filter.mp hv).2 s hsT hzs; exact (mem_sdiff.mp hu).2 hzs
          have hsp := card_sdiff_add_card_inter EvU Used
          have hle := card_le_card hsubE
          omega
        obtain ⟨Mr, hMrE, hMrm, hMrc⟩ := const_matching Eavail (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2) Qfree hdegE
        let Mnew : Fin (r + 1) → Finset (Finset (Fin 13)) := fun i =>
          if hi : i.1 < r then Mprev ⟨i.1, hi⟩ else Mr
        refine ⟨Mnew, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
        · dsimp only [Mnew]; split_ifs with hi; exact hMp_sub _; exact hMrE.trans ((filter_subset _ _).trans sdiff_subset)
        · dsimp only [Mnew]; split_ifs with hi; exact hMp_m _; exact hMrm
        · dsimp only [Mnew]; split_ifs with hi
          · exact hMp_d ⟨i.1, hi⟩
          · have hir : i.1 = r := by have := i.2; omega
            intro e he
            have hds : Disjoint s e := (mem_filter.mp (hMrE he)).2
            have heq_idx : (⟨i.1, by have := i.2; omega⟩ : Fin Text.card) = ⟨r, hr⟩ := Fin.ext hir
            rw [heq_idx]; exact hds
        · dsimp only [Mnew]
          by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
          · rw [dif_pos hi, dif_pos hj]; exact hMp_pd ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · rw [dif_pos hi, dif_neg hj]; exact Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp (hMrE h2)).1).2 (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩)
          · rw [dif_neg hi, dif_pos hj]; exact (Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp (hMrE h2)).1).2 (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h1⟩)).symm
          · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij
        · dsimp only [Mnew]; split_ifs with hi; exact hMp_cov _; exact hMrc
    obtain ⟨Mext, hMext_sub, hMext_m, hMext_d, hMext_pd, hMext_cov⟩ := hexM Text.card le_rfl
    let N : Fin k → Finset (Finset (Fin 13)) := fun c =>
      if hc : 4 ≤ c.1 then Mext ⟨c.1 - 4, by omega⟩ else ∅
    refine close_of_Q_indep L hMcore k c3 N hc3_prop
      (fun c => by dsimp only [N]; split_ifs with hc; exact hMext_m _; exact fun _ h => absurd h (notMem_empty _))
      (fun A e he => by
        dsimp only [N] at he; split_ifs at he with hc
        · dsimp only [c3] at hc he; split_ifs at hc he with hAR hAb
          · dsimp only at hc; have := (cR ⟨A.1, hAR⟩).2; omega
          · dsimp only at hc; omega
          · let idx := eT ⟨A.1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hAb, A.2⟩, hAR⟩⟩
            have hidx : (⟨4 + idx.1 - 4, by have := idx.2; omega⟩ : Fin Text.card) = idx := Fin.ext (by dsimp only; omega)
            have he' : e ∈ Mext idx := hidx ▸ he
            have hd := hMext_d idx e he'
            dsimp only [idx] at hd; rw [Equiv.symm_apply_apply] at hd; exact hd
        · exact absurd he (notMem_empty _))
      Q (fun v hvQ => ?_) (fun v hvU => ?_) (fun e he hsubQ => ?_)
    · -- v ∈ Q = b₁: d_2(v) + 2 d_3(v) + 1 = 12
      have h12 := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      rw [if_pos (hbQ.symm ▸ hvQ)] at h12
      by_cases hvf : v ∈ Qfree
      · -- v has Text.card distinct absorbed edges in Finset.univ.biUnion N!
        have hpick : ∀ i : Fin Text.card, ∃ e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N, e ∈ Mext i := fun i => by
          obtain ⟨e, heM, hve⟩ := hMext_cov i v hvf
          exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hMext_sub i heM)).1, (mem_filter.mp (hMext_sub i heM)).2, hve⟩,
            mem_biUnion.mpr ⟨⟨4 + i.1, by omega⟩, mem_univ _, by
              dsimp only [N]; rw [dif_pos (by omega)]
              have : (⟨4 + i.1 - 4, by omega⟩ : Fin Text.card) = i := Fin.ext (by dsimp only; omega)
              rw [this]; exact heM⟩⟩, heM⟩
        let g : Fin Text.card → Finset (Fin 13) := fun i => (hpick i).choose
        have hginj : Function.Injective g := fun i j heq => by
          dsimp only [g] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hMext_pd i j hne) (hpick i).choose_spec.2
            (heq ▸ (hpick j).choose_spec.2)
        have hge : Text.card ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
          calc Text.card = ((Finset.univ : Finset (Fin Text.card)).image g).card := by rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
            _ ≤ _ := card_le_card (image_subset_iff.mpr fun i _ => (hpick i).choose_spec.1)
        have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
        have hd1 : 1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hbQ.symm ▸ hvQ⟩⟩
        omega
      · -- v ∈ s for some s ∈ Text -> d_3(v) ≥ 2 -> d_2(v) ≤ 7 -> k + rem ≤ 6 + 7 = 13!
        have hex_s : ∃ s ∈ Text, v ∈ s := by by_contra h; push Not at h; exact hvf (mem_filter.mpr ⟨hvQ, h⟩)
        obtain ⟨s, hsT, hvs⟩ := hex_s
        have hsb₁ : s ≠ b₁ := (mem_erase.mp (mem_sdiff.mp hsT).1).1
        have hsub2 : ({b₁, s} : Finset (Finset (Fin 13))) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b :=
          insert_subset (mem_filter.mpr ⟨hb₁L3, hbQ.symm ▸ hvQ⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp hsT).1).2, hvs⟩))
        have hd2 : 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by rw [← card_pair hsb₁.symm]; exact card_le_card hsub2
        have hsd : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
            (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
        omega
    · -- v ∉ Q -> v ∈ U -> d_3(v) ≥ 3 -> d_2(v) ≤ 6 -> k + rem ≤ 6 + 6 = 12 < 13!
      have hvU' : v ∈ U := by by_contra h; exact hvU (mem_sdiff.mpr ⟨mem_univ v, h⟩)
      have h12 := hd2_U v hvU'; have h3 := hd3_U_ge3 v hvU'
      have hsd : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
      omega
    · -- No L2-edge inside Q = b₁ (linearity with b₁)!
      have heL := (mem_filter.mp (mem_sdiff.mp he).1).1
      have he2 := (mem_filter.mp (mem_sdiff.mp he).1).2
      have hne : e ≠ b₁ := fun h => by rw [h, hb₁4] at he2; omega
      have hle := (card_le_card (subset_inter Subset.rfl (hbQ ▸ hsubQ))).trans (hlin e heL b₁ hb₁L hne)
      omega
  · -- Case 2: b₁ ≠ Q! Every block in Eext = L3 \ R gets its own color 4..3+|Eext|, k = 4 + |Eext| ∈ {5, 6, 7}!
    let Eext := L3 \ R
    have hb₁Eext : b₁ ∈ Eext := mem_sdiff.mpr ⟨hb₁L3, hb₁notR⟩
    have hEext_pos : 1 ≤ Eext.card := card_pos.mpr ⟨b₁, hb₁Eext⟩
    have hEext_le3 : Eext.card ≤ 3 := by rw [card_sdiff_of_subset hRL3]; omega
    let k : ℕ := 4 + Eext.card
    have hk_bounds : 5 ≤ k ∧ k ≤ 7 := by omega
    have hb₁_inter_U_pos : 1 ≤ (b₁ ∩ U).card := by
      by_contra h0; push Not at h0
      have hsubQ : b₁ ⊆ Q := fun v hvb => mem_sdiff.mpr ⟨mem_univ v, fun hvU => by
        have : 0 < (b₁ ∩ U).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvb, hvU⟩⟩; omega⟩
      exact hbQ (eq_of_subset_of_card_le hsubQ (by rw [hb₁4, hQ4]))
    let eE : ↑Eext ≃ Fin Eext.card := Finset.equivFinOfCardEq rfl
    let c3 : ↑L3 → Fin k := fun A =>
      if hA : A.1 ∈ R then ⟨(cR ⟨A.1, hA⟩).1, by omega⟩
      else ⟨4 + (eE ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).1, by
        have := (eE ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).2; omega⟩
    have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hinter heq => by
      dsimp only [c3] at heq; have hval := congrArg Fin.val heq
      by_cases hAR : A.1 ∈ R <;> by_cases hBR : B.1 ∈ R
      · simp only [dif_pos hAR, dif_pos hBR] at hval
        exact hcR_prop ⟨A.1, hAR⟩ ⟨B.1, hBR⟩ (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑R → _) h))) hinter (Fin.ext hval)
      · simp only [dif_pos hAR, dif_neg hBR] at hval; have := (cR ⟨A.1, hAR⟩).2; omega
      · simp only [dif_neg hAR, dif_pos hBR] at hval; have := (cR ⟨B.1, hBR⟩).2; omega
      · simp only [dif_neg hAR, dif_neg hBR] at hval
        have h1 : eE ⟨A.1, mem_sdiff.mpr ⟨A.2, hAR⟩⟩ = eE ⟨B.1, mem_sdiff.mpr ⟨B.2, hBR⟩⟩ := Fin.ext (by omega)
        exact hAB (Subtype.ext (congrArg (Subtype.val : ↑Eext → _) (eE.injective h1)))
    -- Absorb ALL L2-edges inside Q using k4_matchings in colors 0, 1, 2!
    obtain ⟨MQ, hMQ_sub, hMQ_m, hMQ_pd, hMQ_cov⟩ := k4_matchings Q hQ4
    let M012 : Fin 3 → Finset (Finset (Fin 13)) := fun i => (MQ i).filter fun e => e ∈ L2
    let Used012 : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Fin 3)).biUnion M012
    let G2' : Finset (Finset (Fin 13)) := L2 \ Used012
    have hG2'_noQ : ∀ e ∈ G2', ¬ e ⊆ Q := fun e he hsubQ => by
      have heL2 := (mem_sdiff.mp he).1
      obtain ⟨i, _, hei⟩ := mem_biUnion.mp (hMQ_cov e (mem_filter.mp heL2).2 hsubQ)
      exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hei, heL2⟩⟩)
    -- Every edge in G2' incident to v ∈ Q has its other endpoint in U!
    have hG2'_Q_deg : ∀ v ∈ Q, (G2'.filter fun e => v ∈ e).card =
        (U.filter fun u => ∀ b ∈ Eext, ¬ (v ∈ b ∧ u ∈ b)).card := fun v hvQ => by
      let Ugood := U.filter fun u => ∀ b ∈ Eext, ¬ (v ∈ b ∧ u ∈ b)
      have hbij : Ugood.image (fun u => ({v, u} : Finset (Fin 13))) = G2'.filter fun e => v ∈ e := by
        ext e; simp only [mem_image, Ugood, mem_filter, G2', mem_sdiff]
        constructor
        · rintro ⟨u, ⟨huU, hno⟩, rfl⟩
          refine ⟨⟨hpair_QU_L2 v hvQ u huU hno, fun h => ?_⟩, mem_insert_self v {u}⟩
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
          have hsubQ := (hMQ_sub i _ (mem_filter.mp hi).1).2
          exact (mem_sdiff.mp (hsubQ (mem_insert_of_mem (mem_singleton_self u)))).2 huU
        · rintro ⟨⟨heL2, hnU⟩, hve⟩
          have he2 := (mem_filter.mp heL2).2
          obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega : 0 < (e.erase v).card)
          have huv : u ≠ v := (mem_erase.mp hu).1; have hue : u ∈ e := (mem_erase.mp hu).2
          have heq : ({v, u} : Finset (Fin 13)) = e := eq_of_subset_of_card_le
            (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair huv.symm, he2])
          have huU : u ∈ U := by
            by_contra hnu
            exact hG2'_noQ e (mem_sdiff.mpr ⟨heL2, hnU⟩) (heq ▸ insert_subset hvQ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ u, hnu⟩)))
          refine ⟨u, ⟨huU, fun b hb ⟨hvb, hub⟩ => ?_⟩, heq⟩
          have hne : e ≠ b := fun h => by
            have h3 := (mem_filter.mp (mem_sdiff.mp hb).1).2; rw [← h, he2] at h3; omega
          have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hve, hvb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hue, hub⟩)))).trans
            (hlin e (mem_filter.mp heL2).1 b (mem_filter.mp (mem_sdiff.mp hb).1).1 hne)
          rw [card_pair huv.symm] at hle; omega
      have hinj : Set.InjOn (fun u => ({v, u} : Finset (Fin 13))) (Ugood : Set (Fin 13)) := fun u1 h1 u2 h2 heq => by
        dsimp only at heq
        have h1v : u1 ≠ v := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_filter.mp (mem_coe.mp h1)).1)
        have hm : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self u1)
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl h1v; rfl
      rw [← hbij, card_image_of_injOn hinj]
    -- Exact formula for (G2'.filter (v ∈ ·)).card when v ∈ Q: = 9 - ∑_{b ∈ Eext, v ∈ b} (b ∩ U).card!
    have hG2'_Q_sum : ∀ v ∈ Q, (G2'.filter fun e => v ∈ e).card +
        ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card = 9 := fun v hvQ => by
      rw [hG2'_Q_deg v hvQ]
      let Bv := Eext.filter fun b => v ∈ b
      have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b ∩ U) := fun b1 h1 b2 h2 hne =>
        Finset.disjoint_left.mpr fun u hu1 hu2 => by
          have hvu : v ≠ u := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_inter.mp hu1).2)
          have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp h1)).2, (mem_filter.mp (mem_coe.mp h2)).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩)))).trans
            (hlin b1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h1)).1).1).1
              b2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h2)).1).1).1 hne)
          rw [card_pair hvu] at hle; omega
      have hsub : Bv.biUnion (fun b => b ∩ U) ⊆ U := biUnion_subset.mpr fun _ _ => inter_subset_right
      have hcomp : U.filter (fun u => ∀ b ∈ Eext, ¬ (v ∈ b ∧ u ∈ b)) = U \ Bv.biUnion (fun b => b ∩ U) := by
        ext u; simp only [mem_filter, mem_sdiff, mem_biUnion, Bv, mem_inter]
        constructor
        · rintro ⟨huU, hno⟩; exact ⟨huU, fun ⟨b, ⟨hbE, hvb⟩, hub, _⟩ => hno b hbE ⟨hvb, hub⟩⟩
        · rintro ⟨huU, hno⟩; exact ⟨huU, fun b hbE ⟨hvb, hub⟩ => hno ⟨b, ⟨hbE, hvb⟩, hub, huU⟩⟩
      rw [hcomp, card_sdiff_of_subset hsub, card_biUnion hpw, hU9]
      have hle9 : ∑ b ∈ Bv, (b ∩ U).card ≤ 9 := by rw [← card_biUnion hpw, ← hU9]; exact card_le_card hsub
      change 9 - ∑ b ∈ Bv, (b ∩ U).card + ∑ b ∈ Bv, (b ∩ U).card = 9; omega
    -- Step A (Round 3, color S3): A3 = U_need ∪ Q_need_3!
    let Uneed : Finset (Fin 13) := U.filter fun v => 12 - k < (G2'.filter fun e => v ∈ e).card
    let Qneed3 : Finset (Fin 13) := Q.filter fun v =>
      ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card < (Eext.filter fun b => v ∈ b).card
    let A3 : Finset (Fin 13) := Uneed ∪ Qneed3
    have hUneed_prop : ∀ v ∈ Uneed, k = 7 ∧ (L3.filter fun b => v ∈ b).card = 3 ∧ v ∉ b₁ ∧
        (∀ b ∈ Eext, v ∉ b) ∧ v ∉ S3 ∧ (G2'.filter fun e => v ∈ e).card = 6 := fun v hv => by
      have hvU := (mem_filter.mp hv).1
      have hgt := (mem_filter.mp hv).2
      have h12 := hd2_U v hvU
      have h3 := hd3_U_ge3 v hvU
      have hleG : (G2'.filter fun e => v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
        have hsub : G2'.filter (fun e => v ∈ e) ⊆ L.filter fun e => e.card = 2 ∧ v ∈ e := fun e he =>
          mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1,
            (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2, (mem_filter.mp he).2⟩
        exact card_le_card hsub
      have hk7 : k = 7 := by omega
      have hd3_3 : (L3.filter fun b => v ∈ b).card = 3 := by omega
      have hnb₁ : v ∉ b₁ := fun h => by rw [if_pos h] at h12; omega
      have hnE : ∀ b ∈ Eext, v ∉ b := fun b hb hvb => by
        have hnot : b ∉ R.filter fun t => v ∈ t := fun h => (mem_sdiff.mp hb).2 (mem_filter.mp h).1
        have hsub : insert b (R.filter fun t => v ∈ t) ⊆ L3.filter fun t => v ∈ t :=
          insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, hvb⟩) (filter_subset_filter _ hRL3)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle
        have := hdR_ge3 v hvU; omega
      have hnS3 : v ∉ S3 := fun h => by
        have h4 := hdR_S3 v h
        have hle := card_le_card (filter_subset_filter (fun t => v ∈ t) hRL3); omega
      exact ⟨hk7, hd3_3, hnb₁, hnE, hnS3, by omega⟩
    -- Every v ∈ Uneed has ALL 6 of its G2'-edges disjoint from S3!
    have hUneed_av6 : ∀ v ∈ Uneed, 6 ≤ ((G2'.filter fun e => Disjoint S3 e).filter fun e => v ∈ e).card := fun v hv => by
      have hp := hUneed_prop v hv
      have heq : (G2'.filter fun e => Disjoint S3 e).filter (fun e => v ∈ e) = G2'.filter fun e => v ∈ e := by
        ext e; simp only [mem_filter]
        refine ⟨fun ⟨⟨heG, _⟩, hve⟩ => ⟨heG, hve⟩, fun ⟨heG, hve⟩ => ⟨⟨heG, Finset.disjoint_left.mpr fun w hwS3 hwe => ?_⟩, hve⟩⟩
        have hvw : v ≠ w := fun h => hp.2.2.2.2.1 (h ▸ hwS3)
        -- w ∈ S3 has d_R(w) = 4, so {v, w} ⊆ U is already covered by R, contradicting e ∈ L2!
        have hw4 := hdR_S3 w hwS3
        let Bw := R.filter fun t => w ∈ t
        have hpw : (Bw : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase w) := fun t1 h1 t2 h2 hne =>
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩)))).trans
              (hlin t1 (mem_filter.mp (hRL3 (mem_filter.mp h1).1)).1 t2 (mem_filter.mp (hRL3 (mem_filter.mp h2).1)).1 hne)
            rw [card_pair (mem_erase.mp hz1).1.symm] at hle; omega
        have hcovW : Bw.biUnion (fun t => t.erase w) = U.erase w := eq_of_subset_of_card_le
          (biUnion_subset.mpr fun t ht => erase_subset_erase w (hRU t (mem_filter.mp ht).1))
          (by rw [card_biUnion hpw, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hRc3 t (mem_filter.mp ht).1],
                  sum_const, smul_eq_mul, hw4, card_erase_of_mem (hS3_sub hwS3), hU9])
        obtain ⟨t, htBw, hvt⟩ := mem_biUnion.mp (hcovW.symm ▸ mem_erase.mpr ⟨hvw, (mem_filter.mp hv).1⟩)
        have he2 := (mem_filter.mp (mem_sdiff.mp heG).1).2
        have hne : e ≠ t := fun h => by have := hRc3 t (mem_filter.mp htBw).1; rw [← h, he2] at this; omega
        have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hve, (mem_erase.mp hvt).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, (mem_filter.mp htBw).2⟩)))).trans
          (hlin e (mem_filter.mp (mem_sdiff.mp heG).1).1 t (mem_filter.mp (hRL3 (mem_filter.mp htBw).1)).1 hne)
        rw [card_pair hvw] at hle; omega
      rw [heq, hp.2.2.2.2.2]
    -- Every v ∈ Qneed3 lies in a UNIQUE triple s* ∈ Eext with s* ⊆ Q!
    have hQneed3_av : ∀ v ∈ Qneed3, A3.card ≤ ((G2'.filter fun e => Disjoint S3 e).filter fun e => v ∈ e).card ∧
        (∀ u ∈ Uneed, A3.card ≤ 6) := by
      -- First prove the clean bound on |A3| and avail(v, 3) for every v ∈ Qneed3!
      intro v hv
      have hvQ := (mem_filter.mp hv).1
      have hlt := (mem_filter.mp hv).2
      -- There exists s* ∈ Eext with v ∈ s* and (s* ∩ U).card = 0 (so s* ⊆ Q, s* ≠ b₁, |s*| = 3)!
      have hex_s : ∃ s ∈ Eext, v ∈ s ∧ s ⊆ Q := by
        by_contra hno; push Not at hno
        have hge : (Eext.filter fun b => v ∈ b).card ≤ ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card := by
          calc (Eext.filter fun b => v ∈ b).card = ∑ _b ∈ Eext.filter (fun b => v ∈ b), 1 := by simp
            _ ≤ _ := sum_le_sum fun b hb => by
                  by_contra h0; push Not at h0
                  have hbQ' : b ⊆ Q := fun x hxb => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
                    have : 0 < (b ∩ U).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxb, hxU⟩⟩; omega⟩
                  exact hno b (mem_filter.mp hb).1 (mem_filter.mp hb).2 hbQ'
        omega
      obtain ⟨sstar, hsstarE, hvsstar, hsstarQ⟩ := hex_s
      have hsstar_neb₁ : sstar ≠ b₁ := fun h => by
        have := hb₁_inter_U_pos
        obtain ⟨u, hu⟩ := card_pos.mp this
        exact (mem_sdiff.mp (hsstarQ (h ▸ (mem_inter.mp hu).1))).2 (mem_inter.mp hu).2
      have hsstar3 : sstar.card = 3 := by
        have hL := (mem_filter.mp (mem_sdiff.mp hsstarE).1).1
        have hge := (mem_filter.mp (mem_sdiff.mp hsstarE).1).2
        have hle := hb3 sstar hL hsstar_neb₁; omega
      -- Any b ∈ Eext \ {sstar} has |b ∩ sstar| ≤ 1 and |b ∩ Q| ≤ 2, hence |b ∩ U| ≥ 1 (and |b₁ ∩ U| ≥ 2)!
      have hother_Q : ∀ b ∈ Eext, b ≠ sstar → (b ∩ Q).card ≤ 2 := fun b hb hne => by
        have h1 : (b ∩ sstar).card ≤ 1 := hlin b (mem_filter.mp (mem_sdiff.mp hb).1).1
          sstar (mem_filter.mp (mem_sdiff.mp hsstarE).1).1 hne
        have h2 : (b ∩ (Q \ sstar)).card ≤ 1 := (card_le_card inter_subset_right).trans (by
          rw [card_sdiff_of_subset hsstarQ, hQ4, hsstar3])
        have hsub : b ∩ Q ⊆ (b ∩ sstar) ∪ (b ∩ (Q \ sstar)) := fun x hx => by
          by_cases hxs : x ∈ sstar
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxs⟩)
          · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxs⟩⟩)
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have hb₁U_ge2 : 2 ≤ (b₁ ∩ U).card := by
        have hsp : (b₁ ∩ U).card + (b₁ ∩ Q).card = 4 := by
          have hd : Disjoint (b₁ ∩ U) (b₁ ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          rw [← card_union_of_disjoint hd]
          have heq : (b₁ ∩ U) ∪ (b₁ ∩ Q) = b₁ := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
          rw [heq, hb₁4]
        have := hother_Q b₁ hb₁Eext hsstar_neb₁.symm; omega
      -- Every x ∈ Qneed3 must be in sstar (since any b ≠ sstar has |b ∩ U| ≥ 1)!
      have hQneed3_sub : Qneed3 ⊆ sstar := fun x hx => by
        by_contra hns
        have hge : (Eext.filter fun b => x ∈ b).card ≤ ∑ b ∈ Eext.filter (fun b => x ∈ b), (b ∩ U).card := by
          calc (Eext.filter fun b => x ∈ b).card = ∑ _b ∈ Eext.filter (fun b => x ∈ b), 1 := by simp
            _ ≤ _ := sum_le_sum fun b hb => by
                  have hne : b ≠ sstar := fun h => hns (h ▸ (mem_filter.mp hb).2)
                  have hbQ2 := hother_Q b (mem_filter.mp hb).1 hne
                  have hsp : (b ∩ U).card + (b ∩ Q).card = b.card := by
                    have hd : Disjoint (b ∩ U) (b ∩ Q) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                    rw [← card_union_of_disjoint hd]
                    have heq : (b ∩ U) ∪ (b ∩ Q) = b := by ext z; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
                    rw [heq]
                  have h3 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb).1).1).2; omega
        have := (mem_filter.mp hx).2; omega
      have hQneed3_le3 : Qneed3.card ≤ 3 := (card_le_card hQneed3_sub).trans (le_of_eq hsstar3)
      -- Also NO x ∈ Qneed3 can lie in b₁ (since |b₁ ∩ U| ≥ 2 and every other b ≠ sstar has |b ∩ U| ≥ 1)!
      have hQneed3_notb₁ : ∀ x ∈ Qneed3, x ∉ b₁ := fun x hx hxb₁ => by
        have hge : (Eext.filter fun b => x ∈ b).card ≤ ∑ b ∈ Eext.filter (fun b => x ∈ b), (b ∩ U).card := by
          let Bx := Eext.filter fun b => x ∈ b
          have hb₁Bx : b₁ ∈ Bx := mem_filter.mpr ⟨hb₁Eext, hxb₁⟩
          rw [← add_sum_erase Bx (fun b => (b ∩ U).card) hb₁Bx]
          have hrest : (Bx.erase b₁).card - 1 ≤ ∑ b ∈ Bx.erase b₁, (b ∩ U).card := by
            by_cases hsBx : sstar ∈ Bx.erase b₁
            · rw [← add_sum_erase (Bx.erase b₁) _ hsBx]
              have hrest2 : ((Bx.erase b₁).erase sstar).card ≤ ∑ b ∈ (Bx.erase b₁).erase sstar, (b ∩ U).card := by
                calc ((Bx.erase b₁).erase sstar).card = ∑ _b ∈ (Bx.erase b₁).erase sstar, 1 := by simp
                  _ ≤ _ := sum_le_sum fun b hb => by
                        have hne := (mem_erase.mp hb).1
                        have hbE := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hb))).1
                        have hbQ2 := hother_Q b hbE hne
                        have hsp : (b ∩ U).card + (b ∩ Q).card = b.card := by
                          have hd : Disjoint (b ∩ U) (b ∩ Q) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                          rw [← card_union_of_disjoint hd]
                          have heq : (b ∩ U) ∪ (b ∩ Q) = b := by ext z; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
                          rw [heq]
                        have h3 := (mem_filter.mp (mem_sdiff.mp hbE).1).2; omega
              rw [card_erase_of_mem hsBx] at hrest2; omega
            · calc (Bx.erase b₁).card - 1 ≤ (Bx.erase b₁).card := Nat.sub_le _ _
                _ = ∑ _b ∈ Bx.erase b₁, 1 := by simp
                _ ≤ _ := sum_le_sum fun b hb => by
                      have hne : b ≠ sstar := fun h => hsBx (h ▸ hb)
                      have hbE := (mem_filter.mp (mem_of_mem_erase hb)).1
                      have hbQ2 := hother_Q b hbE hne
                      have hsp : (b ∩ U).card + (b ∩ Q).card = b.card := by
                        have hd : Disjoint (b ∩ U) (b ∩ Q) := Finset.disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                        rw [← card_union_of_disjoint hd]
                        have heq : (b ∩ U) ∪ (b ∩ Q) = b := by ext z; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
                        rw [heq]
                      have h3 := (mem_filter.mp (mem_sdiff.mp hbE).1).2; omega
          rw [card_erase_of_mem hb₁Bx] at hrest
          have hposBx : 1 ≤ Bx.card := card_pos.mpr ⟨b₁, hb₁Bx⟩
          change Bx.card ≤ (b₁ ∩ U).card + ∑ b ∈ Bx.erase b₁, (b ∩ U).card; omega
        have := (mem_filter.mp hx).2; omega
      -- Compute avail(v, 3) = |U \ S3| - ∑_{b ∈ Eext, v ∈ b} (b ∩ U).card!
      have hav_v : ((G2'.filter fun e => Disjoint S3 e).filter fun e => v ∈ e).card +
          ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card = 9 - S3.card := by
        -- Every G2'-edge at v ∈ Q goes to U; it is disjoint from S3 iff its U-endpoint is in U \ S3!
        -- And no block b ∈ Eext intersects S3 (by hEext_disj_S3), so all (b ∩ U) lie inside U \ S3!
        let Bv := Eext.filter fun b => v ∈ b
        let Ugood := (U \ S3) \ Bv.biUnion (fun b => b ∩ U)
        have hbij : Ugood.image (fun u => ({v, u} : Finset (Fin 13))) = (G2'.filter fun e => Disjoint S3 e).filter fun e => v ∈ e := by
          ext e; simp only [mem_image, Ugood, mem_sdiff, mem_biUnion, Bv, mem_filter, mem_inter, G2']
          constructor
          · rintro ⟨u, ⟨⟨huU, huS3⟩, hno⟩, rfl⟩
            have hvS3 : v ∉ S3 := fun h => (mem_sdiff.mp hvQ).2 (hS3_sub h)
            refine ⟨⟨⟨hpair_QU_L2 v hvQ u huU (fun b hbE ⟨hvb, hub⟩ => hno ⟨b, ⟨hbE, hvb⟩, hub, huU⟩), fun hU0 => ?_⟩,
              Finset.disjoint_left.mpr fun z hzS3 hze => ?_⟩, mem_insert_self v {u}⟩
            · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU0
              exact (mem_sdiff.mp ((hMQ_sub i _ (mem_filter.mp hi).1).2 (mem_insert_of_mem (mem_singleton_self u)))).2 huU
            · simp only [mem_insert, mem_singleton] at hze
              rcases hze with rfl | rfl; exact hvS3 hzS3; exact huS3 hzS3
          · rintro ⟨⟨⟨heL2, hnU⟩, hdisjS3⟩, hve⟩
            have he2 := (mem_filter.mp heL2).2
            obtain ⟨u, hu⟩ := card_pos.mp (by rw [card_erase_of_mem hve, he2]; omega : 0 < (e.erase v).card)
            have huv : u ≠ v := (mem_erase.mp hu).1; have hue : u ∈ e := (mem_erase.mp hu).2
            have heq : ({v, u} : Finset (Fin 13)) = e := eq_of_subset_of_card_le
              (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair huv.symm, he2])
            have huU : u ∈ U := by
              by_contra hnu; exact hG2'_noQ e (mem_sdiff.mpr ⟨heL2, hnU⟩) (heq ▸ insert_subset hvQ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ u, hnu⟩)))
            have huS3 : u ∉ S3 := fun h => Finset.disjoint_left.mp hdisjS3 h hue
            refine ⟨u, ⟨⟨huU, huS3⟩, fun ⟨b, ⟨hbE, hvb⟩, hub, _⟩ => ?_⟩, heq⟩
            have hne : e ≠ b := fun h => by have := (mem_filter.mp (mem_sdiff.mp hbE).1).2; rw [← h, he2] at this; omega
            have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hve, hvb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hue, hub⟩)))).trans
              (hlin e (mem_filter.mp heL2).1 b (mem_filter.mp (mem_sdiff.mp hbE).1).1 hne)
            rw [card_pair huv.symm] at hle; omega
        have hinj : Set.InjOn (fun u => ({v, u} : Finset (Fin 13))) (Ugood : Set (Fin 13)) := fun u1 h1 u2 h2 heq => by
          dsimp only at heq
          have h1v : u1 ≠ v := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_sdiff.mp (mem_sdiff.mp (mem_coe.mp h1)).1).1)
          have hm : u1 ∈ ({v, u2} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self u1)
          simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact absurd rfl h1v; rfl
        have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b ∩ U) := fun b1 h1 b2 h2 hne =>
          Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have hvu : v ≠ u := fun h => (mem_sdiff.mp hvQ).2 (h ▸ (mem_inter.mp hu1).2)
            have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp h1)).2, (mem_filter.mp (mem_coe.mp h2)).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩)))).trans
              (hlin b1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h1)).1).1).1
                b2 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_coe.mp h2)).1).1).1 hne)
            rw [card_pair hvu] at hle; omega
        have hsubU : Bv.biUnion (fun b => b ∩ U) ⊆ U \ S3 := biUnion_subset.mpr fun b hb => fun u hu =>
          mem_sdiff.mpr ⟨(mem_inter.mp hu).2, fun hS => Finset.disjoint_left.mp (hEext_disj_S3 b (mem_filter.mp hb).1) (mem_inter.mp hu).1 hS⟩
        rw [← hbij, card_image_of_injOn hinj, card_sdiff_of_subset hsubU, card_sdiff_of_subset hS3_sub, hU9, card_biUnion hpw]
        have hle := card_le_card hsubU; rw [card_biUnion hpw, card_sdiff_of_subset hS3_sub, hU9] at hle
        change 9 - S3.card - ∑ b ∈ Bv, (b ∩ U).card + ∑ b ∈ Bv, (b ∩ U).card = 9 - S3.card; omega
      -- Now split on Uneed = ∅ vs Uneed.Nonempty (the latter forces k = 7, R.card = 10, S3.card = 3)!
      by_cases hUn : Uneed = ∅
      · have hA3eq : A3 = Qneed3 := by simp [A3, hUn]
        have hsum_le : ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card ≤ 1 := by
          have hcard_le : (Eext.filter fun b => v ∈ b).card ≤ 2 := by
            have hsub : Eext.filter (fun b => v ∈ b) ⊆ Eext.erase b₁ := fun b hb =>
              mem_erase.mpr ⟨fun h => hQneed3_notb₁ v hv (h ▸ (mem_filter.mp hb).2), (mem_filter.mp hb).1⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hb₁Eext] at hle; omega
          omega
        -- If R.card = 12, then Eext = {b₁}, contradicting hsstar_neb₁!
        -- If R.card = 11, then Eext = {b₁, sstar}, so Eext.filter (v ∈ ·) = {sstar} -> sum = 0, avail = 9 - 6 = 3 ≥ |Qneed3|!
        -- If R.card = 10, then S3.card = 3, avail ≥ 9 - 3 - 1 = 5 ≥ 3 ≥ |Qneed3|!
        have hRne12 : R.card ≠ 12 := fun h12 => by
          have hE1 : Eext.card ≤ 1 := by rw [card_sdiff_of_subset hRL3]; omega
          have hsub : ({b₁, sstar} : Finset (Finset (Fin 13))) ⊆ Eext := insert_subset hb₁Eext (singleton_subset_iff.mpr hsstarE)
          have := card_le_card hsub; rw [card_pair hsstar_neb₁.symm] at this; omega
        by_cases hR11 : R.card = 11
        · have hE2 : Eext.card = 2 := by
            have hsub : ({b₁, sstar} : Finset (Finset (Fin 13))) ⊆ Eext := insert_subset hb₁Eext (singleton_subset_iff.mpr hsstarE)
            have hge2 := card_le_card hsub; rw [card_pair hsstar_neb₁.symm] at hge2
            have hle2 : Eext.card ≤ 2 := by rw [card_sdiff_of_subset hRL3]; omega
            omega
          have hEeq : Eext = {b₁, sstar} := (eq_of_subset_of_card_le
            (insert_subset hb₁Eext (singleton_subset_iff.mpr hsstarE)) (by rw [card_pair hsstar_neb₁.symm, hE2])).symm
          have hBv_eq : Eext.filter (fun b => v ∈ b) = {sstar} := by
            ext b; simp only [hEeq, mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvb⟩ => h.resolve_left (fun h' => hQneed3_notb₁ v hv (h' ▸ hvb)), fun h => ⟨Or.inr h, h ▸ hvsstar⟩⟩
          have hsum0 : ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card = 0 := by
            rw [hBv_eq, sum_singleton]
            exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              (mem_sdiff.mp (hsstarQ (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2)
          rw [hS3_card, hR11] at hav_v; rw [hA3eq]
          exact ⟨by omega, fun u hu => by rw [hUn] at hu; exact absurd hu (notMem_empty _)⟩
        · have hR10' : R.card = 10 := by omega
          rw [hS3_card, hR10'] at hav_v; rw [hA3eq]
          exact ⟨by omega, fun u hu => by rw [hUn] at hu; exact absurd hu (notMem_empty _)⟩
      · -- Uneed.Nonempty -> k = 7, Eext.card = 3, R.card = 10, S3.card = 3!
        obtain ⟨u0, hu0⟩ := nonempty_iff_ne_empty.mpr hUn
        have hk7 : k = 7 := (hUneed_prop u0 hu0).1
        have hE3 : Eext.card = 3 := by omega
        have hR10' : R.card = 10 := by rw [card_sdiff_of_subset hRL3] at hE3; omega
        have hS3_3 : S3.card = 3 := by rw [hS3_card, hR10']
        -- Uneed ⊆ (U \ S3) \ (b₁ ∩ U), and b₁ ∩ U ⊆ U \ S3!
        have hb₁U_sub : b₁ ∩ U ⊆ U \ S3 := fun x hx =>
          mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hS => Finset.disjoint_left.mp (hEext_disj_S3 b₁ hb₁Eext) (mem_inter.mp hx).1 hS⟩
        have hUn_sub : Uneed ⊆ (U \ S3) \ (b₁ ∩ U) := fun u hu =>
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hu).1, (hUneed_prop u hu).2.2.2.2.1⟩,
            fun h => (hUneed_prop u hu).2.2.1 (mem_inter.mp h).1⟩
        have hUn_le : Uneed.card ≤ 6 - (b₁ ∩ U).card := by
          have := card_le_card hUn_sub
          rw [card_sdiff_of_subset hb₁U_sub, card_sdiff_of_subset hS3_sub, hU9, hS3_3] at this; exact this
        have hdisj_UQ : Disjoint Uneed Qneed3 := Finset.disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hA3_card : A3.card = Uneed.card + Qneed3.card := card_union_of_disjoint hdisj_UQ
        -- Extract the 3rd block s2 ∈ Eext \ {b₁, sstar}!
        obtain ⟨s2, hs2⟩ := card_pos.mp (by
          rw [card_sdiff_of_subset (insert_subset hb₁Eext (singleton_subset_iff.mpr hsstarE)),
              card_pair hsstar_neb₁.symm, hE3]; omega : 0 < (Eext \ {b₁, sstar}).card)
        have hs2E : s2 ∈ Eext := (mem_sdiff.mp hs2).1
        have hs2_neb₁ : s2 ≠ b₁ := fun h => (mem_sdiff.mp hs2).2 (h ▸ mem_insert_self _ _)
        have hs2_nes : s2 ≠ sstar := fun h => (mem_sdiff.mp hs2).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
        have hEeq : Eext = {b₁, sstar, s2} := (eq_of_subset_of_card_le
          (insert_subset hb₁Eext (insert_subset hsstarE (singleton_subset_iff.mpr hs2E)))
          (by rw [card_insert_of_notMem (by simp [hsstar_neb₁.symm, hs2_neb₁.symm]), card_pair hs2_nes.symm, hE3])).symm
        -- Bound A3.card ≤ 6 AND avail(v, 3) ≥ A3.card!
        -- First: if Qneed3.card = 3, then Qneed3 = sstar, so b₁ ∩ sstar = ∅ -> |b₁ ∩ Q| ≤ 1 -> |b₁ ∩ U| = 3 -> |Uneed| ≤ 3 -> |A3| ≤ 6!
        have hA3_le6 : A3.card ≤ 6 := by
          by_cases hQ3 : Qneed3.card = 3
          · have hQeq : Qneed3 = sstar := eq_of_subset_of_card_le hQneed3_sub (by rw [hsstar3, hQ3])
            have hb₁_disj_s : Disjoint b₁ sstar := Finset.disjoint_left.mpr fun x hxb hxs =>
              hQneed3_notb₁ x (hQeq.symm ▸ hxs) hxb
            have hb₁Q_le1 : (b₁ ∩ Q).card ≤ 1 := by
              have hsub : b₁ ∩ Q ⊆ Q \ sstar := fun x hx =>
                mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxs => Finset.disjoint_left.mp hb₁_disj_s (mem_inter.mp hx).1 hxs⟩
              exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hsstarQ, hQ4, hsstar3])
            have hsp : (b₁ ∩ U).card + (b₁ ∩ Q).card = 4 := by
              have hd : Disjoint (b₁ ∩ U) (b₁ ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              rw [← card_union_of_disjoint hd]
              have heq : (b₁ ∩ U) ∪ (b₁ ∩ Q) = b₁ := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
              rw [heq, hb₁4]
            omega
          · omega
        refine ⟨?_, fun _ _ => hA3_le6⟩
        -- Now check if v ∈ s2:
        by_cases hvs2 : v ∈ s2
        · -- v ∈ s2 and v ∉ b₁ -> Eext.filter (v ∈ ·) = {sstar, s2} -> sum = (s2 ∩ U).card < 2 -> (s2 ∩ U).card = 1!
          have hBv_eq : Eext.filter (fun b => v ∈ b) = {sstar, s2} := by
            ext b; simp only [hEeq, mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hvb⟩ => h.resolve_left (fun h' => hQneed3_notb₁ v hv (h' ▸ hvb)),
              fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), hvsstar⟩; exact ⟨Or.inr (Or.inr rfl), hvs2⟩⟩
          have hsstarU0 : (sstar ∩ U).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
            (mem_sdiff.mp (hsstarQ (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2)
          have hsum_eq : ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card = (s2 ∩ U).card := by
            rw [hBv_eq, sum_pair hs2_nes.symm, hsstarU0, zero_add]
          have hBv_card2 : (Eext.filter fun b => v ∈ b).card = 2 := by rw [hBv_eq, card_pair hs2_nes.symm]
          have hs2U_le1 : (s2 ∩ U).card ≤ 1 := by omega
          have hs2_card3 : s2.card = 3 := by
            have hL := (mem_filter.mp (mem_sdiff.mp hs2E).1).1
            have hge := (mem_filter.mp (mem_sdiff.mp hs2E).1).2
            have hle := hb3 s2 hL hs2_neb₁; omega
          have hs2Q_eq2 : (s2 ∩ Q).card = 2 := by
            have hsp : (s2 ∩ U).card + (s2 ∩ Q).card = 3 := by
              have hd : Disjoint (s2 ∩ U) (s2 ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              rw [← card_union_of_disjoint hd]
              have heq : (s2 ∩ U) ∪ (s2 ∩ Q) = s2 := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
              rw [heq, hs2_card3]
            have := hother_Q s2 hs2E hs2_nes; omega
          have hs2U_eq1 : (s2 ∩ U).card = 1 := by
            have hsp : (s2 ∩ U).card + (s2 ∩ Q).card = 3 := by
              have hd : Disjoint (s2 ∩ U) (s2 ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              rw [← card_union_of_disjoint hd]
              have heq : (s2 ∩ U) ∪ (s2 ∩ Q) = s2 := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
              rw [heq, hs2_card3]
            omega
          -- So avail(v, 3) = 9 - 3 - 1 = 5! Show A3.card ≤ 5!
          -- Since |s2 ∩ Q| = 2 and |s2 ∩ sstar| ≤ 1, s2 MUST contain the unique point q4 ∈ Q \ sstar!
          obtain ⟨q4, hq4⟩ := card_pos.mp (by rw [card_sdiff_of_subset hsstarQ, hQ4, hsstar3]; omega : 0 < (Q \ sstar).card)
          have hq4_eq : Q \ sstar = {q4} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq4)
            (by rw [card_singleton, card_sdiff_of_subset hsstarQ, hQ4, hsstar3])).symm
          have hq4s2 : q4 ∈ s2 := by
            by_contra hnq4
            have hsub : s2 ∩ Q ⊆ s2 ∩ sstar := fun x hx => by
              refine mem_inter.mpr ⟨(mem_inter.mp hx).1, ?_⟩
              by_contra hns; have : x ∈ Q \ sstar := mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hns⟩
              rw [hq4_eq, mem_singleton] at this; exact hnq4 (this ▸ (mem_inter.mp hx).1)
            have hle := (card_le_card hsub).trans (hlin s2 (mem_filter.mp (mem_sdiff.mp hs2E).1).1
              sstar (mem_filter.mp (mem_sdiff.mp hsstarE).1).1 hs2_nes)
            omega
          obtain ⟨u2, hu2⟩ := card_pos.mp (by omega : 0 < (s2 ∩ U).card)
          have hu2s2 : u2 ∈ s2 := (mem_inter.mp hu2).1; have hu2U : u2 ∈ U := (mem_inter.mp hu2).2
          have hu2_notUn : u2 ∉ Uneed := fun h => (hUneed_prop u2 h).2.2.2.1 s2 hs2E hu2s2
          have hu2_notS3 : u2 ∉ S3 := fun h => Finset.disjoint_left.mp (hEext_disj_S3 s2 hs2E) hu2s2 h
          by_cases hu2b₁ : u2 ∈ b₁
          · -- Then q4 ∉ b₁ (by linearity of s2 and b₁!), so b₁ ∩ Q ⊆ sstar -> |b₁ ∩ Q| ≤ 1 -> |b₁ ∩ U| = 3!
            -- AND if Qneed3.card = 3, then b₁ ∩ sstar = ∅ -> b₁ ∩ Q = ∅ -> |b₁ ∩ U| = 4, contradicting hEext_inter_U_le3!
            have hq4nb₁ : q4 ∉ b₁ := fun hq4b₁ => by
              have hq4u2 : q4 ≠ u2 := fun h => (mem_sdiff.mp (mem_sdiff.mp hq4).1).2 (h ▸ hu2U)
              have hle := (card_le_card (insert_subset (mem_inter.mpr ⟨hq4s2, hq4b₁⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu2s2, hu2b₁⟩)))).trans
                (hlin s2 (mem_filter.mp (mem_sdiff.mp hs2E).1).1 b₁ hb₁L hs2_neb₁)
              rw [card_pair hq4u2] at hle; omega
            have hb₁Q_sub : b₁ ∩ Q ⊆ b₁ ∩ sstar := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, by
              by_contra hns; have : x ∈ Q \ sstar := mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hns⟩
              rw [hq4_eq, mem_singleton] at this; exact hq4nb₁ (this ▸ (mem_inter.mp hx).1)⟩
            have hb₁Q_le1 : (b₁ ∩ Q).card ≤ 1 := (card_le_card hb₁Q_sub).trans
              (hlin b₁ hb₁L sstar (mem_filter.mp (mem_sdiff.mp hsstarE).1).1 hsstar_neb₁.symm)
            have hsp : (b₁ ∩ U).card + (b₁ ∩ Q).card = 4 := by
              have hd : Disjoint (b₁ ∩ U) (b₁ ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
              rw [← card_union_of_disjoint hd]
              have heq : (b₁ ∩ U) ∪ (b₁ ∩ Q) = b₁ := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
              rw [heq, hb₁4]
            have hb₁U_3 : (b₁ ∩ U).card = 3 := by have := hEext_inter_U_le3 b₁ hb₁Eext; omega
            have hb₁Q_1 : (b₁ ∩ Q).card = 1 := by omega
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (b₁ ∩ Q).card)
            have hws : w ∈ sstar := (mem_inter.mp (hb₁Q_sub hw)).2
            have hwnQ3 : w ∉ Qneed3 := fun h => hQneed3_notb₁ w h (mem_inter.mp hw).1
            have hQ3_le2 : Qneed3.card ≤ 2 := by
              have hsub : Qneed3 ⊆ sstar.erase w := fun x hx => mem_erase.mpr ⟨fun h => hwnQ3 (h ▸ hx), hQneed3_sub hx⟩
              have hle := card_le_card hsub; rw [card_erase_of_mem hws, hsstar3] at hle; exact hle
            omega
          · -- u2 ∈ (U \ S3) \ (b₁ ∩ U) and u2 ∉ Uneed -> |Uneed| ≤ 6 - |b₁ ∩ U| - 1!
            have hUn_sub2 : Uneed ⊆ ((U \ S3) \ (b₁ ∩ U)).erase u2 := fun u hu =>
              mem_erase.mpr ⟨fun h => hu2_notUn (h ▸ hu), hUn_sub hu⟩
            have hu2_in : u2 ∈ (U \ S3) \ (b₁ ∩ U) := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu2U, hu2_notS3⟩, fun h => hu2b₁ (mem_inter.mp h).1⟩
            have hUn_le2 : Uneed.card ≤ 5 - (b₁ ∩ U).card := by
              have hle := card_le_card hUn_sub2
              rw [card_erase_of_mem hu2_in, card_sdiff_of_subset hb₁U_sub, card_sdiff_of_subset hS3_sub, hU9, hS3_3] at hle; omega
            by_cases hQ3 : Qneed3.card = 3
            · have hQeq : Qneed3 = sstar := eq_of_subset_of_card_le hQneed3_sub (by rw [hsstar3, hQ3])
              have hb₁_disj_s : Disjoint b₁ sstar := Finset.disjoint_left.mpr fun x hxb hxs =>
                hQneed3_notb₁ x (hQeq.symm ▸ hxs) hxb
              have hb₁Q_le1 : (b₁ ∩ Q).card ≤ 1 := by
                have hsub : b₁ ∩ Q ⊆ Q \ sstar := fun x hx =>
                  mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun hxs => Finset.disjoint_left.mp hb₁_disj_s (mem_inter.mp hx).1 hxs⟩
                exact (card_le_card hsub).trans (by rw [card_sdiff_of_subset hsstarQ, hQ4, hsstar3])
              have hsp : (b₁ ∩ U).card + (b₁ ∩ Q).card = 4 := by
                have hd : Disjoint (b₁ ∩ U) (b₁ ∩ Q) := Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
                rw [← card_union_of_disjoint hd]
                have heq : (b₁ ∩ U) ∪ (b₁ ∩ Q) = b₁ := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
                rw [heq, hb₁4]
              omega
            · omega
        · -- v ∉ s2 and v ∉ b₁ -> Eext.filter (v ∈ ·) = {sstar} -> sum = 0 -> avail(v, 3) = 6 ≥ A3.card!
          have hBv_eq : Eext.filter (fun b => v ∈ b) = {sstar} := by
            ext b; simp only [hEeq, mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨h | h | h, hvb⟩
              · exact absurd (h ▸ hvb) (hQneed3_notb₁ v hv)
              · exact h
              · exact absurd (h ▸ hvb) hvs2
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hvsstar⟩
          have hsum0 : ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card = 0 := by
            rw [hBv_eq, sum_singleton]
            exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx =>
              (mem_sdiff.mp (hsstarQ (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2)
          omega
    -- Therefore EVERY v ∈ A3 has avail(v, 3) ≥ A3.card!
    have hdeg_A3 : ∀ v ∈ A3, A3.card ≤ ((G2'.filter fun e => Disjoint S3 e).filter fun e => v ∈ e).card := fun v hv => by
      rcases mem_union.mp hv with hvU | hvQ
      · by_cases hQn : Qneed3 = ∅
        · have hA3eq : A3 = Uneed := by simp [A3, hQn]
          have hUn_le6 : Uneed.card ≤ 6 := by
            have hk7 : k = 7 := (hUneed_prop v hvU).1
            have hE3 : Eext.card = 3 := by omega
            have hR10' : R.card = 10 := by rw [card_sdiff_of_subset hRL3] at hE3; omega
            have hsub : Uneed ⊆ U \ S3 := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, (hUneed_prop u hu).2.2.2.2.1⟩
            have hle := card_le_card hsub; rw [card_sdiff_of_subset hS3_sub, hU9, hS3_card, hR10'] at hle; exact hle
          rw [hA3eq]; exact hUn_le6.trans (hUneed_av6 v hvU)
        · obtain ⟨q0, hq0⟩ := nonempty_iff_ne_empty.mpr hQn
          exact ((hQneed3_av q0 hq0).2 v hvU).trans (hUneed_av6 v hvU)
      · exact (hQneed3_av v hvQ).1
    obtain ⟨M3, hM3sub, hM3m, hM3cov⟩ := const_matching (G2'.filter fun e => Disjoint S3 e)
      (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2) A3 hdeg_A3
    -- Step B (Rounds 4..3+|Eext|): sequentially match ALL v ∈ Q with remaining demand > 0 and v ∉ b_i!
    -- After round 3, every v ∈ Q has used_0(v) = (if v ∈ Qneed3 then 1 else 0), and remaining demand
    -- rem_0(v) = max(0, deg_{G2'}(v) - (13 - k) - used_0(v)) ≤ #{b ∈ Eext | v ∉ b}!
    let Used3 : Finset (Finset (Fin 13)) := Used012 ∪ M3
    have hdem_le_free : ∀ v ∈ Q, (G2'.filter fun e => v ∈ e).card - (13 - k) - (if v ∈ Qneed3 then 1 else 0) ≤
        (Eext.filter fun b => v ∉ b).card := fun v hvQ => by
      have h9 := hG2'_Q_sum v hvQ
      have hsp := card_filter_add_card_filter_not (s := Eext) (p := fun b => v ∈ b)
      by_cases hv3 : v ∈ Qneed3
      · rw [if_pos hv3]
        -- Since v ∈ Qneed3: sum < |Bv|, and sum ≥ |Bv| - 1 (at most one s* ⊆ Q in Eext!)
        -- Wait: prove |{b ∈ Eext | b ⊆ Q}| ≤ 1 directly!
        have hsum_ge : (Eext.filter fun b => v ∈ b).card - 1 ≤ ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card := by
          by_cases hex : ∃ s ∈ Eext.filter (fun b => v ∈ b), (s ∩ U).card = 0
          · obtain ⟨s, hs, hs0⟩ := hex
            rw [← add_sum_erase (Eext.filter fun b => v ∈ b) _ hs]
            have hrest : ((Eext.filter fun b => v ∈ b).erase s).card ≤
                ∑ b ∈ (Eext.filter fun b => v ∈ b).erase s, (b ∩ U).card := by
              calc _ = ∑ _b ∈ (Eext.filter fun b => v ∈ b).erase s, 1 := by simp
                _ ≤ _ := sum_le_sum fun b hb => by
                      have hne := (mem_erase.mp hb).1
                      have hbE := (mem_filter.mp (mem_of_mem_erase hb)).1
                      by_contra h0; push Not at h0
                      have hsQ : s ⊆ Q := fun x hxs => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
                        have : 0 < (s ∩ U).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxs, hxU⟩⟩; omega⟩
                      have hbQ' : b ⊆ Q := fun x hxb => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
                        have : 0 < (b ∩ U).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxb, hxU⟩⟩; omega⟩
                      have hs3 : 3 ≤ s.card := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hs).1).1).2
                      have hb3' : 3 ≤ b.card := (mem_filter.mp (mem_sdiff.mp hbE).1).2
                      have hu : s ∪ b ⊆ Q := union_subset hsQ hbQ'
                      have hle := card_le_card hu; rw [card_union, hQ4] at hle
                      have h1 := hlin s (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hs).1).1).1
                        b (mem_filter.mp (mem_sdiff.mp hbE).1).1 hne.symm
                      omega
            rw [card_erase_of_mem hs] at hrest; omega
          · push Not at hex
            calc (Eext.filter fun b => v ∈ b).card - 1 ≤ (Eext.filter fun b => v ∈ b).card := Nat.sub_le _ _
              _ = ∑ _b ∈ Eext.filter (fun b => v ∈ b), 1 := by simp
              _ ≤ _ := sum_le_sum fun b hb => by have := hex b hb; omega
        omega
      · rw [if_neg hv3]
        have hge : (Eext.filter fun b => v ∈ b).card ≤ ∑ b ∈ Eext.filter (fun b => v ∈ b), (b ∩ U).card := by
          by_contra hlt; push Not at hlt; exact hv3 (mem_filter.mpr ⟨hvQ, hlt⟩)
        omega
    -- Induction on r ≤ Eext.card to build matchings M : Fin r → Finset (Finset (Fin 13))!
    -- Track ACTUAL absorbed G2'-edges `((G2'.filter (v ∈ ·)) ∩ Usedp).card`!
    have hexMext : ∀ r (hr : r ≤ Eext.card), ∃ M : Fin r → Finset (Finset (Fin 13)),
        (∀ i : Fin r, M i ⊆ G2' \ M3) ∧
        (∀ i : Fin r, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin r, ∀ e ∈ M i, Disjoint (eE.symm ⟨i.1, by have := i.2; omega⟩).1 e) ∧
        (∀ i j : Fin r, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v ∈ Q,
          let Used := M3 ∪ (Finset.univ : Finset (Fin r)).biUnion M
          (G2'.filter fun e => v ∈ e).card - (13 - k) - ((G2'.filter fun e => v ∈ e) ∩ Used).card ≤
            ((Finset.univ : Finset (Fin Eext.card)).filter fun j => r ≤ j.1 ∧ v ∉ (eE.symm j).1).card) := by
      intro r hr; induction r with
      | zero =>
        refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v hvQ => ?_⟩
        dsimp only
        have hemp0 : (Finset.univ : Finset (Fin 0)).biUnion (fun i => (Fin.elim0 i : Finset (Finset (Fin 13)))) = ∅ := by ext e; simp
        rw [hemp0, union_empty]
        have hM3_ge : (if v ∈ Qneed3 then 1 else 0) ≤ ((G2'.filter fun e => v ∈ e) ∩ M3).card := by
          split_ifs with hv3
          · obtain ⟨e, heM3, hve⟩ := hM3cov v (mem_union_right Uneed hv3)
            exact card_pos.mpr ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hM3sub heM3)).1, hve⟩, heM3⟩⟩
          · exact Nat.zero_le _
        have hbij : ((Finset.univ : Finset (Fin Eext.card)).filter fun j => 0 ≤ j.1 ∧ v ∉ (eE.symm j).1).card =
            (Eext.filter fun b => v ∉ b).card :=
          card_bij (fun j _ => (eE.symm j).1)
            (fun j hj => mem_filter.mpr ⟨(eE.symm j).2, (mem_filter.mp hj).2.2⟩)
            (fun j1 _ j2 _ h => eE.symm.injective (Subtype.ext h))
            (fun b hb => ⟨eE ⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_univ _, Nat.zero_le _, by
              rw [Equiv.symm_apply_apply]; exact (mem_filter.mp hb).2⟩, by rw [Equiv.symm_apply_apply]⟩)
        rw [hbij]
        have h0 := hdem_le_free v hvQ
        omega
      | succ r ih =>
        obtain ⟨Mp, hMp_sub, hMp_m, hMp_d, hMp_pd, hMp_rem⟩ := ih (by omega)
        let b : Finset (Fin 13) := (eE.symm ⟨r, hr⟩).1
        have hbE : b ∈ Eext := (eE.symm ⟨r, hr⟩).2
        let Usedp : Finset (Finset (Fin 13)) := M3 ∪ (Finset.univ : Finset (Fin r)).biUnion Mp
        let Eavail : Finset (Finset (Fin 13)) := (G2' \ Usedp).filter fun e => Disjoint b e
        let Ar : Finset (Fin 13) := Q.filter fun v => v ∉ b ∧
          13 - k + ((G2'.filter fun e => v ∈ e) ∩ Usedp).card < (G2'.filter fun e => v ∈ e).card
        have hAr_le4 : Ar.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hQ4)
        -- Key 3-line bound: for every v ∈ Ar, avail(v, b) ≥ (14 - k) - |b ∩ U| ≥ 7 - 3 = 4 ≥ |Ar|!
        have hdeg_Ar : ∀ v ∈ Ar, Ar.card ≤ (Eavail.filter fun e => v ∈ e).card := fun v hv => by
          have hvQ := (mem_filter.mp hv).1
          have hvnb := (mem_filter.mp hv).2.1
          have hgt := (mem_filter.mp hv).2.2
          let Ev := G2'.filter fun e => v ∈ e
          let EvRem := Ev \ Usedp
          have hRem_ge : 14 - k ≤ EvRem.card := by
            have hsp := card_sdiff_add_card_inter Ev Usedp
            change 13 - k + (Ev ∩ Usedp).card < Ev.card at hgt
            change 14 - k ≤ (Ev \ Usedp).card; omega
          let Ebad := EvRem.filter fun e => ¬ Disjoint b e
          have hbad_le3 : Ebad.card ≤ 3 := by
            -- Every e ∈ Ebad has v ∈ e and its other endpoint u ∈ b ∩ U!
            have hpick : ∀ e ∈ Ebad, ∃ u ∈ b ∩ U, e = {v, u} := fun e he => by
              have heRem := (mem_filter.mp he).1
              have heEv := (mem_sdiff.mp heRem).1
              have heG := (mem_filter.mp heEv).1
              have hve := (mem_filter.mp heEv).2
              have he2 := (mem_filter.mp (mem_sdiff.mp heG).1).2
              obtain ⟨u, hub, hue⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
              have huv : u ≠ v := fun h => hvnb (h ▸ hub)
              have heq : e = {v, u} := (eq_of_subset_of_card_le
                (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair huv.symm, he2])).symm
              have huU : u ∈ U := by
                by_contra hnu
                exact hG2'_noQ e heG (heq ▸ insert_subset hvQ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ u, hnu⟩)))
              exact ⟨u, mem_inter.mpr ⟨hub, huU⟩, heq⟩
            let f : Finset (Fin 13) → Fin 13 := fun e => if h : e ∈ Ebad then (hpick e h).choose else v
            have hinj : Set.InjOn f (Ebad : Set (Finset (Fin 13))) := fun e1 h1 e2 h2 heq => by
              have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
              dsimp only [f] at heq; rw [dif_pos h1', dif_pos h2'] at heq
              rw [(hpick e1 h1').choose_spec.2, (hpick e2 h2').choose_spec.2, heq]
            have hle := card_le_card_of_injOn f (fun e he => by
              dsimp only [f]; rw [dif_pos (mem_coe.mp he)]; exact mem_coe.mpr (hpick e (mem_coe.mp he)).choose_spec.1) hinj
            exact hle.trans (hEext_inter_U_le3 b hbE)
          have hsubE : EvRem.filter (fun e => Disjoint b e) ⊆ Eavail.filter fun e => v ∈ e := fun e he =>
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1,
              (mem_sdiff.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩,
              (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2⟩
          have hsp := card_filter_add_card_filter_not (s := EvRem) (p := fun e => Disjoint b e)
          have hle := card_le_card hsubE
          change (EvRem.filter fun e => Disjoint b e).card + Ebad.card = EvRem.card at hsp
          omega
        obtain ⟨Mr, hMrE, hMrm, hMrc⟩ := const_matching Eavail
          (fun e he => (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp he).1).1).1).2) Ar hdeg_Ar
        let Mnew : Fin (r + 1) → Finset (Finset (Fin 13)) := fun i =>
          if hi : i.1 < r then Mp ⟨i.1, hi⟩ else Mr
        refine ⟨Mnew, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun v hvQ => ?_⟩
        · dsimp only [Mnew]; split_ifs with hi
          · exact hMp_sub _
          · intro e he; have h1 := (mem_filter.mp (hMrE he)).1
            exact mem_sdiff.mpr ⟨(mem_sdiff.mp h1).1, fun h => (mem_sdiff.mp h1).2 (mem_union_left _ h)⟩
        · dsimp only [Mnew]; split_ifs with hi; exact hMp_m _; exact hMrm
        · dsimp only [Mnew]; split_ifs with hi
          · exact hMp_d ⟨i.1, hi⟩
          · have hir : i.1 = r := by have := i.2; omega
            intro e he
            have hdb : Disjoint b e := (mem_filter.mp (hMrE he)).2
            have heq_idx : (⟨i.1, by have := i.2; omega⟩ : Fin Eext.card) = ⟨r, hr⟩ := Fin.ext hir
            rw [heq_idx]; exact hdb
        · dsimp only [Mnew]
          by_cases hi : i.1 < r <;> by_cases hj : j.1 < r
          · rw [dif_pos hi, dif_pos hj]; exact hMp_pd ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · rw [dif_pos hi, dif_neg hj]; exact Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp (hMrE h2)).1).2
              (mem_union_right _ (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩))
          · rw [dif_neg hi, dif_pos hj]; exact (Finset.disjoint_left.mpr fun e h1 h2 => (mem_sdiff.mp (mem_filter.mp (hMrE h2)).1).2
              (mem_union_right _ (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h1⟩))).symm
          · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij
        · -- Update remaining demand bound for v ∈ Q!
          dsimp only
          let UsedNew := M3 ∪ (Finset.univ : Finset (Fin (r + 1))).biUnion Mnew
          have hUsed_eq : UsedNew = Usedp ∪ Mr := by
            ext e; simp only [UsedNew, Usedp, mem_union, mem_biUnion, mem_univ, true_and, Mnew]
            constructor
            · rintro (h3 | ⟨i, hi⟩)
              · exact Or.inl (Or.inl h3)
              · by_cases hlt : i.1 < r
                · rw [dif_pos hlt] at hi; exact Or.inl (Or.inr ⟨⟨i.1, hlt⟩, hi⟩)
                · rw [dif_neg hlt] at hi; exact Or.inr hi
            · rintro ((h3 | ⟨i, hi⟩) | hMr)
              · exact Or.inl h3
              · exact Or.inr ⟨⟨i.1, by omega⟩, by rw [dif_pos i.2]; exact hi⟩
              · exact Or.inr ⟨⟨r, by omega⟩, by rw [dif_neg (by omega : ¬ r < r)]; exact hMr⟩
          have hdisj_UM : Disjoint Usedp Mr := Finset.disjoint_left.mpr fun e h1 h2 =>
            (mem_sdiff.mp (mem_filter.mp (hMrE h2)).1).2 h1
          -- Count remaining free rounds j ≥ r+1 vs j ≥ r!
          let Fp := (Finset.univ : Finset (Fin Eext.card)).filter fun j => r ≤ j.1 ∧ v ∉ (eE.symm j).1
          let Fn := (Finset.univ : Finset (Fin Eext.card)).filter fun j => r + 1 ≤ j.1 ∧ v ∉ (eE.symm j).1
          have hPrev : (G2'.filter fun e => v ∈ e).card - (13 - k) - ((G2'.filter fun e => v ∈ e) ∩ Usedp).card ≤ Fp.card := hMp_rem v hvQ
          change (G2'.filter fun e => v ∈ e).card - (13 - k) - ((G2'.filter fun e => v ∈ e) ∩ UsedNew).card ≤ Fn.card
          by_cases hvb : v ∈ b
          · -- v ∈ b -> Fp = Fn, and Usedp ⊆ UsedNew!
            have hFeq : Fn = Fp := by
              ext j; simp only [Fn, Fp, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩
                have hne : j.1 ≠ r := fun h => h2 (by
                  have : j = ⟨r, hr⟩ := Fin.ext h
                  rw [this]; exact hvb)
                exact ⟨by omega, h2⟩
            have hleU : ((G2'.filter fun e => v ∈ e) ∩ Usedp).card ≤ ((G2'.filter fun e => v ∈ e) ∩ UsedNew).card :=
              card_le_card (inter_subset_inter_left (hUsed_eq ▸ subset_union_left))
            rw [hFeq]; omega
          · -- v ∉ b -> Fn = Fp.erase ⟨r, hr⟩ (card = Fp.card - 1)!
            have hrFp : (⟨r, hr⟩ : Fin Eext.card) ∈ Fp := mem_filter.mpr ⟨mem_univ _, le_rfl, hvb⟩
            have hFeq : Fn = Fp.erase ⟨r, hr⟩ := by
              ext j; simp only [Fn, Fp, mem_filter, mem_erase, mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega, h2⟩,
                fun ⟨hne, h1, h2⟩ => ⟨by have : j.1 ≠ r := fun h => hne (Fin.ext h); omega, h2⟩⟩
            have hFcard : Fn.card = Fp.card - 1 := by rw [hFeq, card_erase_of_mem hrFp]
            by_cases hneed : 13 - k + ((G2'.filter fun e => v ∈ e) ∩ Usedp).card < (G2'.filter fun e => v ∈ e).card
            · -- v ∈ Ar -> Mr contains a NEW G2'-edge at v (disjoint from Usedp)!
              obtain ⟨e, heMr, hve⟩ := hMrc v (mem_filter.mpr ⟨hvQ, hvb, hneed⟩)
              have heG : e ∈ G2'.filter fun e => v ∈ e := mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (hMrE heMr)).1).1, hve⟩
              have henU : e ∉ (G2'.filter fun e => v ∈ e) ∩ Usedp := fun h => Finset.disjoint_left.mp hdisj_UM (mem_inter.mp h).2 heMr
              have hsubI : insert e ((G2'.filter fun e => v ∈ e) ∩ Usedp) ⊆ (G2'.filter fun e => v ∈ e) ∩ UsedNew :=
                insert_subset (mem_inter.mpr ⟨heG, hUsed_eq ▸ mem_union_right _ heMr⟩)
                  (inter_subset_inter_left (hUsed_eq ▸ subset_union_left))
              have hinc := card_le_card hsubI
              rw [card_insert_of_notMem henU] at hinc
              rw [hFcard]; omega
            · -- Already satisfied!
              have hleU : ((G2'.filter fun e => v ∈ e) ∩ Usedp).card ≤ ((G2'.filter fun e => v ∈ e) ∩ UsedNew).card :=
                card_le_card (inter_subset_inter_left (hUsed_eq ▸ subset_union_left))
              omega
    obtain ⟨Mext, hMext_sub, hMext_m, hMext_d, hMext_pd, hMext_rem⟩ := hexMext Eext.card le_rfl
    -- Assemble N : Fin k → Finset (Finset (Fin 13))!
    let N : Fin k → Finset (Finset (Fin 13)) := fun c =>
      if h3 : c.1 < 3 then M012 ⟨c.1, h3⟩
      else if h4 : c.1 = 3 then M3
      else Mext ⟨c.1 - 4, by omega⟩
    have hM3_G2' : M3 ⊆ G2' := hM3sub.trans (filter_subset _ _)
    have hUbi : Finset.univ.biUnion N = Used012 ∪ (M3 ∪ (Finset.univ : Finset (Fin Eext.card)).biUnion Mext) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, Used012, N]
      constructor
      · rintro ⟨c, hc⟩
        by_cases h3 : c.1 < 3
        · rw [dif_pos h3] at hc; exact Or.inl ⟨⟨c.1, h3⟩, hc⟩
        · rw [dif_neg h3] at hc
          by_cases h4 : c.1 = 3
          · rw [dif_pos h4] at hc; exact Or.inr (Or.inl hc)
          · rw [dif_neg h4] at hc; exact Or.inr (Or.inr ⟨⟨c.1 - 4, by omega⟩, hc⟩)
      · rintro (⟨i, hi⟩ | h3 | ⟨i, hi⟩)
        · exact ⟨⟨i.1, by omega⟩, by rw [dif_pos i.2]; exact hi⟩
        · exact ⟨⟨3, by omega⟩, by rw [dif_neg (by omega : ¬ 3 < 3), dif_pos rfl]; exact h3⟩
        · exact ⟨⟨4 + i.1, by omega⟩, by
            rw [dif_neg (by omega : ¬ 4 + i.1 < 3), dif_neg (by omega : ¬ 4 + i.1 = 3)]
            have : (⟨4 + i.1 - 4, by omega⟩ : Fin Eext.card) = i := Fin.ext (by dsimp only; omega)
            rw [this]; exact hi⟩
    refine close_of_Q_indep L hMcore k c3 N hc3_prop
      (fun c => by
        dsimp only [N]; split_ifs with h3 h4
        · exact fun e₁ h1 e₂ h2 => hMQ_m ⟨c.1, h3⟩ e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
        · exact hM3m
        · exact hMext_m _)
      (fun A e he => by
        dsimp only [N, c3] at he
        by_cases hAR : A.1 ∈ R
        · rw [dif_pos hAR] at he
          by_cases h3 : (cR ⟨A.1, hAR⟩).1 < 3
          · rw [dif_pos h3] at he
            have heQ := (hMQ_sub ⟨(cR ⟨A.1, hAR⟩).1, h3⟩ e (mem_filter.mp he).1).2
            exact Finset.disjoint_left.mpr fun x hxA hxe => (mem_sdiff.mp (heQ hxe)).2 (hRU A.1 hAR hxA)
          · rw [dif_neg h3] at he
            have h4 : (cR ⟨A.1, hAR⟩).1 = 3 := by have := (cR ⟨A.1, hAR⟩).2; omega
            rw [dif_pos h4] at he
            have hAS3 : A.1 ⊆ S3 := fun x hx => mem_biUnion.mpr ⟨⟨A.1, hAR⟩,
              mem_filter.mpr ⟨mem_univ _, Fin.ext h4⟩, hx⟩
            exact (mem_filter.mp (hM3sub he)).2.mono_left hAS3
        · rw [dif_neg hAR] at he
          let idx := eE ⟨A.1, mem_sdiff.mpr ⟨A.2, hAR⟩⟩
          rw [dif_neg (by omega : ¬ 4 + idx.1 < 3), dif_neg (by omega : ¬ 4 + idx.1 = 3)] at he
          have hidx : (⟨4 + idx.1 - 4, by have := idx.2; omega⟩ : Fin Eext.card) = idx := Fin.ext (by dsimp only; omega)
          have hd := hMext_d idx e (hidx ▸ he)
          dsimp only [idx] at hd; rw [Equiv.symm_apply_apply] at hd; exact hd)
      Q (fun v hvQ => ?_) (fun v hvU => ?_) (fun e he hsubQ => ?_)
    · -- v ∈ Q: rem ≤ 13 - k!
      have hrem0 := hMext_rem v hvQ
      dsimp only at hrem0
      have hempF : ((Finset.univ : Finset (Fin Eext.card)).filter fun j => Eext.card ≤ j.1 ∧ v ∉ (eE.symm j).1) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j hj => by have := j.2; have := (mem_filter.mp hj).2.1; omega
      rw [hempF, card_empty] at hrem0
      let UsedEnd := M3 ∪ (Finset.univ : Finset (Fin Eext.card)).biUnion Mext
      have hsub_rem : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (G2'.filter fun e => v ∈ e) \ UsedEnd := fun e he => by
        have heL2 : e ∈ L2 := mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1, (mem_filter.mp (mem_sdiff.mp he).1).2.1⟩
        have hve : v ∈ e := (mem_filter.mp (mem_sdiff.mp he).1).2.2
        have hnN := (mem_sdiff.mp he).2; rw [hUbi] at hnN
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2, fun h => hnN (mem_union_left _ h)⟩, hve⟩,
          fun h => hnN (mem_union_right _ h)⟩
      have hle := card_le_card hsub_rem
      have hsp := card_sdiff_add_card_inter (G2'.filter fun e => v ∈ e) UsedEnd
      change (G2'.filter fun e => v ∈ e).card - (13 - k) - ((G2'.filter fun e => v ∈ e) ∩ UsedEnd).card ≤ 0 at hrem0
      omega
    · -- v ∉ Q -> v ∈ U: k + rem < 13!
      have hvU' : v ∈ U := by by_contra h; exact hvU (mem_sdiff.mpr ⟨mem_univ v, h⟩)
      have hsub_rem : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (G2'.filter fun e => v ∈ e) \ M3 := fun e he => by
        have heL2 : e ∈ L2 := mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1, (mem_filter.mp (mem_sdiff.mp he).1).2.1⟩
        have hve : v ∈ e := (mem_filter.mp (mem_sdiff.mp he).1).2.2
        have hnN := (mem_sdiff.mp he).2; rw [hUbi] at hnN
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2, fun h => hnN (mem_union_left _ h)⟩, hve⟩,
          fun h => hnN (mem_union_right _ (mem_union_left _ h))⟩
      have hle := card_le_card hsub_rem
      by_cases hvUn : v ∈ Uneed
      · obtain ⟨e, heM3, hve⟩ := hM3cov v (mem_union_left Qneed3 hvUn)
        have heG : e ∈ G2'.filter fun e => v ∈ e := mem_filter.mpr ⟨hM3_G2' heM3, hve⟩
        have hpos : 1 ≤ ((G2'.filter fun e => v ∈ e) ∩ M3).card := card_pos.mpr ⟨e, mem_inter.mpr ⟨heG, heM3⟩⟩
        have hsp := card_sdiff_add_card_inter (G2'.filter fun e => v ∈ e) M3
        have hp := hUneed_prop v hvUn
        omega
      · have hle12 : (G2'.filter fun e => v ∈ e).card ≤ 12 - k := by
          by_contra hgt; push Not at hgt; exact hvUn (mem_filter.mpr ⟨hvU', hgt⟩)
        have hsd : ((G2'.filter fun e => v ∈ e) \ M3).card ≤ (G2'.filter fun e => v ∈ e).card := card_le_card sdiff_subset
        omega
    · -- No remaining L2-edge inside Q (all absorbed in Used012)!
      have heL2 : e ∈ L2 := (mem_sdiff.mp he).1
      have hnN := (mem_sdiff.mp he).2; rw [hUbi] at hnN
      exact hG2'_noQ e (mem_sdiff.mpr ⟨heL2, fun h => hnN (mem_union_left _ h)⟩) hsubQ

end E19H2H3STS9

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  exact E19H2H3STS9.h2_solution
