import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1`

Regime: `n = 13`, one 4-block `b₁`, ten triples, every point on at most 3 blocks of `L_3`,
a proper 7-colouring `c3` of `L_3` with `b₁` alone in colour `6` and at most 2 blocks per colour.
Target: the family `N0` of matchings (the precover) of the parent node.

Method: the dynamic matching engine `build_precover_dynamic_future` (rounds = the six triple
colours, sorted by class size) turns a *schedule* into the precover.  A schedule gives, for
every deficient point (`d_{L_3}(v) ≤ 2`), a set of rounds in which the point is free, such that
every round satisfies the staircase count.  The colour classes have sizes `(2,2,2,2,2,0)` or
`(2,2,2,2,1,1)`.  The existence of a schedule is a finite statement about at most five
deficient points (total deficiency `5`); it is the content of the two sub-leaves:

- `H1`: schedule for class sizes `(2,2,2,2,2,0)`;
- `H2`: schedule for class sizes `(2,2,2,2,1,1)`.

Slot data: `d i` = deficiency, `f i` = 1 iff the point is on `b₁`, `u i` = bit mask of the
rounds whose colour class covers the point; slots are sorted by `128 d + 64 f + u`.
Output: `a i` = bit mask of the scheduled rounds, `s` = the slot with reduced demand.
-/

namespace E19H42Sched

open Finset
open scoped Classical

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

/-- Lower bound on the pairs at `v` that avoid `Sc` (`v ∉ Sc`), one 4-block `b₁`. -/
lemma avail_lb_one (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (Sc : Finset (Fin 13))
    (v : Fin 13) (hvnotSc : v ∉ Sc) :
    12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v ∈ b₁ then 1 else 0) - Sc.card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := E19H42OneFourBeta.deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
  have hEv_card : Ev.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) = 12 := h12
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
  change 12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
      (if v ∈ b₁ then 1 else 0) - Sc.card ≤ (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- The six triple colours hold exactly ten blocks. -/
lemma class_sum (L3 : Finset (Finset (Fin 13))) (hL3 : L3.card = 11)
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (c3 : ↑L3 → Fin 7)
    (hcol6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = b₁) :
    ∑ c : Fin 6, (univ.filter fun A : ↑L3 => c3 A = c.castSucc).card = 10 := by
  have h1 : (univ : Finset ↑L3).card = ∑ c : Fin 7, (univ.filter fun A : ↑L3 => c3 A = c).card :=
    card_eq_sum_card_fiberwise (fun A _ => mem_univ (c3 A))
  have h2 : (univ : Finset ↑L3).card = 11 := by rw [card_univ, Fintype.card_coe, hL3]
  have h3 : (univ.filter fun A : ↑L3 => c3 A = Fin.last 6) = {⟨b₁, hb₁L3⟩} := by
    ext A
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, hA⟩; exact Subtype.ext ((hcol6 A).mp hA)
    · rintro rfl; exact ⟨mem_univ _, (hcol6 _).mpr rfl⟩
  rw [Fin.sum_univ_castSucc, h3, card_singleton, h2] at h1
  omega

/-- Class sizes `≤ 2` with sum `10`: sorted they are `(2,2,2,2,2,0)` or `(2,2,2,2,1,1)`. -/
lemma shape_cases (n : Fin 6 → ℕ) (hle : ∀ c, n c ≤ 2) (hsum : ∑ c, n c = 10) :
    ∃ ρ : Fin 6 ≃ Fin 6,
      (∀ t : Fin 6, 3 * n (ρ t) ≤ if t.val < 5 then 6 else 0) ∨
      (∀ t : Fin 6, 3 * n (ρ t) ≤ if t.val < 4 then 6 else 3) := by
  obtain ⟨ρ, hρ⟩ := exists_antitone_perm 6 n
  refine ⟨ρ, ?_⟩
  have hs : ∑ t : Fin 6, n (ρ t) = 10 := by rw [Equiv.sum_comp ρ n]; exact hsum
  rw [Fin.sum_univ_six] at hs
  have h01 := hρ 0 1 (by decide)
  have h12 := hρ 1 2 (by decide)
  have h23 := hρ 2 3 (by decide)
  have h34 := hρ 3 4 (by decide)
  have h45 := hρ 4 5 (by decide)
  have l0 := hle (ρ 0)
  have l1 := hle (ρ 1)
  have l2 := hle (ρ 2)
  have l3 := hle (ρ 3)
  have l4 := hle (ρ 4)
  have l5 := hle (ρ 5)
  have hall : ∀ t : Fin 6, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
  have hcase : (n (ρ 4) = 2 ∧ n (ρ 5) = 0) ∨ (n (ρ 4) = 1 ∧ n (ρ 5) = 1) := by omega
  rcases hcase with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · left
    intro t
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_neg (by decide)]; omega
  · right
    intro t
    rcases hall t with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_pos (by decide)]; omega
    · rw [if_neg (by decide)]; omega
    · rw [if_neg (by decide)]; omega

set_option maxHeartbeats 1600000 in
/-- From a schedule (abstract slot statement `hsched` for round sizes `σ`) to the precover. -/
theorem bridge (L L3 : Finset (Finset (Fin 13)))
    (hL3def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : L3.card = 11)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (c3 : ↑L3 → Fin 7)
    (hproper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = b₁)
    (ρ : Fin 6 ≃ Fin 6) (σ : Fin 6 → ℕ)
    (hσ : ∀ t : Fin 6,
      3 * (univ.filter fun A : ↑L3 => c3 A = (ρ t).castSucc).card ≤ σ t)
    (hsched : ∀ (d f u : Fin 5 → ℕ),
      (∀ i j : Fin 5, i ≤ j → 128 * d j + 64 * f j + u j ≤ 128 * d i + 64 * f i + u i) →
      (∀ i, f i ≤ 1 ∧ u i < 64) →
      (∀ i, d i = 0 → f i = 0 ∧ u i = 0) →
      (∀ i, 1 ≤ d i →
        d i + f i + (univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card = 3) →
      ∑ i, d i = 5 →
      ∑ i, f i ≤ 4 →
      (∀ t : Fin 6, (univ.filter fun i : Fin 5 => (u i).testBit t.val = true).card ≤ σ t) →
      ∃ (a : Fin 5 → ℕ) (s : Fin 5),
        (∀ (i : Fin 5) (t : Fin 6), (a i).testBit t.val = true →
          (u i).testBit t.val = false ∧ 1 ≤ d i) ∧
        (∀ i : Fin 5, 2 * d i - (if i = s then f i else 0) ≤
          (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card) ∧
        (∀ (t : Fin 6) (b : Fin 5), (univ.filter fun i : Fin 5 => (a i).testBit t.val = true ∧
          6 + 2 * d i - f i - σ t - (2 * d i - (if i = s then f i else 0) - 1 -
            (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card) ≤
              b.val).card ≤ b.val)) :
    ∃ (N0 : Fin 7 → Finset (Finset (Fin 13))) (s : Fin 13),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      N0 6 = ∅ ∧
      (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 2 →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6) ∧
      (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
        (∃ b ∈ L, b.card = 4 ∧ v ∈ b) →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) := by
  -- basic facts
  have hmemL3 : ∀ b, b ∈ L3 ↔ b ∈ L ∧ 3 ≤ b.card := fun b => by rw [hL3def, mem_filter]
  have hb₁L3 : b₁ ∈ L3 := (hmemL3 b₁).mpr ⟨hb₁L, by omega⟩
  have hcard3 : ∀ b ∈ L3, b ≠ b₁ → b.card = 3 := fun b hb hne => by
    have h1 := ((hmemL3 b).mp hb).2
    have h2 := hb3 b ((hmemL3 b).mp hb).1 hne
    omega
  have hdeg12 : ∀ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * (L3.filter fun b => v ∈ b).card + (if v ∈ b₁ then 1 else 0) = 12 := fun v => by
    rw [hL3def]
    exact E19H42OneFourBeta.deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let δ : Fin 13 → ℕ := fun v => 3 - d3 v
  let S7 : Fin 7 → Finset (Fin 13) := fun c =>
    (univ.filter fun A : ↑L3 => c3 A = c).biUnion fun A => A.1
  let S : Fin 6 → Finset (Fin 13) := fun c => S7 c.castSucc
  have hmemS7 : ∀ (c : Fin 7) (v : Fin 13), v ∈ S7 c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1 :=
    fun c v => by simp only [S7, mem_biUnion, mem_filter, mem_univ, true_and]
  have hS7six : ∀ v, v ∈ S7 (Fin.last 6) ↔ v ∈ b₁ := fun v => by
    rw [hmemS7]
    constructor
    · rintro ⟨A, hA, hv⟩
      rw [(hcol6 A).mp hA] at hv; exact hv
    · intro hv; exact ⟨⟨b₁, hb₁L3⟩, (hcol6 _).mpr rfl, hv⟩
  -- the degree is the number of colours at `v`
  have hd3 : ∀ v, d3 v = (univ.filter fun c : Fin 6 => v ∈ S c).card +
      (if v ∈ b₁ then 1 else 0) := by
    intro v
    let Bv : Finset ↑L3 := univ.filter fun A : ↑L3 => v ∈ A.1
    have h1 : Bv.card = d3 v := by
      have himg : Bv.image Subtype.val = L3.filter fun b => v ∈ b := by
        ext b
        constructor
        · intro hb
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hb
          exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
        · intro hb
          exact mem_image.mpr ⟨⟨b, (mem_filter.mp hb).1⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩
      show Bv.card = (L3.filter fun b => v ∈ b).card
      rw [← himg, card_image_of_injective Bv Subtype.val_injective]
    have h2 : (univ.filter fun c : Fin 7 => v ∈ S7 c) = Bv.image c3 := by
      ext c
      rw [mem_filter, hmemS7, mem_image]
      constructor
      · rintro ⟨-, A, hA, hv⟩; exact ⟨A, mem_filter.mpr ⟨mem_univ _, hv⟩, hA⟩
      · rintro ⟨A, hA, rfl⟩; exact ⟨mem_univ _, A, rfl, (mem_filter.mp hA).2⟩
    have h3 : (Bv.image c3).card = Bv.card := by
      apply card_image_of_injOn
      intro A hA B hB hAB
      by_contra hne
      exact hproper A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2,
        (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hAB
    have h4 : (univ.filter fun c : Fin 7 => v ∈ S7 c).card =
        (univ.filter fun c : Fin 6 => v ∈ S c).card + (if v ∈ b₁ then 1 else 0) := by
      have hlast : (if v ∈ S7 (Fin.last 6) then 1 else 0) = (if v ∈ b₁ then 1 else 0) :=
        if_congr (hS7six v) rfl rfl
      rw [card_filter, card_filter, Fin.sum_univ_castSucc, hlast]
    rw [← h1, ← h3, ← h2, h4]
  have hScard : ∀ c : Fin 6,
      (S c).card ≤ 3 * (univ.filter fun A : ↑L3 => c3 A = c.castSucc).card := by
    intro c
    have h1 : (S c).card ≤ ∑ A ∈ univ.filter fun A : ↑L3 => c3 A = c.castSucc, A.1.card :=
      card_biUnion_le
    have h2 : ∑ A ∈ univ.filter fun A : ↑L3 => c3 A = c.castSucc, A.1.card =
        ∑ _A ∈ univ.filter fun A : ↑L3 => c3 A = c.castSucc, 3 := by
      refine sum_congr rfl fun A hA => ?_
      apply hcard3 A.1 A.2
      intro hAb
      have h6 := (hcol6 A).mpr hAb
      rw [(mem_filter.mp hA).2] at h6
      have h7 := congrArg Fin.val h6
      have h8 : (c.castSucc : Fin 7).val = c.val := rfl
      have h9 : ((6 : Fin 7) : ℕ) = 6 := rfl
      have := c.2
      omega
    rw [h2, sum_const, smul_eq_mul] at h1
    omega
  -- total deficiency 5
  have hsumd3 : ∑ v : Fin 13, d3 v = 34 := by
    have h1 : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
      show ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext v; simp
    have h2 : ∑ b ∈ L3, b.card = 34 := by
      rw [← insert_erase hb₁L3, sum_insert (notMem_erase _ _), hb₁4]
      have h3 : ∑ b ∈ L3.erase b₁, b.card = ∑ _b ∈ L3.erase b₁, 3 :=
        sum_congr rfl fun b hb => hcard3 b (mem_of_mem_erase hb) (ne_of_mem_erase hb)
      rw [h3, sum_const, card_erase_of_mem hb₁L3, hL3, smul_eq_mul]
    exact h1.trans h2
  have hsumδ : ∑ v : Fin 13, δ v = 5 := by
    have h1 : ∑ v : Fin 13, (δ v + d3 v) = ∑ _v : Fin 13, 3 := sum_congr rfl fun v _ => by
      have := hdeg v
      show 3 - (L3.filter fun b => v ∈ b).card + (L3.filter fun b => v ∈ b).card = 3
      omega
    rw [sum_add_distrib, hsumd3, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  -- masks of unfree rounds and the sorting key
  let mask : Fin 13 → ℕ := fun v => Nat.ofBits fun t : Fin 6 => decide (v ∈ S (ρ t))
  have hmask_lt : ∀ v, mask v < 64 := fun v => Nat.ofBits_lt_two_pow _
  have hmask_bit : ∀ v (t : Fin 6), (mask v).testBit t.val = decide (v ∈ S (ρ t)) :=
    fun v t => Nat.testBit_ofBits_lt _ _ t.2
  let K : Fin 13 → ℕ := fun v =>
    if δ v = 0 then 0 else 128 * δ v + 64 * (if v ∈ b₁ then 1 else 0) + mask v
  obtain ⟨e, he⟩ := exists_antitone_perm 13 K
  let g : Fin 5 → Fin 13 := fun i => e (Fin.castLE (by norm_num) i)
  have hg_inj : Function.Injective g := fun i j hij =>
    Fin.castLE_injective _ (e.injective hij)
  -- every deficient point is one of the five slots
  have hslot : ∀ v, 1 ≤ δ v → ∃ i : Fin 5, g i = v := by
    intro v hv
    by_cases hp : (e.symm v).val < 5
    · refine ⟨⟨(e.symm v).val, hp⟩, ?_⟩
      show e (Fin.castLE _ ⟨(e.symm v).val, hp⟩) = v
      have : Fin.castLE (by norm_num : 5 ≤ 13) ⟨(e.symm v).val, hp⟩ = e.symm v := Fin.ext rfl
      rw [this, Equiv.apply_symm_apply]
    · exfalso
      have hKv : 128 ≤ K v := by
        show 128 ≤ if δ v = 0 then 0 else 128 * δ v + 64 * (if v ∈ b₁ then 1 else 0) + mask v
        rw [if_neg (by omega)]; omega
      let q6 : Fin 6 → Fin 13 := fun q => e (Fin.castLE (by norm_num) q)
      have hq6inj : Function.Injective q6 := fun i j hij =>
        Fin.castLE_injective _ (e.injective hij)
      have hsub : univ.image q6 ⊆ univ.filter fun w => 1 ≤ δ w := by
        intro w hw
        obtain ⟨q, -, rfl⟩ := mem_image.mp hw
        have hle : K (e (e.symm v)) ≤ K (q6 q) :=
          he (Fin.castLE (by norm_num) q) (e.symm v) (Fin.le_def.mpr (by
            have := q.2
            show q.val ≤ (e.symm v).val
            omega))
        rw [Equiv.apply_symm_apply] at hle
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra h0
        have hK0 : K (q6 q) = 0 := by
          show (if δ (q6 q) = 0 then 0 else
            128 * δ (q6 q) + 64 * (if q6 q ∈ b₁ then 1 else 0) + mask (q6 q)) = 0
          rw [if_pos (by omega)]
        omega
      have h6 : 6 ≤ (univ.filter fun w => 1 ≤ δ w).card := by
        have := card_le_card hsub
        rw [card_image_of_injective _ hq6inj, card_univ, Fintype.card_fin] at this
        exact this
      have h5 : (univ.filter fun w => 1 ≤ δ w).card ≤ ∑ w : Fin 13, δ w := by
        rw [card_filter]
        exact sum_le_sum fun w _ => by split_ifs <;> omega
      omega
  -- slot data
  let d : Fin 5 → ℕ := fun i => δ (g i)
  let f : Fin 5 → ℕ := fun i => if 1 ≤ δ (g i) ∧ g i ∈ b₁ then 1 else 0
  let u : Fin 5 → ℕ := fun i => if 1 ≤ δ (g i) then mask (g i) else 0
  have hf_pos : ∀ i, 1 ≤ d i → f i = if g i ∈ b₁ then 1 else 0 := by
    intro i h1
    show (if 1 ≤ δ (g i) ∧ g i ∈ b₁ then 1 else 0) = if g i ∈ b₁ then 1 else 0
    exact if_congr (and_iff_right h1) rfl rfl
  have hu_pos : ∀ i, 1 ≤ d i → u i = mask (g i) := by
    intro i h1
    show (if 1 ≤ δ (g i) then mask (g i) else 0) = mask (g i)
    rw [if_pos h1]
  have hf_zero : ∀ i, d i = 0 → f i = 0 := by
    intro i h0
    show (if 1 ≤ δ (g i) ∧ g i ∈ b₁ then 1 else 0) = 0
    rw [if_neg (fun h => by have h1 : 1 ≤ d i := h.1; omega)]
  have hu_zero : ∀ i, d i = 0 → u i = 0 := by
    intro i h0
    show (if 1 ≤ δ (g i) then mask (g i) else 0) = 0
    rw [if_neg (fun h => by have h1 : 1 ≤ d i := h; omega)]
  have hKslot : ∀ i, 128 * d i + 64 * f i + u i = K (g i) := by
    intro i
    show 128 * d i + 64 * f i + u i =
      if δ (g i) = 0 then 0 else 128 * δ (g i) + 64 * (if g i ∈ b₁ then 1 else 0) + mask (g i)
    by_cases h0 : d i = 0
    · rw [if_pos h0, hf_zero i h0, hu_zero i h0, h0]
    · have h1 : 1 ≤ d i := by omega
      rw [if_neg h0, hf_pos i h1, hu_pos i h1]
  have hubit : ∀ (i : Fin 5) (t : Fin 6), (u i).testBit t.val = true ↔
      (1 ≤ d i ∧ g i ∈ S (ρ t)) := by
    intro i t
    by_cases h0 : d i = 0
    · rw [hu_zero i h0, Nat.zero_testBit]
      constructor
      · intro h; exact absurd h Bool.false_ne_true
      · rintro ⟨h1, -⟩; omega
    · have h1 : 1 ≤ d i := by omega
      rw [hu_pos i h1, hmask_bit, decide_eq_true_eq]
      exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  have hpop : ∀ v, (univ.filter fun t : Fin 6 => (mask v).testBit t.val = true).card =
      (univ.filter fun c : Fin 6 => v ∈ S c).card := by
    intro v
    have h1 : (univ.filter fun t : Fin 6 => (mask v).testBit t.val = true) =
        univ.filter fun t : Fin 6 => v ∈ S (ρ t) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, hmask_bit, decide_eq_true_eq]
    rw [h1, card_filter, card_filter]
    exact Equiv.sum_comp ρ fun c => if v ∈ S c then 1 else 0
  have hSσ : ∀ t : Fin 6, (S (ρ t)).card ≤ σ t := fun t => (hScard (ρ t)).trans (hσ t)
  -- the premises of the schedule statement
  have P_ord : ∀ i j : Fin 5, i ≤ j →
      128 * d j + 64 * f j + u j ≤ 128 * d i + 64 * f i + u i := by
    intro i j hij
    rw [hKslot, hKslot]
    exact he _ _ (Fin.le_def.mpr (Fin.le_def.mp hij))
  have P_fu : ∀ i, f i ≤ 1 ∧ u i < 64 := by
    intro i
    by_cases h0 : d i = 0
    · rw [hf_zero i h0, hu_zero i h0]; omega
    · have h1 : 1 ≤ d i := by omega
      rw [hf_pos i h1, hu_pos i h1]
      refine ⟨?_, hmask_lt _⟩
      split_ifs <;> omega
  have P_zero : ∀ i, d i = 0 → f i = 0 ∧ u i = 0 := fun i h0 => ⟨hf_zero i h0, hu_zero i h0⟩
  have P_pos : ∀ i, 1 ≤ d i →
      d i + f i + (univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card = 3 := by
    intro i h1
    rw [hf_pos i h1, hu_pos i h1, hpop]
    have h3 := hd3 (g i)
    have h4 : d3 (g i) ≤ 3 := hdeg (g i)
    have h5 : d i = 3 - d3 (g i) := rfl
    omega
  have P_sumd : ∑ i, d i = 5 := by
    have h1 : ∑ i : Fin 5, δ (g i) = ∑ v ∈ univ.image g, δ v :=
      (sum_image fun i _ j _ h => hg_inj h).symm
    have h2 : ∑ v ∈ univ.image g, δ v = ∑ v : Fin 13, δ v := by
      refine sum_subset (subset_univ _) fun v _ hv => ?_
      by_contra h0
      obtain ⟨i, rfl⟩ := hslot v (by omega)
      exact hv (mem_image_of_mem g (mem_univ i))
    show ∑ i : Fin 5, δ (g i) = 5
    rw [h1, h2]
    exact hsumδ
  have P_sumf : ∑ i, f i ≤ 4 := by
    have h1 : ∑ i : Fin 5, f i ≤ ∑ i : Fin 5, (if g i ∈ b₁ then 1 else 0) :=
      sum_le_sum fun i _ => by
        show (if 1 ≤ δ (g i) ∧ g i ∈ b₁ then 1 else 0) ≤ if g i ∈ b₁ then 1 else 0
        split_ifs with h1 h2 <;> first | omega | exact absurd h1.2 h2
    have h2 : (univ.filter fun i : Fin 5 => g i ∈ b₁).card ≤ b₁.card :=
      card_le_card_of_injOn g (fun i hi => mem_coe.mpr (mem_filter.mp (mem_coe.mp hi)).2)
        (hg_inj.injOn)
    rw [card_filter] at h2
    omega
  have P_cap : ∀ t : Fin 6,
      (univ.filter fun i : Fin 5 => (u i).testBit t.val = true).card ≤ σ t := by
    intro t
    have h1 : (univ.filter fun i : Fin 5 => (u i).testBit t.val = true).card ≤
        (S (ρ t)).card :=
      card_le_card_of_injOn g
        (fun i hi => mem_coe.mpr ((hubit i t).mp (mem_filter.mp (mem_coe.mp hi)).2).2)
        (hg_inj.injOn)
    exact h1.trans (hSσ t)
  obtain ⟨a, s, hC1, hC2, hC3⟩ := hsched d f u P_ord P_fu P_zero P_pos P_sumd P_sumf P_cap
  -- data for the matching engine
  let need : Fin 13 → ℕ := fun v => 2 * δ v - (if v = g s ∧ v ∈ b₁ then 1 else 0)
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    (univ.filter fun i : Fin 5 => (a i).testBit t.val = true).image g
  have hmemA : ∀ (t : Fin 6) (i : Fin 5), g i ∈ A t ↔ (a i).testBit t.val = true := by
    intro t i
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := mem_image.mp h
      rw [← hg_inj hji]; exact (mem_filter.mp hj).2
    · intro h; exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hAslot : ∀ (t : Fin 6) (v : Fin 13), v ∈ A t →
      ∃ i : Fin 5, g i = v ∧ (a i).testBit t.val = true := by
    intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact ⟨i, rfl, (mem_filter.mp hi).2⟩
  have hneed_slot : ∀ i : Fin 5, 1 ≤ d i →
      need (g i) = 2 * d i - (if i = s then f i else 0) := by
    intro i h1
    show 2 * δ (g i) - (if g i = g s ∧ g i ∈ b₁ then 1 else 0) =
      2 * d i - (if i = s then f i else 0)
    by_cases his : i = s
    · rw [if_pos his, hf_pos i h1]
      have : (if g i = g s ∧ g i ∈ b₁ then 1 else 0) = (if g i ∈ b₁ then 1 else 0) :=
        if_congr (and_iff_right (congrArg g his)) rfl rfl
      rw [this]
    · rw [if_neg his, if_neg (fun h => his (hg_inj h.1))]
  have hneed : ∀ v : Fin 13, need v ≤ (univ.filter fun t : Fin 6 => v ∈ A t).card := by
    intro v
    by_cases hv : 1 ≤ δ v
    · obtain ⟨i, rfl⟩ := hslot v hv
      rw [hneed_slot i hv]
      have h1 : (univ.filter fun t : Fin 6 => g i ∈ A t) =
          univ.filter fun t : Fin 6 => (a i).testBit t.val = true := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA]
      rw [h1]; exact hC2 i
    · have h0 : need v = 0 := by
        show 2 * δ v - (if v = g s ∧ v ∈ b₁ then 1 else 0) = 0
        omega
      omega
  have hfut : ∀ (t : Fin 6) (i : Fin 5),
      (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ g i ∈ A t').card =
      (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card := by
    intro t i
    congr 1
    ext t'
    simp only [mem_filter, mem_univ, true_and, hmemA, Fin.lt_def]
  have hstair : ∀ t : Fin 6, ∃ (r : ℕ) (fe : Fin r → Fin 13),
      Function.Injective fe ∧ A t = Finset.univ.image fe ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ fe i ∉ S (ρ t')).card
          (need (fe i) - 1 -
            (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ fe i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ fe i ∈ e).filter fun e =>
            Disjoint e (S (ρ t))).card := by
    intro t
    let score : Fin 13 → ℕ := fun v =>
      12 - 2 * (L3.filter fun b => v ∈ b).card - (if v ∈ b₁ then 1 else 0) - (S (ρ t)).card -
        (need v - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card)
    have hcnt : ∀ b : ℕ, ((A t).filter fun v => score v ≤ b).card ≤ b := by
      intro b
      by_cases hb : 5 ≤ b
      · have h1 : ((A t).filter fun v => score v ≤ b).card ≤ (A t).card := card_filter_le _ _
        have h2 : (A t).card ≤
            (univ.filter fun i : Fin 5 => (a i).testBit t.val = true).card := card_image_le
        have h3 : (univ.filter fun i : Fin 5 => (a i).testBit t.val = true).card ≤
            (univ : Finset (Fin 5)).card := card_filter_le _ _
        rw [card_univ, Fintype.card_fin] at h3
        omega
      · have hb5 : b < 5 := by omega
        have hsub : ((A t).filter fun v => score v ≤ b) ⊆
            (univ.filter fun i : Fin 5 => (a i).testBit t.val = true ∧
              6 + 2 * d i - f i - σ t - (2 * d i - (if i = s then f i else 0) - 1 -
                (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card) ≤
                  b).image g := by
          intro v hv
          obtain ⟨hvA, hsc⟩ := mem_filter.mp hv
          obtain ⟨i, rfl, hai⟩ := hAslot t v hvA
          refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hai, ?_⟩, rfl⟩
          have h1 : 1 ≤ d i := (hC1 i t hai).2
          have hfi := hf_pos i h1
          have hSle := hSσ t
          have hd : (L3.filter fun b => g i ∈ b).card ≤ 3 := hdeg (g i)
          have hdd : d i = 3 - (L3.filter fun b => g i ∈ b).card := rfl
          have hsc' : 12 - 2 * (L3.filter fun b => g i ∈ b).card -
              (if g i ∈ b₁ then 1 else 0) - (S (ρ t)).card -
              (need (g i) - 1 -
                (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ g i ∈ A t').card) ≤ b := hsc
          rw [hneed_slot i h1, hfut t i] at hsc'
          omega
        have h1 := card_le_card hsub
        have h2 : ((univ.filter fun i : Fin 5 => (a i).testBit t.val = true ∧
              6 + 2 * d i - f i - σ t - (2 * d i - (if i = s then f i else 0) - 1 -
                (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card) ≤
                  b).image g).card ≤ _ := card_image_le
        have h3 := hC3 t ⟨b, hb5⟩
        exact h1.trans (h2.trans h3)
    obtain ⟨r, fe, hinj, himg, hsc⟩ := exists_staircase_enum (A t) score hcnt
    refine ⟨r, fe, hinj, himg, fun i => ?_⟩
    have hfeA : fe i ∈ A t := by rw [himg]; exact mem_image_of_mem fe (mem_univ i)
    obtain ⟨j, hj, haj⟩ := hAslot t (fe i) hfeA
    have hnotS : fe i ∉ S (ρ t) := by
      rw [← hj]
      intro hin
      have hu := hC1 j t haj
      have hbit : (u j).testBit t.val = true := (hubit j t).mpr ⟨hu.2, hin⟩
      rw [hu.1] at hbit
      exact Bool.false_ne_true hbit
    have hav := avail_lb_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (ρ t)) (fe i) hnotS
    rw [← hL3def] at hav
    have hs : i.1 + 1 ≤ 12 - 2 * (L3.filter fun b => fe i ∈ b).card -
        (if fe i ∈ b₁ then 1 else 0) - (S (ρ t)).card -
        (need (fe i) - 1 -
          (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ fe i ∈ A t').card) := hsc i
    omega
  obtain ⟨N0', hsub', hmatch', hdisjS', hpdisj', hcov'⟩ :=
    build_precover_dynamic_future L S (fun t => ρ t) ρ.injective need A hneed hstair
  -- extend to seven colours, colour 6 empty
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    if h : c.val < 6 then N0' ⟨c.val, h⟩ else ∅
  have hN0cast : ∀ c : Fin 6, N0 c.castSucc = N0' c := by
    intro c
    show (if h : (c.castSucc : Fin 7).val < 6 then N0' ⟨(c.castSucc : Fin 7).val, h⟩ else ∅) =
      N0' c
    rw [dif_pos (show (c.castSucc : Fin 7).val < 6 from c.2)]
    rfl
  have hN0cases : ∀ c : Fin 7, N0 c = ∅ ∨ ∃ c' : Fin 6, c = c'.castSucc ∧ N0 c = N0' c' := by
    intro c
    by_cases h : c.val < 6
    · right
      refine ⟨⟨c.val, h⟩, Fin.ext rfl, ?_⟩
      show (if h : c.val < 6 then N0' ⟨c.val, h⟩ else ∅) = N0' ⟨c.val, h⟩
      rw [dif_pos h]
    · left
      show (if h : c.val < 6 then N0' ⟨c.val, h⟩ else ∅) = ∅
      rw [dif_neg h]
  have hres : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card + need v ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
    intro v
    have h1 := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e)
      (univ.biUnion N0)
    have h2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
      apply card_le_card
      apply inter_subset_inter (Subset.refl _)
      intro e he
      obtain ⟨c, -, hc⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨c.castSucc, mem_univ _, by rw [hN0cast]; exact hc⟩
    have h3 := hcov' v
    omega
  have hneed_def : ∀ v : Fin 13, need v =
      2 * (3 - (L3.filter fun b => v ∈ b).card) - (if v = g s ∧ v ∈ b₁ then 1 else 0) :=
    fun _ => rfl
  refine ⟨N0, g s, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rcases hN0cases c with h | ⟨c', -, h⟩
    · rw [h]; exact empty_subset _
    · rw [h]; exact hsub' c'
  · intro c
    rcases hN0cases c with h | ⟨c', -, h⟩
    · rw [h]; intro e₁ h1; exact absurd h1 (notMem_empty _)
    · rw [h]; exact hmatch' c'
  · intro B e he
    rcases hN0cases (c3 B) with h | ⟨c', hc', h⟩
    · rw [h] at he; exact absurd he (notMem_empty _)
    · rw [h] at he
      have hBS : B.1 ⊆ S c' := fun x hx => (hmemS7 _ x).mpr ⟨B, hc', hx⟩
      exact (disjoint_of_subset_right hBS (hdisjS' c' e he)).symm
  · intro c₁ c₂ hne
    rcases hN0cases c₁ with h1 | ⟨c1', hc1, h1⟩
    · rw [h1]; exact disjoint_empty_left _
    · rcases hN0cases c₂ with h2 | ⟨c2', hc2, h2⟩
      · rw [h2]; exact disjoint_empty_right _
      · rw [h1, h2]
        exact hpdisj' c1' c2' (fun h => hne (by rw [hc1, hc2, h]))
  · show (if h : (6 : Fin 7).val < 6 then N0' ⟨(6 : Fin 7).val, h⟩ else ∅) = ∅
    exact dif_neg (by decide)
  · intro v hv
    have h1 := hres v
    have h2 := hdeg12 v
    have h3 := hneed_def v
    have h4 : (if v = g s ∧ v ∈ b₁ then 1 else 0) ≤ (if v ∈ b₁ then 1 else 0) := by
      split_ifs with h5 h6 <;> first | omega | exact absurd h5.2 h6
    have h5 : (if v ∈ b₁ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · rintro v hv hvs ⟨b, hbL, hb4, hvb⟩
    have hbb : b = b₁ := by
      by_contra hne
      have := hb3 b hbL hne
      omega
    rw [hbb] at hvb
    have h1 := hres v
    have h2 := hdeg12 v
    have h3 := hneed_def v
    rw [if_pos hvb] at h2
    rw [if_neg (fun h => hvs h.1)] at h3
    omega

end E19H42Sched

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-- Schedule for round sizes `(6,6,6,6,6,0)` (colour classes `(2,2,2,2,2,0)`): at most five slots, sorted by `128 d + 64 f + u`; output the round masks `a` and the slot `s` with reduced demand. -/
def H1 : Prop := ∀ (d f u : Fin 5 → ℕ),
  (∀ i j : Fin 5, i ≤ j → 128 * d j + 64 * f j + u j ≤ 128 * d i + 64 * f i + u i) →
  (∀ i, f i ≤ 1 ∧ u i < 64) →
  (∀ i, d i = 0 → f i = 0 ∧ u i = 0) →
  (∀ i, 1 ≤ d i →
    d i + f i + (Finset.univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card = 3) →
  ∑ i, d i = 5 →
  ∑ i, f i ≤ 4 →
  (∀ t : Fin 6, (Finset.univ.filter fun i : Fin 5 => (u i).testBit t.val = true).card ≤
    (if t.val < 5 then 6 else 0)) →
  ∃ (a : Fin 5 → ℕ) (s : Fin 5),
    (∀ (i : Fin 5) (t : Fin 6), (a i).testBit t.val = true →
      (u i).testBit t.val = false ∧ 1 ≤ d i) ∧
    (∀ i : Fin 5, 2 * d i - (if i = s then f i else 0) ≤
      (Finset.univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card) ∧
    (∀ (t : Fin 6) (b : Fin 5), (Finset.univ.filter fun i : Fin 5 => (a i).testBit t.val = true ∧
      6 + 2 * d i - f i - (if t.val < 5 then 6 else 0) - (2 * d i - (if i = s then f i else 0) - 1 -
        (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card) ≤
          b.val).card ≤ b.val)

/-- Schedule for round sizes `(6,6,6,6,3,3)` (colour classes `(2,2,2,2,1,1)`), same format as `H1`. -/
def H2 : Prop := ∀ (d f u : Fin 5 → ℕ),
  (∀ i j : Fin 5, i ≤ j → 128 * d j + 64 * f j + u j ≤ 128 * d i + 64 * f i + u i) →
  (∀ i, f i ≤ 1 ∧ u i < 64) →
  (∀ i, d i = 0 → f i = 0 ∧ u i = 0) →
  (∀ i, 1 ≤ d i →
    d i + f i + (Finset.univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card = 3) →
  ∑ i, d i = 5 →
  ∑ i, f i ≤ 4 →
  (∀ t : Fin 6, (Finset.univ.filter fun i : Fin 5 => (u i).testBit t.val = true).card ≤
    (if t.val < 4 then 6 else 3)) →
  ∃ (a : Fin 5 → ℕ) (s : Fin 5),
    (∀ (i : Fin 5) (t : Fin 6), (a i).testBit t.val = true →
      (u i).testBit t.val = false ∧ 1 ≤ d i) ∧
    (∀ i : Fin 5, 2 * d i - (if i = s then f i else 0) ≤
      (Finset.univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card) ∧
    (∀ (t : Fin 6) (b : Fin 5), (Finset.univ.filter fun i : Fin 5 => (a i).testBit t.val = true ∧
      6 + 2 * d i - f i - (if t.val < 4 then 6 else 3) - (2 * d i - (if i = s then f i else 0) - 1 -
        (Finset.univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card) ≤
          b.val).card ≤ b.val)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro hA hB L L3 hsize hlin hcov hL3 _ hb₁ex hdeg c3 hproper hc6 hbal
  obtain ⟨b₁, hb₁L, hb₁4, hb3⟩ := hb₁ex
  have hb₁L3 : b₁ ∈ L3 := Finset.mem_filter.mpr ⟨hb₁L, by omega⟩
  have hcol6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = b₁ := by
    intro A
    rw [hc6 A]
    constructor
    · intro h4
      by_contra hne
      have h1 := hb3 A.1 (Finset.mem_filter.mp A.2).1 hne
      omega
    · intro h; rw [h]; exact hb₁4
  obtain ⟨ρ, hρ⟩ := E19H42Sched.shape_cases
    (fun c : Fin 6 => (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card)
    (fun c => hbal _) (E19H42Sched.class_sum L3 hL3 b₁ hb₁L3 c3 hcol6)
  rcases hρ with hσ | hσ
  · exact E19H42Sched.bridge L L3 rfl hsize hlin hcov hL3 b₁ hb₁L hb₁4 hb3 hdeg c3 hproper
      hcol6 ρ _ hσ hA
  · exact E19H42Sched.bridge L L3 rfl hsize hlin hcov hL3 b₁ hb₁L hb₁4 hb3 hdeg c3 hproper
      hcol6 ρ _ hσ hB

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
