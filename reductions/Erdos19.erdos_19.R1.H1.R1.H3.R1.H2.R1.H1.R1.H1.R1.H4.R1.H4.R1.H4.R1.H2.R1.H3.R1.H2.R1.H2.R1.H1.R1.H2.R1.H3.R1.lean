import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace E19K7L2

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

private lemma staircase_matching (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2) :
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
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : Block13 := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset Block13 := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : Block13) : Block13 := if e ⊆ A' then e else e \ A'
      let BAD : Block13 := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mem_filter.mp h1).1
            have he2 := hE2 e₂ (mem_filter.mp h2).1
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
      have hvw_E : ({v, w} : Block13) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset Block13 := insert ({v, w} : Block13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Block13) e := fun e he =>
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
              have hpair : ({u, w} : Block13) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset Block13 := insert ({v, w} : Block13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Block13) e := fun e he =>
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

private lemma build_precover_dynamic_future (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Block13)
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by
      ext t'; simp
    rw [hfilt]
    have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : Block13 → Fin m := fun e =>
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
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono (by change n < a.1; omega)
            change n ≤ (emb a').1 at h1; change (emb a').1 < (emb a).1 at h2; omega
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
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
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
    let M' : Fin (s + 1) → Finset Block13 := fun i =>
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

private lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (s : Fin 13)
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

private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) → Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j => simp only [toFun, Fin.cases_succ] at hab; exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_zero]; exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_succ]; exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

private lemma exists_staircase_enum (At : Block13) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Block13 := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega

set_option maxHeartbeats 2000000 in
private lemma close_of_k_sweep_singleton (L : Finset Block13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k → Finset Block13)
    (_hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_last : N0 c_last = ∅)
    (hrem_all : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c_last → ∀ v ∈ A.1, v ≠ s0 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem0 (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card
  let Slast : Block13 := Finset.univ.filter fun v => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1
  let T0 : Block13 := Finset.univ.filter fun v => v ∉ Slast ∧ rem0 v = 13 - k
  let Eavail : Finset Block13 := (L2 \ Finset.univ.biUnion N0).filter fun e => e ⊆ T0
  let IsMatch (Mset : Finset Block13) : Prop :=
    Mset ⊆ Eavail ∧ ∀ e₁ ∈ Mset, ∀ e₂ ∈ Mset, e₁ ≠ e₂ → Disjoint e₁ e₂
  have hQ_ex : ∃ m, ∃ Mset, IsMatch Mset ∧ Mset.card = m :=
    ⟨0, ∅, ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
  have hQ_bd : ∀ m, (∃ Mset, IsMatch Mset ∧ Mset.card = m) → m ≤ Eavail.card := by
    rintro m ⟨Mset, ⟨hsub, _⟩, rfl⟩; exact card_le_card hsub
  have hmax : ∃ Mlast, IsMatch Mlast ∧ ∀ M', IsMatch M' → M'.card ≤ Mlast.card := by
    let S := (Finset.range (Eavail.card + 1)).filter fun m => ∃ Mset, IsMatch Mset ∧ Mset.card = m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨Mlast, hML, hMcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨Mlast, hML, fun M' hM' => ?_⟩
    have hm' : M'.card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M', hM', rfl⟩)), M', hM', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨Mlast, ⟨hMl_sub, hMl_match⟩, hMl_max⟩ := hmax
  let N : Fin k → Finset Block13 := fun c => if c = c_last then Mlast else N0 c
  have hN_bi : Finset.univ.biUnion N = Finset.univ.biUnion N0 ∪ Mlast := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, N]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with hcl
      · exact Or.inr hc
      · exact Or.inl ⟨c, hc⟩
    · rintro (⟨c, hc⟩ | he)
      · by_cases hcl : c = c_last
        · subst hcl; rw [hN0_last] at hc; exact absurd hc (notMem_empty _)
        · exact ⟨c, by rw [if_neg hcl]; exact hc⟩
      · exact ⟨c_last, by rw [if_pos rfl]; exact he⟩
  have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ h1 e₂ h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
    · exact hMl_match e₁ h1 e₂ h2 hne
    · exact hN0_match c e₁ h1 e₂ h2 hne
  have hN_disjB : ∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e := by
    intro A e he; dsimp only [N] at he; split_ifs at he with hcl
    · refine disjoint_right.mpr fun v hve hvA => ?_
      have hvT0 : v ∈ T0 := (mem_filter.mp (hMl_sub he)).2 hve
      exact (mem_filter.mp hvT0).2.1 (mem_filter.mpr ⟨mem_univ _, A, hcl, hvA⟩)
    · exact hN0_disjB A e he
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le0 : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem0 v := fun v => by
    rw [hN_bi]
    exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
  apply hnoMAF
  refine ⟨k, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have h1 := hM_le0 v; have h2 := hrem_all v; dsimp only [rem0] at h1; omega
  · let Tset := Finset.univ.filter fun v : Fin 13 =>
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    refine star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) Tset s0 ?_
    intro e he heT
    by_contra hs0not
    have heM2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    rw [hN_bi] at henotN
    have henotN0 : e ∉ Finset.univ.biUnion N0 := fun h => henotN (mem_union_left _ h)
    have henotMl : e ∉ Mlast := fun h => henotN (mem_union_right _ h)
    have heL2 : e ∈ L2 := mem_filter.mpr ⟨hML (mem_filter.mp heM2).1, (mem_filter.mp heM2).2⟩
    have he_sub_T0 : e ⊆ T0 := by
      intro v hve
      have hvT : v ∈ Tset := heT hve
      have h13 := (mem_filter.mp hvT).2
      have hvs0 : v ≠ s0 := fun h => hs0not (h ▸ hve)
      have hrem0_eq : rem0 v = 13 - k := by
        have h1 := hM_le0 v; have h2 := hrem_all v; dsimp only [rem0] at h1 ⊢; omega
      refine mem_filter.mpr ⟨mem_univ _, ?_, hrem0_eq⟩
      intro hvSl
      obtain ⟨A, hAc, hvA⟩ := (mem_filter.mp hvSl).2
      have := hrem_Slast A hAc v hvA hvs0
      change rem0 v ≤ 12 - k at this; omega
    have he_av : e ∈ Eavail := mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2, henotN0⟩, he_sub_T0⟩
    have he_disj_Ml : ∀ e' ∈ Mlast, Disjoint e e' := by
      intro e' he'
      refine disjoint_left.mpr fun v hve hve' => ?_
      have hvT : v ∈ Tset := heT hve
      have h13 := (mem_filter.mp hvT).2
      have he'L2 : e' ∈ L2 := (mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).1
      have he'notN0 : e' ∉ Finset.univ.biUnion N0 := (mem_sdiff.mp (mem_filter.mp (hMl_sub he')).1).2
      have hEv_in : e' ∈ (L.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1, (mem_filter.mp he'L2).2, hve'⟩, he'notN0⟩
      have hEv_not : e' ∉ (M.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N := by
        intro hh; exact (mem_sdiff.mp hh).2 (by rw [hN_bi]; exact mem_union_right _ he')
      have hssub : ((M.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N) ⊂
          ((L.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N0) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => hEv_not (h ▸ hEv_in)⟩
        rw [hN_bi]; exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
      have hlt := card_lt_card hssub
      have := hrem_all v; omega
    have hM' : IsMatch (insert e Mlast) := by
      refine ⟨insert_subset he_av hMl_sub, fun e1 h1 e2 h2 hne => ?_⟩
      rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact he_disj_Ml e2 h2'
      · exact (he_disj_Ml e1 h1').symm
      · exact hMl_match e1 h1' e2 h2' hne
    have hle := hMl_max (insert e Mlast) hM'
    rw [card_insert_of_notMem henotMl] at hle; omega

private def ResEdge {N : ℕ} (cap f : Fin N → Fin N → ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v ∨ 0 < f v u

private def netFlow {N : ℕ} (f : Fin N → Fin N → ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N, (f x y : ℤ)) - (∑ y : Fin N, (f y x : ℤ))

private noncomputable def augOne {N : ℕ} (cap f : Fin N → Fin N → ℕ) (u v : Fin N) :
    Fin N → Fin N → ℕ :=
  if f u v < cap u v then
    fun a b => if a = u ∧ b = v then f a b + 1 else f a b
  else
    fun a b => if a = v ∧ b = u then f a b - 1 else f a b

private lemma augOne_le {N : ℕ} (cap f : Fin N → Fin N → ℕ) (hcap : ∀ a b, f a b ≤ cap a b)
    (u v : Fin N) (a b : Fin N) : augOne cap f u v a b ≤ cap a b := by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]; split_ifs with h2
    · rcases h2 with ⟨rfl, rfl⟩; omega
    · exact hcap a b
  · rw [if_neg hlt]; split_ifs
    · have := hcap a b; omega
    · exact hcap a b

private lemma augOne_eq_other {N : ℕ} (cap f : Fin N → Fin N → ℕ) (u v a b : Fin N)
    (h1 : ¬ (a = u ∧ b = v)) (h2 : ¬ (a = v ∧ b = u)) :
    augOne cap f u v a b = f a b := by
  dsimp only [augOne]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]; rw [if_neg h1]
  · rw [if_neg hlt]; rw [if_neg h2]

private lemma augOne_netFlow {N : ℕ} (cap f : Fin N → Fin N → ℕ)
    (u v : Fin N) (huv : ResEdge cap f u v) (x : Fin N) :
    netFlow (augOne cap f u v) x =
      netFlow f x + (if x = u then (1 : ℤ) else 0) - (if x = v then (1 : ℤ) else 0) := by
  dsimp only [augOne, netFlow]
  by_cases hlt : f u v < cap u v
  · rw [if_pos hlt]
    have hsum1 : ∑ y : Fin N, ((if x = u ∧ y = v then f x y + 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N, (f x y : ℤ)) + (if x = u then 1 else 0) := by
      have h1 : ∀ y : Fin N, ((if x = u ∧ y = v then f x y + 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) + (if x = u ∧ y = v then 1 else 0) := fun y => by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib]
      congr 1
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N, ((if y = u ∧ x = v then f y x + 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N, (f y x : ℤ)) + (if x = v then 1 else 0) := by
      have h1 : ∀ y : Fin N, ((if y = u ∧ x = v then f y x + 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) + (if y = u ∧ x = v then 1 else 0) := fun y => by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib]
      congr 1
      by_cases hxv : x = v
      · subst hxv; simp
      · simp [hxv]
    rw [hsum1, hsum2]; ring
  · rw [if_neg hlt]
    have hpos : 0 < f v u := huv.resolve_left hlt
    have hsum1 : ∑ y : Fin N, ((if x = v ∧ y = u then f x y - 1 else f x y : ℕ) : ℤ) =
        (∑ y : Fin N, (f x y : ℤ)) - (if x = v then 1 else 0) := by
      have h1 : ∀ y : Fin N, ((if x = v ∧ y = u then f x y - 1 else f x y : ℕ) : ℤ) =
          (f x y : ℤ) - (if x = v ∧ y = u then 1 else 0) := fun y => by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; omega
        · omega
      rw [sum_congr rfl fun y _ => h1 y, sum_sub_distrib]
      congr 1
      by_cases hxv : x = v
      · subst hxv; simp
      · simp [hxv]
    have hsum2 : ∑ y : Fin N, ((if y = v ∧ x = u then f y x - 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N, (f y x : ℤ)) - (if x = u then 1 else 0) := by
      have h1 : ∀ y : Fin N, ((if y = v ∧ x = u then f y x - 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) - (if y = v ∧ x = u then 1 else 0) := fun y => by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; omega
        · omega
      rw [sum_congr rfl fun y _ => h1 y, sum_sub_distrib]
      congr 1
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    rw [hsum1, hsum2]; ring

private noncomputable def augPath {N : ℕ} (cap f : Fin N → Fin N → ℕ) :
    List (Fin N) → (Fin N → Fin N → ℕ)
  | [] => f
  | [_] => f
  | u :: v :: rest => augPath cap (augOne cap f u v) (v :: rest)

private def IsResPath {N : ℕ} (cap f : Fin N → Fin N → ℕ) : List (Fin N) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => ResEdge cap f u v ∧ IsResPath cap f (v :: rest)

private lemma isResPath_augOne_tail {N : ℕ} (cap f : Fin N → Fin N → ℕ)
    (u v : Fin N) (rest : List (Fin N)) (hnd : (u :: v :: rest).Nodup)
    (hp : IsResPath cap f (v :: rest)) :
    IsResPath cap (augOne cap f u v) (v :: rest) := by
  have hu_notin : u ∉ v :: rest := (List.nodup_cons.mp hnd).1
  suffices h : ∀ (l : List (Fin N)), u ∉ l → IsResPath cap f l → IsResPath cap (augOne cap f u v) l from
    h (v :: rest) hu_notin hp
  intro l
  induction l with
  | nil => intro _ h; exact h
  | cons a t ih =>
    cases t with
    | nil => intro _ _; trivial
    | cons b t' =>
      intro hnu ⟨hab, hrest⟩
      have hau : a ≠ u := fun h => hnu (h ▸ List.mem_cons_self)
      have hbu : b ≠ u := fun h => hnu (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
      have hab' : ResEdge cap (augOne cap f u v) a b := by
        dsimp only [ResEdge] at hab ⊢
        rw [augOne_eq_other cap f u v a b (fun h => hau h.1) (fun h => hbu h.2),
            augOne_eq_other cap f u v b a (fun h => hbu h.1) (fun h => hau h.2)]
        exact hab
      exact ⟨hab', ih (fun h => hnu (List.mem_cons_of_mem _ h)) hrest⟩

private lemma augPath_spec {N : ℕ} (cap : Fin N → Fin N → ℕ) :
    ∀ (p : List (Fin N)) (f : Fin N → Fin N → ℕ) (a b : Fin N),
      (∀ x y, f x y ≤ cap x y) →
      p.Nodup → IsResPath cap f p → p.head? = some a → p.getLast? = some b →
      (∀ x y, augPath cap f p x y ≤ cap x y) ∧
      ∀ x : Fin N, netFlow (augPath cap f p) x =
        netFlow f x + (if x = a then (1 : ℤ) else 0) - (if x = b then (1 : ℤ) else 0) := by
  intro p
  induction p with
  | nil => intro _ _ _ _ _ hp; cases hp
  | cons u t ih =>
    cases t with
    | nil =>
      intro f a b hcap _ _ hhd hlt
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hhd; subst hlt
      exact ⟨hcap, fun x => by dsimp only [augPath]; ring⟩
    | cons v rest =>
      intro f a b hcap hnd ⟨huv, hrest⟩ hhd hlt
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hlt' : (v :: rest).getLast? = some b := by
        simpa [List.getLast?_cons_cons] using hlt
      have hcap1 := augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hrest1 := isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2, hnet2⟩ := ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2, fun x => ?_⟩
      dsimp only [augPath]
      rw [hnet2 x, augOne_netFlow cap f u v huv x]
      ring

private lemma exists_nodup_resPath {N : ℕ} (cap f : Fin N → Fin N → ℕ) (a b : Fin N)
    (hex : ∃ p : List (Fin N), IsResPath cap f p ∧ p.head? = some a ∧ p.getLast? = some b) :
    ∃ p : List (Fin N), p.Nodup ∧ IsResPath cap f p ∧ p.head? = some a ∧ p.getLast? = some b := by
  have hexn : ∃ n : ℕ, ∃ p : List (Fin N), p.length = n ∧ IsResPath cap f p ∧
      p.head? = some a ∧ p.getLast? = some b :=
    let ⟨p, hp⟩ := hex; ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hlen, hres, hhd, hlt⟩ := Nat.find_spec hexn
  refine ⟨p, ?_, hres, hhd, hlt⟩
  by_contra hdup
  have hsplit : ∃ (l₁ l₂ l₃ : List (Fin N)) (x : Fin N), p = l₁ ++ x :: l₂ ++ x :: l₃ := by
    clear hlen hres hhd hlt hex hexn
    induction p with
    | nil => exact absurd List.nodup_nil hdup
    | cons y ys ih =>
      rw [List.nodup_cons] at hdup; push Not at hdup
      by_cases hy : y ∈ ys
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hy
        exact ⟨[], l₂, l₃, y, rfl⟩
      · obtain ⟨l₁, l₂, l₃, x, rfl⟩ := ih (hdup hy)
        exact ⟨y :: l₁, l₂, l₃, x, rfl⟩
  obtain ⟨l₁, l₂, l₃, x, rfl⟩ := hsplit
  let p' := l₁ ++ x :: l₃
  have hlen_lt : p'.length < (l₁ ++ x :: l₂ ++ x :: l₃).length := by
    simp only [p', List.length_append, List.length_cons]; omega
  have hres_app : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ z :: v) → IsResPath cap f (u ++ [z]) ∧ IsResPath cap f (z :: v) := by
    intro u
    induction u with
    | nil => intro v z h; exact ⟨trivial, h⟩
    | cons w ws ih =>
      intro v z h
      cases ws with
      | nil =>
        rcases h with ⟨hwz, hzv⟩
        exact ⟨⟨hwz, trivial⟩, hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2, hrest⟩
        obtain ⟨h1, h2⟩ := ih v z hrest
        exact ⟨⟨hww2, h1⟩, h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ [z]) → IsResPath cap f (z :: v) → IsResPath cap f (u ++ z :: v) := by
    intro u
    induction u with
    | nil => intro v z _ h; exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil =>
        rcases h1 with ⟨hwz, _⟩
        exact ⟨hwz, h2⟩
      | cons w2 ws2 =>
        rcases h1 with ⟨hww2, h1'⟩
        exact ⟨hww2, ih v z h1' h2⟩
  have h12 := hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3 := (hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IsResPath cap f p' := hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head? = some a := by
    cases l₁ with
    | nil =>
      simp only [p', List.nil_append, List.head?_cons] at hhd ⊢; exact hhd
    | cons w ws =>
      simp only [p', List.cons_append, List.head?_cons] at hhd ⊢; exact hhd
  have hlt' : p'.getLast? = some b := by
    have hne1 : (x :: l₃) ≠ [] := List.cons_ne_nil _ _
    have hne2 : (x :: l₂ ++ x :: l₃) ≠ [] := List.cons_ne_nil _ _
    have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast? = (x :: l₃).getLast? := by
      rw [show l₁ ++ x :: l₂ ++ x :: l₃ = (l₁ ++ x :: l₂) ++ x :: l₃ by simp [List.append_assoc],
          List.getLast?_append_of_ne_nil _ hne1]
    rw [List.getLast?_append_of_ne_nil _ hne1, ← h1, hlt]
  have hmin := Nat.find_min' hexn ⟨p', rfl, hres', hhd', hlt'⟩
  omega

private lemma ford_fulkerson_flow_or_cut {N : ℕ} (cap : Fin N → Fin N → ℕ)
    (src sink : Fin N) (hne : src ≠ sink) (T : ℕ) :
    (∃ f : Fin N → Fin N → ℕ,
      (∀ u v, f u v ≤ cap u v) ∧
      (∀ x, x ≠ src → x ≠ sink → netFlow f x = 0) ∧
      (T : ℤ) ≤ netFlow f src) ∨
    (∃ S : Finset (Fin N), src ∈ S ∧ sink ∉ S ∧
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v < T) := by
  let Valid (f : Fin N → Fin N → ℕ) : Prop :=
    (∀ u v, f u v ≤ cap u v) ∧ (∀ x, x ≠ src → x ≠ sink → netFlow f x = 0)
  let M : ℕ := ∑ y : Fin N, cap src y
  have hval_le : ∀ f, Valid f → netFlow f src ≤ (M : ℤ) := fun f ⟨hcap, _⟩ => by
    have h1 : ∑ y : Fin N, (f src y : ℤ) ≤ ∑ y : Fin N, (cap src y : ℤ) :=
      sum_le_sum fun y _ => Int.ofNat_le.mpr (hcap src y)
    have h2 : (0 : ℤ) ≤ ∑ y : Fin N, (f y src : ℤ) := sum_nonneg fun y _ => Int.natCast_nonneg _
    dsimp only [netFlow, M]; push_cast; omega
  have h0 : Valid (fun _ _ => 0) :=
    ⟨fun _ _ => Nat.zero_le _, fun _ _ _ => by simp [netFlow]⟩
  have hdef_ex : ∃ d : ℕ, ∃ f, Valid f ∧ (M : ℤ) - netFlow f src = (d : ℤ) :=
    ⟨M, fun _ _ => 0, h0, by simp [netFlow]⟩
  obtain ⟨f, hVf, hf_min⟩ := Nat.find_spec hdef_ex
  by_cases hreach : ∃ p : List (Fin N), IsResPath cap f p ∧ p.head? = some src ∧ p.getLast? = some sink
  · exfalso
    obtain ⟨p, hnd, hres, hhd, hlt⟩ := exists_nodup_resPath cap f src sink hreach
    obtain ⟨hcap', hnet'⟩ := augPath_spec cap p f src sink hVf.1 hnd hres hhd hlt
    have hVf' : Valid (augPath cap f p) := ⟨hcap', fun x hxs hxt => by
      rw [hnet' x, if_neg hxs, if_neg hxt, hVf.2 x hxs hxt]; ring⟩
    have hsrc' : netFlow (augPath cap f p) src = netFlow f src + 1 := by
      rw [hnet' src, if_pos rfl, if_neg hne]; ring
    have hleM := hval_le _ hVf'
    let d' : ℕ := (M - (netFlow (augPath cap f p) src).toNat)
    have hd'_eq : (M : ℤ) - netFlow (augPath cap f p) src = ((Nat.find hdef_ex - 1 : ℕ) : ℤ) := by
      have hpos : 1 ≤ Nat.find hdef_ex := by omega
      omega
    have hmin := Nat.find_min' hdef_ex ⟨augPath cap f p, hVf', hd'_eq⟩
    omega
  ·
    let S : Finset (Fin N) := Finset.univ.filter fun x =>
      ∃ p : List (Fin N), IsResPath cap f p ∧ p.head? = some src ∧ p.getLast? = some x
    have hsrcS : src ∈ S := mem_filter.mpr ⟨mem_univ _, [src], trivial, rfl, rfl⟩
    have hsinkS : sink ∉ S := fun hs => hreach (mem_filter.mp hs).2
    have hcut_eq : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f u v = cap u v ∧ f v u = 0 := fun u hu v hv => by
      have hv_not : v ∉ S := (mem_sdiff.mp hv).2
      have hno : ¬ ResEdge cap f u v := fun huv => by
        obtain ⟨p, hres, hhd, hlt⟩ := (mem_filter.mp hu).2
        have hres_ext : ∀ (l : List (Fin N)), IsResPath cap f l → l.getLast? = some u →
            IsResPath cap f (l ++ [v]) := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons a t ih =>
            cases t with
            | nil =>
              intro _ hl; simp only [List.getLast?_singleton, Option.some.injEq] at hl
              subst hl; exact ⟨huv, trivial⟩
            | cons b t' =>
              intro ⟨hab, ht⟩ hl
              exact ⟨hab, ih ht (by simpa [List.getLast?_cons_cons] using hl)⟩
        have hhd_ext : (p ++ [v]).head? = some src := by
          cases p with
          | nil => cases hres
          | cons a t => simpa using hhd
        have hlt_ext : (p ++ [v]).getLast? = some v := by
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        exact hv_not (mem_filter.mpr ⟨mem_univ _, p ++ [v], hres_ext p hres hlt, hhd_ext, hlt_ext⟩)
      dsimp only [ResEdge] at hno; push Not at hno
      have hle := hVf.1 u v
      omega
    have hsum_lhs : ∑ x ∈ S, netFlow f x = netFlow f src := by
      rw [← add_sum_erase S (netFlow f) hsrcS]
      have h0s : ∑ x ∈ S.erase src, netFlow f x = 0 :=
        sum_eq_zero fun x hx => hVf.2 x (mem_erase.mp hx).1 (fun h => hsinkS (h ▸ (mem_erase.mp hx).2))
      rw [h0s, add_zero]
    have hsum_rhs : ∑ x ∈ S, netFlow f x =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (cap u v : ℤ) := by
      have h1 : ∑ x ∈ S, netFlow f x =
          (∑ x ∈ S, ∑ y ∈ S, (f x y : ℤ) + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (f x y : ℤ)) -
          (∑ x ∈ S, ∑ y ∈ S, (f y x : ℤ) + ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (f y x : ℤ)) := by
        dsimp only [netFlow]
        rw [sum_sub_distrib]
        congr 1
        · rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
      have hswap : ∑ x ∈ S, ∑ y ∈ S, (f y x : ℤ) = ∑ x ∈ S, ∑ y ∈ S, (f x y : ℤ) := Finset.sum_comm
      rw [h1, hswap]
      have hzero : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (f y x : ℤ) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => by rw [(hcut_eq x hx y hy).2]; rfl
      have hcap_s : ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (f x y : ℤ) =
          ∑ x ∈ S, ∑ y ∈ Finset.univ \ S, (cap x y : ℤ) :=
        sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [(hcut_eq x hx y hy).1]
      rw [hzero, hcap_s]; ring
    by_cases hT : (T : ℤ) ≤ netFlow f src
    · exact Or.inl ⟨f, hVf.1, hVf.2, hT⟩
    · refine Or.inr ⟨S, hsrcS, hsinkS, ?_⟩
      have hcast : ((∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v : ℕ) : ℤ) = netFlow f src := by
        push_cast; rw [← hsum_rhs, hsum_lhs]
      omega

set_option maxHeartbeats 2000000 in
private lemma exists_static_staircase_schedule {m : ℕ} (need : Fin 13 → ℕ)
    (forb : Fin 13 → Finset (Fin m)) (sc : Fin 13 → Fin m → ℕ)
    (hcut : ∀ b : Fin m → ℕ, (∀ c, b c ≤ 13) →
      ∑ v : Fin 13, (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) ≤
      ∑ c : Fin m, b c) :
    ∃ Sch : Fin 13 → Finset (Fin m),
      (∀ v : Fin 13, (Sch v).card = need v) ∧
      (∀ v : Fin 13, Disjoint (Sch v) (forb v)) ∧
      (∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤ b) := by
  let N := 2 + 13 + 13 * m
  let src : Fin N := ⟨0, by omega⟩
  let sink : Fin N := ⟨1, by omega⟩
  let vNode (v : Fin 13) : Fin N := ⟨2 + v.1, by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N := ⟨2 + 13 + 13 * c.1 + k.1, by
    have := c.2; have := k.2; dsimp only [N]; nlinarith⟩
  let T : ℕ := ∑ v : Fin 13, need v
  let cap' : Fin N → Fin N → ℕ := fun x y =>
    if h0 : x.1 = 0 ∧ 2 ≤ y.1 ∧ y.1 < 15 then
      need ⟨y.1 - 2, by have := h0.2.2; omega⟩
    else if h1 : 2 ≤ x.1 ∧ x.1 < 15 ∧ 15 ≤ y.1 then
      let v : Fin 13 := ⟨x.1 - 2, by omega⟩
      let c : Fin m := ⟨(y.1 - 15) / 13, by
        have hy := y.2; have hy15 := h1.2.2; dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ := (y.1 - 15) % 13
      if c ∉ forb v ∧ 1 ≤ sc v c ∧ k + 1 = min 13 (sc v c) then 1 else 0
    else if 15 ≤ x.1 ∧ 15 ≤ y.1 ∧ (x.1 - 15) / 13 = (y.1 - 15) / 13 ∧ x.1 = y.1 + 1 then
      T + 1
    else if 15 ≤ x.1 ∧ y.1 = 1 then
      1
    else 0
  have hcap_src_v : ∀ v : Fin 13, cap' src (vNode v) = need v := fun v => by
    dsimp only [cap', src, vNode]
    rw [dif_pos (by omega)]
    congr 1; apply Fin.ext; simp
  have hcap_src_other : ∀ y : Fin N, (∀ v : Fin 13, y ≠ vNode v) → cap' src y = 0 := fun y hy => by
    dsimp only [cap', src]
    by_cases h0 : 0 = 0 ∧ 2 ≤ y.1 ∧ y.1 < 15
    · exfalso; exact hy ⟨y.1 - 2, by omega⟩ (Fin.ext (by dsimp only [vNode]; omega))
    · rw [dif_neg h0, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hcap_in_src : ∀ x : Fin N, cap' x src = 0 := fun x => by
    dsimp only [cap', src]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) = if c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) then 1 else 0 := by
    intro v c k
    dsimp only [cap', vNode, cNode]
    rw [dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (2 + 13 + 13 * c.1 + k.1 - 15) / 13 = c.1 := by
      have : 2 + 13 + 13 * c.1 + k.1 - 15 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
    have hmod : (2 + 13 + 13 * c.1 + k.1 - 15) % 13 = k.1 := by
      have : 2 + 13 + 13 * c.1 + k.1 - 15 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2 + v.1 - 2, by omega⟩ : Fin 13) = v := Fin.ext (by simp)
    have hc_eq : (⟨(2 + 13 + 13 * c.1 + k.1 - 15) / 13, by
      have hc2 := c.2; have hk2 := k.2; exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = c := Fin.ext hdiv
    simp only [hv_eq, hc_eq, hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k + 1 < 13),
      cap' (cNode c ⟨k + 1, hk⟩) (cNode c ⟨k, by omega⟩) = T + 1 := fun c k hk => by
    dsimp only [cap', cNode]
    rw [dif_neg (by omega), dif_neg (by omega), if_pos]
    have h1 : (2 + 13 + 13 * c.1 + (k + 1) - 15) / 13 = c.1 := by
      have : 2 + 13 + 13 * c.1 + (k + 1) - 15 = (k + 1) + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have h2 : (2 + 13 + 13 * c.1 + k - 15) / 13 = c.1 := by
      have : 2 + 13 + 13 * c.1 + k - 15 = k + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    exact ⟨by omega, by omega, h1.trans h2.symm, by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13), cap' (cNode c k) sink = 1 := fun c k => by
    dsimp only [cap', cNode, sink]
    rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hvNode_inj : Function.Injective vNode := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [vNode] at this; omega)
  have hcNode_inj : ∀ c1 k1 c2 k2, cNode c1 k1 = cNode c2 k2 → c1 = c2 ∧ k1 = k2 := fun c1 k1 c2 k2 h => by
    have hv := congrArg Fin.val h; dsimp only [cNode] at hv
    have h1 : 13 * c1.1 + k1.1 = 13 * c2.1 + k2.1 := by omega
    have hc : c1.1 = c2.1 := by
      have := congrArg (· / 13) h1
      rw [show 13 * c1.1 + k1.1 = k1.1 + 13 * c1.1 by omega,
          show 13 * c2.1 + k2.1 = k2.1 + 13 * c2.1 by omega,
          Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt k1.2, Nat.div_eq_of_lt k2.2] at this; omega
    exact ⟨Fin.ext hc, Fin.ext (by omega)⟩
  have hne_ss : src ≠ sink := fun h => by have := congrArg Fin.val h; dsimp only [src, sink] at this; omega
  rcases ford_fulkerson_flow_or_cut cap' src sink hne_ss T with ⟨f, hf_cap, hf_cons, hf_val⟩ | ⟨S, hsrcS, hsinkS, hcut_lt⟩
  ·
    have hsum_src : ∑ y : Fin N, cap' src y = T := by
      let Vset : Finset (Fin N) := Finset.univ.image vNode
      rw [← sum_subset (subset_univ Vset) (fun y _ hy => hcap_src_other y fun v hv => hy (mem_image.mpr ⟨v, mem_univ v, hv.symm⟩))]
      rw [sum_image (fun a _ b _ h => hvNode_inj h)]
      exact sum_congr rfl fun v _ => hcap_src_v v
    have hsrc_f : ∀ v : Fin 13, f src (vNode v) = need v := fun v => by
      have h1 : ∑ y : Fin N, f src y ≤ T := (sum_le_sum fun y _ => hf_cap src y).trans hsum_src.le
      have h2 : (T : ℤ) ≤ ∑ y : Fin N, (f src y : ℤ) := by
        have h3 : (0 : ℤ) ≤ ∑ y : Fin N, (f y src : ℤ) := sum_nonneg fun y _ => Int.natCast_nonneg _
        dsimp only [netFlow] at hf_val; omega
      have hsum_eq : ∑ y : Fin N, f src y = ∑ y : Fin N, cap' src y := by
        have h2' : T ≤ ∑ y : Fin N, f src y := by exact_mod_cast h2
        omega
      by_contra hne
      have hlt : f src (vNode v) < cap' src (vNode v) := by
        have := hf_cap src (vNode v); rw [hcap_src_v v] at this ⊢; omega
      have hstrict : ∑ y : Fin N, f src y < ∑ y : Fin N, cap' src y :=
        sum_lt_sum (fun y _ => hf_cap src y) ⟨vNode v, mem_univ _, hlt⟩
      omega
    have hvin_zero : ∀ v : Fin 13, ∀ x : Fin N, x ≠ src → f x (vNode v) = 0 := fun v x hxs => by
      have hc0 : cap' x (vNode v) = 0 := by
        dsimp only [cap', vNode]; split_ifs with h1 h2 h3 h4
        · exfalso; exact hxs (Fin.ext h1.1)
        all_goals omega
      have := hf_cap x (vNode v); omega
    have hvout_zero : ∀ v : Fin 13, ∀ y : Fin N, y.1 < 15 → f (vNode v) y = 0 := fun v y hy => by
      have hc0 : cap' (vNode v) y = 0 := by dsimp only [cap', vNode]; split_ifs <;> omega
      have := hf_cap (vNode v) y; omega
    let Sch (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m => ∃ k : Fin 13, f (vNode v) (cNode c k) = 1
    have hf_vc_le1 : ∀ v c k, f (vNode v) (cNode c k) ≤ 1 := fun v c k => by
      have := hf_cap (vNode v) (cNode c k); rw [hcap_vc] at this; split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k, f (vNode v) (cNode c k) = 1 →
        c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) := fun v c k h1 => by
      have := hf_cap (vNode v) (cNode c k); rw [hcap_vc] at this; split_ifs at this with hc
      · exact hc
      · omega
    have hSch_disj : ∀ v : Fin 13, Disjoint (Sch v) (forb v) := fun v =>
      disjoint_left.mpr fun c hc => by
        obtain ⟨k, hk⟩ := (mem_filter.mp hc).2
        exact (hf_vc_uniq v c k hk).1
    have hSch_card : ∀ v : Fin 13, (Sch v).card = need v := fun v => by
      have hv_ne1 : vNode v ≠ src := fun h => by have := congrArg Fin.val h; dsimp only [vNode, src] at this; omega
      have hv_ne2 : vNode v ≠ sink := fun h => by have := congrArg Fin.val h; dsimp only [vNode, sink] at this; omega
      have hcons := hf_cons (vNode v) hv_ne1 hv_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N, f y (vNode v) = need v := by
        rw [← add_sum_erase Finset.univ (fun y => f y (vNode v)) (mem_univ src), hsrc_f v]
        have h0 : ∑ y ∈ Finset.univ.erase src, f y (vNode v) = 0 :=
          sum_eq_zero fun y hy => hvin_zero v y (mem_erase.mp hy).1
        rw [h0, add_zero]
      have hout : ∑ y : Fin N, f (vNode v) y = (Sch v).card := by
        let Cset : Finset (Fin N) := Finset.univ.biUnion fun c : Fin m => Finset.univ.image (cNode c)
        have hsub : ∀ y : Fin N, y ∉ Cset → f (vNode v) y = 0 := fun y hy => by
          by_cases h15 : y.1 < 15
          · exact hvout_zero v y h15
          · exfalso; refine hy (mem_biUnion.mpr ⟨⟨(y.1 - 15) / 13, by
              have := y.2; dsimp only [N] at this; exact Nat.div_lt_of_lt_mul (by omega)⟩,
              mem_univ _, mem_image.mpr ⟨⟨(y.1 - 15) % 13, Nat.mod_lt _ (by omega)⟩, mem_univ _,
              Fin.ext (by dsimp only [cNode]; have := Nat.div_add_mod (y.1 - 15) 13; omega)⟩⟩)
        rw [← sum_subset (subset_univ Cset) (fun y _ hy => hsub y hy)]
        rw [sum_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun y h1 h2 => by
          obtain ⟨k1, _, rfl⟩ := mem_image.mp h1; obtain ⟨k2, _, heq⟩ := mem_image.mp h2
          exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
        have hper_c : ∀ c : Fin m, ∑ y ∈ Finset.univ.image (cNode c), f (vNode v) y =
            if c ∈ Sch v then 1 else 0 := fun c => by
          rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c ∈ Sch v
          · rw [if_pos hc]
            obtain ⟨k0, hk0⟩ := (mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k => f (vNode v) (cNode c k)) (mem_univ k0), hk0]
            have h0 : ∑ k ∈ Finset.univ.erase k0, f (vNode v) (cNode c k) = 0 :=
              sum_eq_zero fun k hk => by
                have hle := hf_vc_le1 v c k
                by_contra hnz
                have h1 : f (vNode v) (cNode c k) = 1 := by omega
                have hk_eq := (hf_vc_uniq v c k h1).2.2
                have hk0_eq := (hf_vc_uniq v c k0 hk0).2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0, add_zero]
          · rw [if_neg hc]
            refine sum_eq_zero fun k _ => ?_
            have hle := hf_vc_le1 v c k
            by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c, k, by omega⟩)
        rw [sum_congr rfl fun c _ => hper_c c, sum_boole, Nat.cast_id]
        congr 1; ext c; simp
      have hcons_nat : ∑ y : Fin N, f (vNode v) y = ∑ y : Fin N, f y (vNode v) := by
        have h1 : ((∑ y : Fin N, f (vNode v) y : ℕ) : ℤ) = ((∑ y : Fin N, f y (vNode v) : ℕ) : ℤ) := by
          push_cast; omega
        exact_mod_cast h1
      omega
    have hstair : ∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤ b := by
      intro c b
      by_cases hb13 : 13 ≤ b
      · exact ((card_le_univ _).trans (by rw [Fintype.card_fin])).trans hb13
      · let B : Finset (Fin N) := (Finset.univ.filter fun k : Fin 13 => k.1 < b).image (cNode c)
        have hB_cons : ∑ x ∈ B, netFlow f x = 0 := sum_eq_zero fun x hx => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          exact hf_cons (cNode c k)
            (fun h => by have := congrArg Fin.val h; dsimp only [cNode, src] at this; omega)
            (fun h => by have := congrArg Fin.val h; dsimp only [cNode, sink] at this; omega)
        have hB_bal : ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y = ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f y x := by
          have h1 : (0 : ℤ) = (∑ x ∈ B, ∑ y ∈ Finset.univ \ B, (f x y : ℤ)) -
              (∑ x ∈ B, ∑ y ∈ Finset.univ \ B, (f y x : ℤ)) := by
            rw [← hB_cons]
            have hsp : ∑ x ∈ B, netFlow f x =
                (∑ x ∈ B, ∑ y ∈ B, (f x y : ℤ) + ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, (f x y : ℤ)) -
                (∑ x ∈ B, ∑ y ∈ B, (f y x : ℤ) + ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, (f y x : ℤ)) := by
              dsimp only [netFlow]; rw [sum_sub_distrib]; congr 1
              · rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
                rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ B)]
              · rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
                rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ B)]
            have hsw : ∑ x ∈ B, ∑ y ∈ B, (f y x : ℤ) = ∑ x ∈ B, ∑ y ∈ B, (f x y : ℤ) := Finset.sum_comm
            rw [hsp, hsw]; ring
          have h2 : ((∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y : ℕ) : ℤ) =
              ((∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f y x : ℕ) : ℤ) := by push_cast; omega
          exact_mod_cast h2
        have hBout_le : ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y ≤ b := by
          have hper_x : ∀ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y ≤ 1 := fun x hx => by
            obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
            have hkb : k.1 < b := (mem_filter.mp hk).2
            have hsink_in : sink ∈ Finset.univ \ B := mem_sdiff.mpr ⟨mem_univ _, fun hs => by
              obtain ⟨k', _, heq⟩ := mem_image.mp hs
              have := congrArg Fin.val heq; dsimp only [cNode, sink] at this; omega⟩
            rw [← add_sum_erase _ _ hsink_in]
            have h0 : ∑ y ∈ (Finset.univ \ B).erase sink, f (cNode c k) y = 0 :=
              sum_eq_zero fun y hy => by
                have hy_ns : y ≠ sink := (mem_erase.mp hy).1
                have hy_nB : y ∉ B := (mem_sdiff.mp (mem_erase.mp hy).2).2
                have hc0 : cap' (cNode c k) y = 0 := by
                  dsimp only [cap', cNode]
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hyk : ∃ k' : Fin 13, k'.1 < b ∧ cNode c k' = y := by
                      have hdiv : (2 + 13 + 13 * c.1 + k.1 - 15) / 13 = c.1 := by
                        have : 2 + 13 + 13 * c.1 + k.1 - 15 = k.1 + 13 * c.1 := by omega
                        rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
                      have hy15 : 15 ≤ y.1 := h3.2.1
                      have hydiv : (y.1 - 15) / 13 = c.1 := h3.2.2.1.symm.trans hdiv
                      have hysucc : 2 + 13 + 13 * c.1 + k.1 = y.1 + 1 := h3.2.2.2
                      have hymod := Nat.div_add_mod (y.1 - 15) 13
                      have hy_eq : y.1 = 15 + 13 * c.1 + (y.1 - 15) % 13 := by omega
                      have hk_pos : 0 < k.1 := by omega
                      refine ⟨⟨k.1 - 1, by omega⟩, by show k.1 - 1 < b; omega, Fin.ext (by dsimp only [cNode]; omega)⟩
                    obtain ⟨k', hk', rfl⟩ := hyk
                    exact hy_nB (mem_image.mpr ⟨k', mem_filter.mpr ⟨mem_univ _, hk'⟩, rfl⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have := hf_cap (cNode c k) y; omega
            rw [h0, add_zero]
            have := hf_cap (cNode c k) sink; rw [hcap_csink] at this; exact this
          calc ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y
              ≤ ∑ _x ∈ B, 1 := sum_le_sum hper_x
            _ = B.card := by simp
            _ ≤ (Finset.univ.filter fun k : Fin 13 => k.1 < b).card := card_image_le
            _ ≤ b := by
              have hsub : (Finset.univ.filter fun k : Fin 13 => k.1 < b).image Fin.val ⊆ Finset.range b :=
                fun n hn => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hn; exact mem_range.mpr (mem_filter.mp hk).2
              rw [← card_image_of_injective _ Fin.val_injective]
              exact (card_le_card hsub).trans (by rw [card_range])
        let Good := (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b
        have hBin_ge : Good.card ≤ ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f y x := by
          rw [Finset.sum_comm]
          have hsub : Good.image vNode ⊆ Finset.univ \ B := fun y hy => by
            obtain ⟨v, _, rfl⟩ := mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _, fun hB => by
              obtain ⟨k, _, heq⟩ := mem_image.mp hB
              have := congrArg Fin.val heq; dsimp only [vNode, cNode] at this; omega⟩
          have h1 : ∑ y ∈ Good.image vNode, ∑ x ∈ B, f y x ≤ ∑ y ∈ Finset.univ \ B, ∑ x ∈ B, f y x :=
            sum_le_sum_of_subset hsub
          have h2 : Good.card ≤ ∑ y ∈ Good.image vNode, ∑ x ∈ B, f y x := by
            rw [sum_image (fun a _ b _ h => hvNode_inj h)]
            calc Good.card = ∑ _v ∈ Good, 1 := by simp
              _ ≤ ∑ v ∈ Good, ∑ x ∈ B, f (vNode v) x := sum_le_sum fun v hv => by
                have hcS : c ∈ Sch v := (mem_filter.mp (mem_filter.mp hv).1).2
                have hscb : sc v c ≤ b := (mem_filter.mp hv).2
                obtain ⟨k, hk⟩ := (mem_filter.mp hcS).2
                have hk_eq := (hf_vc_uniq v c k hk).2.2
                have hk_lt : k.1 < b := by omega
                have hckB : cNode c k ∈ B := mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk_lt⟩, rfl⟩
                calc 1 = f (vNode v) (cNode c k) := hk.symm
                  _ ≤ ∑ x ∈ B, f (vNode v) x := single_le_sum (fun _ _ => Nat.zero_le _) hckB
          exact h2.trans h1
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch, hSch_card, hSch_disj, hstair⟩
  ·
    exfalso
    have hdown : ∀ (c : Fin m) (k : ℕ) (hk : k + 1 < 13),
        cNode c ⟨k + 1, hk⟩ ∈ S → cNode c ⟨k, by omega⟩ ∈ S := fun c k hk hmem => by
      by_contra hnot
      have hcross : T + 1 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap' u v := by
        calc T + 1 = cap' (cNode c ⟨k + 1, hk⟩) (cNode c ⟨k, by omega⟩) := (hcap_chain c k hk).symm
          _ ≤ ∑ v ∈ Finset.univ \ S, cap' (cNode c ⟨k + 1, hk⟩) v :=
              single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
          _ ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap' u v :=
              single_le_sum (f := fun u => ∑ v ∈ Finset.univ \ S, cap' u v) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hprefix : ∀ (c : Fin m) (k1 k2 : Fin 13), k1.1 ≤ k2.1 → cNode c k2 ∈ S → cNode c k1 ∈ S := by
      intro c k1 k2 hle h2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      induction d generalizing k1 k2 with
      | zero => have : k1 = k2 := Fin.ext (by omega); subst this; exact h2
      | succ d ih =>
        have hk' : k1.1 + d + 1 < 13 := by omega
        have hstep : cNode c ⟨k1.1 + d, by omega⟩ ∈ S :=
          hdown c (k1.1 + d) hk' (by convert h2 using 2; apply Fin.ext; simp; omega)
        exact ih k1 ⟨k1.1 + d, by omega⟩ (by simp) hstep (by simp)
    let b (c : Fin m) : ℕ := (Finset.univ.filter fun k : Fin 13 => cNode c k ∈ S).card
    have hb_le13 : ∀ c, b c ≤ 13 := fun c => (card_le_univ _).trans (by rw [Fintype.card_fin])
    have hb_iff : ∀ (c : Fin m) (k : Fin 13), cNode c k ∈ S ↔ k.1 < b c := fun c k => by
      constructor
      · intro hmem
        have hsub : (Finset.univ.filter fun j : Fin 13 => j.1 ≤ k.1) ⊆
            Finset.univ.filter fun j : Fin 13 => cNode c j ∈ S := fun j hj =>
          mem_filter.mpr ⟨mem_univ _, hprefix c j k (mem_filter.mp hj).2 hmem⟩
        have hcard : (Finset.univ.filter fun j : Fin 13 => j.1 ≤ k.1).card = k.1 + 1 := by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13 => j.1 ≤ k.1).image Fin.val = Finset.range (k.1 + 1) := by
            ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
            exact ⟨fun ⟨j, hj, hjn⟩ => by omega, fun hn => ⟨⟨n, by omega⟩, by simp; omega, rfl⟩⟩
          rw [heq, card_range]
        have := card_le_card hsub; dsimp only [b]; omega
      · intro hlt
        by_contra hnot
        have hsub : (Finset.univ.filter fun j : Fin 13 => cNode c j ∈ S) ⊆
            Finset.univ.filter fun j : Fin 13 => j.1 < k.1 := fun j hj => by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hge
          exact hnot (hprefix c k j (by omega) (mem_filter.mp hj).2)
        have hcard : (Finset.univ.filter fun j : Fin 13 => j.1 < k.1).card = k.1 := by
          rw [← card_image_of_injective _ Fin.val_injective]
          have heq : (Finset.univ.filter fun j : Fin 13 => j.1 < k.1).image Fin.val = Finset.range k.1 := by
            ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
            exact ⟨fun ⟨j, hj, hjn⟩ => by omega, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
          rw [heq, card_range]
        have := card_le_card hsub; dsimp only [b] at hlt; omega
    let X : Finset (Fin 13) := Finset.univ.filter fun v : Fin 13 => vNode v ∈ S
    let S_src : Finset (Fin N) := {src}
    let S_v : Finset (Fin N) := X.image vNode
    let S_c : Finset (Fin N) := Finset.univ.biUnion fun c : Fin m =>
      (Finset.univ.filter fun k : Fin 13 => cNode c k ∈ S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v := disjoint_singleton_left.mpr fun h => by
      obtain ⟨v, _, heq⟩ := mem_image.mp h; have := congrArg Fin.val heq; dsimp only [src, vNode] at this; omega
    have hdisj_sc : Disjoint S_src S_c := disjoint_singleton_left.mpr fun h => by
      obtain ⟨c, _, hk⟩ := mem_biUnion.mp h; obtain ⟨k, _, heq⟩ := mem_image.mp hk
      have := congrArg Fin.val heq; dsimp only [src, cNode] at this; omega
    have hdisj_vc : Disjoint S_v S_c := disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨v, _, rfl⟩ := mem_image.mp h1; obtain ⟨c, _, hk⟩ := mem_biUnion.mp h2
      obtain ⟨k, _, heq⟩ := mem_image.mp hk
      have := congrArg Fin.val heq; dsimp only [vNode, cNode] at this; omega
    have hsubS : S_src ∪ S_v ∪ S_c ⊆ S := union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
      (fun x hx => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hv).2))
      (biUnion_subset.mpr fun c _ x hx => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u ∈ S_src, ∑ v ∈ Finset.univ \ S, cap' u v) +
        (∑ u ∈ S_v, ∑ v ∈ Finset.univ \ S, cap' u v) +
        (∑ u ∈ S_c, ∑ v ∈ Finset.univ \ S, cap' u v) ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap' u v := by
      rw [← sum_union hdisj_sv, ← sum_union (disjoint_union_left.mpr ⟨hdisj_sc, hdisj_vc⟩)]
      exact sum_le_sum_of_subset hsubS
    have hT1 : ∑ v ∈ Finset.univ \ X, need v ≤ ∑ u ∈ S_src, ∑ y ∈ Finset.univ \ S, cap' u y := by
      rw [sum_singleton]
      have hsub : (Finset.univ \ X).image vNode ⊆ Finset.univ \ S := fun y hy => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _, fun hs => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩
      calc ∑ v ∈ Finset.univ \ X, need v
          = ∑ y ∈ (Finset.univ \ X).image vNode, cap' src y := by
            rw [sum_image (fun a _ b _ h => hvNode_inj h)]; exact sum_congr rfl fun v _ => (hcap_src_v v).symm
        _ ≤ ∑ y ∈ Finset.univ \ S, cap' src y := sum_le_sum_of_subset hsub
    have hT2 : ∑ v ∈ X, (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card ≤
        ∑ u ∈ S_v, ∑ y ∈ Finset.univ \ S, cap' u y := by
      rw [sum_image (fun a _ b _ h => hvNode_inj h)]
      refine sum_le_sum fun v _ => ?_
      let Cv := Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1 ≤ sc v c then cNode c ⟨min 13 (sc v c) - 1, by omega⟩ else src
      have hfk_inj : Set.InjOn f_k (Cv : Set (Fin m)) := fun c1 h1 c2 h2 heq => by
        have h1' : 1 ≤ sc v c1 := by have := (mem_filter.mp (mem_coe.mp h1)).2.2; omega
        have h2' : 1 ≤ sc v c2 := by have := (mem_filter.mp (mem_coe.mp h2)).2.2; omega
        dsimp only [f_k] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub : Cv.image f_k ⊆ Finset.univ \ S := fun y hy => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
        have hlt := (mem_filter.mp hc).2.2
        have h1 : 1 ≤ sc v c := by omega
        dsimp only [f_k]; rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
        have := (hb_iff c ⟨min 13 (sc v c) - 1, by omega⟩).mp hmem
        simp at this; omega
      calc Cv.card = (Cv.image f_k).card := (card_image_of_injOn hfk_inj).symm
        _ = ∑ _y ∈ Cv.image f_k, 1 := by simp
        _ ≤ ∑ y ∈ Cv.image f_k, cap' (vNode v) y := sum_le_sum fun y hy => by
            obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
            have ⟨hnf, hlt⟩ := (mem_filter.mp hc).2
            have h1 : 1 ≤ sc v c := by omega
            dsimp only [f_k]; rw [dif_pos h1, hcap_vc, if_pos ⟨hnf, h1, by simp; omega⟩]
        _ ≤ ∑ y ∈ Finset.univ \ S, cap' (vNode v) y := sum_le_sum_of_subset hfk_sub
    have hT3 : ∑ c : Fin m, b c ≤ ∑ u ∈ S_c, ∑ y ∈ Finset.univ \ S, cap' u y := by
      rw [sum_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨k1, _, rfl⟩ := mem_image.mp h1; obtain ⟨k2, _, heq⟩ := mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _ => ?_
      rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
      calc b c = ∑ _k ∈ Finset.univ.filter (fun k : Fin 13 => cNode c k ∈ S), 1 := by simp [b]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 13 => cNode c k ∈ S), ∑ y ∈ Finset.univ \ S, cap' (cNode c k) y :=
            sum_le_sum fun k _ => by
              calc 1 = cap' (cNode c k) sink := (hcap_csink c k).symm
                _ ≤ ∑ y ∈ Finset.univ \ S, cap' (cNode c k) y :=
                    single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsinkS⟩)
    have hT_split : ∑ v ∈ Finset.univ \ X, need v + ∑ v ∈ X, need v = T := by
      dsimp only [T]; rw [← sum_union disjoint_sdiff.symm, union_comm, union_sdiff_of_subset (subset_univ X)]
    have hcut_b := hcut b hb_le13
    have hX_le : ∑ v ∈ X, (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) ≤
        ∑ v : Fin 13, (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v ∈ X, need v ≤
        ∑ v ∈ X, (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) +
        ∑ v ∈ X, (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card := by
      rw [← sum_add_distrib]; exact sum_le_sum fun v _ => by omega
    omega

private lemma exists_static_staircase_of_int_frac {m : ℕ} (need : Fin 13 → ℕ)
    (forb : Fin 13 → Finset (Fin m)) (sc : Fin 13 → Fin m → ℕ)
    (D : ℕ) (hD : 0 < D) (X : Fin 13 → Fin m → ℕ)
    (hX_le : ∀ v c, X v c ≤ D)
    (hX_forb : ∀ v c, c ∈ forb v → X v c = 0)
    (hX_dem : ∀ v, D * need v ≤ ∑ c : Fin m, X v c)
    (hX_cap : ∀ c : Fin m, ∀ b : ℕ, b ≤ 13 →
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v c) ≤ b), X v c ≤ D * b) :
    ∃ Sch : Fin 13 → Finset (Fin m),
      (∀ v : Fin 13, (Sch v).card = need v) ∧
      (∀ v : Fin 13, Disjoint (Sch v) (forb v)) ∧
      (∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤ b) := by
  refine exists_static_staircase_schedule need forb sc fun b hb => ?_
  suffices hmul : D * ∑ v : Fin 13,
      (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) ≤
      D * ∑ c : Fin m, b c from Nat.le_of_mul_le_mul_left hmul hD
  rw [mul_sum, mul_sum]
  have hper_v : ∀ v : Fin 13,
      D * (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card) ≤
      ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := fun v => by
    let Good := Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)
    have hsplit : ∑ c : Fin m, X v c ≤
        (∑ c ∈ Good, X v c) + ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := by
      rw [← sum_filter, ← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m => min 13 (sc v c) ≤ b c) (fun c => X v c)]
      rw [add_comm]
      refine Nat.add_le_add_right ?_ _
      calc ∑ c ∈ Finset.univ.filter (fun c : Fin m => ¬ min 13 (sc v c) ≤ b c), X v c
          = ∑ c ∈ Good, X v c := by
            symm; refine sum_subset ?_ ?_
            · intro c hc; exact mem_filter.mpr ⟨mem_univ _, Nat.not_le.mpr (mem_filter.mp hc).2.2⟩
            · intro c hc hng
              have hlt : b c < min 13 (sc v c) := Nat.lt_of_not_ge (mem_filter.mp hc).2
              by_contra hne
              have hcf : c ∉ forb v := fun h => hne (hX_forb v c h)
              exact hng (mem_filter.mpr ⟨mem_univ _, hcf, hlt⟩)
        _ ≤ ∑ c ∈ Good, X v c := le_rfl
    have hG_le : ∑ c ∈ Good, X v c ≤ D * Good.card := by
      calc ∑ c ∈ Good, X v c ≤ ∑ _c ∈ Good, D := sum_le_sum fun c _ => hX_le v c
        _ = D * Good.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hdem := hX_dem v
    rw [Nat.mul_sub_left_distrib]
    dsimp only [Good] at hG_le hsplit
    omega
  calc ∑ v : Fin 13, D * (need v - (Finset.univ.filter fun c : Fin m => c ∉ forb v ∧ b c < min 13 (sc v c)).card)
      ≤ ∑ v : Fin 13, ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := sum_le_sum fun v _ => hper_v v
    _ = ∑ c : Fin m, ∑ v : Fin 13, (if min 13 (sc v c) ≤ b c then X v c else 0) := Finset.sum_comm
    _ ≤ ∑ c : Fin m, D * b c := sum_le_sum fun c _ => by rw [← sum_filter]; exact hX_cap c (b c) (hb c)

set_option maxHeartbeats 2000000 in
private lemma close_of_k_sweep_star (L : Finset Block13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin k) (s : Fin 13)
    (hs_not : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c_last → s ∉ A.1)
    (hSl_lt : (Finset.univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c_last ∧ v ∈ A.1).card < 14 - k)
    (N0 : Fin k → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_last : N0 c_last = ∅)
    (hrem_s : ((L.filter fun e => e.card = 2 ∧ s ∈ e) \ Finset.univ.biUnion N0).card ≤ 14 - k)
    (hrem_other : ∀ v : Fin 13, v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hrem_Slast : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c_last → ∀ v ∈ A.1,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem0 (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card
  by_cases hs13 : rem0 s ≤ 13 - k
  · exact close_of_k_sweep_singleton L hMcore k hk c3 hc3 c_last s N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v => by by_cases hvs : v = s; subst hvs; exact hs13; exact hrem_other v hvs)
      (fun A hAc v hv _ => hrem_Slast A hAc v hv)
  · have hs14 : rem0 s = 14 - k := by dsimp only [rem0] at hs13 ⊢; omega
    let Slast : Block13 := Finset.univ.filter fun v => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1
    have hs_not_Sl : s ∉ Slast := fun h => by
      obtain ⟨A, hAc, hsA⟩ := (mem_filter.mp h).2; exact hs_not A hAc hsA
    let Evs : Finset Block13 := (L.filter fun e => e.card = 2 ∧ s ∈ e) \ Finset.univ.biUnion N0
    have hex_e0 : ∃ e0 ∈ Evs, Disjoint e0 Slast := by
      by_contra hno
      push Not at hno
      have hhas : ∀ e ∈ Evs, ∃ u ∈ Slast, u ∈ e := fun e he => by
        obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.mp (hno e he)
        exact ⟨u, hu2, hu1⟩
      have hinj : Set.InjOn (fun e => if he : e ∈ Evs then (hhas e he).choose else s) (Evs : Set Block13) := by
        intro e1 h1 e2 h2 heq
        have h1' : e1 ∈ Evs := Finset.mem_coe.mp h1
        have h2' : e2 ∈ Evs := Finset.mem_coe.mp h2
        dsimp only at heq
        rw [dif_pos h1', dif_pos h2'] at heq
        set u := (hhas e1 h1').choose
        have huSl : u ∈ Slast := (hhas e1 h1').choose_spec.1
        have hu1 : u ∈ e1 := (hhas e1 h1').choose_spec.2
        have hu2 : u ∈ e2 := heq ▸ (hhas e2 h2').choose_spec.2
        have hus : u ≠ s := fun h => hs_not_Sl (h ▸ huSl)
        have h1f := mem_filter.mp (mem_sdiff.mp h1').1
        have h2f := mem_filter.mp (mem_sdiff.mp h2').1
        have hpair : ∀ e : Block13, e.card = 2 → s ∈ e → u ∈ e → e = {s, u} := fun e hec hse hue =>
          eq_of_subset_of_card_le
            (insert_subset hse (singleton_subset_iff.mpr hue))
            (by rw [card_pair hus.symm]; omega) |>.symm
        exact (hpair e1 h1f.2.1 h1f.2.2 hu1).trans (hpair e2 h2f.2.1 h2f.2.2 hu2).symm
      have himg : Evs.image (fun e => if he : e ∈ Evs then (hhas e he).choose else s) ⊆ Slast := by
        intro u hu
        obtain ⟨e, he, rfl⟩ := mem_image.mp hu
        rw [dif_pos he]; exact (hhas e he).choose_spec.1
      have hc1 := card_image_of_injOn hinj
      have hc2 := card_le_card himg
      have hEvs : Evs.card = 14 - k := hs14
      change Slast.card < 14 - k at hSl_lt
      omega
    obtain ⟨e0, he0_Evs, he0_disj_Sl⟩ := hex_e0
    have he0_L2 : e0 ∈ L2 := mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp he0_Evs).1).1,
      (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.1⟩
    have he0_s : s ∈ e0 := (mem_filter.mp (mem_sdiff.mp he0_Evs).1).2.2
    have he0_notN0 : e0 ∉ Finset.univ.biUnion N0 := (mem_sdiff.mp he0_Evs).2
    let T0 : Block13 := Finset.univ.filter fun v => v ∉ Slast ∧ v ∉ e0 ∧ rem0 v = 13 - k
    let Eavail : Finset Block13 := (L2 \ Finset.univ.biUnion N0).filter fun e => e ⊆ T0
    let IsMatch (Mset : Finset Block13) : Prop :=
      Mset ⊆ Eavail ∧ ∀ e₁ ∈ Mset, ∀ e₂ ∈ Mset, e₁ ≠ e₂ → Disjoint e₁ e₂
    have hQ_ex : ∃ m, ∃ Mset, IsMatch Mset ∧ Mset.card = m :=
      ⟨0, ∅, ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim⟩, rfl⟩
    have hQ_bd : ∀ m, (∃ Mset, IsMatch Mset ∧ Mset.card = m) → m ≤ Eavail.card := by
      rintro m ⟨Mset, ⟨hsub, _⟩, rfl⟩; exact card_le_card hsub
    have hmax : ∃ Mrest, IsMatch Mrest ∧ ∀ M', IsMatch M' → M'.card ≤ Mrest.card := by
      let S := (Finset.range (Eavail.card + 1)).filter fun m => ∃ Mset, IsMatch Mset ∧ Mset.card = m
      have hSne : S.Nonempty := by
        obtain ⟨m, hm⟩ := hQ_ex
        exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
      obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
      obtain ⟨Mrest, hMR, _⟩ := (mem_filter.mp hmmaxS).2
      refine ⟨Mrest, hMR, fun M' hM' => ?_⟩
      have hm' : M'.card ∈ S :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨M', hM', rfl⟩)), M', hM', rfl⟩
      have := hmmax_ge _ hm'; dsimp only [id] at this; omega
    obtain ⟨Mrest, ⟨hMr_sub, hMr_match⟩, hMr_max⟩ := hmax
    have he0_disj_Mr : ∀ e ∈ Mrest, Disjoint e0 e := fun e he =>
      disjoint_right.mpr fun v hve hve0 => (mem_filter.mp ((mem_filter.mp (hMr_sub he)).2 hve)).2.2.1 hve0
    let Mlast : Finset Block13 := insert e0 Mrest
    let N : Fin k → Finset Block13 := fun c => if c = c_last then Mlast else N0 c
    have hN_bi : Finset.univ.biUnion N = Finset.univ.biUnion N0 ∪ Mlast := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, N]
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with hcl
        · exact Or.inr hc
        · exact Or.inl ⟨c, hc⟩
      · rintro (⟨c, hc⟩ | he)
        · by_cases hcl : c = c_last
          · subst hcl; rw [hN0_last] at hc; exact absurd hc (notMem_empty _)
          · exact ⟨c, by rw [if_neg hcl]; exact hc⟩
        · exact ⟨c_last, by rw [if_pos rfl]; exact he⟩
    have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
      intro c e₁ h1 e₂ h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he0_disj_Mr e₂ h2'
        · exact (he0_disj_Mr e₁ h1').symm
        · exact hMr_match e₁ h1' e₂ h2' hne
      · exact hN0_match c e₁ h1 e₂ h2 hne
    have hN_disjB : ∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e := by
      intro A e he; dsimp only [N] at he; split_ifs at he with hcl
      · rcases mem_insert.mp he with rfl | he'
        · exact disjoint_right.mpr fun v hve0 hvA =>
            disjoint_left.mp he0_disj_Sl hve0 (mem_filter.mpr ⟨mem_univ _, A, hcl, hvA⟩)
        · exact disjoint_right.mpr fun v hve hvA =>
            (mem_filter.mp ((mem_filter.mp (hMr_sub he')).2 hve)).2.1
              (mem_filter.mpr ⟨mem_univ _, A, hcl, hvA⟩)
      · exact hN0_disjB A e he
    obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
    have hM_le0 : ∀ v : Fin 13,
        ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem0 v := fun v => by
      rw [hN_bi]
      exact card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left)
    have hM_lt_e0 : ∀ v ∈ e0,
        ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card < rem0 v := by
      intro v hve0
      have hEv_in : e0 ∈ (L.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N0 :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0_L2).1, (mem_filter.mp he0_L2).2, hve0⟩, he0_notN0⟩
      have hEv_not : e0 ∉ (M.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N := fun hh =>
        (mem_sdiff.mp hh).2 (by rw [hN_bi]; exact mem_union_right _ (mem_insert_self _ _))
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => hEv_not (h ▸ hEv_in)⟩)
      rw [hN_bi]; exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
    apply hnoMAF
    refine ⟨k, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
    · by_cases hvs : v = s
      · rw [hvs]; have hlt := hM_lt_e0 s he0_s; dsimp only [rem0] at hlt; omega
      · have h1 := hM_le0 v; have h2 := hrem_other v hvs; dsimp only [rem0] at h1; omega
    · let Tset := Finset.univ.filter fun v : Fin 13 =>
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
      refine star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
        (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
      intro e he heT
      by_contra hsnot
      have heM2 := (mem_sdiff.mp he).1
      have henotN := (mem_sdiff.mp he).2
      rw [hN_bi] at henotN
      have henotN0 : e ∉ Finset.univ.biUnion N0 := fun h => henotN (mem_union_left _ h)
      have henotMr : e ∉ Mrest := fun h => henotN (mem_union_right _ (mem_insert_of_mem h))
      have heL2 : e ∈ L2 := mem_filter.mpr ⟨hML (mem_filter.mp heM2).1, (mem_filter.mp heM2).2⟩
      have he_sub_T0 : e ⊆ T0 := by
        intro v hve
        have hvT : v ∈ Tset := heT hve
        have h13 := (mem_filter.mp hvT).2
        have hvs : v ≠ s := fun h => hsnot (h ▸ hve)
        have hrem0_eq : rem0 v = 13 - k := by
          have h1 := hM_le0 v; have h2 := hrem_other v hvs; dsimp only [rem0] at h1 ⊢; omega
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, hrem0_eq⟩
        · intro hvSl
          obtain ⟨A, hAc, hvA⟩ := (mem_filter.mp hvSl).2
          have := hrem_Slast A hAc v hvA; change rem0 v ≤ 12 - k at this; omega
        · intro hve0
          have hlt := hM_lt_e0 v hve0; omega
      have he_av : e ∈ Eavail := mem_filter.mpr ⟨mem_sdiff.mpr ⟨heL2, henotN0⟩, he_sub_T0⟩
      have he_disj_Mr : ∀ e' ∈ Mrest, Disjoint e e' := by
        intro e' he'
        refine disjoint_left.mpr fun v hve hve' => ?_
        have hvT : v ∈ Tset := heT hve
        have h13 := (mem_filter.mp hvT).2
        have hvs : v ≠ s := fun h => hsnot (h ▸ hve)
        have he'L2 : e' ∈ L2 := (mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).1
        have he'notN0 : e' ∉ Finset.univ.biUnion N0 := (mem_sdiff.mp (mem_filter.mp (hMr_sub he')).1).2
        have hEv_in : e' ∈ (L.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N0 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he'L2).1, (mem_filter.mp he'L2).2, hve'⟩, he'notN0⟩
        have hEv_not : e' ∉ (M.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N := fun hh =>
          (mem_sdiff.mp hh).2 (by rw [hN_bi]; exact mem_union_right _ (mem_insert_of_mem he'))
        have hssub : ((M.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N) ⊂
            ((L.filter fun f => f.card = 2 ∧ v ∈ f) \ Finset.univ.biUnion N0) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h => hEv_not (h ▸ hEv_in)⟩
          rw [hN_bi]; exact sdiff_subset_sdiff (filter_subset_filter _ hML) subset_union_left
        have hlt := card_lt_card hssub
        have h2 := hrem_other v hvs; omega
      have hM' : IsMatch (insert e Mrest) := by
        refine ⟨insert_subset he_av hMr_sub, fun e1 h1 e2 h2 hne => ?_⟩
        rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact he_disj_Mr e2 h2'
        · exact (he_disj_Mr e1 h1').symm
        · exact hMr_match e1 h1' e2 h2' hne
      have hle := hMr_max (insert e Mrest) hM'
      rw [card_insert_of_notMem henotMr] at hle; omega

private def colorSupp {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k) (c : Fin k) : Block13 :=
  (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1

private lemma mem_colorSupp {L3 : Finset Block13} {k : ℕ} {c3 : ↑L3 → Fin k} {c : Fin k} {u : Fin 13} :
    u ∈ colorSupp c3 c ↔ ∃ A : ↑L3, c3 A = c ∧ u ∈ A.1 := by
  simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]

private lemma colorSupp_card_eq_sum {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin k) :
    (colorSupp c3 c).card = ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := by
  dsimp only [colorSupp]
  refine card_biUnion fun A hA B hB hne => ?_
  have hAc := (mem_filter.mp hA).2
  have hBc := (mem_filter.mp hB).2
  refine disjoint_iff_inter_eq_empty.mpr ?_
  by_contra hneI
  exact hc3 A B hne (nonempty_iff_ne_empty.mpr hneI) (hAc.trans hBc.symm)

private lemma card_class_le_two_of_ind3free {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hInd3Free : ¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (c : Fin k) :
    (L3.attach.filter fun A => c3 A = c).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (L3.attach.filter fun A => c3 A = c).card := by omega
  obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq h3
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hS3
  have hAf := mem_filter.mp (hSsub (mem_insert_self A {B, C}))
  have hBf := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_self B {C})))
  have hCf := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C))))
  have hdisj : ∀ X Y : ↑L3, X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hXY hXc hYc => by
    refine disjoint_iff_inter_eq_empty.mpr ?_
    by_contra hne
    exact hc3 X Y hXY (nonempty_iff_ne_empty.mpr hne) (hXc.trans hYc.symm)
  exact hInd3Free ⟨A.1, A.2, B.1, B.2, C.1, C.2,
    hdisj A B hAB hAf.2 hBf.2, hdisj A C hAC hAf.2 hCf.2, hdisj B C hBC hBf.2 hCf.2⟩

private lemma non6col_singleton_hits_all {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c : Fin 7) (A : ↑L3) (hcls : L3.attach.filter (fun X => c3 X = c) = {A})
    (c' : Fin 7) (hne : c' ≠ c) :
    ∃ B : ↑L3, c3 B = c' ∧ (A.1 ∩ B.1).Nonempty := by
  by_contra hno
  push Not at hno
  let f : ↑L3 → Fin 7 := fun X => if X = A then c' else c3 X
  have hf_ne_c : ∀ X : ↑L3, f X ≠ c := by
    intro X; dsimp only [f]; split_ifs with hXA
    · exact hne
    · intro hXc
      have hmem : X ∈ ({A} : Finset ↑L3) := hcls ▸ mem_filter.mpr ⟨mem_attach _ _, hXc⟩
      exact hXA (mem_singleton.mp hmem)
  have hf_prop : ∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → f X ≠ f Y := by
    intro X Y hXY hI; dsimp only [f]
    by_cases hXA : X = A <;> by_cases hYA : Y = A
    · exact absurd (hXA.trans hYA.symm) hXY
    · rw [if_pos hXA, if_neg hYA]; subst hXA
      intro hYc'; exact hI.ne_empty (hno Y hYc'.symm)
    · rw [if_neg hXA, if_pos hYA]; subst hYA
      intro hXc'; exact hI.ne_empty (by rw [inter_comm]; exact hno X hXc')
    · rw [if_neg hXA, if_neg hYA]; exact hc3 X Y hXY hI
  let comp (x : Fin 7) (hx : x ≠ c) : Fin 6 :=
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hcomp_inj : ∀ x y (hx : x ≠ c) (hy : y ≠ c), comp x hx = comp y hy → x = y := by
    intro x y hx hy heq
    dsimp only [comp] at heq
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1
    · rw [dif_pos h1, dif_pos h2] at heq; exact Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    · rw [dif_pos h1, dif_neg h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_y : y.1 ≠ c.1 := fun h => hy (Fin.ext h); omega
    · rw [dif_neg h1, dif_pos h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_x : x.1 ≠ c.1 := fun h => hx (Fin.ext h); omega
    · rw [dif_neg h1, dif_neg h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_x : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
      have hne_y : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
      exact Fin.ext (by omega)
  exact hno6 ⟨fun X => comp (f X) (hf_ne_c X), fun X Y hXY hI heq =>
    hf_prop X Y hXY hI (hcomp_inj (f X) (f Y) (hf_ne_c X) (hf_ne_c Y) heq)⟩

private lemma non6col_color_nonempty {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c : Fin 7) :
    (L3.attach.filter fun X => c3 X = c).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ X : ↑L3, c3 X ≠ c := fun X hXc => by
    have : X ∈ (∅ : Finset ↑L3) := hemp ▸ mem_filter.mpr ⟨mem_attach _ _, hXc⟩
    exact notMem_empty X this
  let comp (x : Fin 7) (hx : x ≠ c) : Fin 6 :=
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hcomp_inj : ∀ x y (hx : x ≠ c) (hy : y ≠ c), comp x hx = comp y hy → x = y := by
    intro x y hx hy heq; dsimp only [comp] at heq
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1
    · rw [dif_pos h1, dif_pos h2] at heq; exact Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    · rw [dif_pos h1, dif_neg h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : y.1 ≠ c.1 := fun h => hy (Fin.ext h); omega
    · rw [dif_neg h1, dif_pos h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : x.1 ≠ c.1 := fun h => hx (Fin.ext h); omega
    · rw [dif_neg h1, dif_neg h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
      have : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
      exact Fin.ext (by omega)
  exact hno6 ⟨fun X => comp (c3 X) (hne X), fun X Y hXY hI heq =>
    hc3 X Y hXY hI (hcomp_inj (c3 X) (c3 Y) (hne X) (hne Y) heq)⟩

private lemma sum_deg_sub_one_eq_block_deg {L3 : Finset Block13}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    {A : Block13} (hA : A ∈ L3) :
    ∑ v ∈ A, ((L3.filter fun b => v ∈ b).card - 1) =
      ((L3.erase A).filter fun B => (A ∩ B).Nonempty).card := by
  have h1 : ∀ v ∈ A, (L3.filter fun b => v ∈ b).card - 1 =
      ((L3.erase A).filter fun b => v ∈ b).card := fun v hv => by
    have hEq : L3.filter (fun b => v ∈ b) = insert A ((L3.erase A).filter fun b => v ∈ b) := by
      ext b; simp only [mem_filter, mem_insert, mem_erase]
      by_cases hbA : b = A
      · subst hbA; simp [hA, hv]
      · simp [hbA]
    have hnot : A ∉ (L3.erase A).filter (fun b => v ∈ b) := by simp
    rw [hEq, card_insert_of_notMem hnot, Nat.add_sub_cancel]
  rw [sum_congr rfl h1]
  have hpw : (A : Set (Fin 13)).PairwiseDisjoint (fun v => (L3.erase A).filter fun b => v ∈ b) := by
    intro u hu v hv huv
    refine disjoint_left.mpr fun b hb1 hb2 => ?_
    have hbL : b ∈ L3 := mem_of_mem_erase (mem_filter.mp hb1).1
    have hbne : b ≠ A := (mem_erase.mp (mem_filter.mp hb1).1).1
    have hsub : ({u, v} : Block13) ⊆ A ∩ b :=
      insert_subset (mem_inter.mpr ⟨hu, (mem_filter.mp hb1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, (mem_filter.mp hb2).2⟩))
    have h2 : 2 ≤ (A ∩ b).card := (card_pair huv).symm ▸ card_le_card hsub
    have hle := hlin A hA b hbL hbne.symm
    omega
  rw [← card_biUnion hpw]
  congr 1; ext B
  simp only [mem_biUnion, mem_filter, mem_erase, Finset.Nonempty, mem_inter]
  constructor
  · rintro ⟨v, hvA, ⟨hBA, hBL⟩, hvB⟩; exact ⟨⟨hBA, hBL⟩, v, hvA, hvB⟩
  · rintro ⟨⟨hBA, hBL⟩, v, hvA, hvB⟩; exact ⟨v, hvA, ⟨hBA, hBL⟩, hvB⟩

private lemma ind3free_size2_bonus {L : Finset Block13}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hInd3Free : ¬ ∃ A ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ B ∈ L.filter (fun b => 3 ≤ b.card),
      ∃ C ∈ L.filter (fun b => 3 ≤ b.card),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin k) (hc2 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).card = 2)
    (v : Fin 13) (hv : v ∉ colorSupp c3 c) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 c)).card +
      (colorSupp c3 c).card) := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sc := colorSupp c3 c
  obtain ⟨A, B, hAB, hcls⟩ := card_eq_two.mp hc2
  have hA_in : A ∈ (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c) := by
    rw [hcls]; exact mem_insert_self A {B}
  have hB_in : B ∈ (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c) := by
    rw [hcls]; exact mem_insert_of_mem (mem_singleton_self B)
  have hAc : c3 A = c := (mem_filter.mp hA_in).2
  have hBc : c3 B = c := (mem_filter.mp hB_in).2
  have hdisjAB : Disjoint A.1 B.1 := by
    refine disjoint_iff_inter_eq_empty.mpr ?_
    by_contra hne
    exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hAc.trans hBc.symm)
  have hhit : ∀ C ∈ L3.filter (fun b => v ∈ b), (C ∩ Sc).Nonempty := fun C hC => by
    have hCL3 := (mem_filter.mp hC).1
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisjC : Disjoint C Sc := disjoint_iff_inter_eq_empty.mpr hemp
    have hASc : A.1 ⊆ Sc := fun x hx => mem_colorSupp.mpr ⟨A, hAc, hx⟩
    have hBSc : B.1 ⊆ Sc := fun x hx => mem_colorSupp.mpr ⟨B, hBc, hx⟩
    exact hInd3Free ⟨A.1, A.2, B.1, B.2, C, hCL3, hdisjAB,
      (hdisjC.mono_right hASc).symm, (hdisjC.mono_right hBSc).symm⟩
  let pick (C : Block13) : Fin 13 :=
    if h : C ∈ L3.filter (fun b => v ∈ b) then (hhit C h).choose else v
  have hinj : Set.InjOn pick ((L3.filter fun b => v ∈ b) : Set Block13) := by
    intro C1 h1 C2 h2 heq
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    set w := (hhit C1 h1').choose
    have hw1 : w ∈ C1 ∩ Sc := (hhit C1 h1').choose_spec
    have hw2 : w ∈ C2 ∩ Sc := heq ▸ (hhit C2 h2').choose_spec
    have hwv : w ≠ v := fun h => hv (h ▸ (mem_inter.mp hw1).2)
    by_contra hne
    have hsub : ({v, w} : Block13) ⊆ C1 ∩ C2 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have h2c : 2 ≤ (C1 ∩ C2).card := (card_pair hwv.symm).symm ▸ card_le_card hsub
    have hle := hlin C1 (mem_filter.mp (mem_filter.mp h1').1).1 C2 (mem_filter.mp (mem_filter.mp h2').1).1 hne
    omega
  let S_blk : Block13 := (L3.filter fun b => v ∈ b).image pick
  let S_e2 : Block13 := Sc.filter fun w => ({v, w} : Block13) ∈ L.filter (fun e => e.card = 2)
  have hS_blk_sub : S_blk ⊆ Sc := by
    intro w hw; obtain ⟨C, hC, rfl⟩ := mem_image.mp hw
    dsimp only [pick]; rw [dif_pos hC]; exact (mem_inter.mp (hhit C hC).choose_spec).2
  have hdisj_S : Disjoint S_blk S_e2 := by
    refine disjoint_left.mpr fun w h1 h2 => ?_
    obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
    dsimp only [pick] at h2 ⊢; rw [dif_pos hC] at h2
    set u := (hhit C hC).choose
    have huC : u ∈ C := (mem_inter.mp (hhit C hC).choose_spec).1
    have huSc : u ∈ Sc := (mem_inter.mp (hhit C hC).choose_spec).2
    have huv : u ≠ v := fun h => hv (h ▸ huSc)
    have he2 := (mem_filter.mp h2).2
    have heL : ({v, u} : Block13) ∈ L := (mem_filter.mp he2).1
    have hCL : C ∈ L := (mem_filter.mp (mem_filter.mp hC).1).1
    have hC3 : 3 ≤ C.card := (mem_filter.mp (mem_filter.mp hC).1).2
    have hne : ({v, u} : Block13) ≠ C := fun h => by
      have hc := congrArg Finset.card h; rw [card_pair huv.symm] at hc; omega
    have hsub : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ C :=
      insert_subset (mem_inter.mpr ⟨by simp, (mem_filter.mp hC).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp, huC⟩))
    have h2c : 2 ≤ (({v, u} : Block13) ∩ C).card := (card_pair huv.symm).symm ▸ card_le_card hsub
    have hle := hlin _ heL C hCL hne
    omega
  have hSc_lb : (L3.filter fun b => v ∈ b).card + S_e2.card ≤ Sc.card := by
    rw [← card_image_of_injOn hinj]
    have hsubU : S_blk ∪ S_e2 ⊆ Sc := union_subset hS_blk_sub (filter_subset _ Sc)
    have := card_le_card hsubU
    rwa [card_union_of_disjoint hdisj_S] at this
  have he2_part : (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card + S_e2.card := by
    let Eall := L.filter fun e => e.card = 2 ∧ v ∈ e
    let Edisj := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
    let Ehit := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ ¬ Disjoint e Sc
    have hdj : Disjoint Edisj Ehit := disjoint_left.mpr fun e h1 h2 =>
      (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.2.2
    have hun : Edisj ∪ Ehit = Eall := by
      ext e; simp only [Edisj, Ehit, Eall, mem_union, mem_filter]; tauto
    have hhit_eq : Ehit.card = S_e2.card := by
      symm
      refine card_bij (fun w _ => ({v, w} : Block13)) ?_ ?_ ?_
      · intro w hw
        have hwSc := (mem_filter.mp hw).1
        have heL2 := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, by simp, ?_⟩
        exact not_disjoint_iff.mpr ⟨w, by simp, hwSc⟩
      · intro w1 h1 w2 h2 heq
        have hw1v : w1 ≠ v := fun h => hv (h ▸ (mem_filter.mp h1).1)
        have hm : w1 ∈ ({v, w2} : Block13) := heq ▸ by simp
        rcases mem_insert.mp hm with h | h
        · exact absurd h hw1v
        · exact mem_singleton.mp h
      · intro e he
        obtain ⟨heL, he2, hve, hnd⟩ := mem_filter.mp he
        obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp hnd
        have hwv : w ≠ v := fun h => hv (h ▸ hwSc)
        have he_eq : e = {v, w} :=
          (eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hwe))
            (by rw [card_pair hwv.symm]; omega)).symm
        exact ⟨w, mem_filter.mpr ⟨hwSc, mem_filter.mpr ⟨he_eq ▸ heL, he_eq ▸ he2⟩⟩, he_eq.symm⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, hhit_eq] at hc
    exact hc.symm
  dsimp only [L3, Sc] at hSc_lb he2_part
  omega

private lemma avail_lb_of_hit_blocks {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (c : Fin k) (v : Fin 13) (hv : v ∉ colorSupp c3 c)
    (F_hit : Finset Block13)
    (hF_sub : F_hit ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b)
    (hF_hit : ∀ C ∈ F_hit, (C ∩ colorSupp c3 c).Nonempty) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + F_hit.card ≤
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 c)).card +
      (colorSupp c3 c).card := by
  let Sc := colorSupp c3 c
  let pick (C : Block13) : Fin 13 := if h : C ∈ F_hit then (hF_hit C h).choose else v
  have hinj : Set.InjOn pick (F_hit : Set Block13) := by
    intro C1 h1 C2 h2 heq
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
    set w := (hF_hit C1 h1').choose
    have hw1 : w ∈ C1 ∩ Sc := (hF_hit C1 h1').choose_spec
    have hw2 : w ∈ C2 ∩ Sc := heq ▸ (hF_hit C2 h2').choose_spec
    have hwv : w ≠ v := fun h => hv (h ▸ (mem_inter.mp hw1).2)
    by_contra hne
    have hsub : ({v, w} : Block13) ⊆ C1 ∩ C2 :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp (hF_sub h1')).2, (mem_filter.mp (hF_sub h2')).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have h2c : 2 ≤ (C1 ∩ C2).card := (card_pair hwv.symm).symm ▸ card_le_card hsub
    have hle := hlin C1 (mem_filter.mp (mem_filter.mp (hF_sub h1')).1).1
      C2 (mem_filter.mp (mem_filter.mp (hF_sub h2')).1).1 hne
    omega
  let S_blk : Block13 := F_hit.image pick
  let S_e2 : Block13 := Sc.filter fun w => ({v, w} : Block13) ∈ L.filter (fun e => e.card = 2)
  have hS_blk_sub : S_blk ⊆ Sc := by
    intro w hw; obtain ⟨C, hC, rfl⟩ := mem_image.mp hw
    dsimp only [pick]; rw [dif_pos hC]; exact (mem_inter.mp (hF_hit C hC).choose_spec).2
  have hdisj_S : Disjoint S_blk S_e2 := by
    refine disjoint_left.mpr fun w h1 h2 => ?_
    obtain ⟨C, hC, rfl⟩ := mem_image.mp h1
    dsimp only [pick] at h2 ⊢; rw [dif_pos hC] at h2
    set u := (hF_hit C hC).choose
    have huC : u ∈ C := (mem_inter.mp (hF_hit C hC).choose_spec).1
    have huSc : u ∈ Sc := (mem_inter.mp (hF_hit C hC).choose_spec).2
    have huv : u ≠ v := fun h => hv (h ▸ huSc)
    have he2 := (mem_filter.mp h2).2
    have hCF := hF_sub hC
    have hCL : C ∈ L := (mem_filter.mp (mem_filter.mp hCF).1).1
    have hC3 : 3 ≤ C.card := (mem_filter.mp (mem_filter.mp hCF).1).2
    have hne : ({v, u} : Block13) ≠ C := fun h => by
      have hc := congrArg Finset.card h; rw [card_pair huv.symm] at hc; omega
    have hsub : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ C :=
      insert_subset (mem_inter.mpr ⟨by simp, (mem_filter.mp hCF).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp, huC⟩))
    have h2c : 2 ≤ (({v, u} : Block13) ∩ C).card := (card_pair huv.symm).symm ▸ card_le_card hsub
    have hle := hlin _ (mem_filter.mp he2).1 C hCL hne
    omega
  have hSc_lb : F_hit.card + S_e2.card ≤ Sc.card := by
    rw [← card_image_of_injOn hinj]
    have hsubU : S_blk ∪ S_e2 ⊆ Sc := union_subset hS_blk_sub (filter_subset _ Sc)
    have := card_le_card hsubU
    rwa [card_union_of_disjoint hdisj_S] at this
  have he2_part : (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card + S_e2.card := by
    let Eall := L.filter fun e => e.card = 2 ∧ v ∈ e
    let Edisj := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
    let Ehit := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ ¬ Disjoint e Sc
    have hdj : Disjoint Edisj Ehit := disjoint_left.mpr fun e h1 h2 =>
      (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.2.2
    have hun : Edisj ∪ Ehit = Eall := by
      ext e; simp only [Edisj, Ehit, Eall, mem_union, mem_filter]; tauto
    have hhit_eq : Ehit.card = S_e2.card := by
      symm
      refine card_bij (fun w _ => ({v, w} : Block13)) ?_ ?_ ?_
      · intro w hw
        have hwSc := (mem_filter.mp hw).1; have heL2 := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, by simp, ?_⟩
        exact not_disjoint_iff.mpr ⟨w, by simp, hwSc⟩
      · intro w1 h1 w2 h2 heq
        have hw1v : w1 ≠ v := fun h => hv (h ▸ (mem_filter.mp h1).1)
        have hm : w1 ∈ ({v, w2} : Block13) := heq ▸ by simp
        rcases mem_insert.mp hm with h | h
        · exact absurd h hw1v
        · exact mem_singleton.mp h
      · intro e he
        obtain ⟨heL, he2, hve, hnd⟩ := mem_filter.mp he
        obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp hnd
        have hwv : w ≠ v := fun h => hv (h ▸ hwSc)
        have he_eq : e = {v, w} :=
          (eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hwe))
            (by rw [card_pair hwv.symm]; omega)).symm
        exact ⟨w, mem_filter.mpr ⟨hwSc, mem_filter.mpr ⟨he_eq ▸ heL, he_eq ▸ he2⟩⟩, he_eq.symm⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdj, hhit_eq] at hc
    exact hc.symm
  dsimp only [Sc] at hSc_lb he2_part
  omega

private lemma col6_of_disjoint_pairs {L3 : Finset Block13} {m : ℕ}
    (hm : m ≤ 6) (hcard : L3.card ≤ m + 6)
    (a b : Fin m → Block13)
    (haL : ∀ i, a i ∈ L3) (hbL : ∀ i, b i ∈ L3)
    (hdisj : ∀ i, Disjoint (a i) (b i))
    (hab : ∀ i j, a i ≠ b j)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) :
    ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B := by
  let S : Finset Block13 := Finset.univ.image a ∪ Finset.univ.image b
  have hSsub : S ⊆ L3 := union_subset (image_subset_iff.mpr fun i _ => haL i)
    (image_subset_iff.mpr fun i _ => hbL i)
  have hdisjAB : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1
    obtain ⟨j, _, heq⟩ := mem_image.mp h2
    exact hab i j heq.symm
  have hScard : S.card = 2 * m := by
    rw [card_union_of_disjoint hdisjAB, card_image_of_injective _ ha_inj,
      card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin]; omega
  let R : Finset Block13 := L3 \ S
  have hRcard : R.card ≤ 6 - m := by
    dsimp only [R]
    rw [card_sdiff, inter_eq_left.mpr hSsub]
    omega
  obtain ⟨eR⟩ : Nonempty (↑R ≃ Fin R.card) := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe R)⟩
  let c6 : ↑L3 → Fin 6 := fun X =>
    if ha : ∃ i : Fin m, a i = X.1 then ⟨ha.choose.1, by omega⟩
    else if hb : ∃ i : Fin m, b i = X.1 then ⟨hb.choose.1, by omega⟩
    else
      have hXR : X.1 ∈ R := mem_sdiff.mpr ⟨X.2, fun hS => by
        rcases mem_union.mp hS with h1 | h2
        · obtain ⟨i, _, hi⟩ := mem_image.mp h1; exact ha ⟨i, hi⟩
        · obtain ⟨i, _, hi⟩ := mem_image.mp h2; exact hb ⟨i, hi⟩⟩
      ⟨m + (eR ⟨X.1, hXR⟩).1, by have := (eR ⟨X.1, hXR⟩).2; omega⟩
  refine ⟨c6, fun X Y hXY hI heq => ?_⟩
  dsimp only [c6] at heq
  by_cases haX : ∃ i : Fin m, a i = X.1 <;> by_cases haY : ∃ i : Fin m, a i = Y.1
  · rw [dif_pos haX, dif_pos haY] at heq
    have hi : haX.choose = haY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    exact hXY (Subtype.ext (haX.choose_spec.symm.trans (hi ▸ haY.choose_spec)))
  · by_cases hbY : ∃ i : Fin m, b i = Y.1
    · rw [dif_pos haX, dif_neg haY, dif_pos hbY] at heq
      have hi : haX.choose = hbY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      have hd := hdisj haX.choose
      rw [haX.choose_spec, hi, hbY.choose_spec] at hd
      exact (disjoint_iff_inter_eq_empty.mp hd) |> hI.ne_empty
    · rw [dif_pos haX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := haX.choose.2; omega
  · by_cases hbX : ∃ i : Fin m, b i = X.1
    · rw [dif_neg haX, dif_pos hbX, dif_pos haY] at heq
      have hi : hbX.choose = haY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      have hd := (hdisj haY.choose).symm
      rw [haY.choose_spec, ← hi, hbX.choose_spec] at hd
      exact (disjoint_iff_inter_eq_empty.mp hd) |> hI.ne_empty
    · rw [dif_neg haX, dif_neg hbX, dif_pos haY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := haY.choose.2; omega
  · by_cases hbX : ∃ i : Fin m, b i = X.1 <;> by_cases hbY : ∃ i : Fin m, b i = Y.1
    · rw [dif_neg haX, dif_pos hbX, dif_neg haY, dif_pos hbY] at heq
      have hi : hbX.choose = hbY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      exact hXY (Subtype.ext (hbX.choose_spec.symm.trans (hi ▸ hbY.choose_spec)))
    · rw [dif_neg haX, dif_pos hbX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := hbX.choose.2; omega
    · rw [dif_neg haX, dif_neg hbX, dif_neg haY, dif_pos hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := hbY.choose.2; omega
    · rw [dif_neg haX, dif_neg hbX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have heR : eR ⟨X.1, _⟩ = eR ⟨Y.1, _⟩ := Fin.ext (by omega)
      have hsub := eR.injective heR
      exact hXY (Subtype.ext (congrArg (fun z : ↑R => z.1) hsub))

set_option maxHeartbeats 2000000 in
private lemma k7_L3_eq_10_singleton_deg_ge8 {L3 : Finset Block13}
    (hcard10 : L3.card = 10)
    (hInd3Free : ¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hnoK7 : ¬ ∃ K ⊆ L3, K.card = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧
      ∀ A : ↑L3, c3 A = c → 8 ≤ ((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty).card := by
  let cls (c : Fin 7) : Finset ↑L3 := L3.attach.filter fun X => c3 X = c
  have hle2 : ∀ c : Fin 7, (cls c).card ≤ 2 := fun c =>
    card_class_le_two_of_ind3free c3 hc3 hInd3Free c
  have hge1 : ∀ c : Fin 7, 1 ≤ (cls c).card := fun c =>
    card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
  have hsum10 : ∑ c : Fin 7, (cls c).card = 10 := by
    have h1 : ∑ c : Fin 7, (cls c).card = L3.attach.card := by
      rw [← card_biUnion]
      · congr 1; ext X; simp [cls]
      · intro c1 _ c2 _ hne; exact disjoint_left.mpr fun X h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [h1, card_attach, hcard10]
  let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (cls c).card = 2
  let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (cls c).card = 1
  have hdisj12 : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hun12 : S1 ∪ S2 = Finset.univ := by
    ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hge1 c; have := hle2 c; omega
  have htot12 : S1.card + S2.card = 7 := by
    have := congrArg Finset.card hun12
    rw [card_union_of_disjoint hdisj12, card_univ, Fintype.card_fin] at this; exact this
  have hS2_card : S2.card = 3 := by
    have hsum2 : ∑ c ∈ S1, (cls c).card + ∑ c ∈ S2, (cls c).card = 10 := by
      rw [← sum_union hdisj12, hun12]; exact hsum10
    rw [sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
      sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_const, sum_const] at hsum2
    simp only [smul_eq_mul, mul_one] at hsum2
    change S1.card + S2.card * 2 = 10 at hsum2
    omega
  have hS1_card : S1.card = 4 := by omega
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hS2_eq⟩ := card_eq_three.mp hS2_card
  have hc0_2 : (cls c0).card = 2 := (mem_filter.mp (show c0 ∈ S2 by rw [hS2_eq]; simp)).2
  have hc1_2 : (cls c1).card = 2 := (mem_filter.mp (show c1 ∈ S2 by rw [hS2_eq]; simp)).2
  have hc2_2 : (cls c2).card = 2 := (mem_filter.mp (show c2 ∈ S2 by rw [hS2_eq]; simp)).2
  obtain ⟨X0, Y0, hXY0, hcls0⟩ := card_eq_two.mp hc0_2
  obtain ⟨X1, Y1, hXY1, hcls1⟩ := card_eq_two.mp hc1_2
  obtain ⟨X2, Y2, hXY2, hcls2⟩ := card_eq_two.mp hc2_2
  have hX0c : c3 X0 = c0 := (mem_filter.mp (show X0 ∈ cls c0 by rw [hcls0]; exact mem_insert_self _ _)).2
  have hY0c : c3 Y0 = c0 := (mem_filter.mp (show Y0 ∈ cls c0 by rw [hcls0]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hX1c : c3 X1 = c1 := (mem_filter.mp (show X1 ∈ cls c1 by rw [hcls1]; exact mem_insert_self _ _)).2
  have hY1c : c3 Y1 = c1 := (mem_filter.mp (show Y1 ∈ cls c1 by rw [hcls1]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hX2c : c3 X2 = c2 := (mem_filter.mp (show X2 ∈ cls c2 by rw [hcls2]; exact mem_insert_self _ _)).2
  have hY2c : c3 Y2 = c2 := (mem_filter.mp (show Y2 ∈ cls c2 by rw [hcls2]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hdisj0 : Disjoint X0.1 Y0.1 := disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 X0 Y0 hXY0 (nonempty_iff_ne_empty.mpr hne) (hX0c.trans hY0c.symm))
  have hdisj1 : Disjoint X1.1 Y1.1 := disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 X1 Y1 hXY1 (nonempty_iff_ne_empty.mpr hne) (hX1c.trans hY1c.symm))
  have hdisj2 : Disjoint X2.1 Y2.1 := disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 X2 Y2 hXY2 (nonempty_iff_ne_empty.mpr hne) (hX2c.trans hY2c.symm))
  let Sverts : Finset Block13 := S1.biUnion fun c => (cls c).image Subtype.val
  have hSverts_sub : Sverts ⊆ L3 := by
    intro b hb; obtain ⟨c, _, hbi⟩ := mem_biUnion.mp hb
    obtain ⟨X, _, rfl⟩ := mem_image.mp hbi; exact X.2
  have hSverts_card : Sverts.card = 4 := by
    dsimp only [Sverts]
    rw [card_biUnion]
    · rw [sum_congr rfl fun c hc => by
        rw [card_image_of_injective _ Subtype.val_injective, (mem_filter.mp hc).2]]
      simp [hS1_card]
    · intro a _ b _ hne; refine disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp h1; obtain ⟨Y, hY, heq⟩ := mem_image.mp h2
      have hXY : X = Y := Subtype.ext heq.symm
      exact hne ((mem_filter.mp hX).2.symm.trans (hXY ▸ (mem_filter.mp hY).2))
  have hS2_not_S : ∀ Z : ↑L3, c3 Z ∈ S2 → Z.1 ∉ Sverts := by
    intro Z hZc hZin
    obtain ⟨c, hcS1, hbi⟩ := mem_biUnion.mp hZin
    obtain ⟨W, hWc, hWZ⟩ := mem_image.mp hbi
    have hcc : c3 Z = c := (Subtype.ext hWZ.symm : Z = W) ▸ (mem_filter.mp hWc).2
    exact (disjoint_left.mp hdisj12 hcS1) (hcc ▸ hZc)
  have hno4pairs : ∀ (A0 B0 A1 B1 A2 B2 A3 B3 : Block13),
      A0 ∈ L3 → B0 ∈ L3 → A1 ∈ L3 → B1 ∈ L3 → A2 ∈ L3 → B2 ∈ L3 → A3 ∈ L3 → B3 ∈ L3 →
      Disjoint A0 B0 → Disjoint A1 B1 → Disjoint A2 B2 → Disjoint A3 B3 →
      ([A0, B0, A1, B1, A2, B2, A3, B3] : List Block13).Nodup → False := by
    intro A0 B0 A1 B1 A2 B2 A3 B3 hA0 hB0 hA1 hB1 hA2 hB2 hA3 hB3 hd0 hd1 hd2 hd3 hnd
    let L8 : List Block13 := [A0, B0, A1, B1, A2, B2, A3, B3]
    have hL8_len : L8.length = 8 := rfl
    let a : Fin 4 → Block13 := fun i => L8[2 * i.1]'(by omega)
    let b : Fin 4 → Block13 := fun i => L8[2 * i.1 + 1]'(by omega)
    refine hno6 (col6_of_disjoint_pairs (m := 4) (by omega) (by omega) a b ?_ ?_ ?_ ?_ ?_ ?_)
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext (by omega)
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext (by omega)
  have hne_of_c : ∀ (U V : ↑L3), c3 U ≠ c3 V → U.1 ≠ V.1 := fun U V h heq => h (congrArg c3 (Subtype.ext heq))
  have hne_S : ∀ (U : ↑L3) (u : Block13), c3 U ∈ S2 → u ∈ Sverts → U.1 ≠ u := fun U u hU hu heq =>
    hS2_not_S U hU (heq ▸ hu)
  have hS_clique : ∀ u ∈ Sverts, ∀ v ∈ Sverts, u ≠ v → (u ∩ v).Nonempty := by
    intro u hu v hv huv
    by_contra hno
    have hduv : Disjoint u v := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hno)
    refine hno4pairs X0.1 Y0.1 X1.1 Y1.1 X2.1 Y2.1 u v X0.2 Y0.2 X1.2 Y1.2 X2.2 Y2.2 (hSverts_sub hu) (hSverts_sub hv)
      hdisj0 hdisj1 hdisj2 hduv ?_
    have hc0m : c0 ∈ S2 := by rw [hS2_eq]; simp
    have hc1m : c1 ∈ S2 := by rw [hS2_eq]; simp
    have hc2m : c2 ∈ S2 := by rw [hS2_eq]; simp
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => hXY0 (Subtype.ext h), hne_of_c X0 X1 (by rw [hX0c, hX1c]; exact hc01),
      hne_of_c X0 Y1 (by rw [hX0c, hY1c]; exact hc01), hne_of_c X0 X2 (by rw [hX0c, hX2c]; exact hc02),
      hne_of_c X0 Y2 (by rw [hX0c, hY2c]; exact hc02), hne_S X0 u (hX0c ▸ hc0m) hu, hne_S X0 v (hX0c ▸ hc0m) hv⟩,
      ⟨hne_of_c Y0 X1 (by rw [hY0c, hX1c]; exact hc01), hne_of_c Y0 Y1 (by rw [hY0c, hY1c]; exact hc01),
      hne_of_c Y0 X2 (by rw [hY0c, hX2c]; exact hc02), hne_of_c Y0 Y2 (by rw [hY0c, hY2c]; exact hc02),
      hne_S Y0 u (hY0c ▸ hc0m) hu, hne_S Y0 v (hY0c ▸ hc0m) hv⟩,
      ⟨fun h => hXY1 (Subtype.ext h), hne_of_c X1 X2 (by rw [hX1c, hX2c]; exact hc12),
      hne_of_c X1 Y2 (by rw [hX1c, hY2c]; exact hc12), hne_S X1 u (hX1c ▸ hc1m) hu, hne_S X1 v (hX1c ▸ hc1m) hv⟩,
      ⟨hne_of_c Y1 X2 (by rw [hY1c, hX2c]; exact hc12), hne_of_c Y1 Y2 (by rw [hY1c, hY2c]; exact hc12),
      hne_S Y1 u (hY1c ▸ hc1m) hu, hne_S Y1 v (hY1c ▸ hc1m) hv⟩,
      ⟨fun h => hXY2 (Subtype.ext h), hne_S X2 u (hX2c ▸ hc2m) hu, hne_S X2 v (hX2c ▸ hc2m) hv⟩,
      ⟨hne_S Y2 u (hY2c ▸ hc2m) hu, hne_S Y2 v (hY2c ▸ hc2m) hv⟩, huv⟩
  have horient : ∀ (A B C D E F : ↑L3), A ≠ B → C ≠ D → E ≠ F →
      c3 A = c3 B → c3 C = c3 D → c3 E = c3 F →
      c3 A ≠ c3 C → c3 A ≠ c3 E → c3 C ≠ c3 E →
      c3 A ∈ S2 → c3 C ∈ S2 → c3 E ∈ S2 →
      Disjoint A.1 B.1 → Disjoint C.1 D.1 → Disjoint E.1 F.1 →
      ∃ P Q : ↑L3, (P = A ∧ Q = B ∨ P = B ∧ Q = A) ∧ ∀ u ∈ Sverts, (u ∩ Q.1).Nonempty := by
    intro A B C D E F hAB hCD hEF hcAB hcCD hcEF hAC hAE hCE hAS hCS hES hdAB hdCD hdEF
    by_cases hB : ∀ u ∈ Sverts, (u ∩ B.1).Nonempty
    · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, hB⟩
    · push Not at hB; obtain ⟨v, hvS, hvB⟩ := hB
      have hdvB : Disjoint v B.1 := disjoint_iff_inter_eq_empty.mpr hvB
      refine ⟨B, A, Or.inr ⟨rfl, rfl⟩, fun u huS => ?_⟩
      by_contra huA
      have hduA : Disjoint u A.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp huA)
      by_cases huv : u = v
      · subst huv; exact hInd3Free ⟨A.1, A.2, B.1, B.2, u, hSverts_sub huS, hdAB, hduA.symm, hdvB.symm⟩
      · refine hno4pairs u A.1 v B.1 C.1 D.1 E.1 F.1
          (hSverts_sub huS) A.2 (hSverts_sub hvS) B.2 C.2 D.2 E.2 F.2
          hduA hdvB hdCD hdEF ?_
        have hBS : c3 B ∈ S2 := hcAB ▸ hAS
        have hDS : c3 D ∈ S2 := hcCD ▸ hCS
        have hFS : c3 F ∈ S2 := hcEF ▸ hES
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(hne_S A u hAS huS).symm, huv, (hne_S B u hBS huS).symm, (hne_S C u hCS huS).symm,
          (hne_S D u hDS huS).symm, (hne_S E u hES huS).symm, (hne_S F u hFS huS).symm⟩,
          ⟨hne_S A v hAS hvS, fun h => hAB (Subtype.ext h), hne_of_c A C hAC,
          hne_of_c A D (hcCD ▸ hAC), hne_of_c A E hAE, hne_of_c A F (hcEF ▸ hAE)⟩,
          ⟨(hne_S B v hBS hvS).symm, (hne_S C v hCS hvS).symm, (hne_S D v hDS hvS).symm,
          (hne_S E v hES hvS).symm, (hne_S F v hFS hvS).symm⟩,
          ⟨hne_of_c B C (hcAB ▸ hAC), hne_of_c B D (hcAB ▸ hcCD ▸ hAC),
          hne_of_c B E (hcAB ▸ hAE), hne_of_c B F (hcAB ▸ hcEF ▸ hAE)⟩,
          ⟨fun h => hCD (Subtype.ext h), hne_of_c C E hCE, hne_of_c C F (hcEF ▸ hCE)⟩,
          ⟨hne_of_c D E (hcCD ▸ hCE), hne_of_c D F (hcCD ▸ hcEF ▸ hCE)⟩,
          fun h => hEF (Subtype.ext h)⟩
  have hc0m : c0 ∈ S2 := by rw [hS2_eq]; simp
  have hc1m : c1 ∈ S2 := by rw [hS2_eq]; simp
  have hc2m : c2 ∈ S2 := by rw [hS2_eq]; simp
  obtain ⟨P0, Q0, hPQ0, hQ0_hit⟩ := horient X0 Y0 X1 Y1 X2 Y2 hXY0 hXY1 hXY2
    (hX0c.trans hY0c.symm) (hX1c.trans hY1c.symm) (hX2c.trans hY2c.symm)
    (by rw [hX0c, hX1c]; exact hc01) (by rw [hX0c, hX2c]; exact hc02) (by rw [hX1c, hX2c]; exact hc12)
    (hX0c ▸ hc0m) (hX1c ▸ hc1m) (hX2c ▸ hc2m) hdisj0 hdisj1 hdisj2
  obtain ⟨P1, Q1, hPQ1, hQ1_hit⟩ := horient X1 Y1 X0 Y0 X2 Y2 hXY1 hXY0 hXY2
    (hX1c.trans hY1c.symm) (hX0c.trans hY0c.symm) (hX2c.trans hY2c.symm)
    (by rw [hX1c, hX0c]; exact hc01.symm) (by rw [hX1c, hX2c]; exact hc12) (by rw [hX0c, hX2c]; exact hc02)
    (hX1c ▸ hc1m) (hX0c ▸ hc0m) (hX2c ▸ hc2m) hdisj1 hdisj0 hdisj2
  obtain ⟨P2, Q2, hPQ2, hQ2_hit⟩ := horient X2 Y2 X0 Y0 X1 Y1 hXY2 hXY0 hXY1
    (hX2c.trans hY2c.symm) (hX0c.trans hY0c.symm) (hX1c.trans hY1c.symm)
    (by rw [hX2c, hX0c]; exact hc02.symm) (by rw [hX2c, hX1c]; exact hc12.symm) (by rw [hX0c, hX1c]; exact hc01)
    (hX2c ▸ hc2m) (hX0c ▸ hc0m) (hX1c ▸ hc1m) hdisj2 hdisj0 hdisj1
  have hP0c : c3 P0 = c0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hX0c; exact hY0c
  have hQ0c : c3 Q0 = c0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hY0c; exact hX0c
  have hP1c : c3 P1 = c1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hX1c; exact hY1c
  have hQ1c : c3 Q1 = c1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hY1c; exact hX1c
  have hP2c : c3 P2 = c2 := by rcases hPQ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hX2c; exact hY2c
  have hQ2c : c3 Q2 = c2 := by rcases hPQ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hY2c; exact hX2c
  have hPQ0_ne : P0 ≠ Q0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hXY0; exact hXY0.symm
  have hPQ1_ne : P1 ≠ Q1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hXY1; exact hXY1.symm
  have hPQ2_ne : P2 ≠ Q2 := by rcases hPQ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hXY2; exact hXY2.symm
  have hd0 : Disjoint P0.1 Q0.1 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj0; exact hdisj0.symm
  have hd1 : Disjoint P1.1 Q1.1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj1; exact hdisj1.symm
  have hd2 : Disjoint P2.1 Q2.1 := by rcases hPQ2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj2; exact hdisj2.symm
  have hnoK3_S2 : ∀ (A B C : ↑L3), c3 A ∈ S2 → c3 B ∈ S2 → c3 C ∈ S2 →
      c3 A ≠ c3 B → c3 A ≠ c3 C → c3 B ≠ c3 C →
      (∀ u ∈ Sverts, (u ∩ A.1).Nonempty) → (∀ u ∈ Sverts, (u ∩ B.1).Nonempty) → (∀ u ∈ Sverts, (u ∩ C.1).Nonempty) →
      (A.1 ∩ B.1).Nonempty → (A.1 ∩ C.1).Nonempty → (B.1 ∩ C.1).Nonempty → False := by
    intro A B C hAS hBS hCS hAB hAC hBC hAh hBh hCh hIAB hIAC hIBC
    let K : Finset Block13 := insert A.1 (insert B.1 (insert C.1 Sverts))
    have hAnot : A.1 ∉ insert B.1 (insert C.1 Sverts) := fun h => by
      rcases mem_insert.mp h with h1 | h'
      · exact hne_of_c A B hAB h1
      · rcases mem_insert.mp h' with h2 | hS
        · exact hne_of_c A C hAC h2
        · exact hS2_not_S A hAS hS
    have hBnot : B.1 ∉ insert C.1 Sverts := fun h => by
      rcases mem_insert.mp h with h1 | hS
      · exact hne_of_c B C hBC h1
      · exact hS2_not_S B hBS hS
    refine hnoK7 ⟨K, insert_subset A.2 (insert_subset B.2 (insert_subset C.2 hSverts_sub)), ?_, ?_⟩
    · rw [card_insert_of_notMem hAnot, card_insert_of_notMem hBnot, card_insert_of_notMem (hS2_not_S C hCS), hSverts_card]
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx1 <;> rcases mem_insert.mp hy with rfl | hy1
      · exact absurd rfl hxy
      · rcases mem_insert.mp hy1 with rfl | hy2; exact hIAB
        rcases mem_insert.mp hy2 with rfl | hyS; exact hIAC; rw [inter_comm]; exact hAh y hyS
      · rcases mem_insert.mp hx1 with rfl | hx2; rw [inter_comm]; exact hIAB
        rcases mem_insert.mp hx2 with rfl | hxS; rw [inter_comm]; exact hIAC; exact hAh x hxS
      · rcases mem_insert.mp hx1 with rfl | hx2 <;> rcases mem_insert.mp hy1 with rfl | hy2
        · exact absurd rfl hxy
        · rcases mem_insert.mp hy2 with rfl | hyS; exact hIBC; rw [inter_comm]; exact hBh y hyS
        · rcases mem_insert.mp hx2 with rfl | hxS; rw [inter_comm]; exact hIBC; exact hBh x hxS
        · rcases mem_insert.mp hx2 with rfl | hxS <;> rcases mem_insert.mp hy2 with rfl | hyS
          · exact absurd rfl hxy
          · rw [inter_comm]; exact hCh y hyS
          · exact hCh x hxS
          · exact hS_clique x hxS y hyS hxy
  have hsolve_ord : ∀ (A0 B0 A1 B1 A2 B2 : ↑L3),
      A0 ≠ B0 → A1 ≠ B1 → A2 ≠ B2 →
      c3 A0 = c3 B0 → c3 A1 = c3 B1 → c3 A2 = c3 B2 →
      c3 A0 ≠ c3 A1 → c3 A0 ≠ c3 A2 → c3 A1 ≠ c3 A2 →
      c3 A0 ∈ S2 → c3 A1 ∈ S2 → c3 A2 ∈ S2 →
      Disjoint A0.1 B0.1 → Disjoint A1.1 B1.1 → Disjoint A2.1 B2.1 →
      (∀ u ∈ Sverts, (u ∩ B0.1).Nonempty) →
      (∀ u ∈ Sverts, (u ∩ B1.1).Nonempty) →
      (∀ u ∈ Sverts, (u ∩ B2.1).Nonempty) →
      Disjoint B0.1 B1.1 →
      ∃ u ∈ Sverts, 8 ≤ ((L3.erase u).filter fun B => (u ∩ B).Nonempty).card := by
    intro A0 B0 A1 B1 A2 B2 hAB0 hAB1 hAB2 hc0 hc1 hc2 h01 h02 h12 h0S h1S h2S hdA0 hdA1 hdA2 hB0h hB1h hB2h hdB01
    have hB0S : c3 B0 ∈ S2 := hc0 ▸ h0S
    have hB1S : c3 B1 ∈ S2 := hc1 ▸ h1S
    have hB2S : c3 B2 ∈ S2 := hc2 ▸ h2S
    have hdeg8_of : ∀ u ∈ Sverts,
        ((u ∩ A0.1).Nonempty ∧ (u ∩ A1.1).Nonempty) ∨
        ((u ∩ A0.1).Nonempty ∧ (u ∩ A2.1).Nonempty) ∨
        ((u ∩ A1.1).Nonempty ∧ (u ∩ A2.1).Nonempty) →
        8 ≤ ((L3.erase u).filter fun B => (u ∩ B).Nonempty).card := by
      intro u hu htwo
      have hge8 : ∀ (W1 W2 : ↑L3), c3 W1 ∈ S2 → c3 W2 ∈ S2 →
          W1 ≠ B0 → W1 ≠ B1 → W1 ≠ B2 → W2 ≠ B0 → W2 ≠ B1 → W2 ≠ B2 → W1 ≠ W2 →
          (u ∩ W1.1).Nonempty → (u ∩ W2.1).Nonempty →
          8 ≤ ((L3.erase u).filter fun B => (u ∩ B).Nonempty).card := by
        intro W1 W2 hW1S hW2S h10 h11 h12' h20 h21 h22 hW12 hI1 hI2
        let T : Finset Block13 := insert W1.1 (insert W2.1 (insert B0.1 (insert B1.1 (insert B2.1 (Sverts.erase u)))))
        have hsub : T ⊆ (L3.erase u).filter fun B => (u ∩ B).Nonempty := by
          intro B hB
          rcases mem_insert.mp hB with rfl | hB
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_S W1 u hW1S hu, W1.2⟩, hI1⟩
          rcases mem_insert.mp hB with rfl | hB
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_S W2 u hW2S hu, W2.2⟩, hI2⟩
          rcases mem_insert.mp hB with rfl | hB
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_S B0 u hB0S hu, B0.2⟩, hB0h u hu⟩
          rcases mem_insert.mp hB with rfl | hB
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_S B1 u hB1S hu, B1.2⟩, hB1h u hu⟩
          rcases mem_insert.mp hB with rfl | hB
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne_S B2 u hB2S hu, B2.2⟩, hB2h u hu⟩
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hB).1, hSverts_sub (mem_of_mem_erase hB)⟩,
            hS_clique u hu B (mem_of_mem_erase hB) (mem_erase.mp hB).1.symm⟩
        have hTcard : T.card = 8 := by
          dsimp only [T]
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
            card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem hu, hSverts_card]
          · exact fun h => hS2_not_S B2 hB2S (mem_of_mem_erase h)
          · intro h; rcases mem_insert.mp h with h1 | h2
            · exact hne_of_c B1 B2 (hc1 ▸ hc2 ▸ h12) h1
            · exact hS2_not_S B1 hB1S (mem_of_mem_erase h2)
          · intro h; rcases mem_insert.mp h with h1 | h'
            · exact hne_of_c B0 B1 (hc0 ▸ hc1 ▸ h01) h1
            rcases mem_insert.mp h' with h2 | h3
            · exact hne_of_c B0 B2 (hc0 ▸ hc2 ▸ h02) h2
            · exact hS2_not_S B0 hB0S (mem_of_mem_erase h3)
          · intro h; rcases mem_insert.mp h with h1 | h'
            · exact h20 (Subtype.ext h1)
            rcases mem_insert.mp h' with h2 | h''
            · exact h21 (Subtype.ext h2)
            rcases mem_insert.mp h'' with h3 | h4
            · exact h22 (Subtype.ext h3)
            · exact hS2_not_S W2 hW2S (mem_of_mem_erase h4)
          · intro h; rcases mem_insert.mp h with h0 | h'
            · exact hW12 (Subtype.ext h0)
            rcases mem_insert.mp h' with h1 | h''
            · exact h10 (Subtype.ext h1)
            rcases mem_insert.mp h'' with h2 | h'''
            · exact h11 (Subtype.ext h2)
            rcases mem_insert.mp h''' with h3 | h4
            · exact h12' (Subtype.ext h3)
            · exact hS2_not_S W1 hW1S (mem_of_mem_erase h4)
        exact hTcard ▸ card_le_card hsub
      rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact hge8 A0 A1 h0S h1S hAB0 (fun h => h01 (hc1 ▸ congrArg c3 h)) (fun h => h02 (hc2 ▸ congrArg c3 h))
          (fun h => h01 ((congrArg c3 h).trans hc0.symm).symm) hAB1 (fun h => h12 (hc2 ▸ congrArg c3 h))
          (fun h => h01 (congrArg c3 h)) h0 h1
      · exact hge8 A0 A2 h0S h2S hAB0 (fun h => h01 (hc1 ▸ congrArg c3 h)) (fun h => h02 (hc2 ▸ congrArg c3 h))
          (fun h => h02 ((congrArg c3 h).trans hc0.symm).symm) (fun h => h12 ((congrArg c3 h).trans hc1.symm).symm)
          hAB2 (fun h => h02 (congrArg c3 h)) h0 h2
      · exact hge8 A1 A2 h1S h2S (fun h => h01 ((congrArg c3 h).trans hc0.symm).symm) hAB1 (fun h => h12 (hc2 ▸ congrArg c3 h))
          (fun h => h02 ((congrArg c3 h).trans hc0.symm).symm) (fun h => h12 ((congrArg c3 h).trans hc1.symm).symm)
          hAB2 (fun h => h12 (congrArg c3 h)) h1 h2
    have hno_cross01 : ∀ u ∈ Sverts, ∀ v ∈ Sverts, u ≠ v → Disjoint u A0.1 → Disjoint v A1.1 → False := by
      intro u hu v hv huv hdu hdv
      refine hno4pairs u A0.1 v A1.1 B0.1 B1.1 A2.1 B2.1
        (hSverts_sub hu) A0.2 (hSverts_sub hv) A1.2 B0.2 B1.2 A2.2 B2.2
        hdu hdv hdB01 hdA2 ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨(hne_S A0 u h0S hu).symm, huv, (hne_S A1 u h1S hu).symm, (hne_S B0 u hB0S hu).symm,
        (hne_S B1 u hB1S hu).symm, (hne_S A2 u h2S hu).symm, (hne_S B2 u hB2S hu).symm⟩,
        ⟨hne_S A0 v h0S hv, hne_of_c A0 A1 h01, fun h => hAB0 (Subtype.ext h),
        hne_of_c A0 B1 (hc1 ▸ h01), hne_of_c A0 A2 h02, hne_of_c A0 B2 (hc2 ▸ h02)⟩,
        ⟨(hne_S A1 v h1S hv).symm, (hne_S B0 v hB0S hv).symm, (hne_S B1 v hB1S hv).symm,
        (hne_S A2 v h2S hv).symm, (hne_S B2 v hB2S hv).symm⟩,
        ⟨hne_of_c A1 B0 (hc0 ▸ h01.symm), fun h => hAB1 (Subtype.ext h),
        hne_of_c A1 A2 h12, hne_of_c A1 B2 (hc2 ▸ h12)⟩,
        ⟨hne_of_c B0 B1 (hc0 ▸ hc1 ▸ h01), hne_of_c B0 A2 (hc0 ▸ h02), hne_of_c B0 B2 (hc0 ▸ hc2 ▸ h02)⟩,
        ⟨hne_of_c B1 A2 (hc1 ▸ h12), hne_of_c B1 B2 (hc1 ▸ hc2 ▸ h12)⟩,
        fun h => hAB2 (Subtype.ext h)⟩
    by_cases hE0 : ∃ u ∈ Sverts, Disjoint u A0.1
    · by_cases hE1 : ∃ v ∈ Sverts, Disjoint v A1.1
      · obtain ⟨u0, hu0S, hdu0⟩ := hE0
        obtain ⟨v0, hv0S, hdv0⟩ := hE1
        have huv : u0 = v0 := by by_contra hne; exact hno_cross01 u0 hu0S v0 hv0S hne hdu0 hdv0
        subst huv
        have hne_er : (Sverts.erase u0).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu0S, hSverts_card]; omega)
        obtain ⟨w, hwE⟩ := hne_er
        have hwS : w ∈ Sverts := mem_of_mem_erase hwE
        have hwu : w ≠ u0 := (mem_erase.mp hwE).1
        refine ⟨w, hwS, hdeg8_of w hwS (Or.inl ⟨?_, ?_⟩)⟩
        · by_contra h; exact hno_cross01 w hwS u0 hu0S hwu (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)) hdv0
        · by_contra h; exact hno_cross01 u0 hu0S w hwS hwu.symm hdu0 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
      ·
        push Not at hE1
        have hA1h : ∀ u ∈ Sverts, (u ∩ A1.1).Nonempty := fun u hu => not_disjoint_iff_nonempty_inter.mp (hE1 u hu)
        by_contra hno8; push Not at hno8
        have hall0 : ∀ u ∈ Sverts, Disjoint u A0.1 := fun u hu => by
          by_contra hnd; exact absurd (hdeg8_of u hu (Or.inl ⟨not_disjoint_iff_nonempty_inter.mp hnd, hA1h u hu⟩)) (not_le.mpr (hno8 u hu))
        have hall2 : ∀ u ∈ Sverts, Disjoint u A2.1 := fun u hu => by
          by_contra hnd; exact absurd (hdeg8_of u hu (Or.inr (Or.inr ⟨hA1h u hu, not_disjoint_iff_nonempty_inter.mp hnd⟩))) (not_le.mpr (hno8 u hu))
        obtain ⟨u, huS, v, hvS, huv⟩ := one_lt_card.mp (by omega : 1 < Sverts.card)
        have hA1B0 : (A1.1 ∩ B0.1).Nonempty := by
          by_contra h; exact hInd3Free ⟨A1.1, A1.2, B1.1, B1.2, B0.1, B0.2, hdA1,
            disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h), hdB01.symm⟩
        by_cases hB0B2 : (B0.1 ∩ B2.1).Nonempty
        · by_cases hA1B2 : (A1.1 ∩ B2.1).Nonempty
          · exact hnoK3_S2 A1 B0 B2 h1S hB0S hB2S (hc0 ▸ h01.symm) (hc2 ▸ h12) (hc0 ▸ hc2 ▸ h02)
              hA1h hB0h hB2h hA1B0 hA1B2 hB0B2
          · have hdA1B2 : Disjoint A1.1 B2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hA1B2)
            refine hno4pairs u A0.1 v A2.1 A1.1 B2.1 B0.1 B1.1
              (hSverts_sub huS) A0.2 (hSverts_sub hvS) A2.2 A1.2 B2.2 B0.2 B1.2
              (hall0 u huS) (hall2 v hvS) hdA1B2 hdB01 ?_
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨(hne_S A0 u h0S huS).symm, huv, (hne_S A2 u h2S huS).symm, (hne_S A1 u h1S huS).symm,
              (hne_S B2 u hB2S huS).symm, (hne_S B0 u hB0S huS).symm, (hne_S B1 u hB1S huS).symm⟩,
              ⟨hne_S A0 v h0S hvS, hne_of_c A0 A2 h02, hne_of_c A0 A1 h01,
              hne_of_c A0 B2 (hc2 ▸ h02), fun h => hAB0 (Subtype.ext h), hne_of_c A0 B1 (hc1 ▸ h01)⟩,
              ⟨(hne_S A2 v h2S hvS).symm, (hne_S A1 v h1S hvS).symm, (hne_S B2 v hB2S hvS).symm,
              (hne_S B0 v hB0S hvS).symm, (hne_S B1 v hB1S hvS).symm⟩,
              ⟨hne_of_c A2 A1 h12.symm, fun h => hAB2 (Subtype.ext h),
              hne_of_c A2 B0 (hc0 ▸ h02.symm), hne_of_c A2 B1 (hc1 ▸ h12.symm)⟩,
              ⟨hne_of_c A1 B2 (hc2 ▸ h12), hne_of_c A1 B0 (hc0 ▸ h01.symm), fun h => hAB1 (Subtype.ext h)⟩,
              ⟨hne_of_c B2 B0 (hc0 ▸ hc2 ▸ h02.symm), hne_of_c B2 B1 (hc1 ▸ hc2 ▸ h12.symm)⟩,
              hne_of_c B0 B1 (hc0 ▸ hc1 ▸ h01)⟩
        · have hdB0B2 : Disjoint B0.1 B2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hB0B2)
          refine hno4pairs u A0.1 v A2.1 B0.1 B2.1 A1.1 B1.1
            (hSverts_sub huS) A0.2 (hSverts_sub hvS) A2.2 B0.2 B2.2 A1.2 B1.2
            (hall0 u huS) (hall2 v hvS) hdB0B2 hdA1 ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(hne_S A0 u h0S huS).symm, huv, (hne_S A2 u h2S huS).symm, (hne_S B0 u hB0S huS).symm,
            (hne_S B2 u hB2S huS).symm, (hne_S A1 u h1S huS).symm, (hne_S B1 u hB1S huS).symm⟩,
            ⟨hne_S A0 v h0S hvS, hne_of_c A0 A2 h02, fun h => hAB0 (Subtype.ext h),
            hne_of_c A0 B2 (hc2 ▸ h02), hne_of_c A0 A1 h01, hne_of_c A0 B1 (hc1 ▸ h01)⟩,
            ⟨(hne_S A2 v h2S hvS).symm, (hne_S B0 v hB0S hvS).symm, (hne_S B2 v hB2S hvS).symm,
            (hne_S A1 v h1S hvS).symm, (hne_S B1 v hB1S hvS).symm⟩,
            ⟨hne_of_c A2 B0 (hc0 ▸ h02.symm), fun h => hAB2 (Subtype.ext h),
            hne_of_c A2 A1 h12.symm, hne_of_c A2 B1 (hc1 ▸ h12.symm)⟩,
            ⟨hne_of_c B0 B2 (hc0 ▸ hc2 ▸ h02), hne_of_c B0 A1 (hc0 ▸ h01), hne_of_c B0 B1 (hc0 ▸ hc1 ▸ h01)⟩,
            ⟨hne_of_c B2 A1 (hc2 ▸ h12.symm), hne_of_c B2 B1 (hc1 ▸ hc2 ▸ h12.symm)⟩,
            fun h => hAB1 (Subtype.ext h)⟩
    ·
      push Not at hE0
      have hA0h : ∀ u ∈ Sverts, (u ∩ A0.1).Nonempty := fun u hu => not_disjoint_iff_nonempty_inter.mp (hE0 u hu)
      by_contra hno8; push Not at hno8
      have hall1 : ∀ u ∈ Sverts, Disjoint u A1.1 := fun u hu => by
        by_contra hnd; exact absurd (hdeg8_of u hu (Or.inl ⟨hA0h u hu, not_disjoint_iff_nonempty_inter.mp hnd⟩)) (not_le.mpr (hno8 u hu))
      have hall2 : ∀ u ∈ Sverts, Disjoint u A2.1 := fun u hu => by
        by_contra hnd; exact absurd (hdeg8_of u hu (Or.inr (Or.inl ⟨hA0h u hu, not_disjoint_iff_nonempty_inter.mp hnd⟩))) (not_le.mpr (hno8 u hu))
      obtain ⟨u, huS, v, hvS, huv⟩ := one_lt_card.mp (by omega : 1 < Sverts.card)
      have hA0B1 : (A0.1 ∩ B1.1).Nonempty := by
        by_contra h; exact hInd3Free ⟨A0.1, A0.2, B0.1, B0.2, B1.1, B1.2, hdA0,
          disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h), hdB01⟩
      by_cases hB1B2 : (B1.1 ∩ B2.1).Nonempty
      · by_cases hA0B2 : (A0.1 ∩ B2.1).Nonempty
        · exact hnoK3_S2 A0 B1 B2 h0S hB1S hB2S (hc1 ▸ h01) (hc2 ▸ h02) (hc1 ▸ hc2 ▸ h12)
            hA0h hB1h hB2h hA0B1 hA0B2 hB1B2
        · have hdA0B2 : Disjoint A0.1 B2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hA0B2)
          refine hno4pairs u A1.1 v A2.1 A0.1 B2.1 B0.1 B1.1
            (hSverts_sub huS) A1.2 (hSverts_sub hvS) A2.2 A0.2 B2.2 B0.2 B1.2
            (hall1 u huS) (hall2 v hvS) hdA0B2 hdB01 ?_
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨(hne_S A1 u h1S huS).symm, huv, (hne_S A2 u h2S huS).symm, (hne_S A0 u h0S huS).symm,
            (hne_S B2 u hB2S huS).symm, (hne_S B0 u hB0S huS).symm, (hne_S B1 u hB1S huS).symm⟩,
            ⟨hne_S A1 v h1S hvS, hne_of_c A1 A2 h12, hne_of_c A1 A0 h01.symm,
            hne_of_c A1 B2 (hc2 ▸ h12), hne_of_c A1 B0 (hc0 ▸ h01.symm), fun h => hAB1 (Subtype.ext h)⟩,
            ⟨(hne_S A2 v h2S hvS).symm, (hne_S A0 v h0S hvS).symm, (hne_S B2 v hB2S hvS).symm,
            (hne_S B0 v hB0S hvS).symm, (hne_S B1 v hB1S hvS).symm⟩,
            ⟨hne_of_c A2 A0 h02.symm, fun h => hAB2 (Subtype.ext h),
            hne_of_c A2 B0 (hc0 ▸ h02.symm), hne_of_c A2 B1 (hc1 ▸ h12.symm)⟩,
            ⟨hne_of_c A0 B2 (hc2 ▸ h02), fun h => hAB0 (Subtype.ext h), hne_of_c A0 B1 (hc1 ▸ h01)⟩,
            ⟨hne_of_c B2 B0 (hc0 ▸ hc2 ▸ h02.symm), hne_of_c B2 B1 (hc1 ▸ hc2 ▸ h12.symm)⟩,
            hne_of_c B0 B1 (hc0 ▸ hc1 ▸ h01)⟩
      · have hdB1B2 : Disjoint B1.1 B2.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hB1B2)
        refine hno4pairs u A1.1 v A2.1 B1.1 B2.1 A0.1 B0.1
          (hSverts_sub huS) A1.2 (hSverts_sub hvS) A2.2 B1.2 B2.2 A0.2 B0.2
          (hall1 u huS) (hall2 v hvS) hdB1B2 hdA0 ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨(hne_S A1 u h1S huS).symm, huv, (hne_S A2 u h2S huS).symm, (hne_S B1 u hB1S huS).symm,
          (hne_S B2 u hB2S huS).symm, (hne_S A0 u h0S huS).symm, (hne_S B0 u hB0S huS).symm⟩,
          ⟨hne_S A1 v h1S hvS, hne_of_c A1 A2 h12, fun h => hAB1 (Subtype.ext h),
          hne_of_c A1 B2 (hc2 ▸ h12), hne_of_c A1 A0 h01.symm, hne_of_c A1 B0 (hc0 ▸ h01.symm)⟩,
          ⟨(hne_S A2 v h2S hvS).symm, (hne_S B1 v hB1S hvS).symm, (hne_S B2 v hB2S hvS).symm,
          (hne_S A0 v h0S hvS).symm, (hne_S B0 v hB0S hvS).symm⟩,
          ⟨hne_of_c A2 B1 (hc1 ▸ h12.symm), fun h => hAB2 (Subtype.ext h),
          hne_of_c A2 A0 h02.symm, hne_of_c A2 B0 (hc0 ▸ h02.symm)⟩,
          ⟨hne_of_c B1 B2 (hc1 ▸ hc2 ▸ h12), hne_of_c B1 A0 (hc1 ▸ h01.symm), hne_of_c B1 B0 (hc0 ▸ hc1 ▸ h01.symm)⟩,
          ⟨hne_of_c B2 A0 (hc2 ▸ h02.symm), hne_of_c B2 B0 (hc0 ▸ hc2 ▸ h02.symm)⟩,
          fun h => hAB0 (Subtype.ext h)⟩
  have hex_u : ∃ u ∈ Sverts, 8 ≤ ((L3.erase u).filter fun B => (u ∩ B).Nonempty).card := by
    by_cases h01 : (Q0.1 ∩ Q1.1).Nonempty
    · by_cases h02 : (Q0.1 ∩ Q2.1).Nonempty
      · by_cases h12 : (Q1.1 ∩ Q2.1).Nonempty
        · exact absurd (hnoK3_S2 Q0 Q1 Q2 (hQ0c ▸ hc0m) (hQ1c ▸ hc1m) (hQ2c ▸ hc2m)
            (by rw [hQ0c, hQ1c]; exact hc01) (by rw [hQ0c, hQ2c]; exact hc02) (by rw [hQ1c, hQ2c]; exact hc12)
            hQ0_hit hQ1_hit hQ2_hit h01 h02 h12) False.elim
        · exact hsolve_ord P1 Q1 P2 Q2 P0 Q0 hPQ1_ne hPQ2_ne hPQ0_ne
            (hP1c.trans hQ1c.symm) (hP2c.trans hQ2c.symm) (hP0c.trans hQ0c.symm)
            (by rw [hP1c, hP2c]; exact hc12) (by rw [hP1c, hP0c]; exact hc01.symm) (by rw [hP2c, hP0c]; exact hc02.symm)
            (hP1c ▸ hc1m) (hP2c ▸ hc2m) (hP0c ▸ hc0m) hd1 hd2 hd0 hQ1_hit hQ2_hit hQ0_hit
            (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h12))
      · exact hsolve_ord P0 Q0 P2 Q2 P1 Q1 hPQ0_ne hPQ2_ne hPQ1_ne
          (hP0c.trans hQ0c.symm) (hP2c.trans hQ2c.symm) (hP1c.trans hQ1c.symm)
          (by rw [hP0c, hP2c]; exact hc02) (by rw [hP0c, hP1c]; exact hc01) (by rw [hP2c, hP1c]; exact hc12.symm)
          (hP0c ▸ hc0m) (hP2c ▸ hc2m) (hP1c ▸ hc1m) hd0 hd2 hd1 hQ0_hit hQ2_hit hQ1_hit
          (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h02))
    · exact hsolve_ord P0 Q0 P1 Q1 P2 Q2 hPQ0_ne hPQ1_ne hPQ2_ne
        (hP0c.trans hQ0c.symm) (hP1c.trans hQ1c.symm) (hP2c.trans hQ2c.symm)
        (by rw [hP0c, hP1c]; exact hc01) (by rw [hP0c, hP2c]; exact hc02) (by rw [hP1c, hP2c]; exact hc12)
        (hP0c ▸ hc0m) (hP1c ▸ hc1m) (hP2c ▸ hc2m) hd0 hd1 hd2 hQ0_hit hQ1_hit hQ2_hit
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h01))
  obtain ⟨u, huS, hu8⟩ := hex_u
  obtain ⟨c, hcS1, hbi⟩ := mem_biUnion.mp huS
  obtain ⟨U, hUc, hUu⟩ := mem_image.mp hbi
  have hcls_c : (cls c).card = 1 := (mem_filter.mp hcS1).2
  refine ⟨c, hcls_c, fun A hAc => ?_⟩
  have hAU : A = U := by
    obtain ⟨W, hW⟩ := card_eq_one.mp hcls_c
    have h1 : A ∈ cls c := mem_filter.mpr ⟨mem_attach _ _, hAc⟩
    rw [hW, mem_singleton] at h1 hUc
    exact h1.trans hUc.symm
  rw [hAU, hUu]; exact hu8

private noncomputable def k7Av (L : Finset Block13) {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) (k4Mask : Fin 6 → Bool)
    (v : Fin 13) (i : Fin 6) : ℕ :=
  let Sc := colorSupp c3 (cAct i)
  if 6 ≤ Sc.card ∨ k4Mask i = true then
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      (L3.filter fun b => v ∈ b).card - Sc.card
  else
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      (if v ∈ colorSupp c3 c_last then 1 else 0) +
      (Finset.univ.filter fun j : Fin 6 =>
        v ∈ colorSupp c3 (cAct j) ∧ (colorSupp c3 (cAct j)).card ≤ 4).card - Sc.card

private noncomputable def k7Score (L : Finset Block13) {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) (k4Mask : Fin 6 → Bool)
    (need : Fin 13 → ℕ) (v : Fin 13) (i : Fin 6) : ℕ :=
  k7Av L c3 c_last cAct k4Mask v i -
    min (need v - 1) (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card

set_option maxHeartbeats 2000000 in
private lemma k7_build_precover_of_int_frac (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hc_last_1 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (k4Mask : Fin 6 → Bool)
    (hk4 : ∀ i : Fin 6, k4Mask i = true →
      ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = cAct i →
      ∀ B ∈ L.filter fun b => 3 ≤ b.card, B ≠ A.1 → (A.1 ∩ B).Nonempty)
    (need : Fin 13 → ℕ)
    (D : ℕ) (hD : 0 < D)
    (x : Fin 13 → Fin 6 → ℕ)
    (hx_le : ∀ v i, x v i ≤ D)
    (hx_zero : ∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0)
    (hx_dem : ∀ v, need v * D ≤ ∑ i : Fin 6, x v i)
    (hx_cap : ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct k4Mask need v i ≤ b), x v i ≤ b * D) :
    ∃ N0 : Fin 7 → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      N0 c_last = ∅ ∧
      ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Scm (i : Fin 6) : Block13 := colorSupp c3 (cAct i)
  let av (v : Fin 13) (i : Fin 6) : ℕ := k7Av L c3 c_last cAct k4Mask v i
  let score (v : Fin 13) (i : Fin 6) : ℕ := k7Score L c3 c_last cAct k4Mask need v i
  let forb (v : Fin 13) : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => v ∈ Scm i
  obtain ⟨Sch, hSch_card, hSch_disj, hSch_stair⟩ :=
    exists_static_staircase_of_int_frac need forb score D hD x hx_le
      (fun v i hi => hx_zero v i (mem_filter.mp hi).2)
      (fun v => by rw [Nat.mul_comm]; exact hx_dem v)
      (fun i b hb => by
        by_cases hb13 : b = 13
        · subst hb13
          calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (score v i) ≤ 13), x v i
              ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (score v i) ≤ 13), D :=
                sum_le_sum fun v _ => hx_le v i
            _ = (Finset.univ.filter (fun v : Fin 13 => min 13 (score v i) ≤ 13)).card * D := by
                rw [sum_const, smul_eq_mul]
            _ ≤ 13 * D := Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
            _ = D * 13 := Nat.mul_comm _ _
        · have hlt13 : b < 13 := by omega
          have heq : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (score v i) ≤ b), x v i =
              ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ Scm i ∧ score v i ≤ b), x v i := by
            rw [← sum_filter_add_sum_filter_not (Finset.univ.filter fun v : Fin 13 => min 13 (score v i) ≤ b)
              (fun v => v ∉ Scm i)]
            have h0 : ∑ v ∈ (Finset.univ.filter fun v : Fin 13 => min 13 (score v i) ≤ b).filter (fun v => ¬ v ∉ Scm i), x v i = 0 :=
              sum_eq_zero fun v hv => hx_zero v i (not_not.mp (mem_filter.mp hv).2)
            rw [h0, add_zero]
            refine sum_congr ?_ fun _ _ => rfl
            ext v; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hmin, hv⟩; exact ⟨hv, by omega⟩
            · rintro ⟨hv, hsc⟩; exact ⟨by omega, hv⟩
          rw [heq, Nat.mul_comm]; exact hx_cap i b)
  have hfilt_eq : ∀ (v : Fin 13) (i : Fin 6),
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (Scm i)) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).filter (fun e => Disjoint e (Scm i)) := fun v i => by
    ext e; simp only [mem_filter]; tauto
  have hAv_lb : ∀ (v : Fin 13) (i : Fin 6), v ∉ Scm i →
      av v i ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Scm i)).card := fun v i hvnot => by
    rw [← hfilt_eq v i]
    dsimp only [av, k7Av]
    by_cases hcond : 6 ≤ (Scm i).card ∨ k4Mask i = true
    · rw [if_pos hcond]
      rcases hcond with h6 | hk4i
      · have h2 : (L3.attach.filter fun X => c3 X = cAct i).card = 2 := by
          have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free (cAct i)
          have hge1 := card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 (cAct i))
          by_contra hne2
          have h1 : (L3.attach.filter fun X => c3 X = cAct i).card = 1 := by dsimp only [L3] at hne2 ⊢; omega
          obtain ⟨A, hA⟩ := card_eq_one.mp h1
          have hSc_eq : Scm i = A.1 := by dsimp only [Scm, colorSupp]; rw [hA, singleton_biUnion]
          have := hSc_eq ▸ hb4 A.1 (mem_filter.mp A.2).1; omega
        have hbon := ind3free_size2_bonus hsize hlin hcov hInd3Free c3 hc3 (cAct i) h2 v hvnot
        dsimp only [L3, Scm] at hbon ⊢; omega
      · have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free (cAct i)
        have hge1 := card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 (cAct i))
        by_cases h2 : (L3.attach.filter fun X => c3 X = cAct i).card = 2
        · have hbon := ind3free_size2_bonus hsize hlin hcov hInd3Free c3 hc3 (cAct i) h2 v hvnot
          dsimp only [L3, Scm] at hbon ⊢; omega
        · have h1 : (L3.attach.filter fun X => c3 X = cAct i).card = 1 := by dsimp only [L3] at h2 ⊢; omega
          obtain ⟨A, hA⟩ := card_eq_one.mp h1
          have hAc : c3 A = cAct i := (mem_filter.mp (show A ∈ L3.attach.filter (fun X => c3 X = cAct i) by rw [hA]; simp)).2
          have hSc_eq : Scm i = A.1 := by dsimp only [Scm, colorSupp]; rw [hA, singleton_biUnion]
          have hav_raw := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot (L3.filter fun b => v ∈ b)
            Subset.rfl (fun C hC => by
              have hCL3 : C ∈ L3 := (mem_filter.mp hC).1
              have hCA : C ≠ A.1 := fun h => hvnot (hSc_eq ▸ h ▸ (mem_filter.mp hC).2)
              change (C ∩ Scm i).Nonempty
              rw [hSc_eq, inter_comm]
              exact hk4 i hk4i A hAc C hCL3 hCA)
          dsimp only [L3, Scm] at hav_raw ⊢; omega
    · rw [if_neg hcond]
      push Not at hcond
      let Hhit : Finset Block13 := (L3.filter fun b => v ∈ b).filter fun b =>
        ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c_last ∨ (c3 ⟨b, hb⟩ ≠ cAct i ∧ (colorSupp c3 (c3 ⟨b, hb⟩)).card ≤ 4)
      have hHhit_hit : ∀ C ∈ Hhit, (C ∩ Scm i).Nonempty := fun C hC => by
        obtain ⟨hb, hor⟩ := (mem_filter.mp hC).2
        have hC_ne : c3 ⟨C, hb⟩ ≠ cAct i := by
          rcases hor with hl | ⟨hne, _⟩
          · rw [hl]; exact (hcAct_ne i).symm
          · exact hne
        have hC_sing : (L3.attach.filter fun X => c3 X = c3 ⟨C, hb⟩).card = 1 := by
          rcases hor with hl | ⟨_, hle4⟩
          · rw [hl]; exact hc_last_1
          · have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free (c3 ⟨C, hb⟩)
            have hge1 := card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 (c3 ⟨C, hb⟩))
            by_contra hne1
            have h2 : (L3.attach.filter fun X => c3 X = c3 ⟨C, hb⟩).card = 2 := by dsimp only [L3] at hne1 ⊢; omega
            obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp h2
            have hcard := colorSupp_card_eq_sum c3 hc3 (c3 ⟨C, hb⟩)
            rw [hABeq, sum_pair hAB] at hcard
            have := (mem_filter.mp A.2).2; have := (mem_filter.mp B.2).2; omega
        have hcls_eq : L3.attach.filter (fun X => c3 X = c3 ⟨C, hb⟩) = {⟨C, hb⟩} := by
          obtain ⟨W, hW⟩ := card_eq_one.mp hC_sing
          have hmem : (⟨C, hb⟩ : ↑L3) ∈ L3.attach.filter fun X => c3 X = c3 ⟨C, hb⟩ :=
            mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hW, mem_singleton] at hmem
          rw [hW, hmem]
        obtain ⟨B, hBc, hI⟩ := non6col_singleton_hits_all c3 hc3 hno6 (c3 ⟨C, hb⟩) ⟨C, hb⟩ hcls_eq (cAct i) hC_ne.symm
        obtain ⟨x, hx⟩ := hI
        exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hx).2⟩⟩⟩
      have hHhit_card : (if v ∈ colorSupp c3 c_last then 1 else 0) +
          (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card ≤ Hhit.card := by
        let J : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4
        let Cset : Finset (Fin 7) := J.image cAct ∪ (if v ∈ colorSupp c3 c_last then {c_last} else ∅)
        have hdisjC : Disjoint (J.image cAct) (if v ∈ colorSupp c3 c_last then {c_last} else ∅) := by
          split_ifs
          · refine disjoint_right.mpr fun c hc hmem => ?_
            rw [mem_singleton.mp hc] at hmem; obtain ⟨j, _, hj⟩ := mem_image.mp hmem; exact hcAct_ne j hj
          · exact disjoint_empty_right _
        have hCset_card : Cset.card = J.card + (if v ∈ colorSupp c3 c_last then 1 else 0) := by
          dsimp only [Cset]; rw [card_union_of_disjoint hdisjC, card_image_of_injective _ hcAct_inj]; split_ifs <;> simp
        have hC_le : Cset.card ≤ Hhit.card := by
          have hex : ∀ col ∈ Cset, ∃ B ∈ Hhit, ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = col := fun col hcol => by
            rcases mem_union.mp hcol with hJ | hL
            · obtain ⟨j, hjJ, rfl⟩ := mem_image.mp hJ
              have hvj := (mem_filter.mp hjJ).2.1; have hle4 := (mem_filter.mp hjJ).2.2
              obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hvj
              have hjne : j ≠ i := fun h => hvnot (h ▸ hvj)
              refine ⟨A.1, mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, hvA⟩, A.2, Or.inr ⟨?_, ?_⟩⟩, A.2, hAc⟩
              · rw [hAc]; exact fun h => hjne (hcAct_inj h)
              · rw [hAc]; exact hle4
            · split_ifs at hL with hvl
              · rw [mem_singleton.mp hL]; obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hvl
                exact ⟨A.1, mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, hvA⟩, A.2, Or.inl hAc⟩, A.2, hAc⟩
              · exact absurd hL (notMem_empty _)
          refine card_le_card_of_injOn (fun col => if h : col ∈ Cset then (hex col h).choose else ∅)
            (fun col hcol => by
              have h' : col ∈ Cset := mem_coe.mp hcol; simp only [dif_pos h']
              exact mem_coe.mpr (hex col h').choose_spec.1)
            (fun c1 h1 c2 h2 heq => by
              have h1' : c1 ∈ Cset := mem_coe.mp h1; have h2' : c2 ∈ Cset := mem_coe.mp h2
              simp only [dif_pos h1', dif_pos h2'] at heq
              obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec
              obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
              have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
              rw [← hc1, ← hc2, hsub])
        dsimp only [J] at hCset_card
        omega
      have hav_raw := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot Hhit
        (filter_subset _ _) hHhit_hit
      dsimp only [L3, Scm] at hav_raw hHhit_card ⊢; omega
  let A (i : Fin 6) : Block13 := Finset.univ.filter fun v : Fin 13 => i ∈ Sch v
  have hneed_cov : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun i : Fin 6 => v ∈ A i).card := fun v => by
    have heq : (Finset.univ.filter fun i : Fin 6 => v ∈ A i) = Sch v := by ext i; simp [A]
    rw [heq, hSch_card v]
  have hstair : ∀ t : Fin 6, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (Scm t)).card := fun t => by
    obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (fun v => score v t) (hSch_stair t)
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hfiA : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
    have hfiS : t ∈ Sch (f i) := (mem_filter.mp hfiA).2
    have hvnot : f i ∉ Scm t := fun h => disjoint_left.mp (hSch_disj (f i)) hfiS (mem_filter.mpr ⟨mem_univ t, h⟩)
    have h1 := hfi i
    have hav := hAv_lb (f i) t hvnot
    have hmin : min (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card
        (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
        min (need (f i) - 1) (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card := by omega
    dsimp only [score, k7Score] at h1; dsimp only [av] at hav; dsimp only [Scm] at hmin hav ⊢
    omega
  obtain ⟨M0, hM0_sub, hM0_match, hM0_disjS, _hM0_pdisj, hM0_cov⟩ :=
    build_precover_dynamic_future L Scm (Equiv.refl (Fin 6)) (Equiv.refl (Fin 6)).injective need A hneed_cov hstair
  let N0 : Fin 7 → Finset Block13 := fun c =>
    if h : ∃ i : Fin 6, cAct i = c then M0 h.choose else ∅
  have hN0_bi : Finset.univ.biUnion N0 = Finset.univ.biUnion M0 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h; exact ⟨h.choose, hc⟩; exact absurd hc (notMem_empty _)
    · rintro ⟨i, hi⟩; refine ⟨cAct i, ?_⟩
      have hex : ∃ j : Fin 6, cAct j = cAct i := ⟨i, rfl⟩
      rw [dif_pos hex, hcAct_inj hex.choose_spec]; exact hi
  refine ⟨N0,
    fun c => by dsimp only [N0]; split_ifs with h; exact hM0_sub h.choose; exact empty_subset _,
    fun c e1 h1 e2 h2 hne => by
      dsimp only [N0] at h1 h2; split_ifs at h1 h2 with h
      · exact hM0_match h.choose e1 h1 e2 h2 hne
      · exact absurd h1 (notMem_empty _),
    fun A e he => by
      dsimp only [N0] at he; split_ifs at he with h
      · exact disjoint_left.mpr fun x hxA hxe =>
          disjoint_right.mp (hM0_disjS h.choose e he)
            (mem_colorSupp.mpr ⟨A, h.choose_spec.symm, hxA⟩) hxe
      · exact absurd he (notMem_empty _),
    by dsimp only [N0]; rw [dif_neg]; rintro ⟨i, hi⟩; exact hcAct_ne i hi,
    fun v => by
      rw [hN0_bi]
      have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion M0)
      have hcov_v := hM0_cov v
      omega⟩

set_option maxHeartbeats 2000000 in
private lemma close_of_k7_int_frac (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hc_last_1 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (k4Mask : Fin 6 → Bool)
    (hk4 : ∀ i : Fin 6, k4Mask i = true →
      ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = cAct i →
      ∀ B ∈ L.filter fun b => 3 ≤ b.card, B ≠ A.1 → (A.1 ∩ B).Nonempty)
    (s : Fin 13) (hs_not_last : s ∉ colorSupp c3 c_last)
    (need : Fin 13 → ℕ)
    (hnd_s : (L.filter fun e => e.card = 2 ∧ s ∈ e).card - need s ≤ 7)
    (hnd_other : ∀ v : Fin 13, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hnd_last : ∀ v ∈ colorSupp c3 c_last, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5)
    (D : ℕ) (hD : 0 < D) (x : Fin 13 → Fin 6 → ℕ)
    (hx_le : ∀ v i, x v i ≤ D)
    (hx_zero : ∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0)
    (hx_dem : ∀ v, need v * D ≤ ∑ i : Fin 6, x v i)
    (hx_cap : ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct k4Mask need v i ≤ b), x v i ≤ b * D) :
    False := by
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_last, hrem_le⟩ :=
    k7_build_precover_of_int_frac L hsize hlin hcov hb4 hInd3Free hno6 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne
      k4Mask hk4 need D hD x hx_le hx_zero hx_dem hx_cap
  have hSl_lt : (Finset.univ.filter fun v : Fin 13 =>
      ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c_last ∧ v ∈ A.1).card < 14 - 7 := by
    obtain ⟨A, hA⟩ := card_eq_one.mp hc_last_1
    have hsub : (Finset.univ.filter fun v : Fin 13 =>
        ∃ B : ↑(L.filter fun b => 3 ≤ b.card), c3 B = c_last ∧ v ∈ B.1) ⊆ A.1 := by
      intro v hv; obtain ⟨B, hBc, hvB⟩ := (mem_filter.mp hv).2
      have hB : B ∈ (L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c_last :=
        mem_filter.mpr ⟨mem_attach _ _, hBc⟩
      rw [hA, mem_singleton] at hB; exact hB ▸ hvB
    have := (card_le_card hsub).trans (hb4 A.1 (mem_filter.mp A.2).1); omega
  exact close_of_k_sweep_star L hMcore 7 (by omega) c3 hc3 c_last s
    (fun A hAc hsA => hs_not_last (mem_colorSupp.mpr ⟨A, hAc, hsA⟩))
    hSl_lt N0 hN0_sub hN0_match hN0_disjB hN0_last
    ((hrem_le s).trans hnd_s)
    (fun v hv => (hrem_le v).trans (hnd_other v hv))
    (fun A hAc v hvA => (hrem_le v).trans (hnd_last v (mem_colorSupp.mpr ⟨A, hAc, hvA⟩)))

set_option maxHeartbeats 2000000 in
private lemma k7_b4_cap_ne9 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (b : Block13) (hbL3 : b ∈ L.filter fun b => 3 ≤ b.card) (hbc : b.card = 4) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let cb := c3 ⟨b, hbL3⟩
    (b.filter fun v => (L3.filter fun x => v ∈ x).card = 1).card ≤
      4 - ((if (colorSupp c3 cb).card = 4 then 6 else L3.card - 8) + 3) / 4 := by
  intro L3 cb
  have hdeg_lb : (if (colorSupp c3 cb).card = 4 then 6 else L3.card - 8) ≤
      ((L3.erase b).filter fun B => (b ∩ B).Nonempty).card := by
    have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
    have hge1 : ∀ c : Fin 7, 1 ≤ (L3.attach.filter fun X => c3 X = c).card := fun c =>
      card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
    by_cases hw4 : (colorSupp c3 cb).card = 4
    · rw [if_pos hw4]
      have h1 : (L3.attach.filter fun X => c3 X = cb).card = 1 := by
        have hle_cb : (L3.attach.filter fun X => c3 X = cb).card ≤ 2 := hle2 cb
        have hge_cb : 1 ≤ (L3.attach.filter fun X => c3 X = cb).card := hge1 cb
        by_contra hne1
        have h2 : (L3.attach.filter fun X => c3 X = cb).card = 2 := by omega
        obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp h2
        have hs := colorSupp_card_eq_sum c3 hc3 cb; rw [hABeq, sum_pair hAB] at hs
        have := (mem_filter.mp A.2).2; have := (mem_filter.mp B.2).2; omega
      have hcls_eq : L3.attach.filter (fun X => c3 X = cb) = {⟨b, hbL3⟩} := by
        obtain ⟨W, hW⟩ := card_eq_one.mp h1
        have hm : (⟨b, hbL3⟩ : ↑L3) ∈ L3.attach.filter fun X => c3 X = cb := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        rw [hW, mem_singleton] at hm; rw [hW, hm]
      have hex : ∀ c ∈ Finset.univ.erase cb, ∃ B ∈ (L3.erase b).filter (fun B => (b ∩ B).Nonempty),
          ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = c := fun c hc => by
        obtain ⟨B, hBc, hI⟩ := non6col_singleton_hits_all c3 hc3 hno6 cb ⟨b, hbL3⟩ hcls_eq c (mem_erase.mp hc).1
        have hBb : B.1 ≠ b := fun h => (mem_erase.mp hc).1 (hBc.symm.trans (congrArg c3 (Subtype.ext h)))
        exact ⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hBb, B.2⟩, hI⟩, B.2, hBc⟩
      have hcard6 : (Finset.univ.erase cb).card = 6 := by rw [card_erase_of_mem (mem_univ cb), card_univ, Fintype.card_fin]
      rw [← hcard6]
      refine card_le_card_of_injOn (fun c => if h : c ∈ Finset.univ.erase cb then (hex c h).choose else ∅)
        (fun c hc => by have h' := mem_coe.mp hc; simp only [dif_pos h']; exact mem_coe.mpr (hex c h').choose_spec.1)
        (fun c1 h1 c2 h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [dif_pos h1', dif_pos h2'] at heq
          obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec; obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
          have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
          rw [← hc1, ← hc2, hsub])
    · rw [if_neg hw4]
      let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 2
      have hS2_card : S2.card = L3.card - 7 := by
        let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 1
        have hd : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hu : S1 ∪ S2 = Finset.univ := by
          ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
          have hge_c : 1 ≤ (L3.attach.filter fun X => c3 X = c).card := hge1 c
          have hle_c : (L3.attach.filter fun X => c3 X = c).card ≤ 2 := hle2 c
          omega
        have htot : S1.card + S2.card = 7 := by
          have := congrArg Finset.card hu; rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at this; exact this
        have hsum : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = L3.card := by
          rw [← card_biUnion]
          · rw [show (Finset.univ.biUnion fun c : Fin 7 => L3.attach.filter fun X => c3 X = c) = L3.attach by ext X; simp]
            exact card_attach
          · intro a _ c' _ hne; exact disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [← hu, sum_union hd] at hsum
        rw [sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
          sum_const, sum_const] at hsum
        simp only [smul_eq_mul, mul_one] at hsum
        change S1.card + S2.card * 2 = L3.card at hsum; omega
      have hS2er : L3.card - 8 ≤ (S2.erase cb).card := by
        by_cases hm : cb ∈ S2; rw [card_erase_of_mem hm, hS2_card]; omega
        rw [erase_eq_of_notMem hm, hS2_card]; omega
      have hex : ∀ c ∈ S2.erase cb, ∃ B ∈ (L3.erase b).filter (fun B => (b ∩ B).Nonempty),
          ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = c := fun c hc => by
        have hne := (mem_erase.mp hc).1
        have h2 : (L3.attach.filter fun X => c3 X = c).card = 2 := (mem_filter.mp (mem_erase.mp hc).2).2
        obtain ⟨A1, A2, h12, hcls_eq⟩ := card_eq_two.mp h2
        have h1c : c3 A1 = c := (mem_filter.mp (show A1 ∈ L3.attach.filter (fun X => c3 X = c) by rw [hcls_eq]; simp)).2
        have h2c : c3 A2 = c := (mem_filter.mp (show A2 ∈ L3.attach.filter (fun X => c3 X = c) by rw [hcls_eq]; simp)).2
        have hd12 : Disjoint A1.1 A2.1 := disjoint_iff_inter_eq_empty.mpr (by
          by_contra h; exact hc3 A1 A2 h12 (nonempty_iff_ne_empty.mpr h) (h1c.trans h2c.symm))
        by_cases hi1 : (b ∩ A1.1).Nonempty
        · exact ⟨A1.1, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (h1c.symm.trans (congrArg c3 (Subtype.ext h))), A1.2⟩, hi1⟩, A1.2, h1c⟩
        · by_cases hi2 : (b ∩ A2.1).Nonempty
          · exact ⟨A2.1, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (h2c.symm.trans (congrArg c3 (Subtype.ext h))), A2.2⟩, hi2⟩, A2.2, h2c⟩
          · exfalso; exact hInd3Free ⟨b, hbL3, A1.1, A1.2, A2.1, A2.2,
              disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi1),
              disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi2), hd12⟩
      refine hS2er.trans (card_le_card_of_injOn (fun c => if h : c ∈ S2.erase cb then (hex c h).choose else ∅)
        (fun c hc => by have h' := mem_coe.mp hc; simp only [dif_pos h']; exact mem_coe.mpr (hex c h').choose_spec.1)
        (fun c1 h1 c2 h2 heq => by
          have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [dif_pos h1', dif_pos h2'] at heq
          obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec; obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
          have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
          rw [← hc1, ← hc2, hsub]))
  have hsum_eq := sum_deg_sub_one_eq_block_deg (L3 := L3)
    (fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) hbL3
  rw [← hsum_eq] at hdeg_lb
  let B1 := b.filter fun v => (L3.filter fun x => v ∈ x).card = 1
  have hsum_ub : ∑ v ∈ b, ((L3.filter fun x => v ∈ x).card - 1) ≤ 4 * (4 - B1.card) := by
    rw [← sum_filter_add_sum_filter_not b (fun v => (L3.filter fun x => v ∈ x).card = 1)]
    have h0 : ∑ v ∈ B1, ((L3.filter fun x => v ∈ x).card - 1) = 0 :=
      sum_eq_zero fun v hv => by rw [(mem_filter.mp hv).2]; rfl
    have hrest : ∑ v ∈ b.filter (fun v => ¬ (L3.filter fun x => v ∈ x).card = 1), ((L3.filter fun x => v ∈ x).card - 1) ≤
        4 * (b.filter fun v => ¬ (L3.filter fun x => v ∈ x).card = 1).card :=
      (sum_le_sum (g := fun _ => 4) fun v _ => by have := hle5 v; dsimp only [L3]; omega).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
    have hpart := card_filter_add_card_filter_not (s := b) (p := fun v => (L3.filter fun x => v ∈ x).card = 1)
    rw [h0, zero_add]; dsimp only [B1] at hpart ⊢; omega
  have hB1_le : B1.card ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq hbc
  change B1.card ≤ _
  split_ifs at hdeg_lb ⊢ <;> omega

private lemma exists_enum_fin6_4 (c_last : Fin 7) (A1 A2 A3 A4 : Finset (Fin 7))
    (hd12 : Disjoint A1 A2) (hd13 : Disjoint A1 A3) (hd14 : Disjoint A1 A4)
    (hd23 : Disjoint A2 A3) (hd24 : Disjoint A2 A4) (hd34 : Disjoint A3 A4)
    (hu : A1 ∪ A2 ∪ A3 ∪ A4 = Finset.univ.erase c_last) :
    ∃ cAct : Fin 6 → Fin 7, Function.Injective cAct ∧ (∀ i, cAct i ≠ c_last) ∧
      (∀ i : Fin 6, i.1 < A1.card → cAct i ∈ A1) ∧
      (∀ i : Fin 6, A1.card ≤ i.1 → i.1 < A1.card + A2.card → cAct i ∈ A2) ∧
      (∀ i : Fin 6, A1.card + A2.card ≤ i.1 → i.1 < A1.card + A2.card + A3.card → cAct i ∈ A3) ∧
      (∀ i : Fin 6, A1.card + A2.card + A3.card ≤ i.1 → cAct i ∈ A4) := by
  let l1 := A1.toList; let l2 := A2.toList; let l3 := A3.toList; let l4 := A4.toList
  have hn1 : l1.Nodup := nodup_toList A1
  have hn2 : l2.Nodup := nodup_toList A2
  have hn3 : l3.Nodup := nodup_toList A3
  have hn4 : l4.Nodup := nodup_toList A4
  have hl1 : l1.length = A1.card := length_toList A1
  have hl2 : l2.length = A2.card := length_toList A2
  have hl3 : l3.length = A3.card := length_toList A3
  have hl4 : l4.length = A4.card := length_toList A4
  have hsum : A1.card + A2.card + A3.card + A4.card = 6 := by
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint (by rw [disjoint_union_left, disjoint_union_left]; exact ⟨⟨hd14, hd24⟩, hd34⟩),
      card_union_of_disjoint (by rw [disjoint_union_left]; exact ⟨hd13, hd23⟩),
      card_union_of_disjoint hd12, card_erase_of_mem (mem_univ c_last), card_univ, Fintype.card_fin] at hc
    exact hc
  let l := l1 ++ l2 ++ l3 ++ l4
  have hlen : l.length = 6 := by simp only [l, List.length_append, hl1, hl2, hl3, hl4]; exact hsum
  have hnd12 : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨hn1, hn2, fun x h1 y h2 heq =>
    disjoint_left.mp hd12 (mem_toList.mp h1) (heq ▸ mem_toList.mp h2)⟩
  have hnd123 : (l1 ++ l2 ++ l3).Nodup := List.nodup_append.mpr ⟨hnd12, hn3, fun x h1 y h2 heq => by
    rcases List.mem_append.mp h1 with h1' | h1'
    · exact disjoint_left.mp hd13 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)
    · exact disjoint_left.mp hd23 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)⟩
  have hnd : l.Nodup := List.nodup_append.mpr ⟨hnd123, hn4, fun x h1 y h2 heq => by
    rcases List.mem_append.mp h1 with h1' | h1'
    · rcases List.mem_append.mp h1' with h1'' | h1''
      · exact disjoint_left.mp hd14 (mem_toList.mp h1'') (heq ▸ mem_toList.mp h2)
      · exact disjoint_left.mp hd24 (mem_toList.mp h1'') (heq ▸ mem_toList.mp h2)
    · exact disjoint_left.mp hd34 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)⟩
  let cAct : Fin 6 → Fin 7 := fun i => l[i.1]'(by rw [hlen]; exact i.2)
  have hmem_u : ∀ i : Fin 6, cAct i ∈ A1 ∪ A2 ∪ A3 ∪ A4 := fun i => by
    have hm : cAct i ∈ l := List.getElem_mem _
    simp only [l, l1, l2, l3, l4, List.mem_append, mem_toList, mem_union] at hm ⊢
    exact hm
  refine ⟨cAct, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have heq := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext heq
  · intro i; have hm := hmem_u i; rw [hu] at hm; exact (mem_erase.mp hm).1
  · intro i hi
    have h1 : cAct i = l1[i.1]'(hl1 ▸ hi) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_left (by simp [hl1, hl2]; omega),
        List.getElem_append_left (hl1 ▸ hi)]
    rw [h1]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo hhi
    have h2 : cAct i = l2[i.1 - l1.length]'(by omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_left (by simp [hl1, hl2]; omega),
        List.getElem_append_right (by omega)]
    rw [h2]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo hhi
    have h3 : cAct i = l3[i.1 - (l1 ++ l2).length]'(by simp [hl1, hl2, hl3]; omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_right (by simp [hl1, hl2]; omega)]
    rw [h3]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo
    have h4 : cAct i = l4[i.1 - (l1 ++ l2 ++ l3).length]'(by simp [hl1, hl2, hl3, hl4]; omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_right (by simp [hl1, hl2, hl3]; omega)]
    rw [h4]; exact mem_toList.mp (List.getElem_mem _)

private lemma union_filter_not {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) :
    (S.filter p) ∪ (S.filter fun x => ¬ p x) = S := by
  ext x; simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hp : p x; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩

private lemma union_4_erase_pair (S1 S2 : Finset (Fin 7)) (hdisj : Disjoint S1 S2) (hu : S1 ∪ S2 = Finset.univ)
    (c1 c2 : Fin 7) (hc1 : c1 ∈ S1) (hc12 : c1 ≠ c2) (hpref : Fin 7 → Prop) :
    S2 ∪ {c2} ∪ (((S1.erase c1).erase c2).filter hpref) ∪ (((S1.erase c1).erase c2).filter fun c => ¬ hpref c) =
      Finset.univ.erase c1 := by
  rw [union_assoc (S2 ∪ {c2}), union_filter_not]
  ext c; simp only [mem_union, mem_singleton, mem_erase, mem_univ, and_true]
  have hm : c ∈ S1 ∨ c ∈ S2 := by rw [← mem_union, hu]; exact mem_univ c
  constructor
  · rintro ((h2 | rfl) | ⟨_, hne1, _⟩)
    · exact fun h => disjoint_left.mp hdisj hc1 (h ▸ h2)
    · exact hc12.symm
    · exact hne1
  · intro hne1
    by_cases hcc2 : c = c2
    · exact Or.inl (Or.inr hcc2)
    · rcases hm with h1 | h2
      · exact Or.inr ⟨hcc2, hne1, h1⟩
      · exact Or.inl (Or.inl h2)

private lemma union_4_erase_mixed (S1 S2 : Finset (Fin 7)) (hdisj : Disjoint S1 S2) (hu : S1 ∪ S2 = Finset.univ)
    (c1 c2 : Fin 7) (hc1 : c1 ∈ S1) (hc2 : c2 ∈ S2) (hpref : Fin 7 → Prop) :
    ({c2} : Finset (Fin 7)) ∪ (S2.erase c2) ∪ ((S1.erase c1).filter hpref) ∪ ((S1.erase c1).filter fun c => ¬ hpref c) =
      Finset.univ.erase c1 := by
  rw [union_assoc ({c2} ∪ S2.erase c2), union_filter_not]
  have hs2 : ({c2} : Finset (Fin 7)) ∪ S2.erase c2 = S2 := by
    ext c; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · rintro (rfl | ⟨_, h⟩); exact hc2; exact h
    · intro h; by_cases hcc : c = c2; exact Or.inl hcc; exact Or.inr ⟨hcc, h⟩
  rw [hs2]
  ext c; simp only [mem_union, mem_erase, mem_univ, and_true]
  have hm : c ∈ S1 ∨ c ∈ S2 := by rw [← mem_union, hu]; exact mem_univ c
  constructor
  · rintro (h2 | ⟨hne1, _⟩)
    · exact fun h => disjoint_left.mp hdisj hc1 (h ▸ h2)
    · exact hne1
  · intro hne1
    rcases hm with h1 | h2
    · exact Or.inr ⟨hne1, h1⟩
    · exact Or.inl h2

set_option maxHeartbeats 2000000 in
private lemma k7_canon_coloring (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hge9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpref : Fin 7 → Prop)
    (hpref_ex : ∀ S : Finset (Fin 7), S.Nonempty → (∀ c ∈ S, ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card = 1) →
      ∃ c ∈ S, (∃ c' ∈ S, hpref c') → hpref c) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let n2 := L3.card - 7
    ∃ (b₁' b₂' : Block13), ((b₁' = b₁ ∧ b₂' = b₂) ∨ (b₁' = b₂ ∧ b₂' = b₁)) ∧
      ∃ (hb1' : b₁' ∈ L3) (hb2' : b₂' ∈ L3) (c_last : Fin 7) (cAct : Fin 6 → Fin 7),
        Function.Injective cAct ∧ (∀ i, cAct i ≠ c_last) ∧
        (L3.attach.filter fun X => c3 X = c_last).card = 1 ∧
        ( (c3 ⟨b₁', hb1'⟩ = cAct 0 ∧ c3 ⟨b₂', hb2'⟩ = cAct 0 ∧ Disjoint b₁' b₂' ∧
            (colorSupp c3 c_last).card = 3 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 = 0 then 8 else if i.1 < n2 then 6 else 3) ∧
            ((∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (c3 ⟨b₁', hb1'⟩ = cAct 0 ∧ c3 ⟨b₂', hb2'⟩ = cAct 1 ∧
            (colorSupp c3 c_last).card = 3 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 < 2 then 7 else if i.1 < n2 then 6 else 3) ∧
            ((∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (c3 ⟨b₁', hb1'⟩ = c_last ∧ c3 ⟨b₂', hb2'⟩ = cAct 0 ∧
            (colorSupp c3 c_last).card = 4 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 = 0 then 7 else if i.1 < n2 then 6 else 3) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (∃ hle12 : L3.card ≤ 12, c3 ⟨b₁', hb1'⟩ = c_last ∧ c3 ⟨b₂', hb2'⟩ = cAct ⟨n2, by dsimp only [n2]; omega⟩ ∧
            (colorSupp c3 c_last).card = 4 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 < n2 then 6 else if i.1 = n2 then 4 else 3) ∧
            ∀ i j : Fin 6, n2 < i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ) := by
  intro L3 n2
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
  have hge1 : ∀ c : Fin 7, 1 ≤ (L3.attach.filter fun X => c3 X = c).card := fun c =>
    card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
  let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 1
  let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 2
  have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu12 : S1 ∪ S2 = Finset.univ := by
    ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have h1 := hge1 c; have h2 := hle2 c; dsimp only [L3] at h1 h2 ⊢; omega
  have htot7 : S1.card + S2.card = 7 := by
    have := congrArg Finset.card hu12; rw [card_union_of_disjoint hd12, card_univ, Fintype.card_fin] at this; exact this
  have hS2_card : S2.card = n2 := by
    have hsum : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = L3.card := by
      rw [← card_biUnion]
      · rw [show (Finset.univ.biUnion fun c : Fin 7 => L3.attach.filter fun X => c3 X = c) = L3.attach by ext X; simp]
        exact card_attach
      · intro a _ c' _ hne; exact disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← hu12, sum_union hd12, sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
      sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_const, sum_const] at hsum
    simp only [smul_eq_mul, mul_one] at hsum
    change S1.card + S2.card * 2 = L3.card at hsum; dsimp only [n2]; omega
  have hS1_card : S1.card = 7 - n2 := by omega
  let c1 := c3 ⟨b₁, hb1L3⟩
  let c2 := c3 ⟨b₂, hb2L3⟩
  have hw_formula : ∀ c : Fin 7,
      (colorSupp c3 c).card = 3 * (L3.attach.filter fun X => c3 X = c).card +
        (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0) := fun c => by
    rw [colorSupp_card_eq_sum c3 hc3 c]
    let cls := L3.attach.filter fun X => c3 X = c
    have hpt : ∀ X ∈ cls, X.1.card = 3 + (if X = ⟨b₁, hb1L3⟩ then 1 else 0) + (if X = ⟨b₂, hb2L3⟩ then 1 else 0) := fun X _ => by
      have hge3 := (mem_filter.mp X.2).2
      have hL := (mem_filter.mp X.2).1
      by_cases e1 : X.1 = b₁
      · have e1' : X = ⟨b₁, hb1L3⟩ := Subtype.ext e1
        have e2' : X ≠ ⟨b₂, hb2L3⟩ := fun h => hb12 (e1.symm.trans (congrArg Subtype.val h))
        rw [if_pos e1', if_neg e2', e1, hb1c]
      · by_cases e2 : X.1 = b₂
        · have e1' : X ≠ ⟨b₁, hb1L3⟩ := fun h => e1 (congrArg Subtype.val h)
          have e2' : X = ⟨b₂, hb2L3⟩ := Subtype.ext e2
          rw [if_neg e1', if_pos e2', e2, hb2c]
        · have e1' : X ≠ ⟨b₁, hb1L3⟩ := fun h => e1 (congrArg Subtype.val h)
          have e2' : X ≠ ⟨b₂, hb2L3⟩ := fun h => e2 (congrArg Subtype.val h)
          rw [if_neg e1', if_neg e2']; have := hb3 X.1 hL e1 e2; omega
    change ∑ X ∈ cls, X.1.card = 3 * cls.card + (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0)
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have h1 : (∑ X ∈ cls, if X = ⟨b₁, hb1L3⟩ then 1 else 0) = if c = c1 then 1 else 0 := by
      by_cases hc : c = c1
      · have hm : (⟨b₁, hb1L3⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_attach _ _, hc.symm⟩
        rw [if_pos hc, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun X hX => if_neg (mem_erase.mp hX).1), add_zero]
      · rw [if_neg hc]; exact sum_eq_zero fun X hX => if_neg (fun h => hc ((mem_filter.mp hX).2.symm.trans (congrArg c3 h)))
    have h2 : (∑ X ∈ cls, if X = ⟨b₂, hb2L3⟩ then 1 else 0) = if c = c2 then 1 else 0 := by
      by_cases hc : c = c2
      · have hm : (⟨b₂, hb2L3⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_attach _ _, hc.symm⟩
        rw [if_pos hc, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun X hX => if_neg (mem_erase.mp hX).1), add_zero]
      · rw [if_neg hc]; exact sum_eq_zero fun X hX => if_neg (fun h => hc ((mem_filter.mp hX).2.symm.trans (congrArg c3 h)))
    rw [h1, h2]
  by_cases hc1S1 : c1 ∈ S1
  · by_cases hc2S1 : c2 ∈ S1
    ·
      have hc12 : c1 ≠ c2 := by
        intro heq
        have hcard1 := (mem_filter.mp hc1S1).2
        have hsub : ({⟨b₁, hb1L3⟩, ⟨b₂, hb2L3⟩} : Finset ↑L3) ⊆ L3.attach.filter fun X => c3 X = c1 :=
          insert_subset (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩))
        have hle := card_le_card hsub
        rw [card_pair (fun h => hb12 (congrArg Subtype.val h))] at hle; rw [hcard1] at hle; omega
      have hL3_12 : L3.card ≤ 12 := by
        have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ S1 := insert_subset hc1S1 (singleton_subset_iff.mpr hc2S1)
        have hle := card_le_card hsub; rw [card_pair hc12] at hle; omega
      let S1' := (S1.erase c1).erase c2
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : S2 ∪ {c2} ∪ A3 ∪ A4 = Finset.univ.erase c1 :=
        union_4_erase_pair S1 S2 hd12 hu12 c1 c2 hc1S1 hc12 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c1 S2 {c2} A3 A4
        (disjoint_singleton_right.mpr fun h => disjoint_left.mp hd12 hc2S1 h)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).2 h1)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).2 h1)
        (disjoint_singleton_left.mpr fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)
        (disjoint_singleton_left.mpr fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c1, cAct, hinj, hne, (mem_filter.mp hc1S1).2, Or.inr (Or.inr (Or.inr ?_))⟩
      have hc2_eq : cAct ⟨n2, by omega⟩ = c2 := mem_singleton.mp (hA2 ⟨n2, by omega⟩ (by simp [hS2_card]) (by simp [hS2_card]))
      refine ⟨hL3_12, rfl, hc2_eq.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c1, (mem_filter.mp hc1S1).2, if_pos rfl, if_neg hc12]
      · intro i
        by_cases hlt : i.1 < n2
        · have hm := hA1 i (hS2_card.symm ▸ hlt)
          have hne1 : cAct i ≠ c1 := hne i
          have hne2 : cAct i ≠ c2 := fun h => disjoint_left.mp hd12 hc2S1 (h ▸ hm)
          rw [if_pos hlt, hw_formula, (mem_filter.mp hm).2, if_neg hne1, if_neg hne2]
        · by_cases heq : i.1 = n2
          · rw [if_neg hlt, if_pos heq]
            have : cAct i = c2 := by rw [show i = ⟨n2, by omega⟩ from Fin.ext heq]; exact hc2_eq
            rw [this, hw_formula, (mem_filter.mp hc2S1).2, if_neg hc12.symm, if_pos rfl]
          · rw [if_neg hlt, if_neg heq]
            have hmemS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < S2.card + ({c2} : Finset (Fin 7)).card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hne2 := (mem_erase.mp hmemS1').1
            have hne1 := (mem_erase.mp (mem_erase.mp hmemS1').2).1
            have hS1m := (mem_erase.mp (mem_erase.mp hmemS1').2).2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg hne1, if_neg hne2]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : S2.card + ({c2} : Finset (Fin 7)).card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
    ·
      have hc2S2 : c2 ∈ S2 := by
        have : c2 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c2; exact (mem_union.mp this).resolve_left hc2S1
      have hc12 : c1 ≠ c2 := fun h => disjoint_left.mp hd12 hc1S1 (h ▸ hc2S2)
      let S2' := S2.erase c2
      let S1' := S1.erase c1
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : {c2} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c1 :=
        union_4_erase_mixed S1 S2 hd12 hu12 c1 c2 hc1S1 hc2S2 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c1 {c2} S2' A3 A4
        (disjoint_singleton_left.mpr (notMem_erase c2 S2))
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc2S2)
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc2S2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      have hc0 : cAct 0 = c2 := mem_singleton.mp (hA1 0 (by simp))
      have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c2, hc2S2⟩
      have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc2S2, hS2_card]
      refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c1, cAct, hinj, hne, (mem_filter.mp hc1S1).2, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨rfl, hc0.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c1, (mem_filter.mp hc1S1).2, if_pos rfl, if_neg hc12]
      · intro i
        by_cases h0 : i.1 = 0
        · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc2S2).2, if_neg hc12.symm, if_pos rfl]
        · by_cases hlt : i.1 < n2
          · rw [if_neg h0, if_pos hlt]
            have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
            rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg (hne i), if_neg (mem_erase.mp hm).1]
          · rw [if_neg h0, if_neg hlt]
            have hmS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < ({c2} : Finset (Fin 7)).card + S2'.card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hS1m := (mem_erase.mp hmS1').2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg (hne i), if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : ({c2} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
  ·
    have hc1S2 : c1 ∈ S2 := by
      have : c1 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c1; exact (mem_union.mp this).resolve_left hc1S1
    by_cases hc2S1 : c2 ∈ S1
    ·
      have hc21 : c2 ≠ c1 := fun h => disjoint_left.mp hd12 hc2S1 (h ▸ hc1S2)
      let S2' := S2.erase c1
      let S1' := S1.erase c2
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : {c1} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c2 :=
        union_4_erase_mixed S1 S2 hd12 hu12 c2 c1 hc2S1 hc1S2 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c2 {c1} S2' A3 A4
        (disjoint_singleton_left.mpr (notMem_erase c1 S2))
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      have hc0 : cAct 0 = c1 := mem_singleton.mp (hA1 0 (by simp))
      have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c1, hc1S2⟩
      have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc1S2, hS2_card]
      refine ⟨b₂, b₁, Or.inr ⟨rfl, rfl⟩, hb2L3, hb1L3, c2, cAct, hinj, hne, (mem_filter.mp hc2S1).2, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨rfl, hc0.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c2, (mem_filter.mp hc2S1).2, if_neg hc21, if_pos rfl]
      · intro i
        by_cases h0 : i.1 = 0
        · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_neg hc21.symm]
        · by_cases hlt : i.1 < n2
          · rw [if_neg h0, if_pos hlt]
            have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
            rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg (mem_erase.mp hm).1, if_neg (hne i)]
          · rw [if_neg h0, if_neg hlt]
            have hmS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < ({c1} : Finset (Fin 7)).card + S2'.card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hS1m := (mem_erase.mp hmS1').2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)), if_neg (hne i)]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : ({c1} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
    ·
      have hc2S2 : c2 ∈ S2 := by
        have : c2 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c2; exact (mem_union.mp this).resolve_left hc2S1
      have hS1_ne : S1.Nonempty := card_pos.mp (by dsimp only [n2, L3] at hS1_card; omega)
      obtain ⟨c_last, hclS1, hcl_pref⟩ := hpref_ex S1 hS1_ne (fun c hc => (mem_filter.mp hc).2)
      have hcl_ne1 : c_last ≠ c1 := fun h => disjoint_left.mp hd12 hclS1 (h ▸ hc1S2)
      have hcl_ne2 : c_last ≠ c2 := fun h => disjoint_left.mp hd12 hclS1 (h ▸ hc2S2)
      have hcl_w : (colorSupp c3 c_last).card = 3 := by
        rw [hw_formula c_last, (mem_filter.mp hclS1).2, if_neg hcl_ne1, if_neg hcl_ne2]
      have hcl_pref' : (∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last := by
        rintro ⟨c, hc1, hcp⟩; exact hcl_pref ⟨c, mem_filter.mpr ⟨mem_univ c, hc1⟩, hcp⟩
      let S1' := S1.erase c_last
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      by_cases hc12 : c1 = c2
      ·
        have hdisj12 : Disjoint b₁ b₂ := disjoint_iff_inter_eq_empty.mpr (by
          by_contra hne; exact hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (congrArg Subtype.val h))
            (nonempty_iff_ne_empty.mpr hne) hc12)
        let S2' := S2.erase c1
        have hu : {c1} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c_last :=
          union_4_erase_mixed S1 S2 hd12 hu12 c_last c1 hclS1 hc1S2 hpref
        obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c_last {c1} S2' A3 A4
          (disjoint_singleton_left.mpr (notMem_erase c1 S2))
          (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
          (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
          (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
          (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
          (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
        have hc0 : cAct 0 = c1 := mem_singleton.mp (hA1 0 (by simp))
        have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c1, hc1S2⟩
        have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc1S2, hS2_card]
        refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c_last, cAct, hinj, hne, (mem_filter.mp hclS1).2, Or.inl ?_⟩
        refine ⟨hc0.symm, hc12.symm.trans hc0.symm, hdisj12, hcl_w, ?_, hcl_pref', ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_pos hc12]
          · by_cases hlt : i.1 < n2
            · rw [if_neg h0, if_pos hlt]
              have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
              have hne1 := (mem_erase.mp hm).1
              rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg hne1, if_neg (hc12 ▸ hne1)]
            · rw [if_neg h0, if_neg hlt]
              have hmS1' : cAct i ∈ S1' := by
                by_cases h3 : i.1 < ({c1} : Finset (Fin 7)).card + S2'.card + A3.card
                · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
                · exact (mem_filter.mp (hA4 i (by omega))).1
              have hS1m := (mem_erase.mp hmS1').2
              rw [hw_formula, (mem_filter.mp hS1m).2,
                if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)),
                if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
        · intro i j hi hij hj
          by_contra hnot
          have hi_ge : ({c1} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
            by_contra hlt
            exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
          exact (mem_filter.mp (hA4 j (by omega))).2 hj
      ·
        let S2' := (S2.erase c1).erase c2
        have hS2'_card : S2'.card = n2 - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hc12, hc2S2⟩), card_erase_of_mem hc1S2, hS2_card]; omega
        have hn2_ge2 : 2 ≤ n2 := by
          have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ S2 := insert_subset hc1S2 (singleton_subset_iff.mpr hc2S2)
          have hle := card_le_card hsub; rw [card_pair hc12, hS2_card] at hle; exact hle
        let l := [c1, c2] ++ S2'.toList ++ A3.toList ++ A4.toList
        have hl_len : l.length = 6 := by
          have hA34 : A3.card + A4.card = S1'.card := by
            have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
            have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
            rw [← card_union_of_disjoint hd, hu']
          have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; dsimp only [n2, L3] at hS1_card ⊢; omega
          simp only [l, List.length_append, List.length_cons, List.length_nil, length_toList]
          dsimp only [n2, L3] at hS2'_card hS1'_c hn2_ge2 ⊢; omega
        have hnd : l.Nodup := by
          have hnd0 : ([c1, c2] : List (Fin 7)).Nodup := by simp [hc12]
          have hnd1 : ([c1, c2] ++ S2'.toList).Nodup := List.nodup_append.mpr ⟨hnd0, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hy' := mem_toList.mp hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl; exact (mem_erase.mp (mem_erase.mp hy').2).1 rfl; exact (mem_erase.mp hy').1 rfl⟩
          have hnd2 : ([c1, c2] ++ S2'.toList ++ A3.toList).Nodup := List.nodup_append.mpr ⟨hnd1, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hy' := (mem_erase.mp (mem_filter.mp (mem_toList.mp hy)).1).2
            rcases List.mem_append.mp hx with hx' | hx'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
              rcases hx' with rfl | rfl; exact disjoint_left.mp hd12 hy' hc1S2; exact disjoint_left.mp hd12 hy' hc2S2
            · exact disjoint_left.mp hd12 hy' (mem_erase.mp (mem_erase.mp (mem_toList.mp hx')).2).2⟩
          exact List.nodup_append.mpr ⟨hnd2, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hyf := mem_filter.mp (mem_toList.mp hy); have hy' := (mem_erase.mp hyf.1).2
            rcases List.mem_append.mp hx with hx' | hx'
            · rcases List.mem_append.mp hx' with hx'' | hx''
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx''
                rcases hx'' with rfl | rfl; exact disjoint_left.mp hd12 hy' hc1S2; exact disjoint_left.mp hd12 hy' hc2S2
              · exact disjoint_left.mp hd12 hy' (mem_erase.mp (mem_erase.mp (mem_toList.mp hx'')).2).2
            · exact hyf.2 (mem_filter.mp (mem_toList.mp hx')).2⟩
        let cAct : Fin 6 → Fin 7 := fun i => l[i.1]'(by rw [hl_len]; exact i.2)
        have hc0 : cAct 0 = c1 := rfl
        have hc1_eq : cAct 1 = c2 := rfl
        have hinj : Function.Injective cAct := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
        have hne : ∀ i, cAct i ≠ c_last := fun i => by
          have hm : cAct i ∈ l := List.getElem_mem _
          simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_toList] at hm
          rcases hm with (((h1 | h2) | h3) | h4) | h5
          · rw [h1]; exact hcl_ne1.symm
          · rw [h2]; exact hcl_ne2.symm
          · exact fun h => disjoint_left.mp hd12 hclS1 (h ▸ (mem_erase.mp (mem_erase.mp h3).2).2)
          · exact (mem_erase.mp (mem_filter.mp h4).1).1
          · exact (mem_erase.mp (mem_filter.mp h5).1).1
        refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c_last, cAct, hinj, hne, (mem_filter.mp hclS1).2, Or.inr (Or.inl ?_)⟩
        refine ⟨hc0.symm, hc1_eq.symm, hcl_w, ?_, hcl_pref', ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · rw [if_pos (by omega), show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_neg hc12]
          · by_cases h1 : i.1 = 1
            · rw [if_pos (by omega), show i = 1 from Fin.ext h1, hc1_eq, hw_formula, (mem_filter.mp hc2S2).2, if_neg (Ne.symm hc12), if_pos rfl]
            · rw [if_neg (by omega)]
              by_cases hlt : i.1 < n2
              · rw [if_pos hlt]
                have hm : cAct i ∈ S2' := by
                  have hget : cAct i = S2'.toList[i.1 - 2]'(by rw [length_toList, hS2'_card]; omega) := by
                    dsimp only [cAct, l]
                    rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                      List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                      List.getElem_append_right (by simp; omega)]
                    rfl
                  rw [hget]; exact mem_toList.mp (List.getElem_mem _)
                have hne2 := (mem_erase.mp hm).1
                have hne1 := (mem_erase.mp (mem_erase.mp hm).2).1
                have hS2m := (mem_erase.mp (mem_erase.mp hm).2).2
                rw [hw_formula, (mem_filter.mp hS2m).2, if_neg hne1, if_neg hne2]
              · rw [if_neg hlt]
                have hmS1' : cAct i ∈ S1' := by
                  by_cases h3 : i.1 < n2 + A3.card
                  · have hget : cAct i = A3.toList[i.1 - n2]'(by rw [length_toList]; omega) := by
                      dsimp only [cAct, l]
                      rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                        List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
                      congr 1; simp [length_toList, hS2'_card]; omega
                    rw [hget]; exact (mem_filter.mp (mem_toList.mp (List.getElem_mem _))).1
                  · have hget : cAct i = A4.toList[i.1 - (n2 + A3.card)]'(by
                      have hA34 : A3.card + A4.card = S1'.card := by
                        have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
                        have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
                        rw [← card_union_of_disjoint hd, hu']
                      have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; omega
                      rw [length_toList]; omega) := by
                      dsimp only [cAct, l]
                      rw [List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
                      congr 1; simp [length_toList, hS2'_card]; omega
                    rw [hget]; exact (mem_filter.mp (mem_toList.mp (List.getElem_mem _))).1
                have hS1m := (mem_erase.mp hmS1').2
                rw [hw_formula, (mem_filter.mp hS1m).2,
                  if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)),
                  if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
        · intro i j hi hij hj
          by_contra hnot
          have hi_ge : n2 + A3.card ≤ i.1 := by
            by_contra hlt
            have hget : cAct i = A3.toList[i.1 - n2]'(by rw [length_toList]; omega) := by
              dsimp only [cAct, l]
              rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
              congr 1; simp [length_toList, hS2'_card]; omega
            have hm3 : cAct i ∈ A3 := by rw [hget]; exact mem_toList.mp (List.getElem_mem _)
            exact hnot (mem_filter.mp hm3).2
          have hget : cAct j = A4.toList[j.1 - (n2 + A3.card)]'(by
            have hA34 : A3.card + A4.card = S1'.card := by
              have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
              have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
              rw [← card_union_of_disjoint hd, hu']
            have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; omega
            rw [length_toList]; omega) := by
            dsimp only [cAct, l]
            rw [List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
            congr 1; simp [length_toList, hS2'_card]; omega
          have hm4 : cAct j ∈ A4 := by rw [hget]; exact mem_toList.mp (List.getElem_mem _)
          exact (mem_filter.mp hm4).2 hj

end E19K7L2

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 10 → (∀ X : ↑L3, X.1 = b₁ → c3 X = cAct 0) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 0) → Disjoint b₁ b₂ → (∀ i, #(S (cAct i)) = if i.1 = 0 then 8 else if i.1 < 3 then 6 else 3) → #(b₁.filter fun v => d3 v = 1) + #(b₂.filter fun v => d3 v = 1) ≤ 6 → (∀ A : ↑L3, c3 A = c_last → 8 ≤ #((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty)) →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 10 → (∀ X : ↑L3, X.1 = b₁ → c3 X = cAct 0) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 1) → (∀ i, #(S (cAct i)) = if i.1 < 2 then 7 else if i.1 = 2 then 6 else 3) → #(b₁.filter fun v => d3 v = 1) ≤ 3 → #(b₂.filter fun v => d3 v = 1) ≤ 3 → (∀ A : ↑L3, c3 A = c_last → 8 ≤ #((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty)) →
∃ (sw : Bool) (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), let cA (i : Fin 6) := if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i; 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cA i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cA i) ∧ (if 6 ≤ #(S (cA i)) then d2 v + d3 v - #(S (cA i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cA j) ∧ #(S (cA j)) ≤ 4) - #(S (cA i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cA j)) ≤ b), x v i ≤ b * D

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 10 → (∀ X : ↑L3, X.1 = b₁ → c3 X = c_last) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 0) → (∀ i, #(S (cAct i)) = if i.1 = 0 then 7 else if i.1 < 3 then 6 else 3) → #(b₂.filter fun v => d3 v = 1) ≤ 3 →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 10 → (∀ X : ↑L3, X.1 = b₁ → c3 X = c_last) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 3) → (∀ i, #(S (cAct i)) = if i.1 < 3 then 6 else if i.1 = 3 then 4 else 3) → #(b₂.filter fun v => d3 v = 1) ≤ 2 →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore h10 hW12 hex4 hle5 hno6 hc7 hnoK7 hInd3Free
  rcases hex4 with ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1b : b = b₁; rw [h1b, hb1c]
    by_cases h2b : b = b₂; rw [h2b, hb2c]
    exact (hb3 b hb h1b h2b).trans (by decide)
  have h10' : ∀ [DecidablePred (fun b : Finset (Fin 13) => 3 ≤ b.card)], (L.filter fun b => 3 ≤ b.card).card = 10 := fun {_} => by convert h10
  rcases hc7 with ⟨c3, hc3⟩
  have hdeg8 := E19K7L2.k7_L3_eq_10_singleton_deg_ge8 h10 hInd3Free hnoK7 hno6 c3 hc3
  let hpref (c : Fin 7) : Prop := ∀ A : ↑L3, c3 A = c → 8 ≤ ((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty).card
  obtain ⟨b₁', b₂', hswap, hb1', hb2', c_last, cAct, hcAct_inj, hcAct_ne, hc_last_1, hcases⟩ :=
    E19K7L2.k7_canon_coloring L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 (by rw [h10'] <;> decide) (by rw [h10'] <;> decide) hInd3Free hno6 c3 hc3
      hpref (fun S hS _ => by by_cases hex : ∃ c' ∈ S, hpref c'; rcases hex with ⟨c', hc', hp⟩; exact ⟨c', hc', fun _ => hp⟩; rcases hS with ⟨c, hc⟩; exact ⟨c, hc, fun h => absurd h hex⟩)
  have ⟨hb1'L, hb2'L, hb12', hb1'c, hb2'c, hb3'⟩ :
      b₁' ∈ L ∧ b₂' ∈ L ∧ b₁' ≠ b₂' ∧ b₁'.card = 4 ∧ b₂'.card = 4 ∧ ∀ b ∈ L, b ≠ b₁' → b ≠ b₂' → b.card ≤ 3 := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hb1L, hb2L, hb12, hb1c, hb2c, hb3⟩
    · exact ⟨hb2L, hb1L, hb12.symm, hb2c, hb1c, fun b hb ha hb' => hb3 b hb hb' ha⟩
  have hc1_eq : ∀ X : ↑L3, X.1 = b₁' → c3 X = c3 ⟨b₁', hb1'⟩ := fun X hX => congrArg c3 (Subtype.ext hX)
  have hc2_eq : ∀ X : ↑L3, X.1 = b₂' → c3 X = c3 ⟨b₂', hb2'⟩ := fun X hX => congrArg c3 (Subtype.ext hX)
  have hcb1 := E19K7L2.k7_b4_cap_ne9 L hlin hle5 hInd3Free hno6 c3 hc3 b₁' hb1' hb1'c
  have hcb2 := E19K7L2.k7_b4_cap_ne9 L hlin hle5 hInd3Free hno6 c3 hc3 b₂' hb2' hb2'c
  dsimp only at hcb1 hcb2; rw [h10'] at hcb1 hcb2
  rcases hcases with ⟨h0a, h0b, hdisj, _, hw, hpref_last, _⟩ | ⟨h1a, h1b, _, hw, hpref_last, _⟩ | ⟨h2a, h2b, _, hw, _⟩ | ⟨_, h3a, h3b, _, hw, _⟩
  · have hw0 : (E19K7L2.colorSupp c3 (cAct 0)).card = 8 := by have := hw 0; rw [h10'] at this; exact this
    have hc1_le : (b₁'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 3 := by
      rw [h0a, hw0] at hcb1; refine (le_trans ?_ hcb1).trans (by decide); convert le_rfl
    have hc2_le : (b₂'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 3 := by
      rw [h0b, hw0] at hcb2; refine (le_trans ?_ hcb2).trans (by decide); convert le_rfl
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 = 0 then 8 else if i.1 < 3 then 6 else 3 := fun i => by
      have := hw i; rw [h10'] at this; dsimp only [E19K7L2.colorSupp] at this; convert this
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h1 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h10 (fun X hX => (hc1_eq X hX).trans h0a)
        (fun X hX => (hc2_eq X hX).trans h0b) hdisj hw' (Nat.add_le_add hc1_le hc2_le) (hpref_last (by convert hdeg8))
    exact E19K7L2.close_of_k7_int_frac L hsize hlin hcov hb4 hMcore hInd3Free hno6 c3 hc3 c_last hc_last_1
      cAct hcAct_inj hcAct_ne (fun _ => false) (fun _ h => absurd h Bool.false_ne_true) s hs need hnds hndo hndl
      D hD x hxle hxz hxd (fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7L2.k7Score, E19K7L2.k7Av, E19K7L2.colorSupp, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b))
  · have hw0 : (E19K7L2.colorSupp c3 (cAct 0)).card = 7 := by have := hw 0; rw [h10'] at this; exact this
    have hw1 : (E19K7L2.colorSupp c3 (cAct 1)).card = 7 := by have := hw 1; rw [h10'] at this; exact this
    have hc1_le : (b₁'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 3 := by
      rw [h1a, hw0] at hcb1; refine (le_trans ?_ hcb1).trans (by decide); convert le_rfl
    have hc2_le : (b₂'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 3 := by
      rw [h1b, hw1] at hcb2; refine (le_trans ?_ hcb2).trans (by decide); convert le_rfl
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 < 2 then 7 else if i.1 = 2 then 6 else 3 := fun i => by
      have h' : (E19K7L2.colorSupp c3 (cAct i)).card = if i.1 < 2 then 7 else if i.1 = 2 then 6 else 3 := by
        have := hw i; rw [h10'] at this; rw [this]; have := i.2; split_ifs <;> omega
      dsimp only [E19K7L2.colorSupp] at h'; convert h'
    obtain ⟨sw, s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h2 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h10 (fun X hX => (hc1_eq X hX).trans h1a)
        (fun X hX => (hc2_eq X hX).trans h1b) hw' hc1_le hc2_le (hpref_last (by convert hdeg8))
    have hcA_inj : Function.Injective (fun i : Fin 6 => if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i) := by
      cases sw
      · exact hcAct_inj
      · intro i j heq; fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] at heq ⊢ <;> first | rfl | exact absurd (hcAct_inj heq) (by decide)
    have hcA_ne : ∀ i : Fin 6, (if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i) ≠ c_last := fun i => by
      cases sw
      · exact hcAct_ne i
      · split_ifs <;> exact hcAct_ne _
    exact E19K7L2.close_of_k7_int_frac L hsize hlin hcov hb4 hMcore hInd3Free hno6 c3 hc3 c_last hc_last_1
      (fun i => if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i)
      hcA_inj hcA_ne (fun _ => false) (fun _ h => absurd h Bool.false_ne_true) s hs need hnds hndo hndl
      D hD x hxle hxz hxd (fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7L2.k7Score, E19K7L2.k7Av, E19K7L2.colorSupp, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b))
  · have hw0 : (E19K7L2.colorSupp c3 (cAct 0)).card = 7 := by have := hw 0; rw [h10'] at this; exact this
    have hc2_le : (b₂'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 3 := by
      rw [h2b, hw0] at hcb2; refine (le_trans ?_ hcb2).trans (by decide); convert le_rfl
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 = 0 then 7 else if i.1 < 3 then 6 else 3 := fun i => by
      have := hw i; rw [h10'] at this; dsimp only [E19K7L2.colorSupp] at this; convert this
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h3 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h10 (fun X hX => (hc1_eq X hX).trans h2a)
        (fun X hX => (hc2_eq X hX).trans h2b) hw' hc2_le
    exact E19K7L2.close_of_k7_int_frac L hsize hlin hcov hb4 hMcore hInd3Free hno6 c3 hc3 c_last hc_last_1
      cAct hcAct_inj hcAct_ne (fun _ => false) (fun _ h => absurd h Bool.false_ne_true) s hs need hnds hndo hndl
      D hD x hxle hxz hxd (fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7L2.k7Score, E19K7L2.k7Av, E19K7L2.colorSupp, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b))
  · have h3eq : (⟨(L.filter fun b => 3 ≤ b.card).card - 7, by rw [h10'] <;> decide⟩ : Fin 6) = 3 := Fin.ext (by dsimp only; rw [h10']; rfl)
    rw [h3eq] at h3b
    have hw3 : (E19K7L2.colorSupp c3 (cAct 3)).card = 4 := by have := hw 3; rw [h10'] at this; exact this
    have hc2_le : (b₂'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2 := by
      rw [h3b, hw3] at hcb2; refine (le_trans ?_ hcb2).trans (by decide); convert le_rfl
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 < 3 then 6 else if i.1 = 3 then 4 else 3 := fun i => by
      have := hw i; rw [h10'] at this; dsimp only [E19K7L2.colorSupp] at this; convert this
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h4 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h10 (fun X hX => (hc1_eq X hX).trans h3a)
        (fun X hX => (hc2_eq X hX).trans h3b) hw' hc2_le
    exact E19K7L2.close_of_k7_int_frac L hsize hlin hcov hb4 hMcore hInd3Free hno6 c3 hc3 c_last hc_last_1
      cAct hcAct_inj hcAct_ne (fun _ => false) (fun _ h => absurd h Bool.false_ne_true) s hs need hnds hndo hndl
      D hD x hxle hxz hxd (fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7L2.k7Score, E19K7L2.k7Av, E19K7L2.colorSupp, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b))

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
