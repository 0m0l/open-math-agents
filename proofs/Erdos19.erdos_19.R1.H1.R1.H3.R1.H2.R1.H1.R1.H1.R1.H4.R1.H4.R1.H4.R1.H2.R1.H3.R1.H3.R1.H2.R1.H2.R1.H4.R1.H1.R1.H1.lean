import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

section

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
set_option maxHeartbeats 800000 in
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
private lemma staircase_matching_even (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (U : Block13) (hUeven : U.card % 2 = 0) (hEU : ∀ e ∈ E, e ⊆ U)
    (r : ℕ) (f : Fin r → Fin 13) (hfinj : Function.Injective f) (hfU : ∀ i, f i ∈ U)
    (hdeg : ∀ i : Fin r, i.1 + 1 < U.card → i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) :
    ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  have hr_le : r ≤ U.card := by
    have hsub : Finset.univ.image f ⊆ U := image_subset_iff.mpr fun i _ => hfU i
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin] at hcard
    exact hcard
  by_cases hlt : r < U.card
  · exact staircase_matching E hE2 r f hfinj fun i => hdeg i (by omega)
  · have hreq : r = U.card := by omega
    cases r with
    | zero =>
      exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
    | succ q =>
      let f' : Fin q → Fin 13 := fun i => f ⟨i.1, by omega⟩
      have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
      obtain ⟨M, hME, hMmatch, hMcov⟩ :=
        staircase_matching E hE2 q f' hf'inj fun i => hdeg ⟨i.1, by omega⟩ (show i.1 + 1 < U.card by have := i.2; omega)
      have hM_sub_U : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he => hEU e (hME he)
      have hpw : (M : Set Block13).PairwiseDisjoint id := fun e₁ h1 e₂ h2 hne => hMmatch e₁ h1 e₂ h2 hne
      have hM_card : (M.biUnion id).card = 2 * M.card := by
        rw [card_biUnion hpw]
        calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := sum_congr rfl fun e he => hE2 e (hME he)
          _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have himg_sub : Finset.univ.image f' ⊆ M.biUnion id := by
        intro v hv
        obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        obtain ⟨e, heM, hfe⟩ := hMcov i
        exact mem_biUnion.mpr ⟨e, heM, hfe⟩
      have hq_le : q ≤ (M.biUnion id).card := by
        have hc := card_le_card himg_sub
        rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin] at hc
        exact hc
      have hle_U : (M.biUnion id).card ≤ U.card := card_le_card hM_sub_U
      have heq_card : (M.biUnion id).card = U.card := by omega
      have heq_U : M.biUnion id = U := eq_of_subset_of_card_le hM_sub_U (le_of_eq heq_card.symm)
      refine ⟨M, hME, hMmatch, fun i => ?_⟩
      have hmem : f i ∈ M.biUnion id := heq_U.symm ▸ hfU i
      obtain ⟨e, heM, hfe⟩ := mem_biUnion.mp hmem
      exact ⟨e, heM, hfe⟩
private lemma exists_staircase_enum_even (At U : Block13) (score : Fin 13 → ℕ)
    (hAtU : At ⊆ U) (hUeven : U.card % 2 = 0)
    (hcnt : ∀ b : ℕ, b + 1 < U.card → (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, min (i.1 + 1) (U.card - 1) ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  have hAt_le_U : At.card ≤ U.card := card_le_card hAtU
  have hstep : ∀ i : Fin At.card, i.1 + 1 < U.card → i.1 + 1 ≤ score (f i) := fun i hiU => by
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
    have := (card_le_card hsub_le).trans (hcnt i.1 hiU); omega
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_cases hiU : i.1 + 1 < U.card
  · have := hstep i hiU; omega
  · have hi_eq : i.1 + 1 = U.card := by have := i.2; omega
    have hU2 : 2 ≤ U.card := by omega
    let i' : Fin At.card := ⟨U.card - 2, by have := i.2; omega⟩
    have hle_i : i' ≤ i := show i'.1 ≤ i.1 by dsimp only [i']; omega
    have h1 : score (f i') ≤ score (f i) := hmono i' i hle_i
    have h2 : i'.1 + 1 ≤ score (f i') := hstep i' (by dsimp only [i']; omega)
    dsimp only [i'] at h1 h2; omega
private lemma build_precover_dynamic_future_even (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Block13)
    (hA_disj : ∀ t : Fin m, Disjoint (A t) (S (cols t)))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (if (Finset.univ \ S (cols t)).card % 2 = 0
          then min (i.1 + 1) ((Finset.univ \ S (cols t)).card - 1)
          else i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ c, (∀ i, cols i ≠ c) → N0 c = ∅) ∧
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
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro c hc; dsimp only [N0]; rw [dif_neg (fun ⟨i, hi⟩ => hc i hi)]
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
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by ext t'; simp
    rw [hfilt]; have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let U : Block13 := Finset.univ \ S (cols t)
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hEavailU : ∀ e ∈ Eavail, e ⊆ U := fun e he x hx =>
      mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp (mem_filter.mp he).2 hx⟩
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
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec)
          (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose :=
          Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂
          (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2
          (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    have hfU : ∀ i : Fin r, f i ∈ U := fun i =>
      mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hA_disj t) (hAf ▸ mem_image_of_mem f (mem_univ i))⟩
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_U : ∀ j : Fin Iact.card, fAct j ∈ U := fun j => hfU (emb j)
    have hdeg_core : ∀ j : Fin Iact.card,
        (if U.card % 2 = 0 then min ((emb j).1 + 1) (U.card - 1) else (emb j).1 + 1) ≤
        (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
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
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩,
          fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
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
      change (if U.card % 2 = 0 then min ((emb j).1 + 1) (U.card - 1) else (emb j).1 + 1) +
        min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    have hj_le_emb : ∀ j : Fin Iact.card, j.1 ≤ (emb j).1 := by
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
      exact fun j => hmono j.1 j rfl
    have hex_Mnew : ∃ Mnew ⊆ Eavail,
        (∀ e₁ ∈ Mnew, ∀ e₂ ∈ Mnew, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ j : Fin Iact.card, ∃ e ∈ Mnew, fAct j ∈ e := by
      by_cases hUeven : U.card % 2 = 0
      · refine staircase_matching_even Eavail hEavail2 U hUeven hEavailU Iact.card fAct hfAct_inj hfAct_U fun j hjU => ?_
        have h1 := hdeg_core j
        rw [if_pos hUeven] at h1
        have h2 := hj_le_emb j
        omega
      · refine staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj fun j => ?_
        have h1 := hdeg_core j
        rw [if_neg hUeven] at h1
        have h2 := hj_le_emb j
        omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := hex_Mnew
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
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 =>
          disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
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
      congr 1; by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu]
    have hsum2 : ∑ y : Fin N, ((if y = u ∧ x = v then f y x + 1 else f y x : ℕ) : ℤ) =
        (∑ y : Fin N, (f y x : ℤ)) + (if x = v then 1 else 0) := by
      have h1 : ∀ y : Fin N, ((if y = u ∧ x = v then f y x + 1 else f y x : ℕ) : ℤ) =
          (f y x : ℤ) + (if y = u ∧ x = v then 1 else 0) := fun y => by
        split_ifs <;> push_cast <;> omega
      rw [sum_congr rfl fun y _ => h1 y, sum_add_distrib]
      congr 1; by_cases hxv : x = v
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
      congr 1; by_cases hxv : x = v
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
      congr 1; by_cases hxu : x = u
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
      have hlt' : (v :: rest).getLast? = some b := by simpa [List.getLast?_cons_cons] using hlt
      have hcap1 := augOne_le cap f hcap u v
      have hnd1 : (v :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hrest1 := isResPath_augOne_tail cap f u v rest hnd hrest
      obtain ⟨hcap2, hnet2⟩ := ih (augOne cap f u v) v b hcap1 hnd1 hrest1 rfl hlt'
      refine ⟨hcap2, fun x => ?_⟩
      dsimp only [augPath]; rw [hnet2 x, augOne_netFlow cap f u v huv x]; ring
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
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hy; exact ⟨[], l₂, l₃, y, rfl⟩
      · obtain ⟨l₁, l₂, l₃, x, rfl⟩ := ih (hdup hy); exact ⟨y :: l₁, l₂, l₃, x, rfl⟩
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
      | nil => rcases h with ⟨hwz, hzv⟩; exact ⟨⟨hwz, trivial⟩, hzv⟩
      | cons w2 ws2 =>
        rcases h with ⟨hww2, hrest⟩
        obtain ⟨h1, h2⟩ := ih v z hrest; exact ⟨⟨hww2, h1⟩, h2⟩
  have hres_join : ∀ (u v : List (Fin N)) (z : Fin N),
      IsResPath cap f (u ++ [z]) → IsResPath cap f (z :: v) → IsResPath cap f (u ++ z :: v) := by
    intro u
    induction u with
    | nil => intro v z _ h; exact h
    | cons w ws ih =>
      intro v z h1 h2
      cases ws with
      | nil => rcases h1 with ⟨hwz, _⟩; exact ⟨hwz, h2⟩
      | cons w2 ws2 => rcases h1 with ⟨hww2, h1'⟩; exact ⟨hww2, ih v z h1' h2⟩
  have h12 := hres_app l₁ (l₂ ++ x :: l₃) x (by simpa [List.append_assoc] using hres)
  have h3 := (hres_app (x :: l₂) l₃ x (by simpa [List.append_assoc] using h12.2)).2
  have hres' : IsResPath cap f p' := hres_join l₁ l₃ x h12.1 h3
  have hhd' : p'.head? = some a := by
    cases l₁ with
    | nil => simp only [p', List.nil_append, List.head?_cons] at hhd ⊢; exact hhd
    | cons w ws => simp only [p', List.cons_append, List.head?_cons] at hhd ⊢; exact hhd
  have hlt' : p'.getLast? = some b := by
    have hne1 : (x :: l₃) ≠ [] := List.cons_ne_nil _ _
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
    have hd'_eq : (M : ℤ) - netFlow (augPath cap f p) src = ((Nat.find hdef_ex - 1 : ℕ) : ℤ) := by
      have hpos : 1 ≤ Nat.find hdef_ex := by omega
      omega
    have hmin := Nat.find_min' hdef_ex ⟨augPath cap f p, hVf', hd'_eq⟩
    omega
  · let S : Finset (Fin N) := Finset.univ.filter fun x =>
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
      have hle := hVf.1 u v; omega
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
        dsimp only [netFlow]; rw [sum_sub_distrib]; congr 1
        · rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
        · rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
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
private def cumCap {m : ℕ} (evenFree : Fin m → ℕ) (c : Fin m) (b : ℕ) : ℕ :=
  b + if 0 < evenFree c ∧ evenFree c ≤ b then 1 else 0
private def sinkCap {m : ℕ} (evenFree : Fin m → ℕ) (c : Fin m) (k : Fin 13) : ℕ :=
  if 0 < evenFree c ∧ k.1 + 1 = evenFree c then 2 else 1
private lemma sum_sinkCap_eq_cumCap {m : ℕ} (evenFree : Fin m → ℕ) (c : Fin m) (b : ℕ) (hb : b ≤ 13) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin 13 => k.1 < b), sinkCap evenFree c k = cumCap evenFree c b := by
  let F := Finset.univ.filter fun k : Fin 13 => k.1 < b
  have hFcard : F.card = b := by
    rw [← card_image_of_injective _ Fin.val_injective]
    have heq : F.image Fin.val = Finset.range b := by
      ext n; simp only [F, mem_image, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨k, hk, hkn⟩ => by omega, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    rw [heq, card_range]
  have h1 : ∀ k ∈ F, sinkCap evenFree c k = 1 + if 0 < evenFree c ∧ k.1 + 1 = evenFree c then 1 else 0 := fun k _ => by
    dsimp only [sinkCap]; split_ifs <;> omega
  rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, mul_one, hFcard]
  dsimp only [cumCap]; congr 1
  by_cases h : 0 < evenFree c ∧ evenFree c ≤ b
  · rw [if_pos h]
    let k0 : Fin 13 := ⟨evenFree c - 1, by omega⟩
    have hk0F : k0 ∈ F := mem_filter.mpr ⟨mem_univ _, by dsimp only [k0]; omega⟩
    rw [← add_sum_erase F _ hk0F]
    have h0 : ∑ k ∈ F.erase k0, (if 0 < evenFree c ∧ k.1 + 1 = evenFree c then 1 else 0) = 0 :=
      sum_eq_zero fun k hk => by
        rw [if_neg]; rintro ⟨_, heq⟩
        exact (mem_erase.mp hk).1 (Fin.ext (by dsimp only [k0]; omega))
    rw [h0, add_zero, if_pos ⟨h.1, by dsimp only [k0]; omega⟩]
  · rw [if_neg h]
    exact sum_eq_zero fun k hk => by
      have hkb : k.1 < b := (mem_filter.mp hk).2
      rw [if_neg]; rintro ⟨hpos, heq⟩; exact h ⟨hpos, by omega⟩
set_option maxHeartbeats 800000 in
private lemma exists_static_staircase_pairgroup_schedule {m : ℕ} (need : Fin 13 → ℕ)
    (forb : Fin 13 → Finset (Fin m))
    (pairG : Fin 13 → Finset (Fin m))
    (sc : Fin 13 → Fin m → ℕ)
    (evenFree : Fin m → ℕ)
    (hcut : ∀ b : Fin m → ℕ, (∀ c, b c ≤ 13) →
      ∑ v : Fin 13, (need v -
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m, cumCap evenFree c (b c)) :
    ∃ Sch : Fin 13 → Finset (Fin m),
      (∀ v : Fin 13, (Sch v).card = need v) ∧
      (∀ v : Fin 13, Disjoint (Sch v) (forb v)) ∧
      (∀ v : Fin 13, (Sch v ∩ pairG v).card ≤ 1) ∧
      (∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤
          cumCap evenFree c b) := by
  let N := 28 + 13 * m
  let src : Fin N := ⟨0, by omega⟩
  let sink : Fin N := ⟨1, by omega⟩
  let vNode (v : Fin 13) : Fin N := ⟨2 + v.1, by omega⟩
  let gNode (v : Fin 13) : Fin N := ⟨15 + v.1, by omega⟩
  let cNode (c : Fin m) (k : Fin 13) : Fin N := ⟨28 + 13 * c.1 + k.1, by
    have := c.2; have := k.2; dsimp only [N]; nlinarith⟩
  let T : ℕ := ∑ v : Fin 13, need v
  let cap' : Fin N → Fin N → ℕ := fun x y =>
    if h0 : x.1 = 0 ∧ 2 ≤ y.1 ∧ y.1 < 15 then
      need ⟨y.1 - 2, by have := h0.2.2; omega⟩
    else if hvg : 2 ≤ x.1 ∧ x.1 < 15 ∧ y.1 = x.1 + 13 then
      1
    else if h1 : 2 ≤ x.1 ∧ x.1 < 15 ∧ 28 ≤ y.1 then
      let v : Fin 13 := ⟨x.1 - 2, by omega⟩
      let c : Fin m := ⟨(y.1 - 28) / 13, by
        have hy := y.2; have hy28 := h1.2.2; dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ := (y.1 - 28) % 13
      if c ∉ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k + 1 = min 13 (sc v c) then 1 else 0
    else if h2 : 15 ≤ x.1 ∧ x.1 < 28 ∧ 28 ≤ y.1 then
      let v : Fin 13 := ⟨x.1 - 15, by omega⟩
      let c : Fin m := ⟨(y.1 - 28) / 13, by
        have hy := y.2; have hy28 := h2.2.2; dsimp only [N] at hy
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : ℕ := (y.1 - 28) % 13
      if c ∈ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k + 1 = min 13 (sc v c) then 1 else 0
    else if 28 ≤ x.1 ∧ 28 ≤ y.1 ∧ (x.1 - 28) / 13 = (y.1 - 28) / 13 ∧ x.1 = y.1 + 1 then
      T + 1
    else if hcs : 28 ≤ x.1 ∧ y.1 = 1 then
      let c : Fin m := ⟨(x.1 - 28) / 13, by
        have hx := x.2; have hx28 := hcs.1; dsimp only [N] at hx
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let k : Fin 13 := ⟨(x.1 - 28) % 13, Nat.mod_lt _ (by omega)⟩
      sinkCap evenFree c k
    else 0
  have hcap_src_v : ∀ v : Fin 13, cap' src (vNode v) = need v := fun v => by
    dsimp only [cap', src, vNode]; rw [dif_pos (by omega)]; congr 1; apply Fin.ext; simp
  have hcap_src_other : ∀ y : Fin N, (∀ v : Fin 13, y ≠ vNode v) → cap' src y = 0 := fun y hy => by
    dsimp only [cap', src]
    by_cases h0 : 0 = 0 ∧ 2 ≤ y.1 ∧ y.1 < 15
    · exfalso; exact hy ⟨y.1 - 2, by omega⟩ (Fin.ext (by dsimp only [vNode]; omega))
    · rw [dif_neg h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega), dif_neg (by omega)]
  have hcap_vg : ∀ v : Fin 13, cap' (vNode v) (gNode v) = 1 := fun v => by
    dsimp only [cap', vNode, gNode]; rw [dif_neg (by omega), dif_pos (by omega)]
  have hcap_vc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (vNode v) (cNode c k) =
        if c ∉ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) then 1 else 0 := by
    intro v c k
    dsimp only [cap', vNode, cNode]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (28 + 13 * c.1 + k.1 - 28) / 13 = c.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
    have hmod : (28 + 13 * c.1 + k.1 - 28) % 13 = k.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨2 + v.1 - 2, by omega⟩ : Fin 13) = v := Fin.ext (by simp)
    have hc_eq : (⟨(28 + 13 * c.1 + k.1 - 28) / 13, by
      have hc2 := c.2; have hk2 := k.2; exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = c := Fin.ext hdiv
    simp only [hv_eq, hc_eq, hmod]
  have hcap_gc : ∀ (v : Fin 13) (c : Fin m) (k : Fin 13),
      cap' (gNode v) (cNode c k) =
        if c ∈ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) then 1 else 0 := by
    intro v c k
    dsimp only [cap', gNode, cNode]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have hdiv : (28 + 13 * c.1 + k.1 - 28) / 13 = c.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
    have hmod : (28 + 13 * c.1 + k.1 - 28) % 13 = k.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    have hv_eq : (⟨15 + v.1 - 15, by omega⟩ : Fin 13) = v := Fin.ext (by simp)
    have hc_eq : (⟨(28 + 13 * c.1 + k.1 - 28) / 13, by
      have hc2 := c.2; have hk2 := k.2; exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = c := Fin.ext hdiv
    simp only [hv_eq, hc_eq, hmod]
  have hcap_chain : ∀ (c : Fin m) (k : ℕ) (hk : k + 1 < 13),
      cap' (cNode c ⟨k + 1, hk⟩) (cNode c ⟨k, by omega⟩) = T + 1 := fun c k hk => by
    dsimp only [cap', cNode]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_pos]
    have h1 : (28 + 13 * c.1 + (k + 1) - 28) / 13 = c.1 := by
      have : 28 + 13 * c.1 + (k + 1) - 28 = (k + 1) + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have h2 : (28 + 13 * c.1 + k - 28) / 13 = c.1 := by
      have : 28 + 13 * c.1 + k - 28 = k + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    exact ⟨by omega, by omega, h1.trans h2.symm, by omega⟩
  have hcap_csink : ∀ (c : Fin m) (k : Fin 13), cap' (cNode c k) sink = sinkCap evenFree c k := fun c k => by
    dsimp only [cap', cNode, sink]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    have hdiv : (28 + 13 * c.1 + k.1 - 28) / 13 = c.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
    have hmod : (28 + 13 * c.1 + k.1 - 28) % 13 = k.1 := by
      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    have hc_eq : (⟨(28 + 13 * c.1 + k.1 - 28) / 13, by
      have hc2 := c.2; have hk2 := k.2; exact Nat.div_lt_of_lt_mul (by omega)⟩ : Fin m) = c := Fin.ext hdiv
    have hk_eq : (⟨(28 + 13 * c.1 + k.1 - 28) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) = k := Fin.ext hmod
    simp only [hc_eq, hk_eq]
  have hvNode_inj : Function.Injective vNode := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [vNode] at this; omega)
  have hgNode_inj : Function.Injective gNode := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [gNode] at this; omega)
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
        dsimp only [cap', vNode]; split_ifs with h1 h2 h3 h4 h5 h6
        · exfalso; exact hxs (Fin.ext h1.1)
        all_goals omega
      have := hf_cap x (vNode v); omega
    have hgin_zero : ∀ v : Fin 13, ∀ x : Fin N, x ≠ vNode v → f x (gNode v) = 0 := fun v x hxv => by
      have hc0 : cap' x (gNode v) = 0 := by
        dsimp only [cap', gNode]; split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso; exact hxv (Fin.ext (by dsimp only [vNode]; omega))
        all_goals omega
      have := hf_cap x (gNode v); omega
    have hvout_zero : ∀ v : Fin 13, ∀ y : Fin N, y ≠ gNode v → y.1 < 28 → f (vNode v) y = 0 := fun v y hyg hy => by
      have hc0 : cap' (vNode v) y = 0 := by
        dsimp only [cap', vNode]; split_ifs with h1 h2 h3 h4 h5 h6
        · omega
        · exfalso; exact hyg (Fin.ext (by dsimp only [gNode]; omega))
        all_goals omega
      have := hf_cap (vNode v) y; omega
    have hgout_zero : ∀ v : Fin 13, ∀ y : Fin N, y.1 < 28 → f (gNode v) y = 0 := fun v y hy => by
      have hc0 : cap' (gNode v) y = 0 := by dsimp only [cap', gNode]; split_ifs <;> omega
      have := hf_cap (gNode v) y; omega
    let SchV (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m => ∃ k : Fin 13, f (vNode v) (cNode c k) = 1
    let SchG (v : Fin 13) : Finset (Fin m) :=
      Finset.univ.filter fun c : Fin m => ∃ k : Fin 13, f (gNode v) (cNode c k) = 1
    let Sch (v : Fin 13) : Finset (Fin m) := SchV v ∪ SchG v
    have hf_vc_le1 : ∀ v c k, f (vNode v) (cNode c k) ≤ 1 := fun v c k => by
      have := hf_cap (vNode v) (cNode c k); rw [hcap_vc] at this; split_ifs at this <;> omega
    have hf_gc_le1 : ∀ v c k, f (gNode v) (cNode c k) ≤ 1 := fun v c k => by
      have := hf_cap (gNode v) (cNode c k); rw [hcap_gc] at this; split_ifs at this <;> omega
    have hf_vc_uniq : ∀ v c k, f (vNode v) (cNode c k) = 1 →
        c ∉ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) := fun v c k h1 => by
      have := hf_cap (vNode v) (cNode c k); rw [hcap_vc] at this; split_ifs at this with hc
      · exact hc
      · omega
    have hf_gc_uniq : ∀ v c k, f (gNode v) (cNode c k) = 1 →
        c ∈ pairG v ∧ c ∉ forb v ∧ 1 ≤ sc v c ∧ k.1 + 1 = min 13 (sc v c) := fun v c k h1 => by
      have := hf_cap (gNode v) (cNode c k); rw [hcap_gc] at this; split_ifs at this with hc
      · exact hc
      · omega
    have hdisj_VG : ∀ v, Disjoint (SchV v) (SchG v) := fun v => disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨k1, hk1⟩ := (mem_filter.mp h1).2
      obtain ⟨k2, hk2⟩ := (mem_filter.mp h2).2
      exact (hf_vc_uniq v c k1 hk1).1 (hf_gc_uniq v c k2 hk2).1
    have hSch_disj : ∀ v, Disjoint (Sch v) (forb v) := fun v => disjoint_left.mpr fun c hc => by
      rcases mem_union.mp hc with h1 | h2
      · obtain ⟨k, hk⟩ := (mem_filter.mp h1).2; exact (hf_vc_uniq v c k hk).2.1
      · obtain ⟨k, hk⟩ := (mem_filter.mp h2).2; exact (hf_gc_uniq v c k hk).2.1
    have hSch_inter_pair : ∀ v, Sch v ∩ pairG v = SchG v := fun v => by
      ext c; simp only [Sch, mem_inter, mem_union]
      constructor
      · rintro ⟨h1 | h2, hp⟩
        · obtain ⟨k, hk⟩ := (mem_filter.mp h1).2; exact absurd hp (hf_vc_uniq v c k hk).1
        · exact h2
      · intro h2; obtain ⟨k, hk⟩ := (mem_filter.mp h2).2
        exact ⟨Or.inr h2, (hf_gc_uniq v c k hk).1⟩
    let Cset : Finset (Fin N) := Finset.univ.biUnion fun c : Fin m => Finset.univ.image (cNode c)
    have hCset_mem : ∀ y : Fin N, 28 ≤ y.1 → y ∈ Cset := fun y hy =>
      mem_biUnion.mpr ⟨⟨(y.1 - 28) / 13, by
          have := y.2; dsimp only [N] at this; exact Nat.div_lt_of_lt_mul (by omega)⟩,
        mem_univ _, mem_image.mpr ⟨⟨(y.1 - 28) % 13, Nat.mod_lt _ (by omega)⟩, mem_univ _,
        Fin.ext (by dsimp only [cNode]; have := Nat.div_add_mod (y.1 - 28) 13; omega)⟩⟩
    have hCset_disj : ∀ c1 c2 : Fin m, c1 ≠ c2 →
        Disjoint (Finset.univ.image (cNode c1)) (Finset.univ.image (cNode c2)) := fun c1 c2 hne =>
      disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨k1, _, rfl⟩ := mem_image.mp h1; obtain ⟨k2, _, heq⟩ := mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm
    have hG_eq_fvg : ∀ v : Fin 13, (SchG v).card = f (vNode v) (gNode v) := fun v => by
      have hg_ne1 : gNode v ≠ src := fun h => by have := congrArg Fin.val h; dsimp only [gNode, src] at this; omega
      have hg_ne2 : gNode v ≠ sink := fun h => by have := congrArg Fin.val h; dsimp only [gNode, sink] at this; omega
      have hcons := hf_cons (gNode v) hg_ne1 hg_ne2
      dsimp only [netFlow] at hcons
      have hin : ∑ y : Fin N, f y (gNode v) = f (vNode v) (gNode v) := by
        rw [← add_sum_erase Finset.univ (fun y => f y (gNode v)) (mem_univ (vNode v))]
        have h0 : ∑ y ∈ Finset.univ.erase (vNode v), f y (gNode v) = 0 :=
          sum_eq_zero fun y hy => hgin_zero v y (mem_erase.mp hy).1
        rw [h0, add_zero]
      have hout : ∑ y : Fin N, f (gNode v) y = (SchG v).card := by
        rw [← sum_subset (subset_univ Cset) (fun y _ hy => hgout_zero v y (by
          by_contra hge; push Not at hge; exact hy (hCset_mem y hge)))]
        rw [sum_biUnion fun c1 _ c2 _ hne => hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m, ∑ y ∈ Finset.univ.image (cNode c), f (gNode v) y =
            if c ∈ SchG v then 1 else 0 := fun c => by
          rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c ∈ SchG v
          · rw [if_pos hc]
            obtain ⟨k0, hk0⟩ := (mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k => f (gNode v) (cNode c k)) (mem_univ k0), hk0]
            have h0 : ∑ k ∈ Finset.univ.erase k0, f (gNode v) (cNode c k) = 0 :=
              sum_eq_zero fun k hk => by
                have hle := hf_gc_le1 v c k; by_contra hnz
                have h1 : f (gNode v) (cNode c k) = 1 := by omega
                have := (hf_gc_uniq v c k h1).2.2.2; have := (hf_gc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0, add_zero]
          · rw [if_neg hc]; refine sum_eq_zero fun k _ => ?_
            have hle := hf_gc_le1 v c k; by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c, k, by omega⟩)
        rw [sum_congr rfl fun c _ => hper_c c, sum_boole, Nat.cast_id]
        congr 1; ext c; simp
      have hcons_nat : ∑ y : Fin N, f (gNode v) y = ∑ y : Fin N, f y (gNode v) := by
        have h1 : ((∑ y : Fin N, f (gNode v) y : ℕ) : ℤ) = ((∑ y : Fin N, f y (gNode v) : ℕ) : ℤ) := by
          push_cast; omega
        exact_mod_cast h1
      omega
    have hSch_pair : ∀ v : Fin 13, (Sch v ∩ pairG v).card ≤ 1 := fun v => by
      rw [hSch_inter_pair v, hG_eq_fvg v]
      have := hf_cap (vNode v) (gNode v); rw [hcap_vg v] at this; exact this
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
      have hg_not_C : gNode v ∉ Cset := fun h => by
        obtain ⟨c, _, hk⟩ := mem_biUnion.mp h; obtain ⟨k, _, heq⟩ := mem_image.mp hk
        have := congrArg Fin.val heq; dsimp only [gNode, cNode] at this; omega
      have hout : ∑ y : Fin N, f (vNode v) y = (SchV v).card + f (vNode v) (gNode v) := by
        let Uv : Finset (Fin N) := insert (gNode v) Cset
        rw [← sum_subset (subset_univ Uv) (fun y _ hy => hvout_zero v y
          (fun h => hy (h ▸ mem_insert_self _ _))
          (by by_contra hge; push Not at hge; exact hy (mem_insert_of_mem (hCset_mem y hge))))]
        rw [sum_insert hg_not_C, add_comm]
        congr 1
        rw [sum_biUnion fun c1 _ c2 _ hne => hCset_disj c1 c2 hne]
        have hper_c : ∀ c : Fin m, ∑ y ∈ Finset.univ.image (cNode c), f (vNode v) y =
            if c ∈ SchV v then 1 else 0 := fun c => by
          rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
          by_cases hc : c ∈ SchV v
          · rw [if_pos hc]
            obtain ⟨k0, hk0⟩ := (mem_filter.mp hc).2
            rw [← add_sum_erase Finset.univ (fun k => f (vNode v) (cNode c k)) (mem_univ k0), hk0]
            have h0 : ∑ k ∈ Finset.univ.erase k0, f (vNode v) (cNode c k) = 0 :=
              sum_eq_zero fun k hk => by
                have hle := hf_vc_le1 v c k; by_contra hnz
                have h1 : f (vNode v) (cNode c k) = 1 := by omega
                have := (hf_vc_uniq v c k h1).2.2.2; have := (hf_vc_uniq v c k0 hk0).2.2.2
                exact (mem_erase.mp hk).1 (Fin.ext (by omega))
            rw [h0, add_zero]
          · rw [if_neg hc]; refine sum_eq_zero fun k _ => ?_
            have hle := hf_vc_le1 v c k; by_contra hnz
            exact hc (mem_filter.mpr ⟨mem_univ c, k, by omega⟩)
        rw [sum_congr rfl fun c _ => hper_c c, sum_boole, Nat.cast_id]
        congr 1; ext c; simp
      have hcons_nat : ∑ y : Fin N, f (vNode v) y = ∑ y : Fin N, f y (vNode v) := by
        have h1 : ((∑ y : Fin N, f (vNode v) y : ℕ) : ℤ) = ((∑ y : Fin N, f y (vNode v) : ℕ) : ℤ) := by
          push_cast; omega
        exact_mod_cast h1
      rw [card_union_of_disjoint (hdisj_VG v), hG_eq_fvg v]; omega
    have hstair : ∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤
          cumCap evenFree c b := by
      intro c b
      by_cases hb13 : 13 ≤ b
      · have hle13 : ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤ 13 :=
          (card_le_univ _).trans (by rw [Fintype.card_fin])
        dsimp only [cumCap]; omega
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
        have hBout_le : ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f x y ≤ cumCap evenFree c b := by
          have hper_x : ∀ k ∈ Finset.univ.filter (fun k : Fin 13 => k.1 < b),
              ∑ y ∈ Finset.univ \ B, f (cNode c k) y ≤ sinkCap evenFree c k := fun k hk => by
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
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                  split_ifs with h3 h4
                  · exfalso
                    have hdiv : (28 + 13 * c.1 + k.1 - 28) / 13 = c.1 := by
                      have : 28 + 13 * c.1 + k.1 - 28 = k.1 + 13 * c.1 := by omega
                      rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt k.2, zero_add]
                    have hy28 : 28 ≤ y.1 := h3.2.1
                    have hydiv : (y.1 - 28) / 13 = c.1 := h3.2.2.1.symm.trans hdiv
                    have hysucc : 28 + 13 * c.1 + k.1 = y.1 + 1 := h3.2.2.2
                    have hymod := Nat.div_add_mod (y.1 - 28) 13
                    have hk_pos : 0 < k.1 := by omega
                    exact hy_nB (mem_image.mpr ⟨⟨k.1 - 1, by omega⟩,
                      mem_filter.mpr ⟨mem_univ _, by show k.1 - 1 < b; omega⟩,
                      Fin.ext (by dsimp only [cNode]; omega)⟩)
                  · exact absurd (Fin.ext h4.2) hy_ns
                  · rfl
                have := hf_cap (cNode c k) y; omega
            rw [h0, add_zero]
            have := hf_cap (cNode c k) sink; rw [hcap_csink] at this; exact this
          rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
          calc ∑ k ∈ Finset.univ.filter (fun k : Fin 13 => k.1 < b), ∑ y ∈ Finset.univ \ B, f (cNode c k) y
              ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 13 => k.1 < b), sinkCap evenFree c k := sum_le_sum hper_x
            _ = cumCap evenFree c b := sum_sinkCap_eq_cumCap evenFree c b (by omega)
        let Good := (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b
        let GoodV := Good.filter fun v => c ∈ SchV v
        let GoodG := Good.filter fun v => c ∈ SchG v
        have hdisj_gvg : Disjoint GoodV GoodG := disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hdisj_VG v) (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hunion_gvg : GoodV ∪ GoodG = Good := by
          ext v; simp only [GoodV, GoodG, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases mem_union.mp (mem_filter.mp (mem_filter.mp h).1).2 with h1 | h2
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr ⟨h, h2⟩
        have hBin_ge : Good.card ≤ ∑ x ∈ B, ∑ y ∈ Finset.univ \ B, f y x := by
          rw [Finset.sum_comm, ← hunion_gvg, card_union_of_disjoint hdisj_gvg]
          have hsubV : GoodV.image vNode ⊆ Finset.univ \ B := fun y hy => by
            obtain ⟨v, _, rfl⟩ := mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _, fun hB => by
              obtain ⟨k, _, heq⟩ := mem_image.mp hB
              have := congrArg Fin.val heq; dsimp only [vNode, cNode] at this; omega⟩
          have hsubG : GoodG.image gNode ⊆ Finset.univ \ B := fun y hy => by
            obtain ⟨v, _, rfl⟩ := mem_image.mp hy
            exact mem_sdiff.mpr ⟨mem_univ _, fun hB => by
              obtain ⟨k, _, heq⟩ := mem_image.mp hB
              have := congrArg Fin.val heq; dsimp only [gNode, cNode] at this; omega⟩
          have hdisj_img : Disjoint (GoodV.image vNode) (GoodG.image gNode) :=
            disjoint_left.mpr fun y h1 h2 => by
              obtain ⟨v1, _, rfl⟩ := mem_image.mp h1; obtain ⟨v2, _, heq⟩ := mem_image.mp h2
              have := congrArg Fin.val heq; dsimp only [vNode, gNode] at this; omega
          have h1 : (∑ y ∈ GoodV.image vNode, ∑ x ∈ B, f y x) + (∑ y ∈ GoodG.image gNode, ∑ x ∈ B, f y x) ≤
              ∑ y ∈ Finset.univ \ B, ∑ x ∈ B, f y x := by
            rw [← sum_union hdisj_img]
            exact sum_le_sum_of_subset (union_subset hsubV hsubG)
          have h2V : GoodV.card ≤ ∑ y ∈ GoodV.image vNode, ∑ x ∈ B, f y x := by
            rw [sum_image (fun a _ b _ h => hvNode_inj h)]
            calc GoodV.card = ∑ _v ∈ GoodV, 1 := by simp
              _ ≤ ∑ v ∈ GoodV, ∑ x ∈ B, f (vNode v) x := sum_le_sum fun v hv => by
                have hscb : sc v c ≤ b := (mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k, hk⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq := (hf_vc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b := by omega
                have hckB : cNode c k ∈ B := mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk_lt⟩, rfl⟩
                calc 1 = f (vNode v) (cNode c k) := hk.symm
                  _ ≤ ∑ x ∈ B, f (vNode v) x := single_le_sum (fun _ _ => Nat.zero_le _) hckB
          have h2G : GoodG.card ≤ ∑ y ∈ GoodG.image gNode, ∑ x ∈ B, f y x := by
            rw [sum_image (fun a _ b _ h => hgNode_inj h)]
            calc GoodG.card = ∑ _v ∈ GoodG, 1 := by simp
              _ ≤ ∑ v ∈ GoodG, ∑ x ∈ B, f (gNode v) x := sum_le_sum fun v hv => by
                have hscb : sc v c ≤ b := (mem_filter.mp (mem_filter.mp hv).1).2
                obtain ⟨k, hk⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
                have hk_eq := (hf_gc_uniq v c k hk).2.2.2
                have hk_lt : k.1 < b := by omega
                have hckB : cNode c k ∈ B := mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk_lt⟩, rfl⟩
                calc 1 = f (gNode v) (cNode c k) := hk.symm
                  _ ≤ ∑ x ∈ B, f (gNode v) x := single_le_sum (fun _ _ => Nat.zero_le _) hckB
          omega
        exact hBin_ge.trans (hB_bal.symm.trans_le hBout_le)
    exact ⟨Sch, hSch_card, hSch_disj, hSch_pair, hstair⟩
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
    let XG : Finset (Fin 13) := X.filter fun v : Fin 13 => gNode v ∈ S
    let S_src : Finset (Fin N) := {src}
    let S_v : Finset (Fin N) := X.image vNode
    let S_g : Finset (Fin N) := XG.image gNode
    let S_c : Finset (Fin N) := Finset.univ.biUnion fun c : Fin m =>
      (Finset.univ.filter fun k : Fin 13 => cNode c k ∈ S).image (cNode c)
    have hdisj_sv : Disjoint S_src S_v := disjoint_singleton_left.mpr fun h => by
      obtain ⟨v, _, heq⟩ := mem_image.mp h; have := congrArg Fin.val heq; dsimp only [src, vNode] at this; omega
    have hdisj_sg : Disjoint S_src S_g := disjoint_singleton_left.mpr fun h => by
      obtain ⟨v, _, heq⟩ := mem_image.mp h; have := congrArg Fin.val heq; dsimp only [src, gNode] at this; omega
    have hdisj_sc : Disjoint S_src S_c := disjoint_singleton_left.mpr fun h => by
      obtain ⟨c, _, hk⟩ := mem_biUnion.mp h; obtain ⟨k, _, heq⟩ := mem_image.mp hk
      have := congrArg Fin.val heq; dsimp only [src, cNode] at this; omega
    have hdisj_vg : Disjoint S_v S_g := disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨v1, _, rfl⟩ := mem_image.mp h1; obtain ⟨v2, _, heq⟩ := mem_image.mp h2
      have := congrArg Fin.val heq; dsimp only [vNode, gNode] at this; omega
    have hdisj_vc : Disjoint S_v S_c := disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨v, _, rfl⟩ := mem_image.mp h1; obtain ⟨c, _, hk⟩ := mem_biUnion.mp h2
      obtain ⟨k, _, heq⟩ := mem_image.mp hk
      have := congrArg Fin.val heq; dsimp only [vNode, cNode] at this; omega
    have hdisj_gc : Disjoint S_g S_c := disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨v, _, rfl⟩ := mem_image.mp h1; obtain ⟨c, _, hk⟩ := mem_biUnion.mp h2
      obtain ⟨k, _, heq⟩ := mem_image.mp hk
      have := congrArg Fin.val heq; dsimp only [gNode, cNode] at this; omega
    have hsubS : S_src ∪ S_v ∪ S_g ∪ S_c ⊆ S :=
      union_subset (union_subset (union_subset (singleton_subset_iff.mpr hsrcS)
        (fun x hx => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hv).2))
        (fun x hx => by obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hv).2))
        (biUnion_subset.mpr fun c _ x hx => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hk).2)
    have hcut_lb : (∑ u ∈ S_src, ∑ v ∈ Finset.univ \ S, cap' u v) +
        (∑ u ∈ S_v, ∑ v ∈ Finset.univ \ S, cap' u v) +
        (∑ u ∈ S_g, ∑ v ∈ Finset.univ \ S, cap' u v) +
        (∑ u ∈ S_c, ∑ v ∈ Finset.univ \ S, cap' u v) ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap' u v := by
      rw [← sum_union hdisj_sv, ← sum_union (disjoint_union_left.mpr ⟨hdisj_sg, hdisj_vg⟩),
          ← sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_sc, hdisj_vc⟩, hdisj_gc⟩)]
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
    have hT2 : ∑ v ∈ X,
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card) ≤
        (∑ u ∈ S_v, ∑ y ∈ Finset.univ \ S, cap' u y) + (∑ u ∈ S_g, ∑ y ∈ Finset.univ \ S, cap' u y) := by
      rw [sum_image (fun a _ b _ h => hvNode_inj h), sum_image (fun a _ b _ h => hgNode_inj h)]
      have hXg_rewrite : ∑ v ∈ XG, ∑ y ∈ Finset.univ \ S, cap' (gNode v) y =
          ∑ v ∈ X, if gNode v ∈ S then ∑ y ∈ Finset.univ \ S, cap' (gNode v) y else 0 := by
        dsimp only [XG]; rw [sum_filter]
      rw [hXg_rewrite, ← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      let Cv0 := Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)
      let Cv1 := Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)
      let f_k (c : Fin m) : Fin N :=
        if h : 1 ≤ sc v c then cNode c ⟨min 13 (sc v c) - 1, by omega⟩ else src
      have hfk_inj0 : Set.InjOn f_k (Cv0 : Set (Fin m)) := fun c1 h1 c2 h2 heq => by
        have h1' : 1 ≤ sc v c1 := by have := (mem_filter.mp (mem_coe.mp h1)).2.2.2; omega
        have h2' : 1 ≤ sc v c2 := by have := (mem_filter.mp (mem_coe.mp h2)).2.2.2; omega
        dsimp only [f_k] at heq; rw [dif_pos h1', dif_pos h2'] at heq
        exact (hcNode_inj _ _ _ _ heq).1
      have hfk_sub0 : Cv0.image f_k ⊆ Finset.univ \ S := fun y hy => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
        have hlt := (mem_filter.mp hc).2.2.2
        have h1 : 1 ≤ sc v c := by omega
        dsimp only [f_k]; rw [dif_pos h1]
        refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
        have := (hb_iff c ⟨min 13 (sc v c) - 1, by omega⟩).mp hmem
        simp at this; omega
      have hV0_le : Cv0.card ≤ ∑ y ∈ Cv0.image f_k, cap' (vNode v) y := by
        rw [← card_image_of_injOn hfk_inj0]
        calc (Cv0.image f_k).card = ∑ _y ∈ Cv0.image f_k, 1 := by simp
          _ ≤ ∑ y ∈ Cv0.image f_k, cap' (vNode v) y := sum_le_sum fun y hy => by
              obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
              have ⟨hnp, hnf, hlt⟩ := (mem_filter.mp hc).2
              have h1 : 1 ≤ sc v c := by omega
              dsimp only [f_k]; rw [dif_pos h1, hcap_vc, if_pos ⟨hnp, hnf, h1, by simp; omega⟩]
      by_cases hgS : gNode v ∈ S
      · rw [if_pos hgS]
        have hv_part : Cv0.card ≤ ∑ y ∈ Finset.univ \ S, cap' (vNode v) y :=
          hV0_le.trans (sum_le_sum_of_subset hfk_sub0)
        have hg_part : min 1 Cv1.card ≤ ∑ y ∈ Finset.univ \ S, cap' (gNode v) y := by
          by_cases hne1 : Cv1.Nonempty
          · obtain ⟨c, hc⟩ := hne1
            have ⟨hp, hnf, hlt⟩ := (mem_filter.mp hc).2
            have h1 : 1 ≤ sc v c := by omega
            have hmem_sdiff : f_k c ∈ Finset.univ \ S := by
              dsimp only [f_k]; rw [dif_pos h1]
              refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
              have := (hb_iff c ⟨min 13 (sc v c) - 1, by omega⟩).mp hmem
              simp at this; omega
            have hcap1 : cap' (gNode v) (f_k c) = 1 := by
              dsimp only [f_k]; rw [dif_pos h1, hcap_gc, if_pos ⟨hp, hnf, h1, by simp; omega⟩]
            have hle : 1 ≤ ∑ y ∈ Finset.univ \ S, cap' (gNode v) y := by
              rw [← hcap1]; exact single_le_sum (fun _ _ => Nat.zero_le _) hmem_sdiff
            omega
          · rw [not_nonempty_iff_eq_empty.mp hne1]; simp
        dsimp only [Cv0, Cv1] at hv_part hg_part; omega
      · rw [if_neg hgS, add_zero]
        have hg_not_img : gNode v ∉ Cv0.image f_k := fun h => by
          obtain ⟨c, hc, heq⟩ := mem_image.mp h
          have h1 : 1 ≤ sc v c := by have := (mem_filter.mp hc).2.2.2; omega
          dsimp only [f_k] at heq; rw [dif_pos h1] at heq
          have := congrArg Fin.val heq; dsimp only [gNode, cNode] at this; omega
        have hsub_ins : insert (gNode v) (Cv0.image f_k) ⊆ Finset.univ \ S :=
          insert_subset (mem_sdiff.mpr ⟨mem_univ _, hgS⟩) hfk_sub0
        have hsum_ins : 1 + Cv0.card ≤ ∑ y ∈ Finset.univ \ S, cap' (vNode v) y := by
          calc 1 + Cv0.card
              ≤ cap' (vNode v) (gNode v) + ∑ y ∈ Cv0.image f_k, cap' (vNode v) y := by
                rw [hcap_vg v]; omega
            _ = ∑ y ∈ insert (gNode v) (Cv0.image f_k), cap' (vNode v) y := (sum_insert hg_not_img).symm
            _ ≤ ∑ y ∈ Finset.univ \ S, cap' (vNode v) y := sum_le_sum_of_subset hsub_ins
        dsimp only [Cv0] at hsum_ins; omega
    have hT3 : ∑ c : Fin m, cumCap evenFree c (b c) ≤ ∑ u ∈ S_c, ∑ y ∈ Finset.univ \ S, cap' u y := by
      rw [sum_biUnion (fun c1 _ c2 _ hne => disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨k1, _, rfl⟩ := mem_image.mp h1; obtain ⟨k2, _, heq⟩ := mem_image.mp h2
        exact hne (hcNode_inj c2 k2 c1 k1 heq).1.symm)]
      refine sum_le_sum fun c _ => ?_
      rw [sum_image (fun k1 _ k2 _ h => (hcNode_inj c k1 c k2 h).2)]
      have hfilt_eq : (Finset.univ.filter fun k : Fin 13 => cNode c k ∈ S) =
          (Finset.univ.filter fun k : Fin 13 => k.1 < b c) := by
        ext k; simp only [mem_filter, mem_univ, true_and]; exact hb_iff c k
      rw [hfilt_eq, ← sum_sinkCap_eq_cumCap evenFree c (b c) (hb_le13 c)]
      refine sum_le_sum fun k _ => ?_
      calc sinkCap evenFree c k = cap' (cNode c k) sink := (hcap_csink c k).symm
        _ ≤ ∑ y ∈ Finset.univ \ S, cap' (cNode c k) y :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsinkS⟩)
    have hT_split : ∑ v ∈ Finset.univ \ X, need v + ∑ v ∈ X, need v = T := by
      dsimp only [T]; rw [← sum_union disjoint_sdiff.symm, union_comm, union_sdiff_of_subset (subset_univ X)]
    have hcut_b := hcut b hb_le13
    have hX_le : ∑ v ∈ X, (need v -
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) ≤
        ∑ v : Fin 13, (need v -
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) :=
      sum_le_sum_of_subset (subset_univ X)
    have hsub_ineq : ∑ v ∈ X, need v ≤
        ∑ v ∈ X, (need v -
          ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) +
        ∑ v ∈ X,
          ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
           min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card) := by
      rw [← sum_add_distrib]; exact sum_le_sum fun v _ => by omega
    omega
private lemma exists_static_staircase_pairgroup_of_int_frac {m : ℕ} (need : Fin 13 → ℕ)
    (forb : Fin 13 → Finset (Fin m))
    (pairG : Fin 13 → Finset (Fin m))
    (sc : Fin 13 → Fin m → ℕ)
    (evenFree : Fin m → ℕ)
    (D : ℕ) (hD : 0 < D) (X : Fin 13 → Fin m → ℕ)
    (hX_le : ∀ v c, X v c ≤ D)
    (hX_forb : ∀ v c, c ∈ forb v → X v c = 0)
    (hX_pair : ∀ v, ∑ c ∈ pairG v, X v c ≤ D)
    (hX_dem : ∀ v, D * need v ≤ ∑ c : Fin m, X v c)
    (hX_cap : ∀ c : Fin m, ∀ b : ℕ, b ≤ 13 →
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v c) ≤ b), X v c ≤ D * cumCap evenFree c b) :
    ∃ Sch : Fin 13 → Finset (Fin m),
      (∀ v : Fin 13, (Sch v).card = need v) ∧
      (∀ v : Fin 13, Disjoint (Sch v) (forb v)) ∧
      (∀ v : Fin 13, (Sch v ∩ pairG v).card ≤ 1) ∧
      (∀ c : Fin m, ∀ b : ℕ,
        ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v => sc v c ≤ b).card ≤
          cumCap evenFree c b) := by
  refine exists_static_staircase_pairgroup_schedule need forb pairG sc evenFree fun b hb => ?_
  suffices hmul : D * ∑ v : Fin 13, (need v -
      ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
       min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) ≤
      D * ∑ c : Fin m, cumCap evenFree c (b c) from Nat.le_of_mul_le_mul_left hmul hD
  rw [mul_sum, mul_sum]
  have hper_v : ∀ v : Fin 13,
      D * (need v -
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card)) ≤
      ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := fun v => by
    let G0 := Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)
    let G1 := Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)
    have hdisj : Disjoint G0 G1 := disjoint_left.mpr fun c h0 h1 => (mem_filter.mp h0).2.1 (mem_filter.mp h1).2.1
    have hsplit : ∑ c : Fin m, X v c ≤
        (∑ c ∈ G0, X v c) + (∑ c ∈ G1, X v c) + ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := by
      rw [← sum_union hdisj, ← sum_filter,
          ← sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m => min 13 (sc v c) ≤ b c) (fun c => X v c),
          add_comm]
      refine Nat.add_le_add_right ?_ _
      calc ∑ c ∈ Finset.univ.filter (fun c : Fin m => ¬ min 13 (sc v c) ≤ b c), X v c
          = ∑ c ∈ G0 ∪ G1, X v c := by
            symm; refine sum_subset ?_ ?_
            · intro c hc
              rcases mem_union.mp hc with h0 | h1
              · exact mem_filter.mpr ⟨mem_univ _, Nat.not_le.mpr (mem_filter.mp h0).2.2.2⟩
              · exact mem_filter.mpr ⟨mem_univ _, Nat.not_le.mpr (mem_filter.mp h1).2.2.2⟩
            · intro c hc hng
              have hlt : b c < min 13 (sc v c) := Nat.lt_of_not_ge (mem_filter.mp hc).2
              by_contra hne
              have hcf : c ∉ forb v := fun h => hne (hX_forb v c h)
              by_cases hp : c ∈ pairG v
              · exact hng (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hp, hcf, hlt⟩))
              · exact hng (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp, hcf, hlt⟩))
        _ ≤ ∑ c ∈ G0 ∪ G1, X v c := le_rfl
    have hG0_le : ∑ c ∈ G0, X v c ≤ D * G0.card := by
      calc ∑ c ∈ G0, X v c ≤ ∑ _c ∈ G0, D := sum_le_sum fun c _ => hX_le v c
        _ = D * G0.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hG1_le : ∑ c ∈ G1, X v c ≤ D * min 1 G1.card := by
      by_cases hne : G1.Nonempty
      · have hpos : 1 ≤ G1.card := card_pos.mpr hne
        have hmin1 : min 1 G1.card = 1 := min_eq_left hpos
        rw [hmin1, mul_one]
        have hsub : G1 ⊆ pairG v := fun c hc => (mem_filter.mp hc).2.1
        exact (sum_le_sum_of_subset hsub).trans (hX_pair v)
      · rw [not_nonempty_iff_eq_empty.mp hne]; simp
    have hdem := hX_dem v
    rw [Nat.mul_sub_left_distrib, mul_add]
    dsimp only [G0, G1] at hG0_le hG1_le hsplit
    omega
  calc ∑ v : Fin 13, D * (need v -
        ((Finset.univ.filter fun c : Fin m => c ∉ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card +
         min 1 (Finset.univ.filter fun c : Fin m => c ∈ pairG v ∧ c ∉ forb v ∧ b c < min 13 (sc v c)).card))
      ≤ ∑ v : Fin 13, ∑ c : Fin m, (if min 13 (sc v c) ≤ b c then X v c else 0) := sum_le_sum fun v _ => hper_v v
    _ = ∑ c : Fin m, ∑ v : Fin 13, (if min 13 (sc v c) ≤ b c then X v c else 0) := Finset.sum_comm
    _ ≤ ∑ c : Fin m, D * cumCap evenFree c (b c) := sum_le_sum fun c _ => by
        rw [← sum_filter]; exact hX_cap c (b c) (hb c)
set_option maxHeartbeats 800000 in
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
set_option maxHeartbeats 800000 in
private lemma k3_out_lb_gen (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin k) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let cls := L3.attach.filter fun X => c3 X = c
    let sz := cls.card
    let wc := (colorSupp c3 c).card
    let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
    3 * sz ≤ wc ∧ wc ≤ 3 * sz + 2 ∧
    (sz - (wc - 3 * sz)) * (1 + (wc - 3 * sz)) ≤ (Out ∩ colorSupp c3 c).card := by
  intro L3 cls sz wc Out
  have hsum_c : wc = ∑ X ∈ cls, X.1.card := colorSupp_card_eq_sum c3 hc3 c
  have hcard_34 : ∀ X : ↑L3, X.1.card = 3 + (if X.1 = b₁ then 1 else 0) + (if X.1 = b₂ then 1 else 0) := by
    intro X
    have hXL := (mem_filter.mp X.2).1; have hX3 := (mem_filter.mp X.2).2
    by_cases h1 : X.1 = b₁
    · rw [h1, hb1c, if_pos rfl, if_neg hb12]
    · by_cases h2 : X.1 = b₂
      · rw [h2, hb2c, if_neg hb12.symm, if_pos rfl]
      · have := hb3 X.1 hXL h1 h2; rw [if_neg h1, if_neg h2]; omega
  let cls4 := cls.filter fun X => X.1 = b₁ ∨ X.1 = b₂
  let cls3 := cls.filter fun X => X.1 ≠ b₁ ∧ X.1 ≠ b₂
  have hdisj_34 : Disjoint cls3 cls4 := disjoint_left.mpr fun X h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; tauto
  have hunion_34 : cls3 ∪ cls4 = cls := by
    ext X; simp only [cls3, cls4, mem_union, mem_filter]; tauto
  have hsz_sum : cls3.card + cls4.card = sz := by
    rw [← card_union_of_disjoint hdisj_34, hunion_34]
  have hwc_eq : wc = 3 * sz + cls4.card := by
    rw [hsum_c, ← hunion_34, sum_union hdisj_34]
    have hs3 : ∑ X ∈ cls3, X.1.card = 3 * cls3.card := by
      calc ∑ X ∈ cls3, X.1.card = ∑ _X ∈ cls3, 3 := sum_congr rfl fun X hX => by
            have h := hcard_34 X; have hne := (mem_filter.mp hX).2
            rw [if_neg hne.1, if_neg hne.2] at h; omega
        _ = 3 * cls3.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ X ∈ cls4, X.1.card = 4 * cls4.card := by
      calc ∑ X ∈ cls4, X.1.card = ∑ _X ∈ cls4, 4 := sum_congr rfl fun X hX => by
            have h := hcard_34 X
            rcases (mem_filter.mp hX).2 with h1 | h2
            · rw [if_pos h1, if_neg (h1 ▸ hb12)] at h; omega
            · rw [if_neg (h2 ▸ hb12.symm), if_pos h2] at h; omega
        _ = 4 * cls4.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hcls4_le2 : cls4.card ≤ 2 := by
    have hinj : Set.InjOn (fun X : ↑L3 => X.1) (cls4 : Set ↑L3) := fun _ _ _ _ h => Subtype.ext h
    have himg : cls4.image (fun X : ↑L3 => X.1) ⊆ {b₁, b₂} := by
      intro b hb; obtain ⟨X, hX, rfl⟩ := mem_image.mp hb
      rcases (mem_filter.mp hX).2 with h1 | h2
      · exact mem_insert.mpr (Or.inl h1)
      · exact mem_insert_of_mem (mem_singleton.mpr h2)
    have hc1 := card_image_of_injOn hinj
    have hc2 := (card_le_card himg).trans (card_pair hb12).le
    omega
  refine ⟨by omega, by omega, ?_⟩
  have hn4_eq : wc - 3 * sz = cls4.card := by omega
  have hrew : sz - (wc - 3 * sz) = cls3.card := by omega
  rw [hrew, hn4_eq]
  have hsub_bi : cls3.biUnion (fun X => Out ∩ X.1) ⊆ Out ∩ colorSupp c3 c := by
    intro v hv
    obtain ⟨X, hX, hvX⟩ := mem_biUnion.mp hv
    have hXcls := (mem_filter.mp hX).1
    exact mem_inter.mpr ⟨(mem_inter.mp hvX).1,
      mem_colorSupp.mpr ⟨X, (mem_filter.mp hXcls).2, (mem_inter.mp hvX).2⟩⟩
  have hpdisj : Set.PairwiseDisjoint (cls3 : Set ↑L3) (fun X => Out ∩ X.1) := by
    intro X hX Y hY hXY
    have hXc := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hX)).1).2
    have hYc := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hY)).1).2
    refine disjoint_left.mpr fun v hvX hvY => ?_
    exact hc3 X Y hXY ⟨v, mem_inter.mpr ⟨(mem_inter.mp hvX).2, (mem_inter.mp hvY).2⟩⟩ (hXc.trans hYc.symm)
  have hcard_bi : (cls3.biUnion (fun X => Out ∩ X.1)).card = ∑ X ∈ cls3, (Out ∩ X.1).card :=
    card_biUnion hpdisj
  have hper_X : ∀ X ∈ cls3, 1 + cls4.card ≤ (Out ∩ X.1).card := by
    intro X hX
    have hXcls := (mem_filter.mp hX).1
    have hXc : c3 X = c := (mem_filter.mp hXcls).2
    have hne1 : X.1 ≠ b₁ := (mem_filter.mp hX).2.1
    have hne2 : X.1 ≠ b₂ := (mem_filter.mp hX).2.2
    have hX3 : X.1.card = 3 := by
      have h := hcard_34 X; rw [if_neg hne1, if_neg hne2] at h; omega
    have hpart : (Out ∩ X.1).card + ((b₁ ∪ b₂) ∩ X.1).card = 3 := by
      have hd : Disjoint (Out ∩ X.1) ((b₁ ∪ b₂) ∩ X.1) := disjoint_left.mpr fun v h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).1).2 (mem_inter.mp h2).1
      have hun_eq : (Out ∩ X.1) ∪ ((b₁ ∪ b₂) ∩ X.1) = X.1 := by
        ext v; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hun_eq, hX3]
    have hb1_in : ∀ Y ∈ cls4, Y.1 = b₁ → Disjoint X.1 b₁ := fun Y hY hYb =>
      disjoint_left.mpr fun v hvX hv1 =>
        hc3 X Y (fun heq => hne1 (heq ▸ hYb)) ⟨v, mem_inter.mpr ⟨hvX, hYb ▸ hv1⟩⟩
          (hXc.trans (mem_filter.mp (mem_filter.mp hY).1).2.symm)
    have hb2_in : ∀ Y ∈ cls4, Y.1 = b₂ → Disjoint X.1 b₂ := fun Y hY hYb =>
      disjoint_left.mpr fun v hvX hv2 =>
        hc3 X Y (fun heq => hne2 (heq ▸ hYb)) ⟨v, mem_inter.mpr ⟨hvX, hYb ▸ hv2⟩⟩
          (hXc.trans (mem_filter.mp (mem_filter.mp hY).1).2.symm)
    have hle1 : (X.1 ∩ b₁).card ≤ if (∃ Y ∈ cls4, Y.1 = b₁) then 0 else 1 := by
      split_ifs with hex
      · obtain ⟨Y, hY, hYb⟩ := hex
        rw [Finset.disjoint_iff_inter_eq_empty.mp (hb1_in Y hY hYb)]; simp
      · exact hlin X.1 (mem_filter.mp X.2).1 b₁ hb1L hne1
    have hle2 : (X.1 ∩ b₂).card ≤ if (∃ Y ∈ cls4, Y.1 = b₂) then 0 else 1 := by
      split_ifs with hex
      · obtain ⟨Y, hY, hYb⟩ := hex
        rw [Finset.disjoint_iff_inter_eq_empty.mp (hb2_in Y hY hYb)]; simp
      · exact hlin X.1 (mem_filter.mp X.2).1 b₂ hb2L hne2
    have hcnt4 : cls4.card = (if (∃ Y ∈ cls4, Y.1 = b₁) then 1 else 0) +
        (if (∃ Y ∈ cls4, Y.1 = b₂) then 1 else 0) := by
      let f1 := cls4.filter fun Y => Y.1 = b₁
      let f2 := cls4.filter fun Y => Y.1 = b₂
      have hd : Disjoint f1 f2 := disjoint_left.mpr fun Y h1 h2 =>
        hb12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hu : f1 ∪ f2 = cls4 := by
        ext Y; simp only [f1, f2, mem_union, mem_filter]
        exact ⟨fun h => by rcases h with ⟨hY, _⟩ | ⟨hY, _⟩ <;> exact hY,
               fun hY => by rcases (mem_filter.mp hY).2 with h1 | h2; exact Or.inl ⟨hY, h1⟩; exact Or.inr ⟨hY, h2⟩⟩
      have hf1 : f1.card = if (∃ Y ∈ cls4, Y.1 = b₁) then 1 else 0 := by
        split_ifs with hex
        · obtain ⟨Y, hY, hYb⟩ := hex
          have heq : f1 = {Y} := by
            ext Z; simp only [f1, mem_filter, mem_singleton]
            exact ⟨fun ⟨_, hZb⟩ => Subtype.ext (hZb.trans hYb.symm), fun h => h ▸ ⟨hY, hYb⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro Z hZ; exact hex ⟨Z, (mem_filter.mp hZ).1, (mem_filter.mp hZ).2⟩
      have hf2 : f2.card = if (∃ Y ∈ cls4, Y.1 = b₂) then 1 else 0 := by
        split_ifs with hex
        · obtain ⟨Y, hY, hYb⟩ := hex
          have heq : f2 = {Y} := by
            ext Z; simp only [f2, mem_filter, mem_singleton]
            exact ⟨fun ⟨_, hZb⟩ => Subtype.ext (hZb.trans hYb.symm), fun h => h ▸ ⟨hY, hYb⟩⟩
          rw [heq, card_singleton]
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro Z hZ; exact hex ⟨Z, (mem_filter.mp hZ).1, (mem_filter.mp hZ).2⟩
      have hcf : cls4.card = f1.card + f2.card := by rw [← hu, card_union_of_disjoint hd]
      rw [hcf, hf1, hf2]
    have hub : ((b₁ ∪ b₂) ∩ X.1).card ≤ (X.1 ∩ b₁).card + (X.1 ∩ b₂).card := by
      have hsub : (b₁ ∪ b₂) ∩ X.1 ⊆ (X.1 ∩ b₁) ∪ (X.1 ∩ b₂) := fun v hv => by
        rcases mem_union.mp (mem_inter.mp hv).1 with h1 | h2
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, h1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, h2⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    split_ifs at hle1 hle2 hcnt4 <;> omega
  calc cls3.card * (1 + cls4.card)
      = ∑ _X ∈ cls3, (1 + cls4.card) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ X ∈ cls3, (Out ∩ X.1).card := sum_le_sum hper_X
    _ = (cls3.biUnion (fun X => Out ∩ X.1)).card := hcard_bi.symm
    _ ≤ (Out ∩ colorSupp c3 c).card := card_le_card hsub_bi
set_option maxHeartbeats 800000 in
private lemma d2_add_2d3_add_d4_eq12 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
    2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
    ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpart : ∑ b ∈ Bv, (b.card - 1) = 12 := by
    have hbi : Bv.biUnion (fun b => b.erase v) = Finset.univ.erase v := by
      ext u; simp only [Bv, mem_biUnion, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨b, _, huv, _⟩; exact huv
      · intro huv
        obtain ⟨b, hbL, hvb, hub⟩ := hcov v u huv.symm
        exact ⟨b, ⟨hbL, hvb⟩, huv, hub⟩
    have hdj : Set.PairwiseDisjoint (Bv : Set Block13) (fun b => b.erase v) := by
      intro a ha b hb hab
      refine disjoint_left.mpr fun u hua hub => ?_
      have hu_ne : u ≠ v := (mem_erase.mp hua).1
      have hsub : ({v, u} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (Finset.mem_coe.mp ha)).2,
          (mem_filter.mp (Finset.mem_coe.mp hb)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hua).2, (mem_erase.mp hub).2⟩))
      have h2 := (card_pair hu_ne.symm).symm ▸ card_le_card hsub
      have h1 := hlin a (mem_filter.mp (Finset.mem_coe.mp ha)).1
        b (mem_filter.mp (Finset.mem_coe.mp hb)).1 hab
      omega
    have hc := congrArg Finset.card hbi
    rw [card_biUnion hdj, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    change ∑ u ∈ Bv, (u.erase v).card = 12 at hc
    rw [← hc]
    exact sum_congr rfl fun b hb => (card_erase_of_mem (mem_filter.mp hb).2).symm
  have hpt : ∀ b ∈ Bv, b.card - 1 =
      (if b.card = 2 then 1 else 0) + (if 3 ≤ b.card then 2 else 0) + (if b.card = 4 then 1 else 0) := by
    intro b hb
    have h1 := hsize b (mem_filter.mp hb).1
    have h2 := hb4 b (mem_filter.mp hb).1
    split_ifs <;> omega
  have hsum := hpart
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib] at hsum
  have hs2 : ∑ b ∈ Bv, (if b.card = 2 then 1 else 0) = (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1
    ext b; simp only [Bv, mem_filter]; tauto
  have hs3 : ∑ b ∈ Bv, (if 3 ≤ b.card then 2 else 0) =
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 2
    ext b; simp only [Bv, mem_filter]; tauto
  have hs4 : ∑ b ∈ Bv, (if b.card = 4 then 1 else 0) =
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1
    ext b; simp only [Bv, mem_filter]; tauto
  omega
set_option maxHeartbeats 1200000 in
private lemma close_k7_max4_P33 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c_last : Fin 7) (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_last) (hc1l : c1 ≠ c_last)
    (hw0 : (colorSupp c3 c0).card = 13)
    (hw1 : (colorSupp c3 c1).card = 13)
    (cAct : Fin 4 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c1 ∧ cAct i ≠ c_last)
    (hAct_w3 : ∀ i : Fin 4, (colorSupp c3 (cAct i)).card = 3)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) : ℕ := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hS0_univ : colorSupp c3 c0 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hw0, card_univ, Fintype.card_fin])
  have hS1_univ : colorSupp c3 c1 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hw1, card_univ, Fintype.card_fin])
  let Slast := colorSupp c3 c_last
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  have hOut_le6 : Out.card ≤ 6 := by
    have h12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    have hu : (b₁ ∪ b₂).card ≥ 7 := by
      have := card_union_add_card_inter b₁ b₂; omega
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  have hd3_ge2 : ∀ v : Fin 13, 2 ≤ d3 v := fun v => by
    obtain ⟨A0, hA0c, hv0⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
    obtain ⟨A1, hA1c, hv1⟩ := mem_colorSupp.mp (hS1_univ ▸ mem_univ v)
    have hne : A0.1 ≠ A1.1 := fun h => hc01 (hA0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA1c))
    have hsub : ({A0.1, A1.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨A0.2, hv0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨A1.2, hv1⟩))
    exact (card_pair hne).symm ▸ card_le_card hsub
  have hd2_le8 : ∀ v : Fin 13, d2 v ≤ 8 := fun v => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hge := hd3_ge2 v; dsimp only [d2, d3, d4, L3] at hge ⊢; omega
  have hd3_sl_ge3 : ∀ v ∈ Slast, 3 ≤ d3 v := fun v hv => by
    obtain ⟨A0, hA0c, hv0⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
    obtain ⟨A1, hA1c, hv1⟩ := mem_colorSupp.mp (hS1_univ ▸ mem_univ v)
    obtain ⟨Al, hAlc, hvl⟩ := mem_colorSupp.mp hv
    have h01 : A0.1 ≠ A1.1 := fun h => hc01 (hA0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA1c))
    have h0l : A0.1 ≠ Al.1 := fun h => hc0l (hA0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hAlc))
    have h1l : A1.1 ≠ Al.1 := fun h => hc1l (hA1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hAlc))
    have hsub : ({A0.1, A1.1, Al.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨A0.2, hv0⟩)
        (insert_subset (mem_filter.mpr ⟨A1.2, hv1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Al.2, hvl⟩)))
    have hc3s : ({A0.1, A1.1, Al.1} : Finset Block13).card = 3 := by
      rw [card_insert_of_notMem (by simp [h01, h0l]), card_pair h1l]
    exact hc3s ▸ card_le_card hsub
  let need (v : Fin 13) : ℕ := if v ∈ Slast then d2 v - 5 else d2 v - 6
  let forb (v : Fin 13) : Finset (Fin 4) := Finset.univ.filter fun i => v ∈ colorSupp c3 (cAct i)
  have hnd_zero_of_forb : ∀ v i, i ∈ forb v → need v = 0 := by
    intro v i hi
    have hvi : v ∈ colorSupp c3 (cAct i) := (mem_filter.mp hi).2
    obtain ⟨A0, hA0c, hv0⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
    obtain ⟨A1, hA1c, hv1⟩ := mem_colorSupp.mp (hS1_univ ▸ mem_univ v)
    obtain ⟨Ai, hAic, hvi'⟩ := mem_colorSupp.mp hvi
    have h01 : A0.1 ≠ A1.1 := fun h => hc01 (hA0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA1c))
    have h0i : A0.1 ≠ Ai.1 := fun h => (hcAct_ne i).1 (hAic.symm.trans ((congrArg c3 (Subtype.ext h.symm)).trans hA0c))
    have h1i : A1.1 ≠ Ai.1 := fun h => (hcAct_ne i).2.1 (hAic.symm.trans ((congrArg c3 (Subtype.ext h.symm)).trans hA1c))
    have heq12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; split_ifs with hsl
    · obtain ⟨Al, hAlc, hvl⟩ := mem_colorSupp.mp hsl
      have h0l : A0.1 ≠ Al.1 := fun h => hc0l (hA0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hAlc))
      have h1l : A1.1 ≠ Al.1 := fun h => hc1l (hA1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hAlc))
      have hil : Ai.1 ≠ Al.1 := fun h => (hcAct_ne i).2.2 (hAic.symm.trans ((congrArg c3 (Subtype.ext h)).trans hAlc))
      have hsub : ({A0.1, A1.1, Ai.1, Al.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨A0.2, hv0⟩)
          (insert_subset (mem_filter.mpr ⟨A1.2, hv1⟩)
            (insert_subset (mem_filter.mpr ⟨Ai.2, hvi'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Al.2, hvl⟩))))
      have hc4 : ({A0.1, A1.1, Ai.1, Al.1} : Finset Block13).card = 4 := by
        rw [card_insert_of_notMem (by simp [h01, h0i, h0l]),
            card_insert_of_notMem (by simp [h1i, h1l]), card_pair hil]
      have h4 : 4 ≤ d3 v := hc4 ▸ card_le_card hsub
      dsimp only [d2, d3, L3] at h4 ⊢; omega
    · have hsub : ({A0.1, A1.1, Ai.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨A0.2, hv0⟩)
          (insert_subset (mem_filter.mpr ⟨A1.2, hv1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Ai.2, hvi'⟩)))
      have hc3s : ({A0.1, A1.1, Ai.1} : Finset Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [h01, h0i]), card_pair h1i]
      have h3 : 3 ≤ d3 v := hc3s ▸ card_le_card hsub
      dsimp only [d2, d3, L3] at h3 ⊢; omega
  have hnd_le2 : ∀ v : Fin 13, need v ≤ 2 := fun v => by
    dsimp only [need]; split_ifs with hsl
    · have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
      have hge := hd3_sl_ge3 v hsl; dsimp only [d2, d3, L3] at hge ⊢; omega
    · have := hd2_le8 v; omega
  have hnd_out : ∀ v : Fin 13, need v = 2 → v ∈ Out := fun v h2 => by
    have heq := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hge2 := hd3_ge2 v
    have hd4_0 : d4 v = 0 := by
      dsimp only [need] at h2; split_ifs at h2 with hsl
      · have hge3 := hd3_sl_ge3 v hsl; dsimp only [d2, d3, d4, L3] at hge3 h2 ⊢; omega
      · dsimp only [d2, d3, d4, L3] at hge2 h2 ⊢; omega
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    rcases mem_union.mp hu with h1 | h2'
    · have hpos : 0 < d4 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
      omega
    · have hpos : 0 < d4 v := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2'⟩⟩
      omega
  have hnd_sl_out : ∀ v ∈ Slast, 1 ≤ need v → v ∈ Out := fun v hsl h1 => by
    have heq := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hge3 := hd3_sl_ge3 v hsl
    dsimp only [need] at h1; rw [if_pos hsl] at h1
    have hd4_0 : d4 v = 0 := by dsimp only [d2, d3, d4, L3] at hge3 h1 ⊢; omega
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    rcases mem_union.mp hu with h1' | h2'
    · have hpos : 0 < d4 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1'⟩⟩
      omega
    · have hpos : 0 < d4 v := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2'⟩⟩
      omega
  have hsum_need_le16 : ∑ v : Fin 13, need v ≤ 16 := by
    have hpt : ∀ v : Fin 13, need v ≤ (if v ∈ Out then 1 else 0) + (if v ∉ Slast then 1 else 0) := fun v => by
      by_cases h2 : need v = 2
      · have hvO := hnd_out v h2
        have hvnsl : v ∉ Slast := fun hsl => by
          have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
          have hge3 := hd3_sl_ge3 v hsl
          dsimp only [need] at h2; rw [if_pos hsl] at h2
          dsimp only [d2, d3, L3] at hge3 h2; omega
        rw [if_pos hvO, if_pos hvnsl]; omega
      · by_cases h1 : 1 ≤ need v
        · by_cases hsl : v ∈ Slast
          · have hvO := hnd_sl_out v hsl h1
            rw [if_pos hvO]; have := hnd_le2 v; omega
          · rw [if_pos hsl]; have := hnd_le2 v; omega
        · omega
    calc ∑ v : Fin 13, need v
        ≤ ∑ v : Fin 13, ((if v ∈ Out then 1 else 0) + (if v ∉ Slast then 1 else 0)) := sum_le_sum fun v _ => hpt v
      _ = Out.card + (Finset.univ \ Slast).card := by
          rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
          congr 1; · congr 1; ext v; simp
          · congr 1; ext v; simp
      _ ≤ 16 := by
          have hsc : (Finset.univ \ Slast).card = 10 := by
            rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
            change 13 - (colorSupp c3 c_last).card = 10; omega
          omega
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last := (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  let avail (v : Fin 13) (i : Fin 4) : ℕ :=
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 (cAct i))).card
  have hav_lb : ∀ v i, 1 ≤ need v → i ∉ forb v →
      (if v ∈ Slast then 4 else if need v = 2 then 5 else 4) ≤ avail v i := by
    intro v i hnd hnf
    have hvnot : v ∉ colorSupp c3 (cAct i) := fun h => hnf (mem_filter.mpr ⟨mem_univ _, h⟩)
    split_ifs with hsl h2
    · have hBl_hit : (Bl.1 ∩ colorSupp c3 (cAct i)).Nonempty := by
        have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
          ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
          have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
        obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att
          (cAct i) (hcAct_ne i).2.2
        obtain ⟨u, hu⟩ := hne
        exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
      have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot {Bl.1}
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩))
        (fun C hC => (mem_singleton.mp hC) ▸ hBl_hit)
      rw [card_singleton, hAct_w3 i] at hlb
      dsimp only [need] at hnd; rw [if_pos hsl] at hnd
      change d2 v + 1 ≤ avail v i + 3 at hlb; omega
    · have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
      rw [card_empty, hAct_w3 i] at hlb
      dsimp only [need] at h2; rw [if_neg hsl] at h2
      change d2 v + 0 ≤ avail v i + 3 at hlb; omega
    · have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
      rw [card_empty, hAct_w3 i] at hlb
      dsimp only [need] at hnd; rw [if_neg hsl] at hnd
      change d2 v + 0 ≤ avail v i + 3 at hlb; omega
  let sc (v : Fin 13) (_ : Fin 4) : ℕ := 4
  let evenFree : Fin 4 → ℕ := fun _ => 9
  have hX := exists_static_staircase_pairgroup_of_int_frac need forb (fun _ => ∅) sc evenFree 4 (by omega)
    (fun v _ => need v)
    (fun v _ => by have := hnd_le2 v; omega)
    (fun v i hi => hnd_zero_of_forb v i hi)
    (fun _ => by simp)
    (fun v => by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul])
    (fun i b hb => by
      dsimp only [sc, evenFree, cumCap]
      by_cases hb4' : b < 4
      · have hE : (Finset.univ.filter fun v : Fin 13 => min 13 4 ≤ b) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro v hv; have := (mem_filter.mp hv).2; omega
        rw [hE, sum_empty]; exact Nat.zero_le _
      · have hle : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 4 ≤ b), need v ≤ 16 :=
          (sum_le_sum_of_subset (subset_univ _)).trans hsum_need_le16
        omega)
  obtain ⟨Sch, hSch_card, hSch_disj, _, hSch_cap⟩ := hX
  let A (i : Fin 4) : Block13 := Finset.univ.filter fun v => i ∈ Sch v
  have hprec := build_precover_dynamic_future_even L (colorSupp c3) cAct hcAct_inj need A
    (fun i => disjoint_left.mpr fun v hvA hvS =>
      disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩))
    (fun v => by
      have : (Finset.univ.filter fun i : Fin 4 => v ∈ A i) = Sch v := by ext i; simp [A]
      rw [this, hSch_card v])
    (fun i => by
      have hU : (Finset.univ \ colorSupp c3 (cAct i)).card = 10 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hAct_w3 i]
      refine exists_staircase_enum_even (A i) (Finset.univ \ colorSupp c3 (cAct i))
        (fun v => avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1))
        (fun v hvA => mem_sdiff.mpr ⟨mem_univ _, fun hvS =>
          disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩)⟩)
        (by rw [hU])
        (fun b hb => by
          have hsub : (A i).filter (fun v => avail v i -
              min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b) ⊆
              (A i).filter (fun v => sc v i ≤ b) := by
            intro v hv
            have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
            have hiSch : i ∈ Sch v := (mem_filter.mp hvA).2
            have hnd_pos : 1 ≤ need v := by rw [← hSch_card v]; exact card_pos.mpr ⟨i, hiSch⟩
            have hnf : i ∉ forb v := disjoint_left.mp (hSch_disj v) hiSch
            have hav := hav_lb v i hnd_pos hnf
            have hnd2 := hnd_le2 v
            refine mem_filter.mpr ⟨hvA, ?_⟩
            have hmin_le : min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ need v - 1 :=
              min_le_right _ _
            have hsc_le : 4 ≤ avail v i - (need v - 1) := by
              by_cases hsl : v ∈ Slast
              · have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
                have hge3 := hd3_sl_ge3 v hsl
                rw [if_pos hsl] at hav
                have hnd1 : need v ≤ 1 := by dsimp only [need]; rw [if_pos hsl]; dsimp only [d2, d3, L3] at hge3 ⊢; omega
                omega
              · rw [if_neg hsl] at hav
                split_ifs at hav with h2 <;> omega
            have hsub_le : avail v i - (need v - 1) ≤ avail v i -
                min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) :=
              Nat.sub_le_sub_left hmin_le (avail v i)
            exact hsc_le.trans (hsub_le.trans hle)
          have h1 := (card_le_card hsub).trans (hSch_cap i b)
          dsimp only [evenFree, cumCap] at h1
          have hblt : b < 9 := by rw [hU] at hb; omega
          rw [if_neg (by omega)] at h1; exact h1.trans (Nat.le_of_eq (Nat.add_zero b)))
        |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
          have h1 := hfsc j
          have hU_ev : (Finset.univ \ colorSupp c3 (cAct i)).card % 2 = 0 := by rw [hU]
          rw [if_pos hU_ev]
          have hle_fut : min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
              (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) ≤
              min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card (need (f j) - 1) :=
            min_le_min_left _ (Nat.sub_le _ _)
          have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct i))).card =
              avail (f j) i := by
            dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
          rw [hav_eq]
          have hsub_le : min (j.1 + 1) ((Finset.univ \ colorSupp c3 (cAct i)).card - 1) ≤
              avail (f j) i - min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
                (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) :=
            h1.trans (Nat.sub_le_sub_left hle_fut (avail (f j) i))
          have hpos : 0 < min (j.1 + 1) ((Finset.univ \ colorSupp c3 (cAct i)).card - 1) := by rw [hU]; omega
          exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _ hpos hsub_le⟩)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_empty, hN0_cov⟩ := hprec
  have hN0_last : N0 c_last = ∅ := hN0_empty c_last fun i => (hcAct_ne i).2.2
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx => mem_colorSupp.mpr ⟨A, rfl, hx⟩)
  have hrem_le : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v := fun v => by
    have hc := hN0_cov v
    have hpart : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card = d2 v := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last (0 : Fin 13) N0
    hN0_sub hN0_match hN0_disjB hN0_last
    (fun v => by
      have h1 := hrem_le v
      dsimp only [need] at h1; split_ifs at h1 <;> omega)
    (fun A hAc v hv _ => by
      have h1 := hrem_le v
      have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
      dsimp only [need] at h1; rw [if_pos hsl] at h1; omega)
set_option maxHeartbeats 1200000 in
private lemma close_k7_max4_P34 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c_last : Fin 7) (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_last) (hc1l : c1 ≠ c_last)
    (hw0 : (colorSupp c3 c0).card = 13)
    (hw1 : (colorSupp c3 c1).card = 12)
    (cAct : Fin 4 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c1 ∧ cAct i ≠ c_last)
    (hAct_w0 : (colorSupp c3 (cAct 0)).card = 4)
    (hAct_w3 : ∀ i : Fin 4, i ≠ 0 → (colorSupp c3 (cAct i)).card = 3)
    (hAct_sz0 : (Finset.univ.filter fun X => c3 X = cAct 0).card = 1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) : ℕ := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hS0_univ : colorSupp c3 c0 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hw0, card_univ, Fintype.card_fin])
  have hU1_card : (Finset.univ \ colorSupp c3 c1).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw1]
  obtain ⟨q, hq_eq⟩ := card_eq_one.mp hU1_card
  have hq_not1 : q ∉ colorSupp c3 c1 := (mem_sdiff.mp (hq_eq ▸ mem_singleton_self q)).2
  have hne_q_in1 : ∀ v : Fin 13, v ≠ q → v ∈ colorSupp c3 c1 := fun v hvq => by
    by_contra hnot
    have hm : v ∈ Finset.univ \ colorSupp c3 c1 := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    rw [hq_eq, mem_singleton] at hm; exact hvq hm
  let Slast := colorSupp c3 c_last
  let S4 := colorSupp c3 (cAct 0)
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  have hOut_le6 : Out.card ≤ 6 := by
    have h12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    have hu : (b₁ ∪ b₂).card ≥ 7 := by have := card_union_add_card_inter b₁ b₂; omega
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨B4, hB4_eq⟩ := card_eq_one.mp hAct_sz0
  have hB4_c : c3 B4 = cAct 0 :=
    (mem_filter.mp (show B4 ∈ Finset.univ.filter (fun X => c3 X = cAct 0) by rw [hB4_eq]; simp)).2
  have hS4_eq : S4 = B4.1 := by
    ext v; simp only [S4, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct 0) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hB4_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨B4, hB4_c, hv⟩
  have hB4_4 : B4.1.card = 4 := by rw [← hS4_eq]; exact hAct_w0
  have hB4_sub_b12 : S4 ⊆ b₁ ∪ b₂ := by
    rw [hS4_eq]
    by_cases h1 : B4.1 = b₁; exact h1 ▸ subset_union_left
    by_cases h2 : B4.1 = b₂; exact h2 ▸ subset_union_right
    have := hb3 B4.1 (mem_filter.mp B4.2).1 h1 h2; omega
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last :=
    (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  have hBl_3 : Bl.1.card = 3 := by rw [← hSlast_eq]; exact hBl_w3
  have hBl_out_ge1 : 1 ≤ (Out ∩ Slast).card := by
    have hne1 : Bl.1 ≠ b₁ := fun h => by rw [h, hb1c] at hBl_3; omega
    have hne2 : Bl.1 ≠ b₂ := fun h => by rw [h, hb2c] at hBl_3; omega
    have h1 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₁ hb1L hne1
    have h2 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₂ hb2L hne2
    have hpart : (Out ∩ Bl.1).card + ((b₁ ∪ b₂) ∩ Bl.1).card = 3 := by
      have hd : Disjoint (Out ∩ Bl.1) ((b₁ ∪ b₂) ∩ Bl.1) := disjoint_left.mpr fun v a b =>
        (mem_sdiff.mp (mem_inter.mp a).1).2 (mem_inter.mp b).1
      have hu : (Out ∩ Bl.1) ∪ ((b₁ ∪ b₂) ∩ Bl.1) = Bl.1 := by
        ext v; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      rw [← card_union_of_disjoint hd, hu, hBl_3]
    have hub : ((b₁ ∪ b₂) ∩ Bl.1).card ≤ (Bl.1 ∩ b₁).card + (Bl.1 ∩ b₂).card := by
      have hsub : (b₁ ∪ b₂) ∩ Bl.1 ⊆ (Bl.1 ∩ b₁) ∪ (Bl.1 ∩ b₂) := fun v hv => by
        rcases mem_union.mp (mem_inter.mp hv).1 with a | b
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, a⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, b⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    rw [hSlast_eq]; omega
  have hd3_ge_cols : ∀ (v : Fin 13) (C : Finset (Fin 7)),
      (∀ c ∈ C, v ∈ colorSupp c3 c) → C.card ≤ d3 v := by
    intro v C hC
    let pick (c : Fin 7) : Block13 := if h : c ∈ C then (mem_colorSupp.mp (hC c h)).choose.1 else ∅
    have hmaps : ∀ c ∈ C, pick c ∈ L3.filter fun b => v ∈ b := fun c hc => by
      simp only [pick, dif_pos hc]
      exact mem_filter.mpr ⟨(mem_colorSupp.mp (hC c hc)).choose.2, (mem_colorSupp.mp (hC c hc)).choose_spec.2⟩
    have hinj : Set.InjOn pick (C : Set (Fin 7)) := fun c1 h1 c2 h2 heq => by
      have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
      dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      have hA1 := (mem_colorSupp.mp (hC c1 h1')).choose_spec.1
      have hA2 := (mem_colorSupp.mp (hC c2 h2')).choose_spec.1
      exact hA1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hA2)
    exact card_le_card_of_injOn pick hmaps hinj
  let need (v : Fin 13) : ℕ :=
    if v = q then (if q ∈ Slast then d2 q - 6 else d2 q - 7)
    else if v ∈ Slast then d2 v - 5 else d2 v - 6
  let forb (v : Fin 13) : Finset (Fin 4) := Finset.univ.filter fun i => v ∈ colorSupp c3 (cAct i)
  have hv_ne_d3_ge2 : ∀ v : Fin 13, v ≠ q → 2 ≤ d3 v := fun v hvq => by
    have h2 := hd3_ge_cols v {c0, c1} (fun c hc => by
      rcases mem_insert.mp hc with rfl | h
      · exact hS0_univ ▸ mem_univ v
      · exact (mem_singleton.mp h) ▸ hne_q_in1 v hvq)
    rw [card_pair hc01] at h2; exact h2
  have hv_ne_forb_nd0 : ∀ v : Fin 13, v ≠ q → ∀ i : Fin 4, i ∈ forb v → need v = 0 := by
    intro v hvq i hi
    have hvi : v ∈ colorSupp c3 (cAct i) := (mem_filter.mp hi).2
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hvq]; split_ifs with hsl
    · have h4 := hd3_ge_cols v {c0, c1, cAct i, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ v
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q_in1 v hvq
          · rcases mem_insert.mp hc with rfl | hc
            · exact hvi
            · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm, hc0l]),
          card_insert_of_notMem (by simp [(hcAct_ne i).2.1.symm, hc1l]),
          card_pair (hcAct_ne i).2.2] at h4
      dsimp only [d2, d3, L3] at h4 ⊢; omega
    · have h3 := hd3_ge_cols v {c0, c1, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ v
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hvi)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm]),
          card_pair (hcAct_ne i).2.1.symm] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
  have hv_ne_nd_le2 : ∀ v : Fin 13, v ≠ q → need v ≤ 2 := fun v hvq => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hvq]; split_ifs with hsl
    · have h3 := hd3_ge_cols v {c0, c1, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ v
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
    · have h2 := hv_ne_d3_ge2 v hvq
      dsimp only [d2, d3, L3] at h2 ⊢; omega
  have hv_ne_nd2_out : ∀ v : Fin 13, v ≠ q → need v = 2 → v ∈ Out ∧ v ∉ Slast := fun v hvq h2 => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hge2 := hv_ne_d3_ge2 v hvq
    have hvnsl : v ∉ Slast := fun hsl => by
      have h3 := hd3_ge_cols v {c0, c1, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ v
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l] at h3
      dsimp only [need] at h2; rw [if_neg hvq, if_pos hsl] at h2
      dsimp only [d2, d3, L3] at h3 h2; omega
    dsimp only [need] at h2; rw [if_neg hvq, if_neg hvnsl] at h2
    have hd4_0 : d4 v = 0 := by dsimp only [d2, d3, d4, L3] at hge2 h2 ⊢; omega
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩, hvnsl⟩
    rcases mem_union.mp hu with h1 | h2'
    · have : 0 < d4 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩; omega
    · have : 0 < d4 v := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2'⟩⟩; omega
  have hq_d3_ge1 : 1 ≤ d3 q := by
    have h1 := hd3_ge_cols q {c0} (fun c hc => (mem_singleton.mp hc) ▸ (hS0_univ ▸ mem_univ q))
    rw [card_singleton] at h1; exact h1
  have hq_nd_le3 : need q ≤ 3 := by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
    dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
    · have h2 := hd3_ge_cols q {c0, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | h
        · exact hS0_univ ▸ mem_univ q
        · exact (mem_singleton.mp h) ▸ hsl)
      rw [card_pair hc0l] at h2
      dsimp only [d2, d3, L3] at h2 ⊢; omega
    · dsimp only [d2, d3, L3] at hq_d3_ge1 ⊢; omega
  have hq_S4_nd0 : q ∈ S4 → need q = 0 := fun hq4 => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
    have h2 := hd3_ge_cols q {c0, cAct 0} (fun c hc => by
      rcases mem_insert.mp hc with rfl | h
      · exact hS0_univ ▸ mem_univ q
      · exact (mem_singleton.mp h) ▸ hq4)
    rw [card_pair (hcAct_ne 0).1.symm] at h2
    have hd4_pos : 1 ≤ d4 q := card_pos.mpr ⟨B4.1, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B4.2).1, hB4_4⟩, hS4_eq ▸ hq4⟩⟩
    dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
    · have h3 := hd3_ge_cols q {c0, cAct 0, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ q
        · rcases mem_insert.mp hc with rfl | hc
          · exact hq4
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [(hcAct_ne 0).1.symm, hc0l]), card_pair (hcAct_ne 0).2.2] at h3
      dsimp only [d2, d3, d4, L3] at h3 hd4_pos ⊢; omega
    · dsimp only [d2, d3, d4, L3] at h2 hd4_pos ⊢; omega
  have hq_forb_nd_le1 : ∀ i : Fin 4, i ∈ forb q → need q ≤ 1 := fun i hi => by
    by_cases h0 : i = 0
    · subst h0; rw [hq_S4_nd0 (mem_filter.mp hi).2]; omega
    · have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
      have h2 := hd3_ge_cols q {c0, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | h
        · exact hS0_univ ▸ mem_univ q
        · exact (mem_singleton.mp h) ▸ (mem_filter.mp hi).2)
      rw [card_pair (hcAct_ne i).1.symm] at h2
      dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
      · have h3 := hd3_ge_cols q {c0, cAct i, c_last} (fun c hc => by
          rcases mem_insert.mp hc with rfl | hc
          · exact hS0_univ ▸ mem_univ q
          · rcases mem_insert.mp hc with rfl | hc
            · exact (mem_filter.mp hi).2
            · exact (mem_singleton.mp hc) ▸ hsl)
        rw [card_insert_of_notMem (by simp [(hcAct_ne i).1.symm, hc0l]), card_pair (hcAct_ne i).2.2] at h3
        dsimp only [d2, d3, L3] at h3 ⊢; omega
      · dsimp only [d2, d3, L3] at h2 ⊢; omega
  have hq_forb_card_le1_of_pos : 1 ≤ need q → (forb q).card ≤ 1 := fun hpos => by
    by_contra h2
    have hge2 : 2 ≤ (forb q).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < (forb q).card)
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
    have h3 := hd3_ge_cols q {c0, cAct i, cAct j} (fun c hc => by
      rcases mem_insert.mp hc with rfl | hc
      · exact hS0_univ ▸ mem_univ q
      · rcases mem_insert.mp hc with rfl | hc
        · exact (mem_filter.mp hi).2
        · exact (mem_singleton.mp hc) ▸ (mem_filter.mp hj).2)
    rw [card_insert_of_notMem (by simp [(hcAct_ne i).1.symm, (hcAct_ne j).1.symm]),
        card_pair (fun heq => hij (hcAct_inj heq))] at h3
    dsimp only [need] at hpos; rw [if_pos rfl] at hpos; split_ifs at hpos with hsl
    · have h4 := hd3_ge_cols q {c0, cAct i, cAct j, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hS0_univ ▸ mem_univ q
        · rcases mem_insert.mp hc with rfl | hc
          · exact (mem_filter.mp hi).2
          · rcases mem_insert.mp hc with rfl | hc
            · exact (mem_filter.mp hj).2
            · exact (mem_singleton.mp hc) ▸ hsl)
      have hne_ij : cAct i ≠ cAct j := fun heq => hij (hcAct_inj heq)
      rw [card_insert_of_notMem (by simp [(hcAct_ne i).1.symm, (hcAct_ne j).1.symm, hc0l]),
          card_insert_of_notMem (by simp [hne_ij, (hcAct_ne i).2.2]),
          card_pair (hcAct_ne j).2.2] at h4
      dsimp only [d2, d3, L3] at h4 hpos; omega
    · dsimp only [d2, d3, L3] at h3 hpos; omega
  have hq_not_out_nd_le2 : q ∉ Out → need q ≤ 2 := fun hno => by
    have hmem : q ∈ b₁ ∪ b₂ := by
      by_contra hnot; exact hno (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
    have hd4_pos : 1 ≤ d4 q := by
      rcases mem_union.mp hmem with h1 | h2
      · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
      · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
    dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
    · have h2 := hd3_ge_cols q {c0, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | h
        · exact hS0_univ ▸ mem_univ q
        · exact (mem_singleton.mp h) ▸ hsl)
      rw [card_pair hc0l] at h2
      dsimp only [d2, d3, d4, L3] at h2 hd4_pos ⊢; omega
    · dsimp only [d2, d3, d4, L3] at hq_d3_ge1 hd4_pos ⊢; omega
  let X (v : Fin 13) (i : Fin 4) : ℕ :=
    if i ∈ forb v then 0
    else if v = q then
      if need q = 3 then (if i = 0 then 6 else 4)
      else if need q = 2 then (if i = 0 then 6 else 2)
      else if need q = 1 then (if (forb q).card = 0 then (if i = 0 then 0 else 2) else 2)
      else 0
    else
      if need v = 2 then 3
      else if need v = 1 then (if i = 0 then 0 else 2)
      else 0
  have hX_le6 : ∀ v i, X v i ≤ 6 := fun v i => by dsimp only [X]; split_ifs <;> omega
  have hX_forb : ∀ v i, i ∈ forb v → X v i = 0 := fun v i hi => by dsimp only [X]; rw [if_pos hi]
  have hX_dem : ∀ v, 6 * need v ≤ ∑ i : Fin 4, X v i := fun v => by
    by_cases hvq : v = q
    · rw [hvq]
      have hnd3 := hq_nd_le3
      by_cases h0 : need q = 0
      · rw [h0]; omega
      · have hpos : 1 ≤ need q := by omega
        have hfc := hq_forb_card_le1_of_pos hpos
        by_cases hfe : (forb q).card = 0
        · have hnf : ∀ i : Fin 4, i ∉ forb q := fun i hi => by have := card_pos.mpr ⟨i, hi⟩; omega
          simp only [Fin.sum_univ_four, X, if_neg (hnf _), if_pos rfl, hfe]
          split_ifs <;> omega
        · have hf1 : (forb q).card = 1 := by omega
          obtain ⟨j, hj⟩ := card_eq_one.mp hf1
          have hnd1 : need q = 1 := by
            have := hq_forb_nd_le1 j (hj ▸ mem_singleton_self j); omega
          have hmem : ∀ i : Fin 4, (i ∈ forb q) ↔ i = j := fun i => by rw [hj, mem_singleton]
          simp only [Fin.sum_univ_four, X, if_pos rfl, hnd1, hf1, hmem]
          fin_cases j <;> simp
    · have hnd2 := hv_ne_nd_le2 v hvq
      by_cases h0 : need v = 0
      · rw [h0]; omega
      · have hnf : ∀ i : Fin 4, i ∉ forb v := fun i hi => h0 (hv_ne_forb_nd0 v hvq i hi)
        simp only [Fin.sum_univ_four, X, if_neg (hnf _), if_neg hvq]
        split_ifs <;> omega
  have hOut_nsl_le5 : (Out \ Slast).card ≤ 5 := by
    have hpart : (Out \ Slast).card + (Out ∩ Slast).card = Out.card := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  have hX_sum_le24 : ∀ i : Fin 4, ∑ v : Fin 13, X v i ≤ 24 := by
    intro i
    let O8 : Block13 := Finset.univ.filter fun v => v ≠ q ∧ need v = 2
    let O1 : Block13 := Finset.univ.filter fun v => v ≠ q ∧ need v = 1
    have hO8_sub : O8 ⊆ (Out \ Slast).erase q := fun v hv => by
      have hvq := (mem_filter.mp hv).2.1; have h2 := (mem_filter.mp hv).2.2
      have ⟨hO, hnsl⟩ := hv_ne_nd2_out v hvq h2
      exact mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨hO, hnsl⟩⟩
    have hO8_le5 : O8.card ≤ 5 := (card_le_card hO8_sub).trans ((card_le_card (erase_subset _ _)).trans hOut_nsl_le5)
    have hO8_sub_nS4 : O8 ⊆ (Finset.univ \ S4).erase q := fun v hv => by
      have hvq := (mem_filter.mp hv).2.1; have h2 := (mem_filter.mp hv).2.2
      refine mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨mem_univ _, fun hv4 => ?_⟩⟩
      have := hv_ne_forb_nd0 v hvq 0 (mem_filter.mpr ⟨mem_univ _, hv4⟩); omega
    have hO1_sub_nS4 : O1 ⊆ (Finset.univ \ S4).erase q := fun v hv => by
      have hvq := (mem_filter.mp hv).2.1; have h1 := (mem_filter.mp hv).2.2
      refine mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨mem_univ _, fun hv4 => ?_⟩⟩
      have := hv_ne_forb_nd0 v hvq 0 (mem_filter.mpr ⟨mem_univ _, hv4⟩); omega
    have hdisj81 : Disjoint O8 O1 := disjoint_left.mpr fun v h8 h1 => by
      have a := (mem_filter.mp h8).2.2; have b := (mem_filter.mp h1).2.2; omega
    have hU_nS4 : (Finset.univ \ S4).card = 9 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; exact by change 13 - (colorSupp c3 (cAct 0)).card = 9; omega
    by_cases hi0 : i = 0
    · subst hi0
      have hpt : ∀ v : Fin 13, X v 0 ≤ (if v = q then 6 else if v ∈ O8 then 3 else 0) := fun v => by
        by_cases hvq : v = q
        · rw [if_pos hvq]; exact hX_le6 v 0
        · rw [if_neg hvq]; dsimp only [X, O8]; simp only [mem_filter, mem_univ, true_and, hvq, not_false_eq_true, if_neg]
          split_ifs <;> omega
      calc ∑ v : Fin 13, X v 0
          ≤ ∑ v : Fin 13, (if v = q then 6 else if v ∈ O8 then 3 else 0) := sum_le_sum fun v _ => hpt v
        _ ≤ 6 + 3 * O8.card := by
            have hpt2 : ∀ v : Fin 13, (if v = q then 6 else if v ∈ O8 then 3 else 0) ≤
                (if v = q then 6 else 0) + (if v ∈ O8 then 3 else 0) := fun v => by split_ifs <;> omega
            calc ∑ v : Fin 13, (if v = q then 6 else if v ∈ O8 then 3 else 0)
                ≤ ∑ v : Fin 13, ((if v = q then 6 else 0) + (if v ∈ O8 then 3 else 0)) := sum_le_sum fun v _ => hpt2 v
              _ = 6 + 3 * O8.card := by
                  have hO8_f : (Finset.univ.filter fun v : Fin 13 => v ∈ O8) = O8 := by ext v; simp
                  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ q), ← sum_filter, hO8_f, sum_const, smul_eq_mul]; ring
        _ ≤ 24 := by omega
    · have hpt : ∀ v : Fin 13, X v i ≤ (if v = q then X q i else 0) + (if v ∈ O8 then 3 else 0) + (if v ∈ O1 then 2 else 0) := fun v => by
        by_cases hvq : v = q
        · rw [hvq, if_pos rfl]; omega
        · simp only [if_neg hvq, zero_add]
          dsimp only [X, O8, O1]; simp only [mem_filter, mem_univ, true_and, hvq, not_false_eq_true, if_neg]
          split_ifs <;> omega
      have hsum_le : ∑ v : Fin 13, X v i ≤ X q i + 3 * O8.card + 2 * O1.card := by
        calc ∑ v : Fin 13, X v i
            ≤ ∑ v : Fin 13, ((if v = q then X q i else 0) + (if v ∈ O8 then 3 else 0) + (if v ∈ O1 then 2 else 0)) :=
              sum_le_sum fun v _ => hpt v
          _ = X q i + 3 * O8.card + 2 * O1.card := by
              have hO8_f : (Finset.univ.filter fun v : Fin 13 => v ∈ O8) = O8 := by ext v; simp
              have hO1_f : (Finset.univ.filter fun v : Fin 13 => v ∈ O1) = O1 := by ext v; simp
              rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_univ q),
                  ← sum_filter, ← sum_filter, hO8_f, hO1_f, sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
      by_cases hq4 : q ∈ S4
      · have hXq0 : X q i = 0 := by
          have := hq_S4_nd0 hq4; dsimp only [X]; rw [if_pos rfl]; split_ifs <;> omega
        have htot9 : O8.card + O1.card ≤ 9 := by
          rw [← card_union_of_disjoint hdisj81]
          exact (card_le_card (union_subset (hO8_sub_nS4.trans (erase_subset _ _))
            (hO1_sub_nS4.trans (erase_subset _ _)))).trans hU_nS4.le
        omega
      · have hq_in_nS4 : q ∈ Finset.univ \ S4 := mem_sdiff.mpr ⟨mem_univ _, hq4⟩
        have htot8 : O8.card + O1.card ≤ 8 := by
          rw [← card_union_of_disjoint hdisj81]
          have h1 := card_le_card (union_subset hO8_sub_nS4 hO1_sub_nS4)
          rw [card_erase_of_mem hq_in_nS4, hU_nS4] at h1; exact h1
        by_cases hqOS : q ∈ Out \ Slast
        · have hO8_le4 : O8.card ≤ 4 := by
            have h1 := card_le_card hO8_sub
            rw [card_erase_of_mem hqOS] at h1; omega
          have hXq4 : X q i ≤ 4 := by dsimp only [X]; rw [if_pos rfl]; split_ifs <;> omega
          omega
        · have hq_nd2 : need q ≤ 2 := by
            by_cases hqsl : q ∈ Slast
            · have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
              have h2 := hd3_ge_cols q {c0, c_last} (fun c hc => by
                rcases mem_insert.mp hc with rfl | h
                · exact hS0_univ ▸ mem_univ q
                · exact (mem_singleton.mp h) ▸ hqsl)
              rw [card_pair hc0l] at h2
              dsimp only [need]; rw [if_pos rfl, if_pos hqsl]
              dsimp only [d2, d3, L3] at h2 ⊢; omega
            · exact hq_not_out_nd_le2 fun hqO => hqOS (mem_sdiff.mpr ⟨hqO, hqsl⟩)
          have hXq2 : X q i ≤ 2 := by dsimp only [X]; rw [if_pos rfl]; split_ifs <;> omega
          omega
  let avail (v : Fin 13) (i : Fin 4) : ℕ :=
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 (cAct i))).card
  have hsc_ge4 : ∀ v i, 0 < X v i →
      4 ≤ avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) := by
    intro v i hpos
    have hnf : i ∉ forb v := fun h => by rw [hX_forb v i h] at hpos; omega
    have hvnot : v ∉ colorSupp c3 (cAct i) := fun h => hnf (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hwi : (colorSupp c3 (cAct i)).card = if i = 0 then 4 else 3 := by
      split_ifs with h0; exact h0 ▸ hAct_w0; exact hAct_w3 i h0
    have hav0 : d2 v ≤ avail v i + (if i = 0 then 4 else 3) := by
      have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
      rw [card_empty, hwi] at hlb; exact by change d2 v + 0 ≤ avail v i + _ at hlb; omega
    by_cases hvq : v = q
    · rw [hvq] at hpos hnf hvnot hav0 ⊢
      have hnd3 := hq_nd_le3
      have h1_pos : 1 ≤ need q := by
        by_contra h0; have hq0 : need q = 0 := by omega
        dsimp only [X] at hpos; rw [if_neg hnf, if_pos rfl, hq0] at hpos; simp at hpos
      have hbef_le : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ q ∉ colorSupp c3 (cAct j)).card ≤ i.1 := by
        have hsub : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ q ∉ colorSupp c3 (cAct j)) ⊆
            Finset.univ.filter fun j : Fin 4 => j.1 < i.1 := fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
        have hc : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1).card = i.1 := by
          have : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1) = (Finset.range i.1).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
            exact ⟨fun hj => ⟨j.1, mem_range.mpr hj, rfl⟩, fun ⟨a, ha, hja⟩ => by subst hja; exact mem_range.mp ha⟩
          rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
        exact (card_le_card hsub).trans hc.le
      dsimp only [need] at h1_pos hnd3 ⊢; rw [if_pos rfl] at h1_pos hnd3 ⊢
      by_cases hsl : q ∈ Slast
      · rw [if_pos hsl] at h1_pos hnd3 ⊢
        have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
          ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
          have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
        have hBl_hit : (Bl.1 ∩ colorSupp c3 (cAct i)).Nonempty := by
          obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att
            (cAct i) (hcAct_ne i).2.2
          obtain ⟨u, hu⟩ := hne
          exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
        have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) q hvnot {Bl.1}
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩))
          (fun C hC => (mem_singleton.mp hC) ▸ hBl_hit)
        rw [card_singleton, hwi] at hlb
        change d2 q + 1 ≤ avail q i + _ at hlb
        have hq_d2_le8 : d2 q ≤ 8 := by
          have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
          have h2 := hd3_ge_cols q {c0, c_last} (fun c hc => by
            rcases mem_insert.mp hc with rfl | h
            · exact hS0_univ ▸ mem_univ q
            · exact (mem_singleton.mp h) ▸ hsl)
          rw [card_pair hc0l] at h2; dsimp only [d2, d3, L3] at h2 ⊢; omega
        by_cases hi0 : i = 0
        · rw [if_pos hi0] at hlb
          have hi0v : i.1 = 0 := congrArg Fin.val hi0
          have hnd_q_eq2 : d2 q - 6 = 2 ∨ d2 q - 6 = 1 := by omega
          rcases hnd_q_eq2 with h2 | h1
          · omega
          · have : X q i = 0 ∨ (forb q).card = 1 := by
              dsimp only [X]; rw [if_neg hnf, if_pos rfl, hi0]; simp [need, hsl, h1]
              by_cases hf0 : (forb q).card = 0; left; exact card_eq_zero.mp hf0; right; have := hq_forb_card_le1_of_pos (by simp [need, hsl]; omega); omega
            rcases this with h0 | hf1
            · omega
            · obtain ⟨j, hj⟩ := card_eq_one.mp hf1
              have hjne : j ≠ 0 := fun h => hnf (by rw [hj, h, mem_singleton]; exact hi0)
              have h3 := hd3_ge_cols q {c0, cAct j, c_last} (fun c hc => by
                rcases mem_insert.mp hc with rfl | hc
                · exact hS0_univ ▸ mem_univ q
                · rcases mem_insert.mp hc with rfl | hc
                  · have hj_in : j ∈ forb q := by rw [hj]; exact mem_singleton_self j
                    exact (mem_filter.mp hj_in).2
                  · exact (mem_singleton.mp hc) ▸ hsl)
              rw [card_insert_of_notMem (by simp [(hcAct_ne j).1.symm, hc0l]), card_pair (hcAct_ne j).2.2] at h3
              have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q
              dsimp only [d2, d3, L3] at h3 h1; omega
        · rw [if_neg hi0] at hlb; omega
      · rw [if_neg hsl] at h1_pos hnd3 ⊢
        by_cases hi0 : i = 0
        · rw [if_pos hi0] at hav0
          have hi0v : i.1 = 0 := congrArg Fin.val hi0
          omega
        · rw [if_neg hi0] at hav0
          have hi_lt : i.1 ≤ 3 := by omega
          omega
    · have hnd2 := hv_ne_nd_le2 v hvq
      have h1_pos : 1 ≤ need v := by
        by_contra h0; have hv0 : need v = 0 := by omega
        dsimp only [X] at hpos; rw [if_neg hnf, if_neg hvq, hv0] at hpos; simp at hpos
      have hbef_le : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card ≤ i.1 := by
        have hsub : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)) ⊆
            Finset.univ.filter fun j : Fin 4 => j.1 < i.1 := fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
        have hc : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1).card = i.1 := by
          have : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1) = (Finset.range i.1).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
            exact ⟨fun hj => ⟨j.1, mem_range.mpr hj, rfl⟩, fun ⟨a, ha, hja⟩ => by subst hja; exact mem_range.mp ha⟩
          rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
        exact (card_le_card hsub).trans hc.le
      by_cases hi0 : i = 0
      · subst hi0
        have hv2 : need v = 2 := by
          dsimp only [X] at hpos; rw [if_neg hnf, if_neg hvq] at hpos
          by_cases h2 : need v = 2; exact h2
          rw [if_neg h2] at hpos; split_ifs at hpos <;> omega
        have ⟨_, hvnsl⟩ := hv_ne_nd2_out v hvq hv2
        dsimp only [need] at hv2; rw [if_neg hvq, if_neg hvnsl] at hv2
        rw [if_pos rfl] at hav0
        have h0 : (Finset.univ.filter fun j : Fin 4 => j.1 < (0 : Fin 4).1 ∧ v ∉ colorSupp c3 (cAct j)).card = 0 := by
          have : (0 : Fin 4).1 = 0 := rfl; omega
        rw [h0, Nat.zero_min, Nat.sub_zero]; omega
      · rw [if_neg hi0] at hav0
        by_cases hsl : v ∈ Slast
        · have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
            ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
            have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
          have hBl_hit : (Bl.1 ∩ colorSupp c3 (cAct i)).Nonempty := by
            obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att
              (cAct i) (hcAct_ne i).2.2
            obtain ⟨u, hu⟩ := hne
            exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
          have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot {Bl.1}
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩))
            (fun C hC => (mem_singleton.mp hC) ▸ hBl_hit)
          rw [card_singleton, hwi, if_neg hi0] at hlb
          change d2 v + 1 ≤ avail v i + 3 at hlb
          have h3 := hd3_ge_cols v {c0, c1, c_last} (fun c hc => by
            rcases mem_insert.mp hc with rfl | hc
            · exact hS0_univ ▸ mem_univ v
            · rcases mem_insert.mp hc with rfl | hc
              · exact hne_q_in1 v hvq
              · exact (mem_singleton.mp hc) ▸ hsl)
          rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l] at h3
          have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
          dsimp only [need] at h1_pos hnd2 ⊢; rw [if_neg hvq, if_pos hsl] at h1_pos hnd2 ⊢
          dsimp only [d2, d3, L3] at h3 h1_pos hlb h12 ⊢; omega
        · dsimp only [need] at h1_pos hnd2 ⊢; rw [if_neg hvq, if_neg hsl] at h1_pos hnd2 ⊢; omega
  let sc (v : Fin 13) (i : Fin 4) : ℕ := if 0 < X v i then 4 else 0
  let evenFree : Fin 4 → ℕ := fun i => if i = 0 then 13 else 9
  have hX := exists_static_staircase_pairgroup_of_int_frac need forb (fun _ => ∅) sc evenFree 6 (by omega) X
    hX_le6 hX_forb (fun _ => by simp) hX_dem
    (fun i b hb => by
      dsimp only [sc, evenFree, cumCap]
      by_cases hb4' : b < 4
      · have hsum0 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (if 0 < X v i then 4 else 0) ≤ b), X v i = 0 := by
          refine sum_eq_zero fun v hv => ?_
          have hle := (mem_filter.mp hv).2; split_ifs at hle with hp <;> omega
        rw [hsum0]; exact Nat.zero_le _
      · have hle : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (if 0 < X v i then 4 else 0) ≤ b), X v i ≤
            ∑ v : Fin 13, X v i := sum_le_sum_of_subset (subset_univ _)
        have h24 := hX_sum_le24 i
        omega)
  obtain ⟨Sch, hSch_card, hSch_disj, _, hSch_cap⟩ := hX
  let A (i : Fin 4) : Block13 := Finset.univ.filter fun v => i ∈ Sch v
  have hprec := build_precover_dynamic_future_even L (colorSupp c3) cAct hcAct_inj need A
    (fun i => disjoint_left.mpr fun v hvA hvS =>
      disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩))
    (fun v => by
      have : (Finset.univ.filter fun i : Fin 4 => v ∈ A i) = Sch v := by ext i; simp [A]
      rw [this, hSch_card v])
    (fun i => by
      have hU : (Finset.univ \ colorSupp c3 (cAct i)).card = if i = 0 then 9 else 10 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        split_ifs with h0; rw [h0, hAct_w0]; rw [hAct_w3 i h0]
      have hsc_pos_of_A : ∀ v ∈ A i, 0 < X v i := fun v hvA => by
        by_contra h0
        have hsc0 : sc v i = 0 := by dsimp only [sc]; rw [if_neg h0]
        have hcap0 := hSch_cap i 0
        dsimp only [evenFree, cumCap] at hcap0
        have hv_in : v ∈ (Finset.univ.filter fun u : Fin 13 => i ∈ Sch u).filter fun u => sc u i ≤ 0 :=
          mem_filter.mpr ⟨hvA, by omega⟩
        have hpos := card_pos.mpr ⟨v, hv_in⟩
        split_ifs at hcap0 <;> omega
      by_cases hi0 : i = 0
      · have hU9 : (Finset.univ \ colorSupp c3 (cAct i)).card = 9 := by rw [hU, if_pos hi0]
        refine exists_staircase_enum (A i)
          (fun v => avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1))
          (fun b => by
            have hsub : (A i).filter (fun v => avail v i -
                min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b) ⊆
                (A i).filter (fun v => sc v i ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hp := hsc_pos_of_A v hvA
              have h4 := hsc_ge4 v i hp
              exact mem_filter.mpr ⟨hvA, by dsimp only [sc]; rw [if_pos hp]; omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap i b)
            have hef : evenFree i = 13 := by dsimp only [evenFree]; rw [if_pos hi0]
            dsimp only [cumCap] at h1; rw [hef] at h1
            by_cases hb13 : b < 13
            · rw [if_neg (by omega)] at h1; omega
            · have hA13 : ((A i).filter fun v => avail v i -
                  min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b).card ≤ 13 :=
                (card_le_univ _).trans (by simp)
              omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have h1 := hfsc j
            have hodd : ¬ (Finset.univ \ colorSupp c3 (cAct i)).card % 2 = 0 := by rw [hU9]; omega
            rw [if_neg hodd]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
                (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card (need (f j) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct i))).card =
                avail (f j) i := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (Nat.succ_pos j.1) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f j) i)))⟩
      · have hU10 : (Finset.univ \ colorSupp c3 (cAct i)).card = 10 := by rw [hU, if_neg hi0]
        refine exists_staircase_enum_even (A i) (Finset.univ \ colorSupp c3 (cAct i))
          (fun v => avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1))
          (fun v hvA => mem_sdiff.mpr ⟨mem_univ _, fun hvS =>
            disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩)⟩)
          (by rw [hU10])
          (fun b hb => by
            have hsub : (A i).filter (fun v => avail v i -
                min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b) ⊆
                (A i).filter (fun v => sc v i ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hp := hsc_pos_of_A v hvA
              have h4 := hsc_ge4 v i hp
              exact mem_filter.mpr ⟨hvA, by dsimp only [sc]; rw [if_pos hp]; omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap i b)
            have hef : evenFree i = 9 := by dsimp only [evenFree]; rw [if_neg hi0]
            dsimp only [cumCap] at h1; rw [hef] at h1
            have hblt : b < 9 := by rw [hU10] at hb; omega
            rw [if_neg (by omega)] at h1; omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have h1 := hfsc j
            have hev : (Finset.univ \ colorSupp c3 (cAct i)).card % 2 = 0 := by rw [hU10]
            rw [if_pos hev]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
                (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card (need (f j) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct i))).card =
                avail (f j) i := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (by rw [hU10]; omega) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f j) i)))⟩)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_empty, hN0_cov⟩ := hprec
  have hN0_last : N0 c_last = ∅ := hN0_empty c_last fun i => (hcAct_ne i).2.2
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx => mem_colorSupp.mpr ⟨A, rfl, hx⟩)
  have hrem_le : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v := fun v => by
    have hc := hN0_cov v
    have hpart : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card = d2 v := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  by_cases hqsl : q ∈ Slast
  · exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last q N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v => by
        have h1 := hrem_le v
        by_cases hvq : v = q
        · rw [hvq] at h1 ⊢; dsimp only [need] at h1; rw [if_pos rfl, if_pos hqsl] at h1; omega
        · dsimp only [need] at h1; rw [if_neg hvq] at h1; split_ifs at h1 <;> omega)
      (fun A hAc v hv hvq => by
        have h1 := hrem_le v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        dsimp only [need] at h1; rw [if_neg hvq, if_pos hsl] at h1; omega)
  · exact close_of_k_sweep_star L hMcore 7 (by omega) c3 hc3 c_last q
      (fun A hAc hqA => hqsl (mem_colorSupp.mpr ⟨A, hAc, hqA⟩))
      (by
        have heq : (Finset.univ.filter fun v : Fin 13 => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1) = Slast := by
          ext v; simp only [Slast, mem_filter, mem_univ, true_and, mem_colorSupp]; rfl
        rw [heq]; change (colorSupp c3 c_last).card < 14 - 7; omega)
      N0 hN0_sub hN0_match hN0_disjB hN0_last
      (by have h1 := hrem_le q; dsimp only [need] at h1; rw [if_pos rfl, if_neg hqsl] at h1; omega)
      (fun v hvq => by have h1 := hrem_le v; dsimp only [need] at h1; rw [if_neg hvq] at h1; split_ifs at h1 <;> omega)
      (fun A hAc v hv => by
        have h1 := hrem_le v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        have hvq : v ≠ q := fun h => hqsl (h ▸ hsl)
        dsimp only [need] at h1; rw [if_neg hvq, if_pos hsl] at h1; omega)
private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f); omega
private def p35XSlIn (j : Fin 6) : ℕ := match j.1 with | 1 | 4 | 5 => 8 | _ => 0
private def p35XSlOut (j : Fin 6) : ℕ := match j.1 with | 1 | 3 | 4 | 5 => 6 | _ => 0
private def p35XNd1 (j : Fin 6) : ℕ := match j.1 with | 1 | 2 => 6 | _ => 0
private def p35XOutIn (j : Fin 6) : ℕ := match j.1 with | 1 | 2 | 4 | 5 => 9 | _ => 0
private def p35XOutOut (j : Fin 6) : ℕ := match j.1 with | 0 => 0 | 2 => 8 | _ => 7
set_option maxHeartbeats 1200000 in
private lemma close_k7_max4_P35_case2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c_last : Fin 7) (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_last) (hc1l : c1 ≠ c_last)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (hw0 : (colorSupp c3 c0).card = 12)
    (hw1 : (colorSupp c3 c1).card = 12)
    (cAct : Fin 4 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c1 ∧ cAct i ≠ c_last)
    (hAct_w : ∀ i : Fin 4, (colorSupp c3 (cAct i)).card = if i.1 < 2 then 4 else 3)
    (hAct_sz1 : ∀ i : Fin 4, (Finset.univ.filter fun X => c3 X = cAct i).card = 1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (honly2 : ∀ q0 q1, Finset.univ \ colorSupp c3 c0 = {q0} → Finset.univ \ colorSupp c3 c1 = {q1} → q0 = q1 ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => q0 ∈ b).card = 0) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) : ℕ := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hU0_card : (Finset.univ \ colorSupp c3 c0).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw0]
  obtain ⟨q0, hq0_eq⟩ := card_eq_one.mp hU0_card
  have hq0_not0 : q0 ∉ colorSupp c3 c0 := (mem_sdiff.mp (hq0_eq ▸ mem_singleton_self q0)).2
  have hne_q0_in0 : ∀ v : Fin 13, v ≠ q0 → v ∈ colorSupp c3 c0 := fun v hvq => by
    by_contra hnot
    have hm : v ∈ Finset.univ \ colorSupp c3 c0 := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    rw [hq0_eq, mem_singleton] at hm; exact hvq hm
  have hU1_card : (Finset.univ \ colorSupp c3 c1).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw1]
  obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp hU1_card
  have hq1_not1 : q1 ∉ colorSupp c3 c1 := (mem_sdiff.mp (hq1_eq ▸ mem_singleton_self q1)).2
  have hne_q1_in1 : ∀ v : Fin 13, v ≠ q1 → v ∈ colorSupp c3 c1 := fun v hvq => by
    by_contra hnot
    have hm : v ∈ Finset.univ \ colorSupp c3 c1 := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    rw [hq1_eq, mem_singleton] at hm; exact hvq hm
  let Slast := colorSupp c3 c_last
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  have hOut_le6 : Out.card ≤ 6 := by
    have h12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    have hu : (b₁ ∪ b₂).card ≥ 7 := by have := card_union_add_card_inter b₁ b₂; omega
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last :=
    (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  have hBl_3 : Bl.1.card = 3 := by rw [← hSlast_eq]; exact hBl_w3
  have hBl_out_ge1 : 1 ≤ (Out ∩ Slast).card := by
    have hne1 : Bl.1 ≠ b₁ := fun h => by rw [h, hb1c] at hBl_3; omega
    have hne2 : Bl.1 ≠ b₂ := fun h => by rw [h, hb2c] at hBl_3; omega
    have h1 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₁ hb1L hne1
    have h2 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₂ hb2L hne2
    have hpart : (Out ∩ Bl.1).card + ((b₁ ∪ b₂) ∩ Bl.1).card = 3 := by
      have hd : Disjoint (Out ∩ Bl.1) ((b₁ ∪ b₂) ∩ Bl.1) := disjoint_left.mpr fun v a b =>
        (mem_sdiff.mp (mem_inter.mp a).1).2 (mem_inter.mp b).1
      have hu : (Out ∩ Bl.1) ∪ ((b₁ ∪ b₂) ∩ Bl.1) = Bl.1 := by
        ext v; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂ <;> simp [h1, h2]
      rw [← card_union_of_disjoint hd, hu, hBl_3]
    have hub : ((b₁ ∪ b₂) ∩ Bl.1).card ≤ (Bl.1 ∩ b₁).card + (Bl.1 ∩ b₂).card := by
      have hsub : (b₁ ∪ b₂) ∩ Bl.1 ⊆ (Bl.1 ∩ b₁) ∪ (Bl.1 ∩ b₂) := fun v hv => by
        rcases mem_union.mp (mem_inter.mp hv).1 with a | b
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, a⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, b⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    rw [hSlast_eq]; omega
  have hAct01_eq_b12 : colorSupp c3 (cAct 0) ∪ colorSupp c3 (cAct 1) = b₁ ∪ b₂ := by
    have h01 : ∀ i : Fin 4, i.1 < 2 → colorSupp c3 (cAct i) = b₁ ∨ colorSupp c3 (cAct i) = b₂ := fun i hi => by
      obtain ⟨Bi, hBi_eq⟩ := card_eq_one.mp (hAct_sz1 i)
      have hBi_c : c3 Bi = cAct i :=
        (mem_filter.mp (show Bi ∈ Finset.univ.filter (fun X => c3 X = cAct i) by rw [hBi_eq]; simp)).2
      have hSi : colorSupp c3 (cAct i) = Bi.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct i) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hBi_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨Bi, hBi_c, hv⟩⟩
      have hBi4 : Bi.1.card = 4 := by rw [← hSi, hAct_w i, if_pos hi]
      rw [hSi]
      by_cases e1 : Bi.1 = b₁; exact Or.inl e1
      by_cases e2 : Bi.1 = b₂; exact Or.inr e2
      have := hb3 Bi.1 (mem_filter.mp Bi.2).1 e1 e2; omega
    have hneS : colorSupp c3 (cAct 0) ≠ colorSupp c3 (cAct 1) := by
      intro heq
      obtain ⟨B0, hB0_eq⟩ := card_eq_one.mp (hAct_sz1 0)
      obtain ⟨B1, hB1_eq⟩ := card_eq_one.mp (hAct_sz1 1)
      have hB0c : c3 B0 = cAct 0 := (mem_filter.mp (show B0 ∈ _ by rw [hB0_eq]; simp)).2
      have hB1c : c3 B1 = cAct 1 := (mem_filter.mp (show B1 ∈ _ by rw [hB1_eq]; simp)).2
      have hS0 : colorSupp c3 (cAct 0) = B0.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct 0) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hB0_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨B0, hB0c, hv⟩⟩
      have hS1 : colorSupp c3 (cAct 1) = B1.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct 1) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hB1_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨B1, hB1c, hv⟩⟩
      have hBeq : B0 = B1 := Subtype.ext (hS0.symm.trans (heq.trans hS1))
      exact absurd (hcAct_inj (hB0c.symm.trans ((congrArg c3 hBeq).trans hB1c))) (by decide)
    rcases h01 0 (by decide) with e0 | e0 <;> rcases h01 1 (by decide) with e1 | e1
    · exact absurd (e0.trans e1.symm) hneS
    · rw [e0, e1]
    · rw [e0, e1, union_comm]
    · exact absurd (e0.trans e1.symm) hneS
  have hd3_ge_cols : ∀ (v : Fin 13) (C : Finset (Fin 7)),
      (∀ c ∈ C, v ∈ colorSupp c3 c) → C.card ≤ d3 v := by
    intro v C hC
    let pick (c : Fin 7) : Block13 := if h : c ∈ C then (mem_colorSupp.mp (hC c h)).choose.1 else ∅
    have hmaps : ∀ c ∈ C, pick c ∈ L3.filter fun b => v ∈ b := fun c hc => by
      simp only [pick, dif_pos hc]
      exact mem_filter.mpr ⟨(mem_colorSupp.mp (hC c hc)).choose.2, (mem_colorSupp.mp (hC c hc)).choose_spec.2⟩
    have hinj : Set.InjOn pick (C : Set (Fin 7)) := fun c1 h1 c2 h2 heq => by
      have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
      dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      have hA1 := (mem_colorSupp.mp (hC c1 h1')).choose_spec.1
      have hA2 := (mem_colorSupp.mp (hC c2 h2')).choose_spec.1
      exact hA1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hA2)
    exact card_le_card_of_injOn pick hmaps hinj
  have hBl_hit_act : ∀ i : Fin 4, (Bl.1 ∩ colorSupp c3 (cAct i)).Nonempty := fun i => by
    have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
      ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
    obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att
      (cAct i) (hcAct_ne i).2.2
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
  have hAct_hit_act : ∀ i j : Fin 4, i ≠ j →
      (colorSupp c3 (cAct i) ∩ colorSupp c3 (cAct j)).Nonempty := fun i j hij => by
    obtain ⟨Bi, hBi_eq⟩ := card_eq_one.mp (hAct_sz1 i)
    have hBi_c : c3 Bi = cAct i := (mem_filter.mp (show Bi ∈ Finset.univ.filter (fun X => c3 X = cAct i) by rw [hBi_eq]; simp)).2
    have hBi_att : L3.attach.filter (fun X => c3 X = cAct i) = {Bi} := by
      ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      have := Finset.ext_iff.mp hBi_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
    obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 (cAct i) Bi hBi_att
      (cAct j) (fun h => hij (hcAct_inj h.symm))
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, mem_inter.mpr ⟨mem_colorSupp.mpr ⟨Bi, hBi_c, (mem_inter.mp hu).1⟩,
      mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
  have hcase2 : q0 = q1 ∧ d3 q0 = 0 := honly2 q0 q1 hq0_eq hq1_eq
  rcases hcase2 with ⟨hq01, hq0_d3⟩
  subst hq01
  let cls0 := Finset.univ.filter fun X => c3 X = c0
  have hcls0_card : cls0.card = 4 := hsz0
  have hcls0_3 : ∀ X ∈ cls0, X.1.card = 3 := by
    have hsum0 : ∑ X ∈ cls0, X.1.card = 12 := (colorSupp_card_eq_sum c3 hc3 c0).symm.trans hw0
    intro X hX
    have hge3 : ∀ Y ∈ cls0, 3 ≤ Y.1.card := fun Y _ => (mem_filter.mp Y.2).2
    have hrest : 3 * (cls0.erase X).card ≤ ∑ Y ∈ cls0.erase X, Y.1.card := by
      calc 3 * (cls0.erase X).card = ∑ _Y ∈ cls0.erase X, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Y ∈ cls0.erase X, Y.1.card := sum_le_sum fun Y hY => hge3 Y (mem_of_mem_erase hY)
    rw [card_erase_of_mem hX, hcls0_card] at hrest
    have hadd := add_sum_erase cls0 (fun Y : ↑L3 => Y.1.card) hX
    have := hge3 X hX; omega
  have hcls0_ne : cls0.Nonempty := card_pos.mp (by omega)
  obtain ⟨B0b, hB0b_cls, hB0b_min⟩ := Finset.exists_min_image cls0 (fun X => ((Out.erase q0) ∩ X.1).card) hcls0_ne
  have hq0_Out : q0 ∈ Out := by
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    have : 1 ≤ d3 q0 := by
      rcases mem_union.mp hu with h1 | h2
      · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, h1⟩⟩
      · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h2⟩⟩
    omega
  have hOut_er_le5 : (Out.erase q0).card ≤ 5 := by
    rw [card_erase_of_mem hq0_Out]; omega
  have hB0b_cap_le1 : ((Out.erase q0) ∩ B0b.1).card ≤ 1 := by
    have hdj : Set.PairwiseDisjoint (cls0 : Set ↑L3) (fun X => (Out.erase q0) ∩ X.1) := by
      intro X hX Y hY hXY
      refine disjoint_left.mpr fun v hvX hvY => ?_
      exact hc3 X Y hXY ⟨v, mem_inter.mpr ⟨(mem_inter.mp hvX).2, (mem_inter.mp hvY).2⟩⟩
        ((mem_filter.mp (Finset.mem_coe.mp hX)).2.trans (mem_filter.mp (Finset.mem_coe.mp hY)).2.symm)
    have hsum_le5 : ∑ X ∈ cls0, ((Out.erase q0) ∩ X.1).card ≤ 5 := by
      rw [← card_biUnion hdj]
      exact (card_le_card (biUnion_subset.mpr fun X _ => inter_subset_left)).trans hOut_er_le5
    have h4le : 4 * ((Out.erase q0) ∩ B0b.1).card ≤ ∑ X ∈ cls0, ((Out.erase q0) ∩ X.1).card := by
      calc 4 * ((Out.erase q0) ∩ B0b.1).card = ∑ _X ∈ cls0, ((Out.erase q0) ∩ B0b.1).card := by
            rw [sum_const, smul_eq_mul, hcls0_card]
        _ ≤ ∑ X ∈ cls0, ((Out.erase q0) ∩ X.1).card := sum_le_sum fun X hX => hB0b_min X hX
    omega
  let c8 : ↑L3 → Fin 8 := fun X =>
    if X = B0b then 3
    else if c3 X = c0 then 0
    else if c3 X = cAct 0 then 1
    else if c3 X = cAct 1 then 2
    else if c3 X = cAct 2 then 4
    else if c3 X = cAct 3 then 5
    else if c3 X = c1 then 6
    else 7
  have hfin7_exh : ∀ c : Fin 7, c = c0 ∨ c = c1 ∨ c = c_last ∨ ∃ i : Fin 4, c = cAct i := by
    let S7 : Finset (Fin 7) := {c0, c1, c_last} ∪ Finset.univ.image cAct
    have hdj7 : Disjoint ({c0, c1, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        rcases mem_insert.mp h1 with h | h
        · exact (hcAct_ne i).1 h
        · rcases mem_insert.mp h with h | h
          · exact (hcAct_ne i).2.1 h
          · exact (hcAct_ne i).2.2 (mem_singleton.mp h)
    have hcS7 : S7.card = 7 := by
      rw [card_union_of_disjoint hdj7, card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l,
          card_image_of_injective _ hcAct_inj, card_univ, Fintype.card_fin]
    have hS7_eq : S7 = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hcS7, card_univ, Fintype.card_fin])
    intro c
    have hcS : c ∈ S7 := hS7_eq ▸ mem_univ c
    rcases mem_union.mp hcS with h | h
    · rcases mem_insert.mp h with rfl | h
      · exact Or.inl rfl
      · rcases mem_insert.mp h with rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp h)))
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
  have hc8_val : ∀ X : ↑L3,
      (c8 X = 3 → X = B0b) ∧ (c8 X = 0 → c3 X = c0) ∧
      (c8 X = 1 → c3 X = cAct 0) ∧ (c8 X = 2 → c3 X = cAct 1) ∧
      (c8 X = 4 → c3 X = cAct 2) ∧ (c8 X = 5 → c3 X = cAct 3) ∧
      (c8 X = 6 → c3 X = c1) ∧ (c8 X = 7 → c3 X = c_last) := fun X => by
    dsimp only [c8]
    split_ifs with e0 e1 e2 e3 e4 e5 e6 e7
    · exact ⟨fun _ => e0, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun _ => e1, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => e2,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => e3, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => e4, fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => e5,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => e6, fun h => absurd h (by decide)⟩
    · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ => ?_⟩
      rcases hfin7_exh (c3 X) with h | h | h | ⟨i, hi⟩
      · exact absurd h e1
      · exact absurd h e6
      · exact h
      · fin_cases i
        · exact absurd hi e2
        · exact absurd hi e3
        · exact absurd hi e4
        · exact absurd hi e5
  have hc8_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c8 A ≠ c8 B := by
    intro A B hAB hint heq
    have hne3 := hc3 A B hAB hint
    have hA := hc8_val A; have hB := hc8_val B
    generalize h : c8 A = k
    fin_cases k
    · exact hne3 ((hA.2.1 h).trans (hB.2.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.1 h).trans (hB.2.2.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.2.1 h).trans (hB.2.2.2.1 (heq.symm.trans h)).symm)
    · exact hAB ((hA.1 h).trans (hB.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.2.2.1 h).trans (hB.2.2.2.2.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.2.2.2.2.1 h).trans (hB.2.2.2.2.2.2.1 (heq.symm.trans h)).symm)
    · exact hne3 ((hA.2.2.2.2.2.2.2 h).trans (hB.2.2.2.2.2.2.2 (heq.symm.trans h)).symm)
  have hS8_3 : colorSupp c8 3 = B0b.1 := by
    ext v; simp only [mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩; exact (hc8_val A).1 hAc ▸ hvA
    · intro hv; exact ⟨B0b, by simp [c8], hv⟩
  have hS8_0 : colorSupp c8 0 = colorSupp c3 c0 \ B0b.1 := by
    ext v; simp only [mem_sdiff, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hneB : A ≠ B0b := fun h => by subst h; simp [c8] at hAc
      have hAc0 : c3 A = c0 := (hc8_val A).2.1 hAc
      refine ⟨⟨A, hAc0, hvA⟩, fun hvB => ?_⟩
      exact hc3 A B0b hneB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ (hAc0.trans (mem_filter.mp hB0b_cls).2.symm)
    · rintro ⟨⟨A, hAc0, hvA⟩, hvnotB⟩
      have hneB : A ≠ B0b := fun h => hvnotB (h ▸ hvA)
      exact ⟨A, by dsimp only [c8]; rw [if_neg hneB, if_pos hAc0], hvA⟩
  have hS8_act : ∀ (j : Fin 6) (i : Fin 4),
      (j = 1 ∧ i = 0) ∨ (j = 2 ∧ i = 1) ∨ (j = 4 ∧ i = 2) ∨ (j = 5 ∧ i = 3) →
      colorSupp c8 ⟨j.1, by omega⟩ = colorSupp c3 (cAct i) := by
    intro j i hji
    ext v; simp only [mem_colorSupp]
    have hB0b_c0 : c3 B0b = c0 := (mem_filter.mp hB0b_cls).2
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAc' : c3 A = cAct i := by
        rcases hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hc8_val A).2.2.1 hAc
        · exact (hc8_val A).2.2.2.1 hAc
        · exact (hc8_val A).2.2.2.2.1 hAc
        · exact (hc8_val A).2.2.2.2.2.1 hAc
      exact ⟨A, hAc', hvA⟩
    · rintro ⟨A, hAc', hvA⟩
      have hneB : A ≠ B0b := fun h => (hcAct_ne i).1 (hAc'.symm.trans ((congrArg c3 h).trans hB0b_c0))
      refine ⟨A, ?_, hvA⟩
      dsimp only [c8]; rw [if_neg hneB, if_neg (hAc'.symm ▸ (hcAct_ne i).1)]
      rcases hji with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos hAc']; rfl
      · rw [if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)), if_pos hAc']; rfl
      · rw [if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)),
            if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)), if_pos hAc']; rfl
      · rw [if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)),
            if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)),
            if_neg (fun h => absurd (hcAct_inj (hAc'.symm.trans h)) (by decide)), if_pos hAc']; rfl
  have hS8_7 : colorSupp c8 7 = Slast := by
    ext v; simp only [Slast, mem_colorSupp]
    have hB0b_c0 : c3 B0b = c0 := (mem_filter.mp hB0b_cls).2
    constructor
    · rintro ⟨A, hAc, hvA⟩; exact ⟨A, (hc8_val A).2.2.2.2.2.2.2 hAc, hvA⟩
    · rintro ⟨A, hAc', hvA⟩
      have hneB : A ≠ B0b := fun h => hc0l.symm (hAc'.symm.trans ((congrArg c3 h).trans hB0b_c0))
      refine ⟨A, ?_, hvA⟩
      dsimp only [c8]
      rw [if_neg hneB, if_neg (hAc' ▸ hc0l.symm),
          if_neg (fun h => (hcAct_ne 0).2.2 (h.symm.trans hAc')),
          if_neg (fun h => (hcAct_ne 1).2.2 (h.symm.trans hAc')),
          if_neg (fun h => (hcAct_ne 2).2.2 (h.symm.trans hAc')),
          if_neg (fun h => (hcAct_ne 3).2.2 (h.symm.trans hAc')),
          if_neg (hAc' ▸ hc1l.symm)]
  have hS8_card : ∀ j : Fin 6, (colorSupp c8 ⟨j.1, by omega⟩).card =
      if j = 0 then 9 else if j = 1 ∨ j = 2 then 4 else 3 := by
    intro j
    fin_cases j
    · change (colorSupp c8 0).card = _
      rw [hS8_0]
      have hsub : B0b.1 ⊆ colorSupp c3 c0 := fun v hv => mem_colorSupp.mpr ⟨B0b, (mem_filter.mp hB0b_cls).2, hv⟩
      rw [card_sdiff, inter_eq_left.mpr hsub, hw0, hcls0_3 B0b hB0b_cls]; rfl
    · change (colorSupp c8 ⟨(1 : Fin 6).1, by omega⟩).card = _
      rw [hS8_act 1 0 (Or.inl ⟨rfl, rfl⟩), hAct_w 0]; rfl
    · change (colorSupp c8 ⟨(2 : Fin 6).1, by omega⟩).card = _
      rw [hS8_act 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)), hAct_w 1]; rfl
    · change (colorSupp c8 3).card = _
      rw [hS8_3, hcls0_3 B0b hB0b_cls]; rfl
    · change (colorSupp c8 ⟨(4 : Fin 6).1, by omega⟩).card = _
      rw [hS8_act 4 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hAct_w 2]; rfl
    · change (colorSupp c8 ⟨(5 : Fin 6).1, by omega⟩).card = _
      rw [hS8_act 5 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hAct_w 3]; rfl
  have hq0_d2 : d2 q0 = 12 := by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q0
    have hd4_0 : d4 q0 = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
      have : b ∈ L3.filter fun x => q0 ∈ x :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, by have := (mem_filter.mp (mem_filter.mp hb).1).2; omega⟩, (mem_filter.mp hb).2⟩
      have := card_pos.mpr ⟨b, this⟩; change 0 < d3 q0 at this; omega
    dsimp only [d2, d3, d4, L3] at hq0_d3 hd4_0 ⊢; omega
  have hq0_nsl : q0 ∉ Slast := fun h => by
    have h1 := hd3_ge_cols q0 {c_last} (fun c hc => (mem_singleton.mp hc) ▸ h)
    rw [card_singleton] at h1; omega
  let need (v : Fin 13) : ℕ :=
    if v = q0 then 6 else if v ∈ Slast then d2 v - 4 else d2 v - 5
  let cols6 : Fin 6 → Fin 8 := fun j => ⟨j.1, by omega⟩
  have hcols6_inj : Function.Injective cols6 := fun a b h => Fin.ext (Fin.mk.inj h)
  let forb (v : Fin 13) : Finset (Fin 6) := Finset.univ.filter fun j => v ∈ colorSupp c8 (cols6 j)
  have hv_ne_b12_nd0 : ∀ v : Fin 13, v ≠ q0 → v ∈ b₁ ∪ b₂ → need v = 0 := by
    intro v hvq hv12
    rw [← hAct01_eq_b12] at hv12
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hd4_pos : 1 ≤ d4 v := by
      rw [hAct01_eq_b12] at hv12
      rcases mem_union.mp hv12 with h1 | h2
      · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
      · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
    have hex_i : ∃ i : Fin 4, v ∈ colorSupp c3 (cAct i) := by
      rcases mem_union.mp hv12 with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    obtain ⟨i, hvi⟩ := hex_i
    dsimp only [need]; rw [if_neg hvq]; split_ifs with hsl
    · have h4 := hd3_ge_cols v {c0, c1, cAct i, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hvq
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hvq
          · rcases mem_insert.mp hc with rfl | hc
            · exact hvi
            · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm, hc0l]),
          card_insert_of_notMem (by simp [(hcAct_ne i).2.1.symm, hc1l]),
          card_pair (hcAct_ne i).2.2] at h4
      dsimp only [d2, d3, d4, L3] at h4 hd4_pos ⊢; omega
    · have h3 := hd3_ge_cols v {c0, c1, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hvq
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hvi)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm]),
          card_pair (hcAct_ne i).2.1.symm] at h3
      dsimp only [d2, d3, d4, L3] at h3 hd4_pos ⊢; omega
  have hv_ne_d3_ge2 : ∀ v : Fin 13, v ≠ q0 → 2 ≤ d3 v := fun v hvq => by
    have h2 := hd3_ge_cols v {c0, c1} (fun c hc => by
      rcases mem_insert.mp hc with rfl | h
      · exact hne_q0_in0 v hvq
      · exact (mem_singleton.mp h) ▸ hne_q1_in1 v hvq)
    rw [card_pair hc01] at h2; exact h2
  have hv_ne_nd_le : ∀ v : Fin 13, v ≠ q0 → need v ≤ (if v ∈ Slast then 2 else 3) := fun v hvq => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hvq]; split_ifs with hsl
    · have h3 := hd3_ge_cols v {c0, c1, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hvq
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
    · have h2 := hv_ne_d3_ge2 v hvq
      dsimp only [d2, d3, L3] at h2 ⊢; omega
  have hv_ne_act23_nd : ∀ v : Fin 13, v ≠ q0 → ∀ i : Fin 4, 2 ≤ i.1 → v ∈ colorSupp c3 (cAct i) →
      need v ≤ (if v ∈ Slast then 0 else 1) := by
    intro v hvq i _ hvi
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hvq]; split_ifs with hsl
    · have h4 := hd3_ge_cols v {c0, c1, cAct i, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hvq
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hvq
          · rcases mem_insert.mp hc with rfl | hc
            · exact hvi
            · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm, hc0l]),
          card_insert_of_notMem (by simp [(hcAct_ne i).2.1.symm, hc1l]),
          card_pair (hcAct_ne i).2.2] at h4
      dsimp only [d2, d3, L3] at h4 ⊢; omega
    · have h3 := hd3_ge_cols v {c0, c1, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hvq
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hvq
          · exact (mem_singleton.mp hc) ▸ hvi)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm]),
          card_pair (hcAct_ne i).2.1.symm] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
  let X (v : Fin 13) (j : Fin 6) : ℕ :=
    if v = q0 then 12
    else if need v = 0 then 0
    else if v ∈ Slast then
      if v ∈ B0b.1 then p35XSlIn j else p35XSlOut j
    else if need v = 1 then p35XNd1 j
    else if v ∈ B0b.1 then p35XOutIn j else p35XOutOut j
  have hv_ne_d2_even : ∀ v : Fin 13, v ≠ q0 → 1 ≤ need v → d4 v = 0 ∧ Even (d2 v) := fun v hvq hpos => by
    have hvO : v ∈ Out := by
      by_contra hno
      have h12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hno (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      have := hv_ne_b12_nd0 v hvq h12; omega
    have hd4_0 : d4 v = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
      have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
      have hb4' := (mem_filter.mp (mem_filter.mp hb).1).2
      have hvb := (mem_filter.mp hb).2
      have h12 : b = b₁ ∨ b = b₂ := by
        by_contra h; push Not at h; have := hb3 b hbL h.1 h.2; omega
      exact (mem_sdiff.mp hvO).2 (by rcases h12 with rfl | rfl; exact mem_union_left _ hvb; exact mem_union_right _ hvb)
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    refine ⟨hd4_0, ⟨6 - d3 v, ?_⟩⟩
    dsimp only [d2, d3, d4, L3] at hd4_0 ⊢; omega
  have hX_le12 : ∀ v j, X v j ≤ 12 := fun v j => by
    dsimp only [X]; split_ifs <;> first | omega | (fin_cases j <;> decide)
  have hX_forb : ∀ v j, j ∈ forb v → X v j = 0 := by
    intro v j hj
    have hvj : v ∈ colorSupp c8 (cols6 j) := (mem_filter.mp hj).2
    by_cases hvq : v = q0
    · subst v
      exfalso
      have : 1 ≤ d3 q0 := by
        obtain ⟨A, _, hvA⟩ := mem_colorSupp.mp hvj
        exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
      omega
    · dsimp only [X]; rw [if_neg hvq]
      by_cases h0 : need v = 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have hvns4 : v ∉ colorSupp c3 (cAct 0) ∧ v ∉ colorSupp c3 (cAct 1) := by
          constructor <;> intro h <;> apply h0 <;> exact hv_ne_b12_nd0 v hvq (hAct01_eq_b12 ▸ by first | exact mem_union_left _ h | exact mem_union_right _ h)
        fin_cases j
        · split_ifs <;> rfl
        · change v ∈ colorSupp c8 ⟨(1 : Fin 6).1, by omega⟩ at hvj
          rw [hS8_act 1 0 (Or.inl ⟨rfl, rfl⟩)] at hvj; exact absurd hvj hvns4.1
        · change v ∈ colorSupp c8 ⟨(2 : Fin 6).1, by omega⟩ at hvj
          rw [hS8_act 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))] at hvj; exact absurd hvj hvns4.2
        · change v ∈ colorSupp c8 3 at hvj
          rw [hS8_3] at hvj; split_ifs <;> first | rfl | contradiction
        · change v ∈ colorSupp c8 ⟨(4 : Fin 6).1, by omega⟩ at hvj
          rw [hS8_act 4 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))] at hvj
          have hle := hv_ne_act23_nd v hvq 2 (by decide) hvj
          by_cases hsl : v ∈ Slast
          · rw [if_pos hsl] at hle; omega
          · rw [if_neg hsl] at hle; rw [if_neg hsl, if_pos (by omega)]; rfl
        · change v ∈ colorSupp c8 ⟨(5 : Fin 6).1, by omega⟩ at hvj
          rw [hS8_act 5 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))] at hvj
          have hle := hv_ne_act23_nd v hvq 3 (by decide) hvj
          by_cases hsl : v ∈ Slast
          · rw [if_pos hsl] at hle; omega
          · rw [if_neg hsl] at hle; rw [if_neg hsl, if_pos (by omega)]; rfl
  have hX_dem : ∀ v, 12 * need v ≤ ∑ j : Fin 6, X v j := by
    intro v
    by_cases hvq : v = q0
    · subst hvq; simp only [X, need, if_pos rfl, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
    · by_cases h0 : need v = 0
      · rw [h0]; omega
      · have ⟨hd4_0, ⟨k, hk⟩⟩ := hv_ne_d2_even v hvq (by omega)
        have hle := hv_ne_nd_le v hvq
        dsimp only [need] at h0 hle ⊢; rw [if_neg hvq] at h0 hle ⊢
        by_cases hsl : v ∈ Slast
        · simp only [hsl, ite_true] at h0 hle ⊢
          have hnd2 : d2 v - 4 = 2 := by dsimp only [d2] at hk h0 hle ⊢; omega
          simp only [Fin.sum_univ_six, X, need, if_neg hvq, if_pos hsl, hnd2, show ¬ (2 = 0) by decide, ite_false]
          by_cases hB : v ∈ B0b.1 <;> simp only [hB, ite_true, ite_false] <;> decide
        · simp only [hsl, ite_false] at h0 hle ⊢
          have hnd13 : d2 v - 5 = 1 ∨ d2 v - 5 = 3 := by dsimp only [d2] at hk h0 hle ⊢; omega
          rcases hnd13 with h1 | h3
          · simp only [Fin.sum_univ_six, X, need, if_neg hvq, if_neg hsl, h1, show ¬ (1 = 0) by decide, ite_true, ite_false]; decide
          · simp only [Fin.sum_univ_six, X, need, if_neg hvq, if_neg hsl, h3, show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, ite_false]
            by_cases hB : v ∈ B0b.1 <;> simp only [hB, ite_true, ite_false] <;> decide
  let sc (v : Fin 13) (j : Fin 6) : ℕ :=
    if X v j = 0 then 0
    else if v = q0 then (if j = 0 then 3 else 4)
    else if (v ∈ Slast ∧ v ∉ B0b.1 ∧ j = 3) ∨ (v ∈ B0b.1 ∧ (j = 1 ∨ j = 2)) then 2
    else 3
  let avail (v : Fin 13) (j : Fin 6) : ℕ :=
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c8 (cols6 j))).card
  have hbef_le_fin6 : ∀ (v : Fin 13) (j : Fin 6),
      (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card ≤
      j.1 - (if 0 < j.1 ∧ v ∈ colorSupp c8 (cols6 0) then 1 else 0) := by
    intro v j
    let A1 := Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')
    let A2 := Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1
    have hA2_card : A2.card = j.1 := by
      have : A2 = (Finset.range j.1).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
        ext k; simp only [A2, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        exact ⟨fun hk => ⟨k.1, mem_range.mpr hk, rfl⟩, fun ⟨a, ha, hka⟩ => by subst hka; exact mem_range.mp ha⟩
      rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
    split_ifs with h0
    · have hsub : A1 ⊆ A2.erase 0 := fun k hk => by
        have hk1 := (mem_filter.mp hk).2.1; have hk2 := (mem_filter.mp hk).2.2
        exact mem_erase.mpr ⟨fun h => hk2 (h ▸ h0.2), mem_filter.mpr ⟨mem_univ _, hk1⟩⟩
      have h0in : (0 : Fin 6) ∈ A2 := mem_filter.mpr ⟨mem_univ _, h0.1⟩
      have := card_le_card hsub; rw [card_erase_of_mem h0in, hA2_card] at this; exact this
    · exact (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩).trans hA2_card.le
  have hsc_sound : ∀ v j, 0 < X v j →
      sc v j ≤ avail v j - min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1) := by
    intro v j hpos
    have hnf : j ∉ forb v := fun h => by rw [hX_forb v j h] at hpos; omega
    have hvnot : v ∉ colorSupp c8 (cols6 j) := fun h => hnf (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hwj := hS8_card j
    have hav0 : d2 v ≤ avail v j + (colorSupp c8 (cols6 j)).card := by
      have hlb := avail_lb_of_hit_blocks hlin c8 (cols6 j) v hvnot ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
      rw [card_empty] at hlb; exact by change d2 v + 0 ≤ avail v j + _ at hlb; omega
    have hbef := hbef_le_fin6 v j
    by_cases hvq : v = q0
    · subst v
      dsimp only [sc]; rw [if_neg (by omega), if_pos rfl]
      have hnd6 : need q0 = 6 := by simp [need]
      rw [hnd6]
      fin_cases j <;> dsimp only at *
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 9 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (0 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 0 := hbef.trans (Nat.sub_le _ _)
        change 3 ≤ _; omega
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 4 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (1 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 1 := hbef.trans (Nat.sub_le _ _)
        change 4 ≤ _; omega
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 4 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (2 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 2 := hbef.trans (Nat.sub_le _ _)
        change 4 ≤ _; omega
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 3 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (3 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 3 := hbef.trans (Nat.sub_le _ _)
        change 4 ≤ _; omega
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 3 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (4 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 4 := hbef.trans (Nat.sub_le _ _)
        change 4 ≤ _; omega
      · rw [hwj] at hav0; change d2 q0 ≤ avail q0 _ + 3 at hav0
        have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < (5 : Fin 6).1 ∧ q0 ∉ colorSupp c8 (cols6 j')).card ≤ 5 := hbef.trans (Nat.sub_le _ _)
        change 4 ≤ _; omega
    · have hnd_pos : 1 ≤ need v := by
        by_contra h0; have hv0 : need v = 0 := by omega
        dsimp only [X] at hpos; rw [if_neg hvq, if_pos hv0] at hpos; omega
      have ⟨hd4_0, ⟨k, hk⟩⟩ := hv_ne_d2_even v hvq hnd_pos
      have hv0 : v ∈ colorSupp c3 c0 := hne_q0_in0 v hvq
      have hne_j0 : j ≠ 0 := by
        intro hj0; subst hj0; dsimp only [X] at hpos; rw [if_neg hvq, if_neg (by omega)] at hpos
        split_ifs at hpos <;> first | omega | simp [p35XSlIn, p35XSlOut, p35XNd1, p35XOutIn, p35XOutOut] at hpos
      have hnotB_in0 : v ∉ B0b.1 → v ∈ colorSupp c8 (cols6 0) := fun hB => by
        change v ∈ colorSupp c8 0; rw [hS8_0]; exact mem_sdiff.mpr ⟨hv0, hB⟩
      by_cases hsl : v ∈ Slast
      · have hnd_le := hv_ne_nd_le v hvq
        dsimp only [need] at hnd_pos hnd_le ⊢; simp only [hvq, hsl, ite_true, ite_false] at hnd_pos hnd_le ⊢
        have hd2_6 : d2 v = 6 := by dsimp only [d2] at hk hnd_pos hnd_le ⊢; omega
        have hBl_hit_j : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 → (Bl.1 ∩ colorSupp c8 (cols6 j)).Nonempty := fun hj => by
          rcases hj with rfl | rfl | rfl | rfl
          · rw [hS8_act 1 0 (Or.inl ⟨rfl, rfl⟩)]; exact hBl_hit_act 0
          · rw [hS8_act 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))]; exact hBl_hit_act 1
          · rw [hS8_act 4 2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]; exact hBl_hit_act 2
          · rw [hS8_act 5 3 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]; exact hBl_hit_act 3
        have hne_j2 : j ≠ 2 := by
          intro hj2; subst hj2; dsimp only [X] at hpos
          rw [if_neg hvq, if_neg (by dsimp only [need]; rw [if_neg hvq, if_pos hsl]; omega), if_pos hsl] at hpos
          by_cases hB : v ∈ B0b.1
          · rw [if_pos hB] at hpos; simp [p35XSlIn] at hpos
          · rw [if_neg hB] at hpos; simp [p35XSlOut] at hpos
        by_cases hB : v ∈ B0b.1
        · have hne_j3 : j ≠ 3 := fun hj3 => hvnot (by rw [hj3]; change v ∈ colorSupp c8 3; rw [hS8_3]; exact hB)
          have hhit : (Bl.1 ∩ colorSupp c8 (cols6 j)).Nonempty := by
            apply hBl_hit_j
            fin_cases j
            · exact absurd rfl hne_j0
            · exact Or.inl rfl
            · exact absurd rfl hne_j2
            · exact absurd rfl hne_j3
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hlb := avail_lb_of_hit_blocks hlin c8 (cols6 j) v hvnot {Bl.1}
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩))
            (fun C hC => (mem_singleton.mp hC) ▸ hhit)
          rw [card_singleton] at hlb; change d2 v + 1 ≤ avail v j + _ at hlb
          dsimp only [sc]; rw [if_neg (by omega), if_neg hvq]
          fin_cases j <;> dsimp only at *
          · exact absurd rfl hne_j0
          · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 4 at hlb
            have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) = 2 := by simp [hB]
            change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
          · exact absurd rfl hne_j2
          · exact absurd rfl hne_j3
          · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 3 at hlb
            have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) = 3 := by simp
            change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
          · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 3 at hlb
            have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) = 3 := by simp
            change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
        · have hvin0 := hnotB_in0 hB
          dsimp only [sc]; rw [if_neg (by omega), if_neg hvq]
          by_cases hj3 : j = 3
          · subst hj3
            have hw' : (colorSupp c8 (cols6 3)).card = 3 := by simpa [cols6] using hwj
            have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (3 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2)) then 2 else 3) = 2 := by simp [hsl, hB]
            rw [hsc']; omega
          · have hhit : (Bl.1 ∩ colorSupp c8 (cols6 j)).Nonempty := by
              apply hBl_hit_j
              fin_cases j
              · exact absurd rfl hne_j0
              · exact Or.inl rfl
              · exact absurd rfl hne_j2
              · exact absurd rfl hj3
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            have hlb := avail_lb_of_hit_blocks hlin c8 (cols6 j) v hvnot {Bl.1}
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩))
              (fun C hC => (mem_singleton.mp hC) ▸ hhit)
            rw [card_singleton] at hlb; change d2 v + 1 ≤ avail v j + _ at hlb
            fin_cases j <;> dsimp only at *
            · exact absurd rfl hne_j0
            · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 4 at hlb
              have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < 1 ∧ v ∉ colorSupp c8 (cols6 j')).card ≤ 0 := by
                simpa [hvin0] using hbef
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · exact absurd rfl hne_j2
            · exact absurd rfl hj3
            · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 3 at hlb
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hlb; change d2 v + 1 ≤ avail v _ + 3 at hlb
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
      · have hnd_le := hv_ne_nd_le v hvq
        dsimp only [need] at hnd_pos hnd_le ⊢; simp only [hvq, hsl, ite_false] at hnd_pos hnd_le ⊢
        have hd2_68 : d2 v = 6 ∨ d2 v = 8 := by dsimp only [d2] at hk hnd_pos hnd_le ⊢; omega
        rcases hd2_68 with hd2_6 | hd2_8
        ·
          have hd3_3 : d3 v = 3 := by
            have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
            dsimp only [d2, d3, d4, L3] at hd4_0 hd2_6 ⊢; omega
          have hj12 : j = 1 ∨ j = 2 := by
            dsimp only [X] at hpos
            rw [if_neg hvq, if_neg (by dsimp only [need]; rw [if_neg hvq, if_neg hsl]; omega),
                if_neg hsl, if_pos (by dsimp only [need]; rw [if_neg hvq, if_neg hsl]; omega)] at hpos
            fin_cases j
            · simp [p35XNd1] at hpos
            · exact Or.inl rfl
            · exact Or.inr rfl
            · simp [p35XNd1] at hpos
            · simp [p35XNd1] at hpos
            · simp [p35XNd1] at hpos
          have hex_23 : ∃ i : Fin 4, (i = 2 ∨ i = 3) ∧ v ∈ colorSupp c3 (cAct i) := by
            by_contra hno
            push Not at hno
            have hsub2 : (L3.filter fun b => v ∈ b).image (fun b => if hb : b ∈ L3 then c3 ⟨b, hb⟩ else c0) ⊆ {c0, c1} := by
              intro c hc
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
              have hbL3 := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
              rw [dif_pos hbL3]
              have hvc : v ∈ colorSupp c3 (c3 ⟨b, hbL3⟩) := mem_colorSupp.mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
              rcases hfin7_exh (c3 ⟨b, hbL3⟩) with h | h | h | ⟨i, hi⟩
              · rw [h]; exact mem_insert_self _ _
              · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
              · rw [h] at hvc; exact absurd hvc hsl
              · rw [hi] at hvc
                fin_cases i
                · have h0 := hv_ne_b12_nd0 v hvq (hAct01_eq_b12 ▸ mem_union_left _ hvc)
                  dsimp only [need] at h0; rw [if_neg hvq, if_neg hsl] at h0; omega
                · have h0 := hv_ne_b12_nd0 v hvq (hAct01_eq_b12 ▸ mem_union_right _ hvc)
                  dsimp only [need] at h0; rw [if_neg hvq, if_neg hsl] at h0; omega
                · exact absurd hvc (hno 2 (Or.inl rfl))
                · exact absurd hvc (hno 3 (Or.inr rfl))
            have hinj : Set.InjOn (fun b => if hb : b ∈ L3 then c3 ⟨b, hb⟩ else c0) ((L3.filter fun b => v ∈ b) : Set Block13) := by
              intro a ha b hb heq
              have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
              dsimp only at heq; rw [dif_pos (mem_filter.mp ha').1, dif_pos (mem_filter.mp hb').1] at heq
              by_contra hne
              exact hc3 ⟨a, (mem_filter.mp ha').1⟩ ⟨b, (mem_filter.mp hb').1⟩ (fun h => hne (congrArg Subtype.val h))
                ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩⟩ heq
            have hle2 : d3 v ≤ 2 := by
              have h1 := card_image_of_injOn hinj
              have h2 := (card_le_card hsub2).trans (card_pair hc01).le
              change (L3.filter fun b => v ∈ b).card ≤ 2; omega
            omega
          obtain ⟨i23, _, hvi23⟩ := hex_23
          obtain ⟨Bi, hBi_eq⟩ := card_eq_one.mp (hAct_sz1 i23)
          have hBi_c : c3 Bi = cAct i23 := (mem_filter.mp (show Bi ∈ _ by rw [hBi_eq]; simp)).2
          have hSi_eq : colorSupp c3 (cAct i23) = Bi.1 := by
            ext u; simp only [mem_colorSupp]
            exact ⟨fun ⟨A, hAc, hu⟩ => by
              have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct i23) := mem_filter.mpr ⟨mem_univ _, hAc⟩
              rw [hBi_eq, mem_singleton] at hAm; exact hAm ▸ hu, fun hu => ⟨Bi, hBi_c, hu⟩⟩
          have hhit : (Bi.1 ∩ colorSupp c8 (cols6 j)).Nonempty := by
            rw [← hSi_eq]
            rcases hj12 with rfl | rfl
            · rw [hS8_act 1 0 (Or.inl ⟨rfl, rfl⟩)]; exact hAct_hit_act i23 0 (by rcases ‹i23 = 2 ∨ i23 = 3› with rfl | rfl <;> decide)
            · rw [hS8_act 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))]; exact hAct_hit_act i23 1 (by rcases ‹i23 = 2 ∨ i23 = 3› with rfl | rfl <;> decide)
          have hlb := avail_lb_of_hit_blocks hlin c8 (cols6 j) v hvnot {Bi.1}
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bi.2, hSi_eq ▸ hvi23⟩))
            (fun C hC => (mem_singleton.mp hC) ▸ hhit)
          rw [card_singleton] at hlb; change d2 v + 1 ≤ avail v j + _ at hlb
          dsimp only [sc]; rw [if_neg (by omega), if_neg hvq]
          rcases hj12 with rfl | rfl
          · have hw' : (colorSupp c8 (cols6 1)).card = 4 := by simpa [cols6] using hwj
            have hsc_le3 : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) ≤ 3 := by split_ifs <;> omega
            omega
          · have hw' : (colorSupp c8 (cols6 2)).card = 4 := by simpa [cols6] using hwj
            have hsc_le3 : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (2 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2)) then 2 else 3) ≤ 3 := by split_ifs <;> omega
            omega
        ·
          dsimp only [sc]; rw [if_neg (by omega), if_neg hvq]
          by_cases hB : v ∈ B0b.1
          · have hne_j3 : j ≠ 3 := fun hj3 => hvnot (by rw [hj3]; change v ∈ colorSupp c8 3; rw [hS8_3]; exact hB)
            fin_cases j <;> dsimp only at *
            · exact absurd rfl hne_j0
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 4 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) = 2 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 4 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (2 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2)) then 2 else 3) = 2 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (2 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · exact absurd rfl hne_j3
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 3 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) = 3 := by simp
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 3 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) = 3 := by simp
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
          · have hvin0 := hnotB_in0 hB
            fin_cases j <;> dsimp only at *
            · exact absurd rfl hne_j0
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 4 at hav0
              have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < 1 ∧ v ∉ colorSupp c8 (cols6 j')).card ≤ 0 := by simpa [hvin0] using hbef
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (1 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 4 at hav0
              have hb' : (Finset.univ.filter fun j' : Fin 6 => j'.1 < 2 ∧ v ∉ colorSupp c8 (cols6 j')).card ≤ 1 := by simpa [hvin0] using hbef
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (2 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (2 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 3 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (3 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hsl, hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (3 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 3 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (4 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
            · rw [hwj] at hav0; change d2 v ≤ avail v _ + 3 at hav0
              have hsc' : (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) = 3 := by simp [hB]
              change (if (v ∈ Slast ∧ v ∉ B0b.1 ∧ (5 : Fin 6) = 3) ∨ (v ∈ B0b.1 ∧ ((5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2)) then 2 else 3) ≤ _; rw [hsc']; omega
  have hOut_er_sum : ∀ j : Fin 6, j ≠ 0 → ∑ v ∈ Out.erase q0, X v j ≤ 36 := by
    intro j hj0
    let R := Out.erase q0
    let R_bi := R.filter fun v => v ∈ B0b.1
    let R_sl := R.filter fun v => v ∉ B0b.1 ∧ v ∈ Slast
    let R_o8 := R.filter fun v => v ∉ B0b.1 ∧ v ∉ Slast
    have hR_bi_le1 : R_bi.card ≤ 1 := by
      have hsub : R_bi ⊆ (Out.erase q0) ∩ B0b.1 := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
      exact (card_le_card hsub).trans hB0b_cap_le1
    have hdisj1 : Disjoint R_bi R_sl := disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
    have hdisj2 : Disjoint (R_bi ∪ R_sl) R_o8 := disjoint_left.mpr fun v h1 h2 => by
      rcases mem_union.mp h1 with ha | hb
      · exact (mem_filter.mp h2).2.1 (mem_filter.mp ha).2
      · exact (mem_filter.mp h2).2.2 (mem_filter.mp hb).2.2
    have hun : (R_bi ∪ R_sl) ∪ R_o8 = R := by
      ext v; simp only [R_bi, R_sl, R_o8, mem_union, mem_filter]
      by_cases h1 : v ∈ B0b.1 <;> by_cases h2 : v ∈ Slast <;> simp [h1, h2]
    have htot_le5 : R_bi.card + R_sl.card + R_o8.card ≤ 5 := by
      rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2, hun]; exact hOut_er_le5
    have ho8_le4 : R_o8.card ≤ 4 := by
      have hRsl_ge1 : 1 ≤ (R ∩ Slast).card := by
        have heq : R ∩ Slast = Out ∩ Slast := by
          ext v; simp only [R, mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, hO⟩, hS⟩ => ⟨hO, hS⟩, fun ⟨hO, hS⟩ => ⟨⟨fun h => hq0_nsl (h ▸ hS), hO⟩, hS⟩⟩
        rw [heq]; exact hBl_out_ge1
      have hsub : R_o8 ⊆ R \ Slast := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
      have hpart : (R \ Slast).card + (R ∩ Slast).card = R.card := by
        rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
      have hR5 : R.card ≤ 5 := hOut_er_le5
      have := card_le_card hsub; omega
    have hbi_o8_le4 : R_bi.card + R_o8.card ≤ 4 ∨ (R_bi.card = 1 ∧ 1 ≤ (R_bi ∩ Slast).card) := by
      by_cases h1 : 1 ≤ (R_bi ∩ Slast).card
      · have hle := card_le_card (inter_subset_left : R_bi ∩ Slast ⊆ R_bi)
        right; omega
      · left
        have hsub_ns : R_bi ⊆ R \ Slast := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, fun hS => by
          have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv, hS⟩⟩; omega⟩
        have hsub_o8 : R_o8 ⊆ R \ Slast := fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
        have hdj_bo : Disjoint R_bi R_o8 := disjoint_left.mpr fun v a b => (mem_filter.mp b).2.1 (mem_filter.mp a).2
        have hRsl_ge1 : 1 ≤ (R ∩ Slast).card := by
          have heq : R ∩ Slast = Out ∩ Slast := by
            ext v; simp only [R, mem_inter, mem_erase]
            exact ⟨fun ⟨⟨_, hO⟩, hS⟩ => ⟨hO, hS⟩, fun ⟨hO, hS⟩ => ⟨⟨fun h => hq0_nsl (h ▸ hS), hO⟩, hS⟩⟩
          rw [heq]; exact hBl_out_ge1
        have hpart : (R \ Slast).card + (R ∩ Slast).card = R.card := by
          rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
        have hR5 : R.card ≤ 5 := hOut_er_le5
        have := (card_union_of_disjoint hdj_bo).symm ▸ card_le_card (union_subset hsub_ns hsub_o8)
        omega
    have hbi_int_le : (R_bi ∩ Slast).card ≤ R_bi.card := card_le_card inter_subset_left
    change ∑ v ∈ R, X v j ≤ 36
    rw [← hun, sum_union hdisj2, sum_union hdisj1]
    fin_cases j
    · exact absurd rfl hj0
    ·
      change (∑ v ∈ R_bi, X v 1) + (∑ v ∈ R_sl, X v 1) + (∑ v ∈ R_o8, X v 1) ≤ 36
      have hbi : ∑ v ∈ R_bi, X v 1 ≤ (if 1 ≤ (R_bi ∩ Slast).card then 8 else 9 * R_bi.card) := by
        split_ifs with h1
        · obtain ⟨u, hu⟩ := card_pos.mp h1
          have hRbi_eq : R_bi = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hu).1) (by rw [card_singleton]; omega)).symm
          rw [hRbi_eq, sum_singleton]
          have huq : u ≠ q0 := (mem_erase.mp (mem_filter.mp (mem_inter.mp hu).1).1).1
          have huS : u ∈ Slast := (mem_inter.mp hu).2
          have huB : u ∈ B0b.1 := (mem_filter.mp (mem_inter.mp hu).1).2
          dsimp only [X]; rw [if_neg huq]; by_cases h0 : need u = 0
          · rw [if_pos h0]; omega
          · rw [if_neg h0, if_pos huS, if_pos huB]; decide
        · calc ∑ v ∈ R_bi, X v 1 ≤ ∑ _v ∈ R_bi, 9 := sum_le_sum fun v hv => by
                have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
                dsimp only [X]; rw [if_neg hvq]; split_ifs <;> decide
            _ = 9 * R_bi.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsl : ∑ v ∈ R_sl, X v 1 ≤ 6 * R_sl.card := by
        calc ∑ v ∈ R_sl, X v 1 ≤ ∑ _v ∈ R_sl, 6 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∈ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_pos hvS, if_neg hvB]; decide
          _ = 6 * R_sl.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have ho8 : ∑ v ∈ R_o8, X v 1 ≤ 7 * R_o8.card := by
        calc ∑ v ∈ R_o8, X v 1 ≤ ∑ _v ∈ R_o8, 7 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∉ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_neg hvS]; by_cases h1' : need v = 1
                · rw [if_pos h1']; decide
                · rw [if_neg h1', if_neg hvB]; decide
          _ = 7 * R_o8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      split_ifs at hbi <;> rcases hbi_o8_le4 with h | h <;> omega
    ·
      change (∑ v ∈ R_bi, X v 2) + (∑ v ∈ R_sl, X v 2) + (∑ v ∈ R_o8, X v 2) ≤ 36
      have hbi : ∑ v ∈ R_bi, X v 2 ≤ 9 * R_bi.card := by
        calc ∑ v ∈ R_bi, X v 2 ≤ ∑ _v ∈ R_bi, 9 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              dsimp only [X]; rw [if_neg hvq]; split_ifs <;> decide
          _ = 9 * R_bi.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsl : ∑ v ∈ R_sl, X v 2 = 0 := sum_eq_zero fun v hv => by
        have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
        have hvS : v ∈ Slast := (mem_filter.mp hv).2.2
        dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
        · rw [if_pos h0]
        · rw [if_neg h0, if_pos hvS]; split_ifs <;> rfl
      have ho8 : ∑ v ∈ R_o8, X v 2 ≤ 8 * R_o8.card := by
        calc ∑ v ∈ R_o8, X v 2 ≤ ∑ _v ∈ R_o8, 8 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∉ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_neg hvS]; by_cases h1' : need v = 1
                · rw [if_pos h1']; decide
                · rw [if_neg h1', if_neg hvB]; decide
          _ = 8 * R_o8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rcases hbi_o8_le4 with h | h
      · omega
      · obtain ⟨u, hu⟩ := card_pos.mp h.2
        have hRbi_eq : R_bi = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hu).1) (by rw [card_singleton]; omega)).symm
        have hbi0 : ∑ v ∈ R_bi, X v 2 = 0 := by
          rw [hRbi_eq, sum_singleton]
          have huq : u ≠ q0 := (mem_erase.mp (mem_filter.mp (mem_inter.mp hu).1).1).1
          have huS : u ∈ Slast := (mem_inter.mp hu).2
          dsimp only [X]; rw [if_neg huq]; by_cases h0 : need u = 0
          · rw [if_pos h0]
          · rw [if_neg h0, if_pos huS]; split_ifs <;> rfl
        omega
    ·
      change (∑ v ∈ R_bi, X v 3) + (∑ v ∈ R_sl, X v 3) + (∑ v ∈ R_o8, X v 3) ≤ 36
      have hbi : ∑ v ∈ R_bi, X v 3 = 0 := sum_eq_zero fun v hv => by
        have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
        have hvB : v ∈ B0b.1 := (mem_filter.mp hv).2
        dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
        · rw [if_pos h0]
        · rw [if_neg h0]; by_cases hvS : v ∈ Slast
          · rw [if_pos hvS, if_pos hvB]; rfl
          · rw [if_neg hvS]; by_cases h1' : need v = 1
            · rw [if_pos h1']; rfl
            · rw [if_neg h1', if_pos hvB]; rfl
      have hsl : ∑ v ∈ R_sl, X v 3 ≤ 6 * R_sl.card := by
        calc ∑ v ∈ R_sl, X v 3 ≤ ∑ _v ∈ R_sl, 6 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∈ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_pos hvS, if_neg hvB]; decide
          _ = 6 * R_sl.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have ho8 : ∑ v ∈ R_o8, X v 3 ≤ 7 * R_o8.card := by
        calc ∑ v ∈ R_o8, X v 3 ≤ ∑ _v ∈ R_o8, 7 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∉ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_neg hvS]; by_cases h1' : need v = 1
                · rw [if_pos h1']; decide
                · rw [if_neg h1', if_neg hvB]; decide
          _ = 7 * R_o8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    ·
      change (∑ v ∈ R_bi, X v 4) + (∑ v ∈ R_sl, X v 4) + (∑ v ∈ R_o8, X v 4) ≤ 36
      have hbi : ∑ v ∈ R_bi, X v 4 ≤ (if 1 ≤ (R_bi ∩ Slast).card then 8 else 9 * R_bi.card) := by
        split_ifs with h1
        · obtain ⟨u, hu⟩ := card_pos.mp h1
          have hRbi_eq : R_bi = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hu).1) (by rw [card_singleton]; omega)).symm
          rw [hRbi_eq, sum_singleton]
          have huq : u ≠ q0 := (mem_erase.mp (mem_filter.mp (mem_inter.mp hu).1).1).1
          have huS : u ∈ Slast := (mem_inter.mp hu).2
          have huB : u ∈ B0b.1 := (mem_filter.mp (mem_inter.mp hu).1).2
          dsimp only [X]; rw [if_neg huq]; by_cases h0 : need u = 0
          · rw [if_pos h0]; omega
          · rw [if_neg h0, if_pos huS, if_pos huB]; decide
        · calc ∑ v ∈ R_bi, X v 4 ≤ ∑ _v ∈ R_bi, 9 := sum_le_sum fun v hv => by
                have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
                dsimp only [X]; rw [if_neg hvq]; split_ifs <;> decide
            _ = 9 * R_bi.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsl : ∑ v ∈ R_sl, X v 4 ≤ 6 * R_sl.card := by
        calc ∑ v ∈ R_sl, X v 4 ≤ ∑ _v ∈ R_sl, 6 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∈ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_pos hvS, if_neg hvB]; decide
          _ = 6 * R_sl.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have ho8 : ∑ v ∈ R_o8, X v 4 ≤ 7 * R_o8.card := by
        calc ∑ v ∈ R_o8, X v 4 ≤ ∑ _v ∈ R_o8, 7 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∉ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_neg hvS]; by_cases h1' : need v = 1
                · rw [if_pos h1']; decide
                · rw [if_neg h1', if_neg hvB]; decide
          _ = 7 * R_o8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      split_ifs at hbi <;> rcases hbi_o8_le4 with h | h <;> omega
    ·
      change (∑ v ∈ R_bi, X v 5) + (∑ v ∈ R_sl, X v 5) + (∑ v ∈ R_o8, X v 5) ≤ 36
      have hbi : ∑ v ∈ R_bi, X v 5 ≤ (if 1 ≤ (R_bi ∩ Slast).card then 8 else 9 * R_bi.card) := by
        split_ifs with h1
        · obtain ⟨u, hu⟩ := card_pos.mp h1
          have hRbi_eq : R_bi = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hu).1) (by rw [card_singleton]; omega)).symm
          rw [hRbi_eq, sum_singleton]
          have huq : u ≠ q0 := (mem_erase.mp (mem_filter.mp (mem_inter.mp hu).1).1).1
          have huS : u ∈ Slast := (mem_inter.mp hu).2
          have huB : u ∈ B0b.1 := (mem_filter.mp (mem_inter.mp hu).1).2
          dsimp only [X]; rw [if_neg huq]; by_cases h0 : need u = 0
          · rw [if_pos h0]; omega
          · rw [if_neg h0, if_pos huS, if_pos huB]; decide
        · calc ∑ v ∈ R_bi, X v 5 ≤ ∑ _v ∈ R_bi, 9 := sum_le_sum fun v hv => by
                have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
                dsimp only [X]; rw [if_neg hvq]; split_ifs <;> decide
            _ = 9 * R_bi.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hsl : ∑ v ∈ R_sl, X v 5 ≤ 6 * R_sl.card := by
        calc ∑ v ∈ R_sl, X v 5 ≤ ∑ _v ∈ R_sl, 6 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∈ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_pos hvS, if_neg hvB]; decide
          _ = 6 * R_sl.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have ho8 : ∑ v ∈ R_o8, X v 5 ≤ 7 * R_o8.card := by
        calc ∑ v ∈ R_o8, X v 5 ≤ ∑ _v ∈ R_o8, 7 := sum_le_sum fun v hv => by
              have hvq : v ≠ q0 := (mem_erase.mp (mem_filter.mp hv).1).1
              have hvB : v ∉ B0b.1 := (mem_filter.mp hv).2.1
              have hvS : v ∉ Slast := (mem_filter.mp hv).2.2
              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
              · rw [if_pos h0]; omega
              · rw [if_neg h0, if_neg hvS]; by_cases h1' : need v = 1
                · rw [if_pos h1']; decide
                · rw [if_neg h1', if_neg hvB]; decide
          _ = 7 * R_o8.card := by rw [sum_const, smul_eq_mul, mul_comm]
      split_ifs at hbi <;> rcases hbi_o8_le4 with h | h <;> omega
  have hX_zero_outside_Out : ∀ v j, v ∉ Out → X v j = 0 := fun v j hno => by
    have hvq : v ≠ q0 := fun h => hno (h ▸ hq0_Out)
    have hv12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hno (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    have h0 := hv_ne_b12_nd0 v hvq hv12
    dsimp only [X]; rw [if_neg hvq, if_pos h0]
  let evenFree : Fin 6 → ℕ := fun j => if j = 0 then 3 else if j = 1 ∨ j = 2 then 13 else 9
  have hX_flow := exists_static_staircase_pairgroup_of_int_frac need forb (fun _ => ∅) sc evenFree 12 (by omega) X
    hX_le12 hX_forb (fun _ => by simp) hX_dem
    (fun j b hb => by
      dsimp only [evenFree, cumCap]
      by_cases hj0 : j = 0
      · subst hj0
        have hsum_le12 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v 0) ≤ b), X v 0 ≤
            if b < 3 then 0 else 12 := by
          split_ifs with hb3'
          · refine le_of_eq (sum_eq_zero fun v hv => ?_)
            have hle := (mem_filter.mp hv).2
            by_cases hx0 : X v 0 = 0; exact hx0
            have hvq : v = q0 := by by_contra h; dsimp only [X] at hx0; rw [if_neg h] at hx0; split_ifs at hx0 <;> first | omega | simp [p35XSlIn, p35XSlOut, p35XNd1, p35XOutIn, p35XOutOut] at hx0
            have hsc3 : sc v 0 = 3 := by dsimp only [sc]; rw [if_neg hx0, if_pos hvq, if_pos rfl]
            omega
          · calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v 0) ≤ b), X v 0
                ≤ ∑ v : Fin 13, X v 0 := sum_le_sum_of_subset (subset_univ _)
              _ = X q0 0 := sum_eq_single q0 (fun v _ hvq => by dsimp only [X]; rw [if_neg hvq]; split_ifs <;> rfl) (fun h => absurd (mem_univ _) h)
              _ = 12 := by simp [X]
        split_ifs at hsum_le12 ⊢ <;> omega
      · by_cases hb2 : b < 2
        · have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v j) ≤ b), X v j = 0 := by
            refine sum_eq_zero fun v hv => ?_
            have hle := (mem_filter.mp hv).2
            by_cases hx0 : X v j = 0; exact hx0
            have hsc2 : 2 ≤ sc v j := by dsimp only [sc]; rw [if_neg hx0]; split_ifs <;> omega
            omega
          rw [h0]; exact Nat.zero_le _
        · by_cases hb3' : b = 2
          · subst hb3'
            have hle24 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v j) ≤ 2), X v j ≤ 24 := by
              have hsub : (Finset.univ.filter fun v : Fin 13 => min 13 (sc v j) ≤ 2) ⊆
                  (Finset.univ.filter fun v : Fin 13 => X v j = 0) ∪
                  (if j = 3 then (Out.erase q0) ∩ Slast else (Out.erase q0) ∩ B0b.1) := by
                intro v hv
                by_cases hx0 : X v j = 0
                · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx0⟩)
                · refine mem_union_right _ ?_
                  have hle := (mem_filter.mp hv).2
                  have hvq : v ≠ q0 := fun h => by
                    have h4 : sc v j = 4 := by dsimp only [sc]; rw [if_neg hx0, if_pos h, if_neg hj0]
                    omega
                  have hvO : v ∈ Out := by by_contra h; exact hx0 (hX_zero_outside_Out v j h)
                  have hvR : v ∈ Out.erase q0 := mem_erase.mpr ⟨hvq, hvO⟩
                  have hsc2 : (v ∈ Slast ∧ v ∉ B0b.1 ∧ j = 3) ∨ (v ∈ B0b.1 ∧ (j = 1 ∨ j = 2)) := by
                    dsimp only [sc] at hle; rw [if_neg hx0, if_neg hvq] at hle
                    by_contra hnot; rw [if_neg hnot] at hle; omega
                  rcases hsc2 with ⟨hS, _, rfl⟩ | ⟨hB, hj12⟩
                  · rw [if_pos rfl]; exact mem_inter.mpr ⟨hvR, hS⟩
                  · rw [if_neg (by rcases hj12 with rfl | rfl <;> decide)]; exact mem_inter.mpr ⟨hvR, hB⟩
              calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v j) ≤ 2), X v j
                  ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin 13 => X v j = 0) ∪
                      (if j = 3 then (Out.erase q0) ∩ Slast else (Out.erase q0) ∩ B0b.1), X v j := sum_le_sum_of_subset hsub
                _ ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin 13 => X v j = 0), X v j) +
                    (∑ v ∈ (if j = 3 then (Out.erase q0) ∩ Slast else (Out.erase q0) ∩ B0b.1), X v j) := sum_union_le_nat _ _ _
                _ = ∑ v ∈ (if j = 3 then (Out.erase q0) ∩ Slast else (Out.erase q0) ∩ B0b.1), X v j := by
                    rw [sum_eq_zero (fun v hv => (mem_filter.mp hv).2), zero_add]
                _ ≤ 24 := by
                    split_ifs with hj3
                    · subst hj3
                      calc ∑ v ∈ (Out.erase q0) ∩ Slast, X v 3 ≤ ∑ _v ∈ (Out.erase q0) ∩ Slast, 6 :=
                            sum_le_sum fun v hv => by
                              have hvq : v ≠ q0 := (mem_erase.mp (mem_inter.mp hv).1).1
                              have hvS : v ∈ Slast := (mem_inter.mp hv).2
                              dsimp only [X]; rw [if_neg hvq]; by_cases h0 : need v = 0
                              · rw [if_pos h0]; omega
                              · rw [if_neg h0, if_pos hvS]; split_ifs <;> decide
                        _ = 6 * ((Out.erase q0) ∩ Slast).card := by rw [sum_const, smul_eq_mul, mul_comm]
                        _ ≤ 6 * Slast.card := Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
                        _ ≤ 24 := by change 6 * (colorSupp c3 c_last).card ≤ 24; omega
                    · calc ∑ v ∈ (Out.erase q0) ∩ B0b.1, X v j ≤ ∑ _v ∈ (Out.erase q0) ∩ B0b.1, 12 :=
                            sum_le_sum fun v _ => hX_le12 v j
                        _ = 12 * ((Out.erase q0) ∩ B0b.1).card := by rw [sum_const, smul_eq_mul, mul_comm]
                        _ ≤ 24 := by omega
            have hcb : 2 ≤ if 2 < (if j = 0 then 3 else if j = 1 ∨ j = 2 then 13 else 9) then 2 else 13 := by split_ifs <;> omega
            omega
          · by_cases hb4' : b = 3
            · subst hb4'
              have hle36 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v j) ≤ 3), X v j ≤ 36 := by
                have hsub : (Finset.univ.filter fun v : Fin 13 => min 13 (sc v j) ≤ 3) ⊆
                    (Finset.univ.filter fun v : Fin 13 => X v j = 0) ∪ (Out.erase q0) := by
                  intro v hv
                  by_cases hx0 : X v j = 0
                  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx0⟩)
                  · refine mem_union_right _ ?_
                    have hle := (mem_filter.mp hv).2
                    have hvq : v ≠ q0 := fun h => by
                      have h4 : sc v j = 4 := by dsimp only [sc]; rw [if_neg hx0, if_pos h, if_neg hj0]
                      omega
                    exact mem_erase.mpr ⟨hvq, by by_contra h; exact hx0 (hX_zero_outside_Out v j h)⟩
                calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v j) ≤ 3), X v j
                    ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin 13 => X v j = 0), X v j) +
                      (∑ v ∈ Out.erase q0, X v j) := (sum_le_sum_of_subset hsub).trans (sum_union_le_nat _ _ _)
                  _ ≤ 36 := by rw [sum_eq_zero (fun v hv => (mem_filter.mp hv).2), zero_add]; exact hOut_er_sum j hj0
              have hcb : 3 ≤ if 3 < (if j = 0 then 3 else if j = 1 ∨ j = 2 then 13 else 9) then 3 else 13 := by split_ifs <;> omega
              omega
            · have htot48 : ∑ v : Fin 13, X v j ≤ 48 := by
                have hsub : Finset.univ ⊆ (Finset.univ \ Out) ∪ insert q0 (Out.erase q0) := fun v _ => by
                  by_cases hvO : v ∈ Out
                  · exact mem_union_right _ (by rw [insert_erase hq0_Out]; exact hvO)
                  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hvO⟩)
                calc ∑ v : Fin 13, X v j
                    ≤ (∑ v ∈ Finset.univ \ Out, X v j) + ∑ v ∈ insert q0 (Out.erase q0), X v j :=
                      (sum_le_sum_of_subset hsub).trans (sum_union_le_nat _ _ _)
                  _ = X q0 j + ∑ v ∈ Out.erase q0, X v j := by
                      rw [sum_eq_zero (fun v hv => hX_zero_outside_Out v j (mem_sdiff.mp hv).2), zero_add,
                          sum_insert (notMem_erase _ _)]
                  _ ≤ 48 := by have := hX_le12 q0 j; have := hOut_er_sum j hj0; omega
              have hle : ∑ v ∈ Finset.univ.filter (fun v => min 13 (sc v j) ≤ b), X v j ≤ 48 :=
                (sum_le_sum_of_subset (subset_univ _)).trans htot48
              have hcb : 4 ≤ if b < (if j = 0 then 3 else if j = 1 ∨ j = 2 then 13 else 9) then b else 13 := by split_ifs <;> omega
              omega)
  obtain ⟨Sch, hSch_card, hSch_disj, _, hSch_cap⟩ := hX_flow
  let A (j : Fin 6) : Block13 := Finset.univ.filter fun v => j ∈ Sch v
  have hprec := build_precover_dynamic_future_even L (colorSupp c8) cols6 hcols6_inj need A
    (fun j => disjoint_left.mpr fun v hvA hvS =>
      disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩))
    (fun v => by
      have : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) = Sch v := by ext j; simp [A]
      rw [this, hSch_card v])
    (fun j => by
      have hU : (Finset.univ \ colorSupp c8 (cols6 j)).card = if j = 0 then 4 else if j = 1 ∨ j = 2 then 9 else 10 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hS8_card j]; split_ifs <;> omega
      have hsc_pos : ∀ v ∈ A j, 0 < X v j := fun v hvA => by
        by_contra h0
        have hsc0 : sc v j = 0 := by dsimp only [sc]; rw [if_pos (by omega)]
        have hcap0 := hSch_cap j 0
        change ((A j).filter fun v => sc v j ≤ 0).card ≤ _ at hcap0
        have hcc0 : cumCap evenFree j 0 = 0 := by dsimp only [cumCap, evenFree]; split_ifs <;> omega
        rw [hcc0] at hcap0
        have hpos : 0 < ((A j).filter fun v => sc v j ≤ 0).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvA, by omega⟩⟩
        omega
      by_cases hj12 : j = 1 ∨ j = 2
      · have hj0 : j ≠ 0 := by rcases hj12 with rfl | rfl <;> decide
        have hU9 : (Finset.univ \ colorSupp c8 (cols6 j)).card = 9 := by
          rw [hU, if_neg hj0, if_pos hj12]
        refine exists_staircase_enum (A j)
          (fun v => avail v j - min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1))
          (fun b => by
            have hsub : (A j).filter (fun v => avail v j -
                min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1) ≤ b) ⊆
                (A j).filter (fun v => sc v j ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hs := hsc_sound v j (hsc_pos v hvA); exact mem_filter.mpr ⟨hvA, by omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap j b)
            have hcc : cumCap evenFree j b = b + (if 13 ≤ b then 1 else 0) := by
              simp only [cumCap, evenFree, hj0, hj12, ite_true, ite_false]; split_ifs <;> omega
            rw [hcc] at h1
            by_cases hb13 : b < 13
            · rw [if_neg (by omega)] at h1; omega
            · have hA13 : ((A j).filter fun v => avail v j -
                  min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1) ≤ b).card ≤ 13 :=
                (card_le_univ _).trans (by simp)
              omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun i => by
            have h1 := hfsc i
            have hodd : ¬ (Finset.univ \ colorSupp c8 (cols6 j)).card % 2 = 0 := by rw [hU9]; omega
            rw [if_neg hodd]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 6 => t'.1 < j.1 ∧ f i ∉ colorSupp c8 (cols6 t')).card
                (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => j.1 < t'.1 ∧ f i ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 6 => t'.1 < j.1 ∧ f i ∉ colorSupp c8 (cols6 t')).card (need (f i) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (colorSupp c8 (cols6 j))).card =
                avail (f i) j := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (Nat.succ_pos i.1) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f i) j)))⟩
      · have hUev : (Finset.univ \ colorSupp c8 (cols6 j)).card % 2 = 0 := by
          rw [hU]; split_ifs <;> first | rfl | exact absurd ‹_› hj12
        refine exists_staircase_enum_even (A j) (Finset.univ \ colorSupp c8 (cols6 j))
          (fun v => avail v j - min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1))
          (fun v hvA => mem_sdiff.mpr ⟨mem_univ _, fun hvS =>
            disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩)⟩)
          hUev
          (fun b hb => by
            have hsub : (A j).filter (fun v => avail v j -
                min (Finset.univ.filter fun j' : Fin 6 => j'.1 < j.1 ∧ v ∉ colorSupp c8 (cols6 j')).card (need v - 1) ≤ b) ⊆
                (A j).filter (fun v => sc v j ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hs := hsc_sound v j (hsc_pos v hvA); exact mem_filter.mpr ⟨hvA, by omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap j b)
            dsimp only [evenFree, cumCap] at h1
            rw [hU] at hb; split_ifs at h1 hb <;> first | omega | exact absurd ‹_› hj12)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun i => by
            have h1 := hfsc i
            rw [if_pos hUev]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 6 => t'.1 < j.1 ∧ f i ∉ colorSupp c8 (cols6 t')).card
                (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => j.1 < t'.1 ∧ f i ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 6 => t'.1 < j.1 ∧ f i ∉ colorSupp c8 (cols6 t')).card (need (f i) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (colorSupp c8 (cols6 j))).card =
                avail (f i) j := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            have hU2 : 2 ≤ (Finset.univ \ colorSupp c8 (cols6 j)).card := by
              rw [hU]; split_ifs <;> omega
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (by omega) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f i) j)))⟩)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_empty, hN0_cov⟩ := hprec
  have hN0_last : N0 7 = ∅ := hN0_empty 7 fun j h => by have := congrArg Fin.val h; dsimp only [cols6] at this; omega
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c8 A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c8 A) e he).symm.mono_left (fun x hx => mem_colorSupp.mpr ⟨A, rfl, hx⟩)
  have hrem_le : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v := fun v => by
    have hc := hN0_cov v
    have hpart : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card = d2 v := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  exact close_of_k_sweep_star L hMcore 8 (by omega) c8 hc8_prop 7 q0
    (fun A hAc hqA => hq0_nsl (hS8_7 ▸ mem_colorSupp.mpr ⟨A, hAc, hqA⟩))
    (by
      have heq : (Finset.univ.filter fun v : Fin 13 => ∃ A : ↑L3, c8 A = 7 ∧ v ∈ A.1) = Slast := by
        rw [← hS8_7]; ext v; simp [mem_colorSupp]
      rw [heq]; change (colorSupp c3 c_last).card < 14 - 8; omega)
    N0 hN0_sub hN0_match hN0_disjB hN0_last
    (by have h1 := hrem_le q0; dsimp only [need] at h1; rw [if_pos rfl] at h1; omega)
    (fun v hvq => by have h1 := hrem_le v; dsimp only [need] at h1; rw [if_neg hvq] at h1; split_ifs at h1 <;> omega)
    (fun A hAc v hv => by
      have h1 := hrem_le v
      have hsl : v ∈ Slast := hS8_7 ▸ mem_colorSupp.mpr ⟨A, hAc, hv⟩
      have hvq : v ≠ q0 := fun h => hq0_nsl (h ▸ hsl)
      dsimp only [need] at h1; rw [if_neg hvq, if_pos hsl] at h1; omega)
set_option maxHeartbeats 2400000 in
private lemma close_k7_max4_P35_case1 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c_last : Fin 7) (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_last) (hc1l : c1 ≠ c_last)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (hw0 : (colorSupp c3 c0).card = 12)
    (hw1 : (colorSupp c3 c1).card = 12)
    (cAct : Fin 4 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c1 ∧ cAct i ≠ c_last)
    (hAct_w : ∀ i : Fin 4, (colorSupp c3 (cAct i)).card = if i.1 < 2 then 4 else 3)
    (hAct_sz1 : ∀ i : Fin 4, (Finset.univ.filter fun X => c3 X = cAct i).card = 1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (honly1 : ∀ q0 q1, Finset.univ \ colorSupp c3 c0 = {q0} → Finset.univ \ colorSupp c3 c1 = {q1} → ¬ (q0 = q1 ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => q0 ∈ b).card = 0)) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) : ℕ := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hU0_card : (Finset.univ \ colorSupp c3 c0).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw0]
  obtain ⟨q0, hq0_eq⟩ := card_eq_one.mp hU0_card
  have hq0_not0 : q0 ∉ colorSupp c3 c0 := (mem_sdiff.mp (hq0_eq ▸ mem_singleton_self q0)).2
  have hne_q0_in0 : ∀ v : Fin 13, v ≠ q0 → v ∈ colorSupp c3 c0 := fun v hvq => by
    by_contra hnot
    have hm : v ∈ Finset.univ \ colorSupp c3 c0 := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    rw [hq0_eq, mem_singleton] at hm; exact hvq hm
  have hU1_card : (Finset.univ \ colorSupp c3 c1).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw1]
  obtain ⟨q1, hq1_eq⟩ := card_eq_one.mp hU1_card
  have hq1_not1 : q1 ∉ colorSupp c3 c1 := (mem_sdiff.mp (hq1_eq ▸ mem_singleton_self q1)).2
  have hne_q1_in1 : ∀ v : Fin 13, v ≠ q1 → v ∈ colorSupp c3 c1 := fun v hvq => by
    by_contra hnot
    have hm : v ∈ Finset.univ \ colorSupp c3 c1 := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
    rw [hq1_eq, mem_singleton] at hm; exact hvq hm
  let Slast := colorSupp c3 c_last
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  have hOut_le6 : Out.card ≤ 6 := by
    have h12 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    have hu : (b₁ ∪ b₂).card ≥ 7 := by have := card_union_add_card_inter b₁ b₂; omega
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last :=
    (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  have hBl_3 : Bl.1.card = 3 := by rw [← hSlast_eq]; exact hBl_w3
  have hBl_out_ge1 : 1 ≤ (Out ∩ Slast).card := by
    have hne1 : Bl.1 ≠ b₁ := fun h => by rw [h, hb1c] at hBl_3; omega
    have hne2 : Bl.1 ≠ b₂ := fun h => by rw [h, hb2c] at hBl_3; omega
    have h1 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₁ hb1L hne1
    have h2 := hlin Bl.1 (mem_filter.mp Bl.2).1 b₂ hb2L hne2
    have hpart : (Out ∩ Bl.1).card + ((b₁ ∪ b₂) ∩ Bl.1).card = 3 := by
      have hd : Disjoint (Out ∩ Bl.1) ((b₁ ∪ b₂) ∩ Bl.1) := disjoint_left.mpr fun v a b =>
        (mem_sdiff.mp (mem_inter.mp a).1).2 (mem_inter.mp b).1
      have hu : (Out ∩ Bl.1) ∪ ((b₁ ∪ b₂) ∩ Bl.1) = Bl.1 := by
        ext v; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂ <;> simp [h1, h2]
      rw [← card_union_of_disjoint hd, hu, hBl_3]
    have hub : ((b₁ ∪ b₂) ∩ Bl.1).card ≤ (Bl.1 ∩ b₁).card + (Bl.1 ∩ b₂).card := by
      have hsub : (b₁ ∪ b₂) ∩ Bl.1 ⊆ (Bl.1 ∩ b₁) ∪ (Bl.1 ∩ b₂) := fun v hv => by
        rcases mem_union.mp (mem_inter.mp hv).1 with a | b
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, a⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hv).2, b⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    rw [hSlast_eq]; omega
  have hAct01_eq_b12 : colorSupp c3 (cAct 0) ∪ colorSupp c3 (cAct 1) = b₁ ∪ b₂ := by
    have h01 : ∀ i : Fin 4, i.1 < 2 → colorSupp c3 (cAct i) = b₁ ∨ colorSupp c3 (cAct i) = b₂ := fun i hi => by
      obtain ⟨Bi, hBi_eq⟩ := card_eq_one.mp (hAct_sz1 i)
      have hBi_c : c3 Bi = cAct i :=
        (mem_filter.mp (show Bi ∈ Finset.univ.filter (fun X => c3 X = cAct i) by rw [hBi_eq]; simp)).2
      have hSi : colorSupp c3 (cAct i) = Bi.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct i) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hBi_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨Bi, hBi_c, hv⟩⟩
      have hBi4 : Bi.1.card = 4 := by rw [← hSi, hAct_w i, if_pos hi]
      rw [hSi]
      by_cases e1 : Bi.1 = b₁; exact Or.inl e1
      by_cases e2 : Bi.1 = b₂; exact Or.inr e2
      have := hb3 Bi.1 (mem_filter.mp Bi.2).1 e1 e2; omega
    have hneS : colorSupp c3 (cAct 0) ≠ colorSupp c3 (cAct 1) := by
      intro heq
      obtain ⟨B0, hB0_eq⟩ := card_eq_one.mp (hAct_sz1 0)
      obtain ⟨B1, hB1_eq⟩ := card_eq_one.mp (hAct_sz1 1)
      have hB0c : c3 B0 = cAct 0 := (mem_filter.mp (show B0 ∈ _ by rw [hB0_eq]; simp)).2
      have hB1c : c3 B1 = cAct 1 := (mem_filter.mp (show B1 ∈ _ by rw [hB1_eq]; simp)).2
      have hS0 : colorSupp c3 (cAct 0) = B0.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct 0) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hB0_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨B0, hB0c, hv⟩⟩
      have hS1 : colorSupp c3 (cAct 1) = B1.1 := by
        ext v; simp only [mem_colorSupp]
        exact ⟨fun ⟨A, hAc, hv⟩ => by
          have hAm : A ∈ Finset.univ.filter (fun X => c3 X = cAct 1) := mem_filter.mpr ⟨mem_univ _, hAc⟩
          rw [hB1_eq, mem_singleton] at hAm; exact hAm ▸ hv, fun hv => ⟨B1, hB1c, hv⟩⟩
      have hBeq : B0 = B1 := Subtype.ext (hS0.symm.trans (heq.trans hS1))
      exact absurd (hcAct_inj (hB0c.symm.trans ((congrArg c3 hBeq).trans hB1c))) (by decide)
    rcases h01 0 (by decide) with e0 | e0 <;> rcases h01 1 (by decide) with e1 | e1
    · exact absurd (e0.trans e1.symm) hneS
    · rw [e0, e1]
    · rw [e0, e1, union_comm]
    · exact absurd (e0.trans e1.symm) hneS
  have hd3_ge_cols : ∀ (v : Fin 13) (C : Finset (Fin 7)),
      (∀ c ∈ C, v ∈ colorSupp c3 c) → C.card ≤ d3 v := by
    intro v C hC
    let pick (c : Fin 7) : Block13 := if h : c ∈ C then (mem_colorSupp.mp (hC c h)).choose.1 else ∅
    have hmaps : ∀ c ∈ C, pick c ∈ L3.filter fun b => v ∈ b := fun c hc => by
      simp only [pick, dif_pos hc]
      exact mem_filter.mpr ⟨(mem_colorSupp.mp (hC c hc)).choose.2, (mem_colorSupp.mp (hC c hc)).choose_spec.2⟩
    have hinj : Set.InjOn pick (C : Set (Fin 7)) := fun c1 h1 c2 h2 heq => by
      have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
      dsimp only [pick] at heq; rw [dif_pos h1', dif_pos h2'] at heq
      have hA1 := (mem_colorSupp.mp (hC c1 h1')).choose_spec.1
      have hA2 := (mem_colorSupp.mp (hC c2 h2')).choose_spec.1
      exact hA1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hA2)
    exact card_le_card_of_injOn pick hmaps hinj
  have hBl_hit_act : ∀ i : Fin 4, (Bl.1 ∩ colorSupp c3 (cAct i)).Nonempty := fun i => by
    have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
      ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
    obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att
      (cAct i) (hcAct_ne i).2.2
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
  have hAct_hit_act : ∀ i j : Fin 4, i ≠ j →
      (colorSupp c3 (cAct i) ∩ colorSupp c3 (cAct j)).Nonempty := fun i j hij => by
    obtain ⟨Bi, hBi_eq⟩ := card_eq_one.mp (hAct_sz1 i)
    have hBi_c : c3 Bi = cAct i := (mem_filter.mp (show Bi ∈ Finset.univ.filter (fun X => c3 X = cAct i) by rw [hBi_eq]; simp)).2
    have hBi_att : L3.attach.filter (fun X => c3 X = cAct i) = {Bi} := by
      ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
      have := Finset.ext_iff.mp hBi_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
    obtain ⟨B, hBc, hne⟩ := non6col_singleton_hits_all c3 hc3 hno6 (cAct i) Bi hBi_att
      (cAct j) (fun h => hij (hcAct_inj h.symm))
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, mem_inter.mpr ⟨mem_colorSupp.mpr ⟨Bi, hBi_c, (mem_inter.mp hu).1⟩,
      mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
  have hcase2 : ¬ (q0 = q1 ∧ d3 q0 = 0) := honly1 q0 q1 hq0_eq hq1_eq
  have hq0_d3_ge1 : 1 ≤ d3 q0 := by
    by_cases h01 : q0 = q1
    · by_contra h0; exact hcase2 ⟨h01, by omega⟩
    · have h1 := hd3_ge_cols q0 {c1} (fun c hc => (mem_singleton.mp hc) ▸ hne_q1_in1 q0 h01)
      rw [card_singleton] at h1; exact h1
  let need (v : Fin 13) : ℕ :=
    if v = q0 then (if q0 ∈ Slast then d2 q0 - 6 else d2 q0 - 7)
    else if v ∈ Slast then d2 v - 5 else d2 v - 6
  let forb (v : Fin 13) : Finset (Fin 4) := Finset.univ.filter fun i => v ∈ colorSupp c3 (cAct i)
  have hv_other_forb_nd0 : ∀ v : Fin 13, v ≠ q0 → v ≠ q1 → ∀ i : Fin 4, i ∈ forb v → need v = 0 := by
    intro v hv0 hv1 i hi
    have hvi := (mem_filter.mp hi).2
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hv0]; split_ifs with hsl
    · have h4 := hd3_ge_cols v {c0, c1, cAct i, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hv0
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hv1
          · rcases mem_insert.mp hc with rfl | hc
            · exact hvi
            · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm, hc0l]),
          card_insert_of_notMem (by simp [(hcAct_ne i).2.1.symm, hc1l]),
          card_pair (hcAct_ne i).2.2] at h4
      dsimp only [d2, d3, L3] at h4 ⊢; omega
    · have h3 := hd3_ge_cols v {c0, c1, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hv0
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hv1
          · exact (mem_singleton.mp hc) ▸ hvi)
      rw [card_insert_of_notMem (by simp [hc01, (hcAct_ne i).1.symm]),
          card_pair (hcAct_ne i).2.1.symm] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
  have hv_other_nd_le : ∀ v : Fin 13, v ≠ q0 → v ≠ q1 → need v ≤ (if v ∈ Slast then 1 else 2) := by
    intro v hv0 hv1
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    dsimp only [need]; rw [if_neg hv0]; split_ifs with hsl
    · have h3 := hd3_ge_cols v {c0, c1, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hv0
        · rcases mem_insert.mp hc with rfl | hc
          · exact hne_q1_in1 v hv1
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [hc01, hc0l]), card_pair hc1l] at h3
      dsimp only [d2, d3, L3] at h3 ⊢; omega
    · have h2 := hd3_ge_cols v {c0, c1} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q0_in0 v hv0
        · exact (mem_singleton.mp hc) ▸ hne_q1_in1 v hv1)
      rw [card_pair hc01] at h2
      dsimp only [d2, d3, L3] at h2 ⊢; omega
  have hq0_d2_le10 : d2 q0 ≤ 10 := by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q0
    dsimp only [d2, d3, L3] at hq0_d3_ge1 ⊢; omega
  have hq0_nd_le3 : q0 ≠ q1 → need q0 ≤ 3 := fun h01 => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q0
    dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
    · have h2 := hd3_ge_cols q0 {c1, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | h
        · exact hne_q1_in1 q0 h01
        · exact (mem_singleton.mp h) ▸ hsl)
      rw [card_pair hc1l] at h2; dsimp only [d2, d3, L3] at h2 ⊢; omega
    · dsimp only [d2, d3, L3] at hq0_d3_ge1 ⊢; omega
  have hq0_b12_nd0_ne : q0 ≠ q1 → q0 ∈ b₁ ∪ b₂ → need q0 = 0 := fun h01 hq12 => by
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 q0
    have hd4_pos : 1 ≤ d4 q0 := by
      rcases mem_union.mp hq12 with h1 | h2
      · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
      · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
    rw [← hAct01_eq_b12] at hq12
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, q0 ∈ colorSupp c3 (cAct i) := by
      rcases mem_union.mp hq12 with h0 | h1; exact ⟨0, h0⟩; exact ⟨1, h1⟩
    dsimp only [need]; rw [if_pos rfl]; split_ifs with hsl
    · have h3 := hd3_ge_cols q0 {c1, cAct i, c_last} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q1_in1 q0 h01
        · rcases mem_insert.mp hc with rfl | hc
          · exact hi
          · exact (mem_singleton.mp hc) ▸ hsl)
      rw [card_insert_of_notMem (by simp [(hcAct_ne i).2.1.symm, hc1l]), card_pair (hcAct_ne i).2.2] at h3
      dsimp only [d2, d3, d4, L3] at h3 hd4_pos ⊢; omega
    · have h2 := hd3_ge_cols q0 {c1, cAct i} (fun c hc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact hne_q1_in1 q0 h01
        · exact (mem_singleton.mp hc) ▸ hi)
      rw [card_pair (hcAct_ne i).2.1.symm] at h2
      dsimp only [d2, d3, d4, L3] at h2 hd4_pos ⊢; omega
  let X (v : Fin 13) (i : Fin 4) : ℕ :=
    if i ∈ forb v then 0
    else if v = q0 ∨ v = q1 then
      if (forb v).card = 0 then 3 * need v
      else if (forb v).card = 1 then 4 * need v
      else if (forb v).card = 2 then 6 * need v
      else 0
    else
      if need v = 2 then 6
      else if need v = 1 then (if i.1 < 2 then 0 else 6)
      else 0
  have hq_forb_nd_bd : ∀ v : Fin 13, v = q0 ∨ v = q1 →
      (forb v).card * 2 + (if v = q0 ∧ q0 = q1 then 0 else 2) +
      (if v ∈ Slast then 2 else 0) + (if v ∈ b₁ ∪ b₂ then 1 else 0) + d2 v ≤ 12 := by
    intro v hvq
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hd4_ge : (if v ∈ b₁ ∪ b₂ then 1 else 0) ≤ d4 v := by
      split_ifs with h12'
      · rcases mem_union.mp h12' with h1 | h2
        · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
        · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
      · exact Nat.zero_le _
    let Cact : Finset (Fin 7) := (forb v).image cAct
    have hCact_card : Cact.card = (forb v).card := card_image_of_injective _ hcAct_inj
    let Cext : Finset (Fin 7) := Cact ∪
      (if v = q0 ∧ q0 = q1 then ∅ else if v = q0 then {c1} else {c0}) ∪
      (if v ∈ Slast then {c_last} else ∅)
    have hCext_in : ∀ c ∈ Cext, v ∈ colorSupp c3 c := fun c hc => by
      rcases mem_union.mp hc with h1 | h2
      · rcases mem_union.mp h1 with ha | hb
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha; exact (mem_filter.mp hi).2
        · split_ifs at hb with h01 h0
          · exact absurd hb (notMem_empty _)
          · rw [mem_singleton.mp hb]; exact h0 ▸ hne_q1_in1 q0 (fun h => h01 ⟨h0, h⟩)
          · rw [mem_singleton.mp hb]; exact hne_q0_in0 v h0
      · split_ifs at h2 with hsl
        · rw [mem_singleton.mp h2]; exact hsl
        · exact absurd h2 (notMem_empty _)
    have hdj1 : Disjoint Cact (if v = q0 ∧ q0 = q1 then ∅ else if v = q0 then {c1} else {c0}) :=
      disjoint_left.mpr fun c ha hb => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        split_ifs at hb
        · exact notMem_empty _ hb
        · exact (hcAct_ne i).2.1 (mem_singleton.mp hb)
        · exact (hcAct_ne i).1 (mem_singleton.mp hb)
    have hdj2 : Disjoint (Cact ∪ (if v = q0 ∧ q0 = q1 then ∅ else if v = q0 then {c1} else {c0}))
        (if v ∈ Slast then {c_last} else ∅) :=
      disjoint_left.mpr fun c ha hb => by
        split_ifs at hb with hsl
        · have hcl : c = c_last := mem_singleton.mp hb
          rcases mem_union.mp ha with h1 | h2
          · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact (hcAct_ne i).2.2 hcl
          · split_ifs at h2
            · exact notMem_empty _ h2
            · exact hc1l (mem_singleton.mp h2 ▸ hcl)
            · exact hc0l (mem_singleton.mp h2 ▸ hcl)
        · exact notMem_empty _ hb
    have hCext_card : Cext.card = (forb v).card + (if v = q0 ∧ q0 = q1 then 0 else 1) + (if v ∈ Slast then 1 else 0) := by
      rw [card_union_of_disjoint hdj2, card_union_of_disjoint hdj1, hCact_card]
      congr 1; · congr 1; split_ifs <;> simp
      · split_ifs <;> simp
    have hd3_ge := hd3_ge_cols v Cext hCext_in
    rw [hCext_card] at hd3_ge
    dsimp only [d2, d3, d4, L3] at hd3_ge hd4_ge ⊢
    split_ifs at hd3_ge hd4_ge ⊢ <;> omega
  have hq_d2_le10 : ∀ v : Fin 13, v = q0 ∨ v = q1 → d2 v ≤ 10 := fun v hvq => by
    rcases hvq with hv0 | hv1
    · rw [hv0]; exact hq0_d2_le10
    · rw [hv1]; by_cases h01 : q0 = q1
      · exact h01 ▸ hq0_d2_le10
      · have hbd := hq_forb_nd_bd q1 (Or.inr rfl)
        rw [if_neg (fun h => h01 h.2)] at hbd; omega
  have hX_le12 : ∀ v i, X v i ≤ 12 := fun v i => by
    dsimp only [X]
    split_ifs with hf hvq hf0 hf1 hf2
    all_goals try omega
    · have hbd := hq_forb_nd_bd v hvq; have h10 := hq_d2_le10 v hvq
      by_cases hv0 : v = q0
      · subst hv0; dsimp only [need]; split_ifs at hbd ⊢ <;> omega
      · dsimp only [need]; rw [if_neg hv0]; split_ifs at hbd ⊢ <;> omega
    · have hbd := hq_forb_nd_bd v hvq; have h10 := hq_d2_le10 v hvq
      by_cases hv0 : v = q0
      · subst hv0; dsimp only [need]; split_ifs at hbd ⊢ <;> omega
      · dsimp only [need]; rw [if_neg hv0]; split_ifs at hbd ⊢ <;> omega
    · have hbd := hq_forb_nd_bd v hvq; have h10 := hq_d2_le10 v hvq
      by_cases hv0 : v = q0
      · subst hv0; dsimp only [need]; split_ifs at hbd ⊢ <;> omega
      · dsimp only [need]; rw [if_neg hv0]; split_ifs at hbd ⊢ <;> omega
  have hX_forb : ∀ v i, i ∈ forb v → X v i = 0 := fun v i hi => by dsimp only [X]; rw [if_pos hi]
  have hX_dem : ∀ v, 12 * need v ≤ ∑ i : Fin 4, X v i := by
    intro v
    by_cases hvq : v = q0 ∨ v = q1
    · have hbd := hq_forb_nd_bd v hvq
      have hsum_eq : ∑ i : Fin 4, X v i =
          (4 - (forb v).card) * (if (forb v).card = 0 then 3 * need v
            else if (forb v).card = 1 then 4 * need v
            else if (forb v).card = 2 then 6 * need v else 0) := by
        have hcomp : (Finset.univ \ forb v).card = 4 - (forb v).card := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        rw [← hcomp, ← smul_eq_mul, ← sum_const]
        symm
        calc ∑ i ∈ Finset.univ \ forb v, (if (forb v).card = 0 then 3 * need v
                else if (forb v).card = 1 then 4 * need v
                else if (forb v).card = 2 then 6 * need v else 0)
            = ∑ i ∈ Finset.univ \ forb v, X v i := sum_congr rfl fun i hi => by
                dsimp only [X]; rw [if_neg (mem_sdiff.mp hi).2, if_pos hvq]
          _ = ∑ i : Fin 4, X v i := sum_subset (subset_univ _) fun i _ hi => by
                have hif : i ∈ forb v := by by_contra h; exact hi (mem_sdiff.mpr ⟨mem_univ _, h⟩)
                exact hX_forb v i hif
      rw [hsum_eq]
      have hfc_le4 : (forb v).card ≤ 4 := (card_le_univ _).trans (by simp)
      split_ifs with hf0 hf1 hf2
      · rw [hf0]; omega
      · rw [hf1]; omega
      · rw [hf2]; omega
      · by_cases hv0 : v = q0
        · subst hv0; dsimp only [need]; split_ifs at hbd ⊢ <;> omega
        · dsimp only [need]; rw [if_neg hv0]; split_ifs at hbd ⊢ <;> omega
    · push Not at hvq
      by_cases h0 : need v = 0
      · rw [h0]; omega
      · have hnf : ∀ i : Fin 4, i ∉ forb v := fun i hi => h0 (hv_other_forb_nd0 v hvq.1 hvq.2 i hi)
        have hnd_le := hv_other_nd_le v hvq.1 hvq.2
        have hnd2 : need v = 1 ∨ need v = 2 := by split_ifs at hnd_le <;> omega
        simp only [Fin.sum_univ_four, X, if_neg (hnf _), if_neg (show ¬(v = q0 ∨ v = q1) by tauto)]
        rcases hnd2 with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
  let sc (v : Fin 13) (i : Fin 4) : ℕ :=
    if X v i = 0 then 0
    else if v ≠ q0 ∧ v ≠ q1 ∧ need v = 2 ∧ i.1 = 1 then 3
    else 4
  let avail (v : Fin 13) (i : Fin 4) : ℕ :=
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 (cAct i))).card
  have hbef_le_fin4 : ∀ (v : Fin 13) (i : Fin 4),
      (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card ≤ i.1 := by
    intro v i
    have hsub : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)) ⊆
        Finset.univ.filter fun j : Fin 4 => j.1 < i.1 := fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
    have hc : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1).card = i.1 := by
      have : (Finset.univ.filter fun j : Fin 4 => j.1 < i.1) = (Finset.range i.1).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists]
        exact ⟨fun hj => ⟨j.1, mem_range.mpr hj, rfl⟩, fun ⟨a, ha, hja⟩ => by subst hja; exact mem_range.mp ha⟩
      rw [this, card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)), card_attach, card_range]
    exact (card_le_card hsub).trans hc.le
  have hav_bonus : ∀ v i, i ∉ forb v →
      d2 v + (forb v).card + (if v ∈ Slast then 1 else 0) ≤ avail v i + (if i.1 < 2 then 4 else 3) := by
    intro v i hnf
    have hvnot : v ∉ colorSupp c3 (cAct i) := fun h => hnf (mem_filter.mpr ⟨mem_univ _, h⟩)
    let B_of (j : Fin 4) : Block13 :=
      if hj : j ∈ forb v then (mem_colorSupp.mp (mem_filter.mp hj).2).choose.1 else ∅
    let Fhit : Finset Block13 := (forb v).image B_of ∪ (if v ∈ Slast then {Bl.1} else ∅)
    have hB_in : ∀ j, (hj : j ∈ forb v) → ∃ hL3 : B_of j ∈ L3, v ∈ B_of j ∧ c3 ⟨B_of j, hL3⟩ = cAct j := fun j hj => by
      dsimp only [B_of]; rw [dif_pos hj]
      exact ⟨(mem_colorSupp.mp (mem_filter.mp hj).2).choose.2,
             (mem_colorSupp.mp (mem_filter.mp hj).2).choose_spec.2,
             (mem_colorSupp.mp (mem_filter.mp hj).2).choose_spec.1⟩
    have hB_inj : Set.InjOn B_of (forb v : Set (Fin 4)) := fun j1 h1 j2 h2 heq => by
      obtain ⟨_, _, c1⟩ := hB_in j1 (Finset.mem_coe.mp h1)
      obtain ⟨_, _, c2⟩ := hB_in j2 (Finset.mem_coe.mp h2)
      exact hcAct_inj (c1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans c2))
    have hdj_sl : Disjoint ((forb v).image B_of) (if v ∈ Slast then {Bl.1} else ∅) :=
      disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
        obtain ⟨_, _, hcj⟩ := hB_in j hj
        split_ifs at h2 with hsl
        · have hBeq : B_of j = Bl.1 := mem_singleton.mp h2
          exact (hcAct_ne j).2.2 (hcj.symm.trans ((congrArg c3 (Subtype.ext hBeq)).trans hBl_c))
        · exact notMem_empty _ h2
    have hFcard : Fhit.card = (forb v).card + (if v ∈ Slast then 1 else 0) := by
      rw [card_union_of_disjoint hdj_sl, card_image_of_injOn hB_inj]
      congr 1; split_ifs <;> simp
    have hFsub : Fhit ⊆ L3.filter fun b => v ∈ b := fun B hB => by
      rcases mem_union.mp hB with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
        obtain ⟨hL3, hvB, _⟩ := hB_in j hj
        exact mem_filter.mpr ⟨hL3, hvB⟩
      · split_ifs at h2 with hsl
        · rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hsl⟩
        · exact absurd h2 (notMem_empty _)
    have hFhit : ∀ B ∈ Fhit, (B ∩ colorSupp c3 (cAct i)).Nonempty := fun B hB => by
      rcases mem_union.mp hB with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp h1
        obtain ⟨hL3, _, hcj⟩ := hB_in j hj
        have hji : j ≠ i := fun h => hnf (h ▸ hj)
        have hSj_eq : colorSupp c3 (cAct j) = B_of j := by
          obtain ⟨Bj, hBj_eq⟩ := card_eq_one.mp (hAct_sz1 j)
          have hBeq : (⟨B_of j, hL3⟩ : ↑L3) = Bj := by
            have hm : (⟨B_of j, hL3⟩ : ↑L3) ∈ Finset.univ.filter fun X => c3 X = cAct j :=
              mem_filter.mpr ⟨mem_univ _, hcj⟩
            rw [hBj_eq, mem_singleton] at hm; exact hm
          ext u; simp only [mem_colorSupp]
          exact ⟨fun ⟨A, hAc, hu⟩ => by
            have hAm : A ∈ Finset.univ.filter fun X => c3 X = cAct j := mem_filter.mpr ⟨mem_univ _, hAc⟩
            rw [hBj_eq, mem_singleton] at hAm
            have hAB : A.1 = B_of j := congrArg Subtype.val (hAm.trans hBeq.symm)
            exact hAB ▸ hu,
            fun hu => ⟨⟨B_of j, hL3⟩, hcj, hu⟩⟩
        rw [← hSj_eq]; exact hAct_hit_act j i hji
      · split_ifs at h2 with hsl
        · rw [mem_singleton.mp h2]; exact hBl_hit_act i
        · exact absurd h2 (notMem_empty _)
    have hlb := avail_lb_of_hit_blocks hlin c3 (cAct i) v hvnot Fhit hFsub hFhit
    rw [hFcard, hAct_w i] at hlb
    dsimp only [d2, avail]; rw [← add_assoc] at hlb; exact hlb
  have hsc_sound : ∀ v i, 0 < X v i →
      sc v i ≤ avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) := by
    intro v i hpos
    have hnf : i ∉ forb v := fun h => by rw [hX_forb v i h] at hpos; omega
    have hav := hav_bonus v i hnf
    have hbef := hbef_le_fin4 v i
    have hnd_pos : 1 ≤ need v := by
      by_contra h0; have hv0 : need v = 0 := by omega
      dsimp only [X] at hpos; rw [if_neg hnf] at hpos
      split_ifs at hpos <;> omega
    by_cases hvq : v = q0 ∨ v = q1
    · dsimp only [sc]; rw [if_neg (by omega), if_neg (fun h => by rcases hvq with rfl | rfl; exact h.1 rfl; exact h.2.1 rfl)]
      by_cases hv0 : v = q0
      · subst hv0; dsimp only [need] at hnd_pos ⊢; rw [if_pos rfl] at hnd_pos ⊢
        split_ifs at hav hnd_pos ⊢ <;> omega
      · have hv1 : v = q1 := hvq.resolve_left hv0
        have hq1_lb : (forb v).card = 0 → 12 ≤ d2 v + 2 + (if v ∈ Slast then 2 else 0) := fun hf0 => by
          have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
          have hnb12 : v ∉ b₁ ∪ b₂ := fun h12' => by
            rw [← hAct01_eq_b12] at h12'
            rcases mem_union.mp h12' with h0 | h1
            · have : 0 < (forb v).card := card_pos.mpr ⟨(0 : Fin 4), mem_filter.mpr ⟨mem_univ _, h0⟩⟩; omega
            · have : 0 < (forb v).card := card_pos.mpr ⟨(1 : Fin 4), mem_filter.mpr ⟨mem_univ _, h1⟩⟩; omega
          have hd4_0 : d4 v = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
            have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
            have hb4' := (mem_filter.mp (mem_filter.mp hb).1).2
            have hvb := (mem_filter.mp hb).2
            by_cases e1 : b = b₁; exact hnb12 (mem_union_left _ (e1 ▸ hvb))
            by_cases e2 : b = b₂; exact hnb12 (mem_union_right _ (e2 ▸ hvb))
            have := hb3 b hbL e1 e2; omega
          have h3_le : d3 v ≤ 1 + (if v ∈ Slast then 1 else 0) := by
            have hsub : (L3.filter fun b => v ∈ b).image (fun b => if hb : b ∈ L3 then c3 ⟨b, hb⟩ else c0) ⊆
                {c0} ∪ (if v ∈ Slast then {c_last} else ∅) := by
              intro c hc; obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
              have hbL3 := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
              rw [dif_pos hbL3]
              have hv_in : v ∈ colorSupp c3 (c3 ⟨b, hbL3⟩) := mem_colorSupp.mpr ⟨⟨b, hbL3⟩, rfl, hvb⟩
              by_cases ec0 : c3 ⟨b, hbL3⟩ = c0; exact mem_union_left _ (mem_singleton.mpr ec0)
              by_cases ec1 : c3 ⟨b, hbL3⟩ = c1; exact absurd (hv1 ▸ ec1 ▸ hv_in) hq1_not1
              by_cases ecl : c3 ⟨b, hbL3⟩ = c_last
              · have hvsl : v ∈ Slast := by dsimp only [Slast]; exact ecl ▸ hv_in
                exact mem_union_right _ (by rw [if_pos hvsl]; exact mem_singleton.mpr ecl)
              · exfalso
                have hnot_act : ∀ j : Fin 4, c3 ⟨b, hbL3⟩ ≠ cAct j := fun j hj => by
                  have : 0 < (forb v).card := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj ▸ hv_in⟩⟩; omega
                have h7 : (Finset.univ : Finset (Fin 7)) = {c0, c1, c_last} ∪ Finset.univ.image cAct := by
                  symm; refine eq_of_subset_of_card_le (subset_univ _) ?_
                  have hdj : Disjoint ({c0, c1, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
                    disjoint_left.mpr fun x hx hy => by
                      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
                      simp only [mem_insert, mem_singleton] at hx
                      rcases hx with h | h | h
                      · exact (hcAct_ne j).1 h
                      · exact (hcAct_ne j).2.1 h
                      · exact (hcAct_ne j).2.2 h
                  rw [card_union_of_disjoint hdj, card_insert_of_notMem (by simp [hc01, hc0l]),
                      card_pair hc1l, card_image_of_injective _ hcAct_inj]
                  simp only [card_univ, Fintype.card_fin]; omega
                have hmem : c3 ⟨b, hbL3⟩ ∈ ({c0, c1, c_last} : Finset (Fin 7)) ∪ Finset.univ.image cAct := by rw [← h7]; exact mem_univ _
                rcases mem_union.mp hmem with h | h
                · simp only [mem_insert, mem_singleton] at h
                  rcases h with h | h | h
                  · exact ec0 h
                  · exact ec1 h
                  · exact ecl h
                · obtain ⟨j, _, hj⟩ := mem_image.mp h; exact hnot_act j hj.symm
            have hinj : Set.InjOn (fun b => if hb : b ∈ L3 then c3 ⟨b, hb⟩ else c0) ((L3.filter fun b => v ∈ b) : Set Block13) := by
              intro a ha b hb heq
              have haL3 := (mem_filter.mp (Finset.mem_coe.mp ha)).1; have hva := (mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hbL3 := (mem_filter.mp (Finset.mem_coe.mp hb)).1; have hvb := (mem_filter.mp (Finset.mem_coe.mp hb)).2
              dsimp only at heq; rw [dif_pos haL3, dif_pos hbL3] at heq
              by_contra hne
              exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hva, hvb⟩⟩ heq
            have hle := card_le_card hsub
            rw [card_image_of_injOn hinj] at hle
            have hu := card_union_le ({c0} : Finset (Fin 7)) (if v ∈ Slast then {c_last} else ∅)
            have h1c : ({c0} : Finset (Fin 7)).card = 1 := card_singleton _
            have h2c : (if v ∈ Slast then ({c_last} : Finset (Fin 7)) else ∅).card = if v ∈ Slast then 1 else 0 := by split_ifs <;> simp
            dsimp only [d3, L3] at hle ⊢; omega
          dsimp only [d2, d3, d4, L3] at h3_le hd4_0 ⊢; split_ifs at h3_le ⊢ <;> omega
        dsimp only [need] at hnd_pos ⊢; rw [if_neg hv0] at hnd_pos ⊢
        by_cases hf0 : (forb v).card = 0
        · have hlb := hq1_lb hf0; split_ifs at hav hlb hnd_pos ⊢ <;> omega
        · split_ifs at hav hnd_pos ⊢ <;> omega
    · push Not at hvq
      have hnd_le := hv_other_nd_le v hvq.1 hvq.2
      have hfc0 : (forb v).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro j hj
        have := hv_other_forb_nd0 v hvq.1 hvq.2 j hj; omega
      by_cases hsl : v ∈ Slast
      · have hnd1 : need v = 1 := by split_ifs at hnd_le <;> omega
        have hi23 : ¬ i.1 < 2 := by
          intro hi2; dsimp only [X] at hpos
          rw [if_neg hnf, if_neg (fun h => h.elim hvq.1 hvq.2), if_neg (by omega), if_pos hnd1, if_pos hi2] at hpos; omega
        dsimp only [sc]; rw [if_neg (by omega), if_neg (by omega)]
        dsimp only [need] at hnd1 ⊢; rw [if_neg hvq.1, if_pos hsl] at hnd1 ⊢
        rw [if_pos hsl, if_neg hi23] at hav; omega
      · have hnd12 : need v = 1 ∨ need v = 2 := by split_ifs at hnd_le <;> omega
        rcases hnd12 with h1 | h2
        · have hi23 : ¬ i.1 < 2 := by
            intro hi2; dsimp only [X] at hpos
            rw [if_neg hnf, if_neg (fun h => h.elim hvq.1 hvq.2), if_neg (by omega), if_pos h1, if_pos hi2] at hpos; omega
          dsimp only [sc]; rw [if_neg (by omega), if_neg (by omega)]
          dsimp only [need] at h1 ⊢; rw [if_neg hvq.1, if_neg hsl] at h1 ⊢
          rw [if_neg hsl, if_neg hi23] at hav; omega
        · dsimp only [sc]; rw [if_neg (by omega), h2]
          dsimp only [need] at h2; rw [if_neg hvq.1, if_neg hsl] at h2
          fin_cases i <;> dsimp only at hav hbef ⊢ <;> split_ifs at hav ⊢ <;> omega
  have hX_sum_le48 : ∀ i : Fin 4, ∑ v : Fin 13, X v i ≤ 48 := by
    intro i
    let R : Block13 := Out \ {q0, q1}
    have hX_other_zero : ∀ v : Fin 13, v ≠ q0 → v ≠ q1 → v ∉ Out → X v i = 0 := fun v hv0 hv1 hno => by
      have hv12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hno (mem_sdiff.mpr ⟨mem_univ _, h⟩)
      rw [← hAct01_eq_b12] at hv12
      have hnd0 : need v = 0 := by
        rcases mem_union.mp hv12 with h0 | h1
        · exact hv_other_forb_nd0 v hv0 hv1 0 (mem_filter.mpr ⟨mem_univ _, h0⟩)
        · exact hv_other_forb_nd0 v hv0 hv1 1 (mem_filter.mpr ⟨mem_univ _, h1⟩)
      dsimp only [X]; split_ifs <;> omega
    have hX_other_le6 : ∀ v : Fin 13, v ≠ q0 → v ≠ q1 → X v i ≤ 6 := fun v hv0 hv1 => by
      dsimp only [X]; split_ifs <;> first | omega | exact absurd ‹_› (by tauto)
    have hR_sum : ∑ v ∈ R, X v i ≤ 6 * R.card := by
      calc ∑ v ∈ R, X v i ≤ ∑ _v ∈ R, 6 := sum_le_sum fun v hv =>
            hX_other_le6 v (fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_self _ _))
              (fun h => (mem_sdiff.mp hv).2 (h ▸ mem_insert_of_mem (mem_singleton_self _)))
        _ = 6 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsplit : ∑ v : Fin 13, X v i ≤ (∑ v ∈ ({q0, q1} : Block13), X v i) + ∑ v ∈ R, X v i := by
      have hsub : Finset.univ ⊆ ({q0, q1} : Block13) ∪ R ∪ (Finset.univ \ (Out ∪ {q0, q1})) := fun v _ => by
        by_cases h1 : v ∈ ({q0, q1} : Block13); exact mem_union_left _ (mem_union_left _ h1)
        by_cases h2 : v ∈ Out; exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h2, h1⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hu => by rcases mem_union.mp hu with ha | hb; exact h2 ha; exact h1 hb⟩)
      calc ∑ v : Fin 13, X v i
          ≤ (∑ v ∈ ({q0, q1} : Block13) ∪ R, X v i) + ∑ v ∈ Finset.univ \ (Out ∪ {q0, q1}), X v i :=
            (sum_le_sum_of_subset hsub).trans (sum_union_le_nat _ _ _)
        _ = ∑ v ∈ ({q0, q1} : Block13) ∪ R, X v i := by
            have hz : ∑ v ∈ Finset.univ \ (Out ∪ {q0, q1}), X v i = 0 := sum_eq_zero fun v hv => by
              have h := (mem_sdiff.mp hv).2
              exact hX_other_zero v (fun e => h (mem_union_right _ (e ▸ mem_insert_self _ _)))
                (fun e => h (mem_union_right _ (e ▸ mem_insert_of_mem (mem_singleton_self _))))
                (fun hO => h (mem_union_left _ hO))
            rw [hz, add_zero]
        _ ≤ (∑ v ∈ ({q0, q1} : Block13), X v i) + ∑ v ∈ R, X v i := sum_union_le_nat _ _ _
    by_cases h01 : q0 = q1
    · subst h01
      have hqsum : ∑ v ∈ ({q0, q0} : Block13), X v i = X q0 i := by simp
      have hR_le : R.card ≤ Out.card := card_le_card sdiff_subset
      have h12 := hX_le12 q0 i
      omega
    · rw [sum_pair h01] at hsplit
      have hq0_le : X q0 i ≤ if q0 ∈ Out then 9 else 0 := by
        split_ifs with hO
        · have hbd := hq_forb_nd_bd q0 (Or.inl rfl)
          have h3 := hq0_nd_le3 h01
          dsimp only [X]; split_ifs with hf _ hf0 hf1 hf2 <;> try omega
          ·
            dsimp only [need] at hbd ⊢; split_ifs at hbd ⊢ <;> omega
          · dsimp only [need] at hbd ⊢; split_ifs at hbd ⊢ <;> omega
        · have h0 := hq0_b12_nd0_ne h01 (by by_contra h; exact hO (mem_sdiff.mpr ⟨mem_univ _, h⟩))
          dsimp only [X]; split_ifs <;> omega
      have hq1_le : X q1 i ≤ if q1 ∈ Out then 12 else 6 := by
        split_ifs with hO
        · exact hX_le12 q1 i
        · have h12' : q1 ∈ b₁ ∪ b₂ := by by_contra h; exact hO (mem_sdiff.mpr ⟨mem_univ _, h⟩)
          have hbd := hq_forb_nd_bd q1 (Or.inr rfl)
          have hfc1 : 1 ≤ (forb q1).card := by
            rw [← hAct01_eq_b12] at h12'
            rcases mem_union.mp h12' with h0 | h1
            · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
            · exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
          dsimp only [X]; split_ifs with hf _ hf0 hf1 hf2 <;> try omega
          · dsimp only [need] at hbd ⊢; split_ifs at hbd ⊢ <;> omega
          · dsimp only [need] at hbd ⊢; split_ifs at hbd ⊢ <;> omega
      have hR_card : R.card + (if q0 ∈ Out then 1 else 0) + (if q1 ∈ Out then 1 else 0) = Out.card := by
        have hpart : (Out \ {q0, q1}).card + (Out ∩ {q0, q1}).card = Out.card := by
          rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
        have hint : (Out ∩ {q0, q1}).card = (if q0 ∈ Out then 1 else 0) + (if q1 ∈ Out then 1 else 0) := by
          by_cases h0 : q0 ∈ Out <;> by_cases h1 : q1 ∈ Out
          · have : Out ∩ {q0, q1} = {q0, q1} := by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            rw [this, card_pair h01, if_pos h0, if_pos h1]
          · have : Out ∩ {q0, q1} = {q0} := by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun ⟨hv, h⟩ => by rcases h with rfl | rfl; rfl; exact absurd hv h1, fun h => ⟨h ▸ h0, Or.inl h⟩⟩
            rw [this, card_singleton, if_pos h0, if_neg h1]
          · have : Out ∩ {q0, q1} = {q1} := by ext v; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun ⟨hv, h⟩ => by rcases h with rfl | rfl; exact absurd hv h0; rfl, fun h => ⟨h ▸ h1, Or.inr h⟩⟩
            rw [this, card_singleton, if_neg h0, if_pos h1]
          · have : Out ∩ {q0, q1} = ∅ := by ext v; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨hv, rfl | rfl⟩; exact h0 hv; exact h1 hv
            rw [this, card_empty, if_neg h0, if_neg h1]
        change (Out \ {q0, q1}).card + _ + _ = Out.card; omega
      split_ifs at hq0_le hq1_le hR_card <;> omega
  let evenFree : Fin 4 → ℕ := fun i => if i.1 < 2 then 13 else 9
  have hX_flow := exists_static_staircase_pairgroup_of_int_frac need forb (fun _ => ∅) sc evenFree 12 (by omega) X
    hX_le12 hX_forb (fun _ => by simp) hX_dem
    (fun i b hb => by
      dsimp only [evenFree, cumCap]
      by_cases hb3' : b < 3
      · have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v i) ≤ b), X v i = 0 := by
          refine sum_eq_zero fun v hv => ?_
          have hle := (mem_filter.mp hv).2
          by_cases hx0 : X v i = 0; exact hx0
          have hsc3 : 3 ≤ sc v i := by dsimp only [sc]; rw [if_neg hx0]; split_ifs <;> omega
          omega
        rw [h0]; exact Nat.zero_le _
      · by_cases hb4' : b = 3
        · subst hb4'
          have hle36 : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v i) ≤ 3), X v i ≤ 36 := by
            have hsub : (Finset.univ.filter fun v : Fin 13 => min 13 (sc v i) ≤ 3) ⊆
                (Finset.univ.filter fun v : Fin 13 => X v i = 0) ∪ ((Out \ Slast) \ {q0, q1}) := by
              intro v hv
              by_cases hx0 : X v i = 0
              · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx0⟩)
              · refine mem_union_right _ ?_
                have hle := (mem_filter.mp hv).2
                have hcond : v ≠ q0 ∧ v ≠ q1 ∧ need v = 2 ∧ i.1 = 1 := by
                  dsimp only [sc] at hle; rw [if_neg hx0] at hle
                  by_contra hnot; rw [if_neg hnot] at hle; omega
                have hnsl : v ∉ Slast := fun hS => by
                  have hle' := hv_other_nd_le v hcond.1 hcond.2.1; rw [if_pos hS] at hle'; omega
                have hvO : v ∈ Out := by
                  by_contra hno
                  have hv12 : v ∈ b₁ ∪ b₂ := by by_contra h; exact hno (mem_sdiff.mpr ⟨mem_univ _, h⟩)
                  rw [← hAct01_eq_b12] at hv12
                  rcases mem_union.mp hv12 with h0 | h1
                  · have := hv_other_forb_nd0 v hcond.1 hcond.2.1 0 (mem_filter.mpr ⟨mem_univ _, h0⟩); omega
                  · have := hv_other_forb_nd0 v hcond.1 hcond.2.1 1 (mem_filter.mpr ⟨mem_univ _, h1⟩); omega
                exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvO, hnsl⟩, by simp [hcond.1, hcond.2.1]⟩
            have hOut_nsl : (Out \ Slast).card ≤ 5 := by
              have hpart : (Out \ Slast).card + (Out ∩ Slast).card = Out.card := by
                rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
              omega
            calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v i) ≤ 3), X v i
                ≤ (∑ v ∈ Finset.univ.filter (fun v : Fin 13 => X v i = 0), X v i) +
                  (∑ v ∈ (Out \ Slast) \ {q0, q1}, X v i) := (sum_le_sum_of_subset hsub).trans (sum_union_le_nat _ _ _)
              _ = ∑ v ∈ (Out \ Slast) \ {q0, q1}, X v i := by rw [sum_eq_zero (fun v hv => (mem_filter.mp hv).2), zero_add]
              _ ≤ ∑ _v ∈ (Out \ Slast) \ {q0, q1}, 6 := sum_le_sum fun v hv => by
                  have hnq := (mem_sdiff.mp hv).2
                  have hv0 : v ≠ q0 := fun h => hnq (h ▸ mem_insert_self _ _)
                  have hv1 : v ≠ q1 := fun h => hnq (h ▸ mem_insert_of_mem (mem_singleton_self _))
                  dsimp only [X]; split_ifs <;> first | omega | exact absurd ‹_› (by tauto)
              _ = 6 * ((Out \ Slast) \ {q0, q1}).card := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ 6 * (Out \ Slast).card := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
              _ ≤ 36 := by omega
          have hcb : 3 ≤ if 3 < (if i.1 < 2 then 13 else 9) then 3 else 13 := by split_ifs <;> omega
          omega
        · have hle : ∑ v ∈ Finset.univ.filter (fun v => min 13 (sc v i) ≤ b), X v i ≤ 48 :=
            (sum_le_sum_of_subset (subset_univ _)).trans (hX_sum_le48 i)
          have hcb : 4 ≤ if b < (if i.1 < 2 then 13 else 9) then b else 13 := by split_ifs <;> omega
          omega)
  obtain ⟨Sch, hSch_card, hSch_disj, _, hSch_cap⟩ := hX_flow
  let A (i : Fin 4) : Block13 := Finset.univ.filter fun v => i ∈ Sch v
  have hprec := build_precover_dynamic_future_even L (colorSupp c3) cAct hcAct_inj need A
    (fun i => disjoint_left.mpr fun v hvA hvS =>
      disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩))
    (fun v => by
      have : (Finset.univ.filter fun i : Fin 4 => v ∈ A i) = Sch v := by ext i; simp [A]
      rw [this, hSch_card v])
    (fun i => by
      have hU : (Finset.univ \ colorSupp c3 (cAct i)).card = if i.1 < 2 then 9 else 10 := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hAct_w i]; split_ifs <;> omega
      have hsc_pos : ∀ v ∈ A i, 0 < X v i := fun v hvA => by
        by_contra h0
        have hsc0 : sc v i = 0 := by dsimp only [sc]; rw [if_pos (by omega)]
        have hcap0 := hSch_cap i 0
        change ((A i).filter fun v => sc v i ≤ 0).card ≤ _ at hcap0
        dsimp only [evenFree, cumCap] at hcap0
        have hpos : 0 < ((A i).filter fun v => sc v i ≤ 0).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hvA, by omega⟩⟩
        split_ifs at hcap0 <;> omega
      by_cases hi2 : i.1 < 2
      · have hU9 : (Finset.univ \ colorSupp c3 (cAct i)).card = 9 := by rw [hU, if_pos hi2]
        refine exists_staircase_enum (A i)
          (fun v => avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1))
          (fun b => by
            have hsub : (A i).filter (fun v => avail v i -
                min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b) ⊆
                (A i).filter (fun v => sc v i ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hs := hsc_sound v i (hsc_pos v hvA); exact mem_filter.mpr ⟨hvA, by omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap i b)
            simp only [evenFree, cumCap, hi2, ite_true, ite_false] at h1
            by_cases hb13 : b < 13
            · rw [if_neg (by omega)] at h1; omega
            · have hA13 : ((A i).filter fun v => avail v i -
                  min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b).card ≤ 13 :=
                (card_le_univ _).trans (by simp)
              omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have h1 := hfsc j
            have hodd : ¬ (Finset.univ \ colorSupp c3 (cAct i)).card % 2 = 0 := by rw [hU9]; omega
            rw [if_neg hodd]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
                (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card (need (f j) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct i))).card =
                avail (f j) i := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (Nat.succ_pos j.1) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f j) i)))⟩
      · have hU10 : (Finset.univ \ colorSupp c3 (cAct i)).card = 10 := by rw [hU, if_neg hi2]
        refine exists_staircase_enum_even (A i) (Finset.univ \ colorSupp c3 (cAct i))
          (fun v => avail v i - min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1))
          (fun v hvA => mem_sdiff.mpr ⟨mem_univ _, fun hvS =>
            disjoint_left.mp (hSch_disj v) (mem_filter.mp hvA).2 (mem_filter.mpr ⟨mem_univ _, hvS⟩)⟩)
          (by rw [hU10])
          (fun b hb => by
            have hsub : (A i).filter (fun v => avail v i -
                min (Finset.univ.filter fun j : Fin 4 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card (need v - 1) ≤ b) ⊆
                (A i).filter (fun v => sc v i ≤ b) := fun v hv => by
              have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
              have hs := hsc_sound v i (hsc_pos v hvA); exact mem_filter.mpr ⟨hvA, by omega⟩
            have h1 := (card_le_card hsub).trans (hSch_cap i b)
            simp only [evenFree, cumCap, hi2, ite_true, ite_false] at h1
            have hblt : b < 9 := by rw [hU10] at hb; omega
            rw [if_neg (by omega)] at h1; omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have h1 := hfsc j
            have hev : (Finset.univ \ colorSupp c3 (cAct i)).card % 2 = 0 := by rw [hU10]
            rw [if_pos hev]
            have hle_fut : min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card
                (need (f j) - 1 - (Finset.univ.filter fun t' : Fin 4 => i.1 < t'.1 ∧ f j ∈ A t').card) ≤
                min (Finset.univ.filter fun t' : Fin 4 => t'.1 < i.1 ∧ f j ∉ colorSupp c3 (cAct t')).card (need (f j) - 1) :=
              min_le_min_left _ (Nat.sub_le _ _)
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct i))).card =
                avail (f j) i := by
              dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            exact (fun a b c (ha : 0 < a) (h : a ≤ c - b) => (by omega : a + b ≤ c)) _ _ _
              (by rw [hU10]; omega) (h1.trans (Nat.sub_le_sub_left hle_fut (avail (f j) i)))⟩)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_empty, hN0_cov⟩ := hprec
  have hN0_last : N0 c_last = ∅ := hN0_empty c_last fun i => (hcAct_ne i).2.2
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx => mem_colorSupp.mpr ⟨A, rfl, hx⟩)
  have hrem_le : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v := fun v => by
    have hc := hN0_cov v
    have hpart : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card = d2 v := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  by_cases hqsl : q0 ∈ Slast
  · exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last q0 N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v => by
        have h1 := hrem_le v; dsimp only [need] at h1
        by_cases hvq : v = q0
        · subst hvq; rw [if_pos rfl, if_pos hqsl] at h1; omega
        · rw [if_neg hvq] at h1; split_ifs at h1 <;> omega)
      (fun A hAc v hv hvq => by
        have h1 := hrem_le v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        dsimp only [need] at h1; rw [if_neg hvq, if_pos hsl] at h1; omega)
  · exact close_of_k_sweep_star L hMcore 7 (by omega) c3 hc3 c_last q0
      (fun A hAc hqA => hqsl (mem_colorSupp.mpr ⟨A, hAc, hqA⟩))
      (by
        have heq : (Finset.univ.filter fun v : Fin 13 => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1) = Slast := by
          ext v; simp only [mem_filter, mem_univ, true_and, Slast, mem_colorSupp]; rfl
        rw [heq]; change (colorSupp c3 c_last).card < 14 - 7; omega)
      N0 hN0_sub hN0_match hN0_disjB hN0_last
      (by have h1 := hrem_le q0; dsimp only [need] at h1; rw [if_pos rfl, if_neg hqsl] at h1; omega)
      (fun v hvq => by have h1 := hrem_le v; dsimp only [need] at h1; rw [if_neg hvq] at h1; split_ifs at h1 <;> omega)
      (fun A hAc v hv => by
        have h1 := hrem_le v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        have hvq : v ≠ q0 := fun h => hqsl (h ▸ hsl)
        dsimp only [need] at h1; rw [if_neg hvq, if_pos hsl] at h1; omega)
private lemma close_k7_max4_P35 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c1 c_last : Fin 7) (hc01 : c0 ≠ c1) (hc0l : c0 ≠ c_last) (hc1l : c1 ≠ c_last)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (hw0 : (colorSupp c3 c0).card = 12)
    (hw1 : (colorSupp c3 c1).card = 12)
    (cAct : Fin 4 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c1 ∧ cAct i ≠ c_last)
    (hAct_w : ∀ i : Fin 4, (colorSupp c3 (cAct i)).card = if i.1 < 2 then 4 else 3)
    (hAct_sz1 : ∀ i : Fin 4, (Finset.univ.filter fun X => c3 X = cAct i).card = 1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3) : False := by
  by_cases h : ∀ q0 q1, Finset.univ \ colorSupp c3 c0 = {q0} → Finset.univ \ colorSupp c3 c1 = {q1} → q0 = q1 ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => q0 ∈ b).card = 0
  · exact close_k7_max4_P35_case2 L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 c0 c1 c_last hc01 hc0l hc1l hsz0 hw0 hw1 cAct hcAct_inj hcAct_ne hAct_w hAct_sz1 hBl_sz1 hBl_w3 h
  · refine close_k7_max4_P35_case1 L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 c0 c1 c_last hc01 hc0l hc1l hsz0 hw0 hw1 cAct hcAct_inj hcAct_ne hAct_w hAct_sz1 hBl_sz1 hBl_w3 ?_
    intro q0 q1 h0 h1 hc; apply h; intro q0' q1' h0' h1'
    have e0 : q0' = q0 := singleton_injective (h0'.symm.trans h0)
    have e1 : q1' = q1 := singleton_injective (h1'.symm.trans h1)
    subst e0; subst e1; exact hc
set_option maxHeartbeats 1000000 in
private lemma k7_max4_canonical_colors (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc4_ex : ∃ c : Fin 7, (Finset.univ.filter fun X => c3 X = c).card = 4) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let sz (c : Fin 7) := (Finset.univ.filter fun X => c3 X = c).card
    let wc (c : Fin 7) := (colorSupp c3 c).card
    ∃ (c0 c_last : Fin 7) (cAct : Fin 5 → Fin 7),
      c0 ≠ c_last ∧ Function.Injective cAct ∧ (∀ i, cAct i ≠ c0 ∧ cAct i ≠ c_last) ∧
      sz c0 = 4 ∧ (wc c0 = 12 ∨ wc c0 = 13) ∧
      sz c_last = 1 ∧ wc c_last = 3 ∧
      (∀ i : Fin 5, 1 ≤ sz (cAct i) ∧ sz (cAct i) ≤ 4 ∧
        3 * sz (cAct i) ≤ wc (cAct i) ∧ wc (cAct i) ≤ 4 * sz (cAct i) ∧ wc (cAct i) ≤ 3 * sz (cAct i) + 2) ∧
      wc (cAct 0) ≤ wc c0 ∧ wc (cAct 1) ≤ wc (cAct 0) ∧ wc (cAct 2) ≤ wc (cAct 1) ∧
      wc (cAct 3) ≤ wc (cAct 2) ∧ wc (cAct 4) ≤ wc (cAct 3) ∧
      4 + (∑ i : Fin 5, sz (cAct i)) + 1 = L3.card ∧
      wc c0 + (∑ i : Fin 5, wc (cAct i)) + 3 = 3 * L3.card + 2 ∧
      (Finset.univ \ (b₁ ∪ b₂)).card ≤ 6 ∧
      ((∃ i : Fin 5, wc (cAct i) = 3 * sz (cAct i) + 2) → (Finset.univ \ (b₁ ∪ b₂)).card ≤ 5) := by
  intro L3 sz wc
  have hsz_pos : ∀ c : Fin 7, 1 ≤ sz c := fun c => by
    have hne := non6col_color_nonempty c3 hc3 hno6 c
    obtain ⟨A, hA⟩ := hne
    have hAc : c3 A = c := (mem_filter.mp hA).2
    exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hAc⟩⟩
  have hsum_sz : ∑ c : Fin 7, sz c = L3.card := by
    have hpart : (Finset.univ : Finset ↑L3).card = ∑ c : Fin 7, sz c := by
      rw [← card_biUnion]
      · congr 1; ext X; simp
      · intro a _ b _ hab; exact disjoint_left.mpr fun X h1 h2 =>
          hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← hpart, card_univ, Fintype.card_coe]
  have hsum_w : ∑ c : Fin 7, wc c = 3 * L3.card + 2 := by
    have h1 : ∀ c : Fin 7, wc c = ∑ X ∈ Finset.univ.filter (fun X => c3 X = c), X.1.card := fun c => by
      have h := colorSupp_card_eq_sum c3 hc3 c
      dsimp only [wc]; rw [h]; refine sum_congr ?_ (fun _ _ => rfl); ext X; simp
    rw [sum_congr rfl fun c _ => h1 c, ← sum_biUnion]
    · have hun : Finset.univ.biUnion (fun c : Fin 7 => Finset.univ.filter fun X : ↑L3 => c3 X = c) = Finset.univ := by
        ext X; simp
      rw [hun]
      have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
      have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
      have hsum_L3 : ∑ X : ↑L3, X.1.card = ∑ b ∈ L3, b.card := sum_attach L3 (fun b => b.card)
      rw [hsum_L3]
      have hpt : ∀ b ∈ L3, b.card = 3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0) := fun b hb => by
        by_cases e1 : b = b₁; subst e1; rw [hb1c, if_pos rfl, if_neg hb12]
        by_cases e2 : b = b₂; subst e2; rw [hb2c, if_neg e1, if_pos rfl]
        have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 e1 e2
        rw [if_neg e1, if_neg e2]; omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
      simp [hb1L3, hb2L3]; omega
    · intro a _ b _ hab; exact disjoint_left.mpr fun X h1 h2 =>
        hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hwc_bounds : ∀ c : Fin 7, 3 * sz c ≤ wc c ∧ wc c ≤ 4 * sz c ∧ wc c ≤ 3 * sz c + 2 ∧ wc c ≤ 13 := fun c => by
    have hk := k3_out_lb_gen L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c
    dsimp only at hk
    have hsz_eq : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card = sz c := by congr 1
    rw [hsz_eq] at hk
    have hle13 : wc c ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have h4 : wc c ≤ 4 * sz c := by
      have h1 := colorSupp_card_eq_sum c3 hc3 c
      calc wc c = ∑ X ∈ L3.attach.filter (fun X => c3 X = c), X.1.card := h1
        _ ≤ ∑ _X ∈ L3.attach.filter (fun X => c3 X = c), 4 := sum_le_sum fun X _ => by
            by_cases e1 : X.1 = b₁; exact e1 ▸ hb1c.le
            by_cases e2 : X.1 = b₂; exact e2 ▸ hb2c.le
            exact (hb3 X.1 (mem_filter.mp X.2).1 e1 e2).trans (by omega)
        _ = 4 * sz c := by rw [sum_const, smul_eq_mul, mul_comm, hsz_eq]
    exact ⟨hk.1, h4, hk.2.1, hle13⟩
  have hL3' : L3.card ≤ 13 := hL3_le13
  obtain ⟨c4, hc4_sz0⟩ := hc4_ex
  have hc4_sz : sz c4 = 4 := hc4_sz0
  have hex_last : ∃ c_last : Fin 7, sz c_last = 1 ∧ wc c_last = 3 := by
    let S1 := Finset.univ.filter fun c : Fin 7 => sz c = 1
    have hS1_ge3 : 3 ≤ S1.card := by
      by_contra hlt
      have hge2 : ∀ c ∈ (Finset.univ.erase c4) \ S1, 2 ≤ sz c := fun c hc => by
        have hpos := hsz_pos c
        have hne1 : sz c ≠ 1 := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
      have hc4_not_S1 : c4 ∉ S1 := fun h => by have := (mem_filter.mp h).2; omega
      have hsub : S1 ⊆ Finset.univ.erase c4 := fun c hc => mem_erase.mpr ⟨fun h => hc4_not_S1 (h ▸ hc), mem_univ _⟩
      have hcard_rest : ((Finset.univ.erase c4) \ S1).card = 6 - S1.card := by
        rw [card_sdiff, inter_eq_left.mpr hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have hsum_er : ∑ c ∈ Finset.univ.erase c4, sz c = L3.card - 4 := by
        have := add_sum_erase Finset.univ sz (mem_univ c4); rw [hsum_sz, hc4_sz] at this; omega
      have hsplit : ∑ c ∈ Finset.univ.erase c4, sz c = (∑ c ∈ S1, sz c) + ∑ c ∈ (Finset.univ.erase c4) \ S1, sz c := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
      have hs1 : ∑ c ∈ S1, sz c = S1.card := by
        calc ∑ c ∈ S1, sz c = ∑ _c ∈ S1, 1 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
          _ = S1.card := by rw [sum_const, smul_eq_mul, mul_one]
      have hs2 : 2 * (6 - S1.card) ≤ ∑ c ∈ (Finset.univ.erase c4) \ S1, sz c := by
        rw [← hcard_rest]
        calc 2 * ((Finset.univ.erase c4) \ S1).card = ∑ _c ∈ (Finset.univ.erase c4) \ S1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ c ∈ (Finset.univ.erase c4) \ S1, sz c := sum_le_sum hge2
      omega
    have hsum_ex : ∑ c : Fin 7, (wc c - 3 * sz c) = 2 := by
      have hadd : (∑ c : Fin 7, (wc c - 3 * sz c)) + 3 * ∑ c : Fin 7, sz c = ∑ c : Fin 7, wc c := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => by have := (hwc_bounds c).1; omega
      rw [hsum_sz, hsum_w] at hadd; omega
    by_contra hno; push Not at hno
    have hge1 : ∀ c ∈ S1, 1 ≤ wc c - 3 * sz c := fun c hc => by
      have h1 := (mem_filter.mp hc).2; have hne3 := hno c h1; have hb := (hwc_bounds c).1; omega
    have h3le : 3 ≤ ∑ c : Fin 7, (wc c - 3 * sz c) := by
      calc 3 ≤ S1.card := hS1_ge3
        _ = ∑ _c ∈ S1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ c ∈ S1, (wc c - 3 * sz c) := sum_le_sum hge1
        _ ≤ ∑ c : Fin 7, (wc c - 3 * sz c) := sum_le_sum_of_subset (subset_univ _)
    omega
  obtain ⟨c_last, hcl_sz, hcl_w⟩ := hex_last
  have hcard6 : (Finset.univ.erase c_last).card = 6 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let e6 : Fin 6 ≃ ↑(Finset.univ.erase c_last) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard6])).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm 6 (fun i => 13 - wc (e6 i).1)
  let col6 (i : Fin 6) : Fin 7 := (e6 (perm i)).1
  have hcol6_inj : Function.Injective col6 := fun a b h => perm.injective (e6.injective (Subtype.ext h))
  have hcol6_ne : ∀ i : Fin 6, col6 i ≠ c_last := fun i => (mem_erase.mp (e6 (perm i)).2).1
  have hcol6_desc : ∀ i j : Fin 6, i ≤ j → wc (col6 j) ≤ wc (col6 i) := fun i j hij => by
    have hm := hmono i j hij
    have hi := (hwc_bounds (col6 i)).2.2.2; have hj := (hwc_bounds (col6 j)).2.2.2
    dsimp only [col6] at hi hj ⊢; omega
  let c0 : Fin 7 := col6 0
  let cAct : Fin 5 → Fin 7 := fun i => col6 ⟨i.1 + 1, by omega⟩
  have hcAct_inj : Function.Injective cAct := fun a b h => Fin.ext (by have := Fin.mk.inj (hcol6_inj h); omega)
  have hcAct_ne : ∀ i : Fin 5, cAct i ≠ c0 ∧ cAct i ≠ c_last := fun i =>
    ⟨fun h => by have := congrArg Fin.val (hcol6_inj h); simp at this, hcol6_ne _⟩
  have hc4_ne_l : c4 ≠ c_last := fun h => by rw [h] at hc4_sz; omega
  have hwc0_ge12 : 12 ≤ wc c0 := by
    let idx4 : Fin 6 := perm.symm (e6.symm ⟨c4, mem_erase.mpr ⟨hc4_ne_l, mem_univ _⟩⟩)
    have h4eq : col6 idx4 = c4 := by dsimp only [col6, idx4]; simp
    have hle := hcol6_desc 0 idx4 (Fin.zero_le idx4)
    rw [h4eq] at hle; have := (hwc_bounds c4).1; dsimp only [c0]; omega
  have hc0_sz4 : sz c0 = 4 := by
    have h1 := (hwc_bounds c0).1
    have h2 := (hwc_bounds c0).2.2.1
    have h3 := (hwc_bounds c0).2.2.2
    omega
  have hc0_w1213 : wc c0 = 12 ∨ wc c0 = 13 := by have := (hwc_bounds c0).2.2.2; omega
  have hpart7 : (Finset.univ : Finset (Fin 7)) = insert c_last (Finset.univ.image col6) := by
    symm; refine eq_of_subset_of_card_le (subset_univ _) ?_
    have hnot : c_last ∉ Finset.univ.image col6 := fun h => by
      obtain ⟨i, _, hi⟩ := mem_image.mp h; exact hcol6_ne i hi
    rw [card_insert_of_notMem hnot, card_image_of_injective _ hcol6_inj]
    simp only [card_univ, Fintype.card_fin]; omega
  have hsum_col6 : ∀ f : Fin 7 → ℕ, ∑ c : Fin 7, f c = f c0 + (∑ i : Fin 5, f (cAct i)) + f c_last := fun f => by
    have hnot : c_last ∉ Finset.univ.image col6 := fun h => by
      obtain ⟨i, _, hi⟩ := mem_image.mp h; exact hcol6_ne i hi
    rw [hpart7, sum_insert hnot, sum_image (fun a _ b _ h => hcol6_inj h), Fin.sum_univ_succ]
    have hs : ∑ i : Fin 5, f (col6 i.succ) = ∑ i : Fin 5, f (cAct i) :=
      sum_congr rfl fun i _ => congrArg f (congrArg col6 (Fin.ext rfl))
    dsimp only [c0]; rw [hs]; omega
  have hsz_act_le4 : ∀ i : Fin 5, sz (cAct i) ≤ 4 := fun i => by
    have hle := hcol6_desc 0 ⟨i.1 + 1, by omega⟩ (Fin.zero_le _)
    have hb := (hwc_bounds (cAct i)).1; have hc0b := (hwc_bounds c0).2.2.2
    dsimp only [c0, cAct] at hle hb hc0b ⊢; omega
  have hOut_le6 : (Finset.univ \ (b₁ ∪ b₂)).card ≤ 6 := by
    have hun : (b₁ ∪ b₂).card + (b₁ ∩ b₂).card = 8 := by rw [card_union_add_card_inter, hb1c, hb2c]
    have hi : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  have hOut_le5_of_same : (∃ i : Fin 5, wc (cAct i) = 3 * sz (cAct i) + 2) → (Finset.univ \ (b₁ ∪ b₂)).card ≤ 5 := by
    rintro ⟨i, hwi⟩
    let clsi := Finset.univ.filter fun X : ↑L3 => c3 X = cAct i
    have hsum_i : ∑ X ∈ clsi, X.1.card = 3 * clsi.card + 2 := by
      have h := colorSupp_card_eq_sum c3 hc3 (cAct i)
      have h1 : wc (cAct i) = ∑ X ∈ clsi, X.1.card := by dsimp only [wc]; rw [h]; refine sum_congr ?_ (fun _ _ => rfl); ext X; simp [clsi]
      rw [← h1, hwi]
    have h1_in : ∃ A ∈ clsi, A.1 = b₁ := by
      by_contra hno; push Not at hno
      have hle : ∑ X ∈ clsi, X.1.card ≤ 3 * clsi.card + 1 := by
        have hpt : ∀ X ∈ clsi, X.1.card ≤ 3 + (if X.1 = b₂ then 1 else 0) := fun X hX => by
          by_cases e2 : X.1 = b₂; rw [e2, hb2c, if_pos rfl]
          have := hb3 X.1 (mem_filter.mp X.2).1 (hno X hX) e2; rw [if_neg e2]; omega
        calc ∑ X ∈ clsi, X.1.card ≤ ∑ X ∈ clsi, (3 + if X.1 = b₂ then 1 else 0) := sum_le_sum hpt
          _ = 3 * clsi.card + (clsi.filter fun X => X.1 = b₂).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
          _ ≤ 3 * clsi.card + 1 := by
              have hle1 : (clsi.filter fun X => X.1 = b₂).card ≤ 1 := card_le_one.mpr fun X hX Y hY =>
                Subtype.ext ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
              omega
      omega
    have h2_in : ∃ B ∈ clsi, B.1 = b₂ := by
      by_contra hno; push Not at hno
      have hle : ∑ X ∈ clsi, X.1.card ≤ 3 * clsi.card + 1 := by
        have hpt : ∀ X ∈ clsi, X.1.card ≤ 3 + (if X.1 = b₁ then 1 else 0) := fun X hX => by
          by_cases e1 : X.1 = b₁; rw [e1, hb1c, if_pos rfl]
          have := hb3 X.1 (mem_filter.mp X.2).1 e1 (hno X hX); rw [if_neg e1]; omega
        calc ∑ X ∈ clsi, X.1.card ≤ ∑ X ∈ clsi, (3 + if X.1 = b₁ then 1 else 0) := sum_le_sum hpt
          _ = 3 * clsi.card + (clsi.filter fun X => X.1 = b₁).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
          _ ≤ 3 * clsi.card + 1 := by
              have hle1 : (clsi.filter fun X => X.1 = b₁).card ≤ 1 := card_le_one.mpr fun X hX Y hY =>
                Subtype.ext ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
              omega
      omega
    obtain ⟨A, hA, hAb1⟩ := h1_in
    obtain ⟨B, hB, hBb2⟩ := h2_in
    have hdj : Disjoint b₁ b₂ := disjoint_left.mpr fun v hv1 hv2 =>
      hc3 A B (fun h => hb12 (hAb1.symm.trans ((congrArg Subtype.val h).trans hBb2)))
        ⟨v, mem_inter.mpr ⟨hAb1 ▸ hv1, hBb2 ▸ hv2⟩⟩
        ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_union_of_disjoint hdj, hb1c, hb2c]
  refine ⟨c0, c_last, cAct, hcol6_ne 0, hcAct_inj, hcAct_ne, hc0_sz4, hc0_w1213, hcl_sz, hcl_w,
    fun i => ⟨hsz_pos _, hsz_act_le4 i, (hwc_bounds _).1, (hwc_bounds _).2.1, (hwc_bounds _).2.2.1⟩,
    hcol6_desc 0 1 (by decide), hcol6_desc 1 2 (by decide), hcol6_desc 2 3 (by decide),
    hcol6_desc 3 4 (by decide), hcol6_desc 4 5 (by decide),
    ?_, ?_, hOut_le6, hOut_le5_of_same⟩
  · have := hsum_col6 sz; rw [hsum_sz, hc0_sz4, hcl_sz] at this; exact this.symm
  · have := hsum_col6 wc; rw [hsum_w, hcl_w] at this; exact this.symm

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hle13 ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩ _hle5 hno6 ⟨c3, hc3, _hwsq, ⟨ca, cb, hcab, hca4, hcb4⟩⟩
  obtain ⟨c0, c_last, cAct, hc0l, hcAct_inj, hcAct_ne, hsz0, hw0_1213, hcl_sz, hcl_w, hact_bds,
      hd0, hd1, hd2, hd3, hd4, hsum_sz, hsum_w, _, _⟩ :=
    k7_max4_canonical_colors L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle13 hno6 c3 hc3 ⟨ca, hca4⟩
  dsimp only at hca4 hcb4 hsz0 hw0_1213 hcl_sz hcl_w hact_bds hd0 hd1 hd2 hd3 hd4 hsum_sz hsum_w
  change 4 + ∑ i, (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card + 1 = L3.card at hsum_sz
  change (colorSupp c3 c0).card + ∑ i, (colorSupp c3 (cAct i)).card + 3 = 3 * L3.card + 2 at hsum_w
  have hpart7 : (Finset.univ : Finset (Fin 7)) = {c0, c_last} ∪ Finset.univ.image cAct := by
    symm; refine eq_of_subset_of_card_le (subset_univ _) ?_
    have hdj : Disjoint ({c0, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
      disjoint_left.mpr fun x hx hy => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        rcases mem_insert.mp hx with h | h
        · exact (hcAct_ne i).1 h
        · exact (hcAct_ne i).2 (mem_singleton.mp h)
    rw [card_union_of_disjoint hdj, card_pair hc0l, card_image_of_injective _ hcAct_inj]
    simp only [card_univ, Fintype.card_fin]; decide
  have hex_act4 : ∃ j : Fin 5, (Finset.univ.filter fun X : ↑L3 => c3 X = cAct j).card = 4 := by
    have h1 : ∃ c : Fin 7, c ≠ c0 ∧ (Finset.univ.filter fun X : ↑L3 => c3 X = c).card = 4 := by
      by_cases h : ca = c0; exact ⟨cb, fun e => hcab (h.trans e.symm), hcb4⟩; exact ⟨ca, h, hca4⟩
    obtain ⟨c, hcne, hc4⟩ := h1
    have hcl_ne : c ≠ c_last := fun e => by rw [e] at hc4; exact absurd (hc4.symm.trans hcl_sz) (by decide)
    have hm : c ∈ ({c0, c_last} : Finset (Fin 7)) ∪ Finset.univ.image cAct := by rw [← hpart7]; exact mem_univ _
    rcases mem_union.mp hm with h | h
    · rcases mem_insert.mp h with h | h; exact absurd h hcne; exact absurd (mem_singleton.mp h) hcl_ne
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h; exact ⟨j, hc4⟩
  obtain ⟨j4, hj4⟩ := hex_act4
  have hwc_desc : ∀ i : Fin 5, (colorSupp c3 (cAct i)).card ≤ (colorSupp c3 (cAct 0)).card := fun i => by
    fin_cases i
    · exact le_rfl
    · exact hd1
    · exact hd2.trans hd1
    · exact hd3.trans (hd2.trans hd1)
    · exact hd4.trans (hd3.trans (hd2.trans hd1))
  have hsz_act0 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card = 4 := by
    have h1 : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct j4).card ≤ (colorSupp c3 (cAct j4)).card := (hact_bds j4).2.2.1
    rw [hj4] at h1
    have h2 := hwc_desc j4
    have h3 : (colorSupp c3 (cAct 0)).card ≤ 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card + 2 := (hact_bds 0).2.2.2.2
    have h4 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card ≤ 4 := (hact_bds 0).2.1
    omega
  have hL3_13 : L3.card = 13 ∧ ∀ i : Fin 4, (Finset.univ.filter fun X : ↑L3 => c3 X = cAct ⟨i.1 + 1, by omega⟩).card = 1 := by
    rw [Fin.sum_univ_five] at hsum_sz
    have b0 : 1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card := (hact_bds 0).1
    have b1 : 1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 1).card := (hact_bds 1).1
    have b2 : 1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 2).card := (hact_bds 2).1
    have b3 : 1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 3).card := (hact_bds 3).1
    have b4 : 1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 4).card := (hact_bds 4).1
    have hsz0' : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card = 4 := hsz_act0
    refine ⟨by omega, fun i => ?_⟩
    fin_cases i
    · change (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 1).card = 1; omega
    · change (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 2).card = 1; omega
    · change (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 3).card = 1; omega
    · change (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 4).card = 1; omega
  let c1 : Fin 7 := cAct 0
  let cAct4 : Fin 4 → Fin 7 := fun i => cAct ⟨i.1 + 1, by omega⟩
  have hc01 : c0 ≠ c1 := (hcAct_ne 0).1.symm
  have hc1l : c1 ≠ c_last := (hcAct_ne 0).2
  have hcAct4_inj : Function.Injective cAct4 := fun a b h => Fin.ext (by have := Fin.mk.inj (hcAct_inj h); omega)
  have hcAct4_ne : ∀ i : Fin 4, cAct4 i ≠ c0 ∧ cAct4 i ≠ c1 ∧ cAct4 i ≠ c_last := fun i =>
    ⟨(hcAct_ne _).1, fun h => by have := congrArg Fin.val (hcAct_inj h); dsimp only at this; omega, (hcAct_ne _).2⟩
  rw [Fin.sum_univ_five, hL3_13.1] at hsum_w
  have w1_lo : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 0).card ≤ (colorSupp c3 (cAct 0)).card := (hact_bds 0).2.2.1
  rw [hsz_act0] at w1_lo
  have hs1 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 1).card = 1 := hL3_13.2 0
  have hs2 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 2).card = 1 := hL3_13.2 1
  have hs3 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 3).card = 1 := hL3_13.2 2
  have hs4 : (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 4).card = 1 := hL3_13.2 3
  have w_lo1 : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 1).card ≤ (colorSupp c3 (cAct 1)).card := (hact_bds 1).2.2.1
  have w_hi1 : (colorSupp c3 (cAct 1)).card ≤ 4 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 1).card := (hact_bds 1).2.2.2.1
  rw [hs1] at w_lo1 w_hi1
  have w_lo2 : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 2).card ≤ (colorSupp c3 (cAct 2)).card := (hact_bds 2).2.2.1
  have w_hi2 : (colorSupp c3 (cAct 2)).card ≤ 4 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 2).card := (hact_bds 2).2.2.2.1
  rw [hs2] at w_lo2 w_hi2
  have w_lo3 : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 3).card ≤ (colorSupp c3 (cAct 3)).card := (hact_bds 3).2.2.1
  have w_hi3 : (colorSupp c3 (cAct 3)).card ≤ 4 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 3).card := (hact_bds 3).2.2.2.1
  rw [hs3] at w_lo3 w_hi3
  have w_lo4 : 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 4).card ≤ (colorSupp c3 (cAct 4)).card := (hact_bds 4).2.2.1
  have w_hi4 : (colorSupp c3 (cAct 4)).card ≤ 4 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct 4).card := (hact_bds 4).2.2.2.1
  rw [hs4] at w_lo4 w_hi4
  by_cases hw0_13 : (colorSupp c3 c0).card = 13
  · by_cases hw1_13 : (colorSupp c3 c1).card = 13
    · exact close_k7_max4_P33 L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 c0 c1 c_last
        hc01 hc0l hc1l hw0_13 hw1_13 cAct4 hcAct4_inj hcAct4_ne
        (fun i => by
          have hw1' : (colorSupp c3 (cAct 0)).card = 13 := hw1_13
          fin_cases i
          · change (colorSupp c3 (cAct 1)).card = 3; omega
          · change (colorSupp c3 (cAct 2)).card = 3; omega
          · change (colorSupp c3 (cAct 3)).card = 3; omega
          · change (colorSupp c3 (cAct 4)).card = 3; omega) hcl_sz hcl_w
    · have hw1_12 : (colorSupp c3 c1).card = 12 := by change (colorSupp c3 (cAct 0)).card = 12; change (colorSupp c3 (cAct 0)).card ≠ 13 at hw1_13; omega
      have hw1' : (colorSupp c3 (cAct 0)).card = 12 := hw1_12
      exact close_k7_max4_P34 L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 c0 c1 c_last
        hc01 hc0l hc1l hw0_13 hw1_12 cAct4 hcAct4_inj hcAct4_ne
        (by change (colorSupp c3 (cAct 1)).card = 4; omega)
        (fun i hi => by
          fin_cases i
          · exact absurd rfl hi
          · change (colorSupp c3 (cAct 2)).card = 3; omega
          · change (colorSupp c3 (cAct 3)).card = 3; omega
          · change (colorSupp c3 (cAct 4)).card = 3; omega)
        (hL3_13.2 0) hcl_sz hcl_w
  · have hw0_12 : (colorSupp c3 c0).card = 12 := by omega
    have hw1_12 : (colorSupp c3 c1).card = 12 := by change (colorSupp c3 (cAct 0)).card = 12; omega
    have hw1' : (colorSupp c3 (cAct 0)).card = 12 := hw1_12
    exact close_k7_max4_P35 L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 c0 c1 c_last
      hc01 hc0l hc1l hsz0 hw0_12 hw1_12 cAct4 hcAct4_inj hcAct4_ne
      (fun i => by
        fin_cases i
        · change (colorSupp c3 (cAct 1)).card = 4; omega
        · change (colorSupp c3 (cAct 2)).card = 4; omega
        · change (colorSupp c3 (cAct 3)).card = 3; omega
        · change (colorSupp c3 (cAct 4)).card = 3; omega) hL3_13.2 hcl_sz hcl_w

end
