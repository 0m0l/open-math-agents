import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Finite n=13 leaf closure for Erdos #19. -/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)
private lemma deg_eq_12_le4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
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
  let B4 := (L.filter fun b => b.card = 4).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + B4.card := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b.card = 4 then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hle := hb4 b (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        split_ifs <;> omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext b; simp only [B3, B4, mem_filter]
    constructor
    · rintro ⟨⟨⟨hbL, _⟩, hvb⟩, hc4⟩; exact ⟨⟨hbL, hc4⟩, hvb⟩
    · rintro ⟨⟨hbL, hc4⟩, hvb⟩; exact ⟨⟨⟨hbL, by omega⟩, hvb⟩, hc4⟩
  change B2.card + 2 * B3.card + B4.card = 12; omega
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
private lemma k7_strengthened_pair_count (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (T : Block13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    6 * L3.card + 12 + ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) ≤
      H.card * (H.card - 1) + 2 * ∑ v ∈ T, (2 * d3 v + d4 v) := by
  intro L3 H d3 d4
  have hb4 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4 := fun b hb => by
    have hbL := (mem_filter.mp hb).1; have h3 := (mem_filter.mp hb).2
    by_cases h1 : b = b₁; · exact Or.inr (h1 ▸ hb1c)
    · by_cases h2 : b = b₂; · exact Or.inr (h2 ▸ hb2c)
      · have := hb3 b hbL h1 h2; omega
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hpt : ∀ b ∈ L3, b.card * (b.card - 1) + (b ∩ T).card * ((b ∩ T).card - 1) =
      (b ∩ H).card * ((b ∩ H).card - 1) + 2 * (b ∩ T).card * (b.card - 1) := fun b hb => by
    have hsplit : (b ∩ T).card + (b ∩ H).card = b.card := by
      have hd : Disjoint (b ∩ T) (b ∩ H) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and, H]; tauto
    rcases hb4 b hb with h3 | h4
    · rw [h3] at hsplit ⊢
      have hH : (b ∩ H).card = 3 - (b ∩ T).card := by omega
      rw [hH]; have : (b ∩ T).card ≤ 3 := by omega
      interval_cases h : (b ∩ T).card <;> omega
    · rw [h4] at hsplit ⊢
      have hH : (b ∩ H).card = 4 - (b ∩ T).card := by omega
      rw [hH]; have : (b ∩ T).card ≤ 4 := by omega
      interval_cases h : (b ∩ T).card <;> omega
  have hsum_bb : ∑ b ∈ L3, b.card * (b.card - 1) = 6 * L3.card + 12 := by
    have h1 : ∀ b ∈ L3, b.card * (b.card - 1) = 6 + (if b = b₁ then 6 else 0) + (if b = b₂ then 6 else 0) :=
      fun b hb => by
        by_cases h1 : b = b₁; · subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
        · by_cases h2 : b = b₂; · subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          · have h3 : b.card = 3 := by have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2; omega
            rw [h3, if_neg h1, if_neg h2]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
    simp [hb1L3, hb2L3]; omega
  have hsum_H : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
    let P (S : Block13) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hPcard : ∀ S : Block13, (P S).card = S.card * (S.card - 1) := fun S => by
      have h1 : (S ×ˢ S).card = (P S).card + ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card :=
        (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
      have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
        refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
          (fun p1 h1 p2 h2 heq => by
            have e1 : p1.1 = p1.2 := not_ne_iff.mp (mem_filter.mp h1).2
            have e2 : p2.1 = p2.2 := not_ne_iff.mp (mem_filter.mp h2).2
            exact Prod.ext heq (e1.symm.trans (heq.trans e2)))
          (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
      rw [card_product, hdiag] at h1
      cases h : S.card with
      | zero => rw [h] at h1; omega
      | succ k => rw [h] at h1; simp only [Nat.add_sub_cancel]; nlinarith
    have hdisj : (L3 : Set Block13).PairwiseDisjoint (fun b => P (b ∩ H)) := by
      intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      have hne := (mem_filter.mp hp1).2
      have hsub : ({p.1, p.2} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1,
          (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair hne] at hle; omega
    have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
          (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
    calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
        = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
      _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisj).symm
      _ ≤ (P H).card := card_le_card hsubH
      _ = H.card * (H.card - 1) := hPcard H
  have hsum_T : ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, (2 * d3 v + d4 v) := by
    calc ∑ b ∈ L3, (b ∩ T).card * (b.card - 1)
        = ∑ b ∈ L3, ∑ v ∈ T, (if v ∈ b then b.card - 1 else 0) := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext x; simp only [mem_inter, mem_filter]; tauto
      _ = ∑ v ∈ T, ∑ b ∈ L3, (if v ∈ b then b.card - 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ T, (2 * d3 v + d4 v) := sum_congr rfl fun v _ => by
            have h1 : ∀ b ∈ L3, (if v ∈ b then b.card - 1 else 0) =
                (if v ∈ b then 2 else 0) + (if v ∈ b ∧ b.card = 4 then 1 else 0) := fun b hb => by
              rcases hb4 b hb with h3 | h4
              · by_cases hvb : v ∈ b <;> simp [h3, hvb]
              · by_cases hvb : v ∈ b <;> simp [h4, hvb]
            rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, ← sum_filter]
            simp only [sum_const, smul_eq_mul, mul_one]
            have heq4 : (L3.filter fun b => v ∈ b ∧ b.card = 4) =
                (L.filter fun b => b.card = 4).filter fun b => v ∈ b := by
              ext b; simp only [L3, mem_filter]; constructor
              · rintro ⟨⟨hbL, _⟩, hvb, h4⟩; exact ⟨⟨hbL, h4⟩, hvb⟩
              · rintro ⟨⟨hbL, h4⟩, hvb⟩; exact ⟨⟨hbL, by omega⟩, hvb, h4⟩
            rw [heq4]; dsimp only [d3, d4]; omega
  have htot : (∑ b ∈ L3, b.card * (b.card - 1)) + (∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1)) =
      (∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)) + 2 * ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b hb => by have := hpt b hb; rw [Nat.mul_assoc] at this; exact this
  rw [hsum_bb, hsum_T] at htot; omega
private lemma k7_H_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (T : Block13) (d_max : ℕ)
    (hH_d2 : ∀ v : Fin 13, v ∉ T → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ d_max) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let d3T := ∑ v ∈ T, d3 v
    let d4T := ∑ v ∈ T, d4 v
    d4T ≤ 8 ∧ d3T ≤ 3 * L3.card + 2 ∧
    let d3H := 3 * L3.card + 2 - d3T
    let d4H := 8 - d4T
    d3H ≤ 5 * H.card ∧
    2 * d3H ≤ 2 * L3.card + H.card * (H.card - 1) ∧
    d4H ≤ H.card + 1 ∧
    (12 - d_max) * H.card ≤ 2 * d3H + d4H := by
  intro L3 H d3 d4 d3T d4T
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hL4_eq : L.filter (fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hbL, hc4⟩; by_contra hne; push Not at hne; have := hb3 b hbL hne.1 hne.2; omega
    · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
  have hdisj : Disjoint T H := disjoint_sdiff_self_right
  have hun : T ∪ H = Finset.univ := union_sdiff_of_subset (subset_univ T)
  have hsum_d3_all : ∑ v : Fin 13, d3 v = 3 * L3.card + 2 := by
    calc ∑ v : Fin 13, d3 v = ∑ v : Fin 13, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      _ = ∑ b ∈ L3, (3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0)) := sum_congr rfl fun b hb => by
          by_cases h1 : b = b₁; subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
          by_cases h2 : b = b₂; subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2
          rw [if_neg h1, if_neg h2]; omega
      _ = 3 * L3.card + 2 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
          simp [hb1L3, hb2L3]; omega
  have hsum_d4_all : ∑ v : Fin 13, d4 v = 8 := by
    have hpt : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
      dsimp only [d4]; rw [hL4_eq]
      by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_pair hb12, if_pos h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [heq, card_singleton, if_pos h1, if_neg h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [heq, card_singleton, if_neg h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_empty, if_neg h1, if_neg h2]
    rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib]
    have hc : ∀ b : Block13, (∑ v : Fin 13, if v ∈ b then 1 else 0) = b.card := fun b => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
    rw [hc b₁, hc b₂, hb1c, hb2c]
  have hd3_split : d3T + ∑ v ∈ H, d3 v = 3 * L3.card + 2 := by
    rw [← sum_union hdisj, hun]; exact hsum_d3_all
  have hd4_split : d4T + ∑ v ∈ H, d4 v = 8 := by
    rw [← sum_union hdisj, hun]; exact hsum_d4_all
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hle : ∑ v ∈ H, d3 v ≤ 5 * H.card :=
      (sum_le_sum fun v _ => hle5 v).trans (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  ·
    have hsum_bH : ∑ v ∈ H, d3 v = ∑ b ∈ L3, (b ∩ H).card := by
      calc ∑ v ∈ H, d3 v = ∑ v ∈ H, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ b ∈ L3, ∑ v ∈ H, (if v ∈ b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ L3, (b ∩ H).card := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
    have h2a : ∀ a : ℕ, 2 * a ≤ 2 + a * (a - 1) := fun a => by
      rcases a with _ | _ | _ | k <;> (simp [Nat.mul_succ, Nat.succ_mul]; try nlinarith)
    have hpairH : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
      let P (S : Block13) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
      have hPcard : ∀ S : Block13, (P S).card = S.card * (S.card - 1) := fun S => by
        have h1 := (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
        have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
          refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p1 h1 p2 h2 heq => Prod.ext heq ((not_ne_iff.mp (mem_filter.mp h1).2).symm.trans (heq.trans (not_ne_iff.mp (mem_filter.mp h2).2))))
            (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
        rw [card_product, hdiag] at h1
        change S.card * S.card = (P S).card + S.card at h1
        cases h : S.card with | zero => rw [h] at h1; omega | succ k => rw [h] at h1; simp only [Nat.add_sub_cancel]; nlinarith
      have hdisjP : (L3 : Set Block13).PairwiseDisjoint (fun b => P (b ∩ H)) := by
        intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
        have hne := (mem_filter.mp hp1).2
        have hsub : ({p.1, p.2} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1,
              (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
        rw [card_pair hne] at hle; omega
      have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
        biUnion_subset.mpr fun b _ p hp =>
          mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
      calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
          = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
        _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisjP).symm
        _ ≤ (P H).card := card_le_card hsubH
        _ = H.card * (H.card - 1) := hPcard H
    have hcalc : 2 * ∑ v ∈ H, d3 v ≤ 2 * L3.card + H.card * (H.card - 1) := by
      rw [hsum_bH, mul_sum]
      calc ∑ b ∈ L3, 2 * (b ∩ H).card
          ≤ ∑ b ∈ L3, (2 + (b ∩ H).card * ((b ∩ H).card - 1)) := sum_le_sum fun b _ => h2a _
        _ = 2 * L3.card + ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * L3.card + H.card * (H.card - 1) := Nat.add_le_add_left hpairH _
    omega
  ·
    have h1 : ∑ v ∈ H, d4 v = (b₁ ∩ H).card + (b₂ ∩ H).card := by
      have hpt : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
        dsimp only [d4]; rw [hL4_eq]
        by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
            rintro (rfl | rfl); exact h1; exact h2
          rw [heq, card_pair hb12, if_pos h1, if_pos h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
          rw [heq, card_singleton, if_pos h1, if_neg h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
          rw [heq, card_singleton, if_neg h1, if_pos h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl); exact h1; exact h2
          rw [heq, card_empty, if_neg h1, if_neg h2]
      rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib]
      have hc : ∀ b : Block13, (∑ v ∈ H, if v ∈ b then 1 else 0) = (b ∩ H).card := fun b => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
      rw [hc b₁, hc b₂]
    have hu := card_union_add_card_inter (b₁ ∩ H) (b₂ ∩ H)
    have hsub1 : (b₁ ∩ H) ∪ (b₂ ∩ H) ⊆ H := union_subset inter_subset_right inter_subset_right
    have hsub2 : (b₁ ∩ H) ∩ (b₂ ∩ H) ⊆ b₁ ∩ b₂ := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
    have hc1 := card_le_card hsub1
    have hc2 := (card_le_card hsub2).trans (hlin b₁ hb1L b₂ hb2L hb12)
    omega
  · have hpt : ∀ v ∈ H, 12 - d_max ≤ 2 * d3 v + d4 v := fun v hv => by
      have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
      have hd2 := hH_d2 v (mem_sdiff.mp hv).2
      dsimp only [d3, d4, L3] at *; omega
    have hsum := (sum_le_sum hpt).trans_eq (by rw [sum_add_distrib, ← mul_sum])
    rw [sum_const, smul_eq_mul, mul_comm] at hsum
    omega
private def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allN n f
private def anyN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyN n f
private def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f n + sumN n f
private lemma allN_true_iff (n : ℕ) (f : ℕ → Bool) :
    allN n f = true ↔ ∀ i : ℕ, i < n → f i = true := by
  induction n with
  | zero => simp [allN]
  | succ k ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h; exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩
private lemma anyN_true_iff (n : ℕ) (f : ℕ → Bool) :
    anyN n f = true ↔ ∃ i : ℕ, i < n ∧ f i = true := by
  induction n with
  | zero => simp [anyN]
  | succ k ih =>
    simp only [anyN, Bool.or_eq_true, ih]
    constructor
    · rintro (hk | ⟨i, hi, hfi⟩)
      · exact ⟨k, Nat.lt_succ_self k, hk⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inr ⟨i, h, hfi⟩
      · exact Or.inl hfi
private lemma sumN_eq_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    sumN n f = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [sumN, ih, Fin.val_castSucc, Fin.val_last, Nat.add_comm]
private structure NRow where
  pos : List ℕ
  neg : List ℕ
  rPos : ℕ
  rNeg : ℕ
private def dotNatAux : ℕ → List ℕ → (ℕ → ℕ) → ℕ
  | _, [], _ => 0
  | k, c :: rest, n => Nat.add (Nat.mul c (n k)) (dotNatAux (Nat.add k 1) rest n)
private def dotNat (a : List ℕ) (n : ℕ → ℕ) : ℕ := dotNatAux 0 a n
private def nVecZero : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: nVecZero k
private def nVecUnit : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | t + 1, v => 0 :: nVecUnit t v
private def nVecScale (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => Nat.mul s x :: nVecScale s xs
private def nVecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.add x y :: nVecAdd xs ys
private def nAddScaled (y : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | _, [] => []
  | x :: xs, a :: acc => Nat.add a (Nat.mul y x) :: nAddScaled y xs acc
private def nGetRow : ℕ → List NRow → NRow
  | _, [] => ⟨[], [], 0, 0⟩
  | 0, r :: _ => r
  | k + 1, _ :: rs => nGetRow k rs
private def ysInBounds (len : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (idx, _) :: rest => Nat.blt idx len && ysInBounds len rest
private def nCombAcc (cs : List NRow) : List (ℕ × ℕ) → List ℕ × List ℕ × ℕ × ℕ → List ℕ × List ℕ × ℕ × ℕ
  | [], st => st
  | (idx, y) :: rest, (ap, an, rp, rn) =>
    let r := nGetRow idx cs
    nCombAcc cs rest
      (nAddScaled y r.pos ap, nAddScaled y r.neg an,
       Nat.add rp (Nat.mul y r.rPos), Nat.add rn (Nat.mul y r.rNeg))
private def nAllLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.ble a b && nAllLe as bs
  | _, _ => false
private def nCheckRem (t : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (lt lo g : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
    let wt := Nat.mul g (wb t)
    let rem := if isOut t then Nat.sub (Nat.sub wt lt) lo else Nat.sub wt lt
    Nat.ble (Nat.add rem q) p && nCheckRem (Nat.add t 1) isOut wb lt lo g ps qs
  | _, _ => false
private def k7LeafOk (m : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (cs : List NRow) (csLen : ℕ) (lt lo g : ℕ) (ys : List (ℕ × ℕ)) : Bool :=
  ysInBounds csLen ys &&
  let z := nVecZero m
  let (ap, an, rp, rn) := nCombAcc cs ys (z, z, 0, 0)
  if Nat.beq g 0 then
    nAllLe an ap && Nat.ble (Nat.add rp 1) rn
  else
    nCheckRem 0 isOut wb lt lo g ap an &&
    Nat.ble (Nat.add (Nat.add (Nat.mul lt capTot) (Nat.mul lo capOut)) rp) (Nat.add (Nat.mul g rhs) rn)
private def LinOk (m : ℕ) (cs : List NRow) (n : ℕ → ℕ) : Prop :=
  ∀ r ∈ cs, r.pos.length ≤ m ∧ r.neg.length ≤ m ∧ dotNat r.pos n + r.rNeg ≤ dotNat r.neg n + r.rPos
private lemma nVecZero_len (m : ℕ) : (nVecZero m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [nVecZero, ih]
private lemma dotNatAux_zero (k m : ℕ) (n : ℕ → ℕ) : dotNatAux k (nVecZero m) n = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [nVecZero, dotNatAux, ih]
private lemma nVecUnit_len (t v : ℕ) : (nVecUnit t v).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [nVecUnit, ih]
private lemma dotNatAux_unit (k t v : ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecUnit t v) n = v * n (k + t) := by
  induction t generalizing k with
  | zero => simp [nVecUnit, dotNatAux]
  | succ t ih =>
    simp only [nVecUnit, dotNatAux, Nat.mul_eq, Nat.add_eq, Nat.zero_mul, Nat.zero_add]
    rw [ih (k + 1), show k + 1 + t = k + (t + 1) by omega]
private lemma dotNat_unit (t v : ℕ) (n : ℕ → ℕ) : dotNat (nVecUnit t v) n = v * n t := by
  simpa [dotNat] using dotNatAux_unit 0 t v n
private lemma nVecScale_len (s : ℕ) (xs : List ℕ) : (nVecScale s xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [nVecScale, ih]
private lemma dotNatAux_scale (k s : ℕ) (xs : List ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecScale s xs) n = s * dotNatAux k xs n := by
  induction xs generalizing k with
  | nil => simp [nVecScale, dotNatAux]
  | cons x xs ih =>
    simp only [nVecScale, dotNatAux, ih (k + 1)]
    change s * x * n k + s * dotNatAux (k + 1) xs n = s * (x * n k + dotNatAux (k + 1) xs n)
    ring
private lemma dotNat_scale (s : ℕ) (xs : List ℕ) (n : ℕ → ℕ) :
    dotNat (nVecScale s xs) n = s * dotNat xs n := dotNatAux_scale 0 s xs n
private lemma nVecAdd_len (xs ys : List ℕ) : (nVecAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [nVecAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nVecAdd]
    | cons y ys => simp [nVecAdd, ih ys, Nat.succ_max_succ]
private lemma dotNatAux_add (k : ℕ) (xs ys : List ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecAdd xs ys) n = dotNatAux k xs n + dotNatAux k ys n := by
  induction xs generalizing k ys with
  | nil => simp [nVecAdd, dotNatAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nVecAdd, dotNatAux]
    | cons y ys =>
      simp only [nVecAdd, dotNatAux, ih (k + 1) ys]
      change (x + y) * n k + (dotNatAux (k + 1) xs n + dotNatAux (k + 1) ys n) =
        x * n k + dotNatAux (k + 1) xs n + (y * n k + dotNatAux (k + 1) ys n)
      ring
private lemma dotNat_add (xs ys : List ℕ) (n : ℕ → ℕ) :
    dotNat (nVecAdd xs ys) n = dotNat xs n + dotNat ys n := dotNatAux_add 0 xs ys n
private lemma nAddScaled_len (y : ℕ) (xs acc : List ℕ) : (nAddScaled y xs acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases acc with
    | nil => rfl
    | cons a acc => simp [nAddScaled, ih acc]
private lemma dotNatAux_addScaled (k y : ℕ) (xs acc : List ℕ) (hlen : xs.length ≤ acc.length) (n : ℕ → ℕ) :
    dotNatAux k (nAddScaled y xs acc) n = dotNatAux k acc n + y * dotNatAux k xs n := by
  induction xs generalizing k acc with
  | nil => simp [nAddScaled, dotNatAux]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons a acc =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      simp only [nAddScaled, dotNatAux, ih (k + 1) acc hlen]
      change (a + y * x) * n k + (dotNatAux (k + 1) acc n + y * dotNatAux (k + 1) xs n) =
        a * n k + dotNatAux (k + 1) acc n + y * (x * n k + dotNatAux (k + 1) xs n)
      ring
private lemma dotNat_addScaled (y : ℕ) (xs acc : List ℕ) (hlen : xs.length ≤ acc.length) (n : ℕ → ℕ) :
    dotNat (nAddScaled y xs acc) n = dotNat acc n + y * dotNat xs n :=
  dotNatAux_addScaled 0 y xs acc hlen n
private lemma nGetRow_mem (cs : List NRow) (idx : ℕ) (h : idx < cs.length) : nGetRow idx cs ∈ cs := by
  induction cs generalizing idx with
  | nil => simp at h
  | cons r rs ih =>
    cases idx with
    | zero => simp [nGetRow]
    | succ k => exact List.mem_cons_of_mem r (ih k (by simp at h; omega))
private lemma nCombAcc_sound (m : ℕ) (cs : List NRow) (n : ℕ → ℕ) (hcs : LinOk m cs n)
    (ys : List (ℕ × ℕ)) (hin : ysInBounds cs.length ys = true)
    (ap an : List ℕ) (rp rn : ℕ)
    (hap : ap.length = m) (han : an.length = m)
    (hinv : dotNat ap n + rn ≤ dotNat an n + rp) :
    let res := nCombAcc cs ys (ap, an, rp, rn)
    res.1.length = m ∧ res.2.1.length = m ∧ dotNat res.1 n + res.2.2.2 ≤ dotNat res.2.1 n + res.2.2.1 := by
  induction ys generalizing ap an rp rn with
  | nil => exact ⟨hap, han, hinv⟩
  | cons p rest ih =>
    simp only [ysInBounds, Bool.and_eq_true] at hin
    have hidx : p.1 < cs.length := (Iff.of_eq Nat.blt_eq).mp hin.1
    obtain ⟨hplen, hnlen, hr⟩ := hcs _ (nGetRow_mem cs p.1 hidx)
    dsimp only [nCombAcc]
    refine ih hin.2 _ _ _ _ (by rw [nAddScaled_len, hap]) (by rw [nAddScaled_len, han]) ?_
    rw [dotNat_addScaled p.2 _ ap (hap ▸ hplen), dotNat_addScaled p.2 _ an (han ▸ hnlen)]
    have hmul : p.2 * dotNat (nGetRow p.1 cs).pos n + p.2 * (nGetRow p.1 cs).rNeg ≤
        p.2 * dotNat (nGetRow p.1 cs).neg n + p.2 * (nGetRow p.1 cs).rPos := by
      have := Nat.mul_le_mul_left p.2 hr; simp only [Nat.mul_add] at this; exact this
    change dotNat ap n + p.2 * dotNat (nGetRow p.1 cs).pos n + (rn + p.2 * (nGetRow p.1 cs).rNeg) ≤
      dotNat an n + p.2 * dotNat (nGetRow p.1 cs).neg n + (rp + p.2 * (nGetRow p.1 cs).rPos)
    omega
private lemma nAllLe_sound (k : ℕ) (as bs : List ℕ) (n : ℕ → ℕ) (h : nAllLe as bs = true) :
    dotNatAux k as n ≤ dotNatAux k bs n := by
  induction as generalizing k bs with
  | nil =>
    cases bs with
    | nil => exact le_rfl
    | cons _ _ => simp [nAllLe] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [nAllLe] at h
    | cons b bs =>
      simp only [nAllLe, Bool.and_eq_true] at h
      have hab : a ≤ b := Nat.le_of_ble_eq_true h.1
      have hrest := ih (k + 1) bs h.2
      simp only [dotNatAux]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) hrest
private lemma nCheckRem_sound (isOut : ℕ → Bool) (wb : ℕ → ℕ) (lt lo g : ℕ) (n : ℕ → ℕ) :
    ∀ (k : ℕ) (ps qs : List ℕ), ps.length = qs.length →
    nCheckRem k isOut wb lt lo g ps qs = true →
    (∑ i : Fin ps.length, n (k + i.1) * (if isOut (k + i.1) = true then g * wb (k + i.1) - lt - lo else g * wb (k + i.1) - lt)) +
      dotNatAux k qs n ≤ dotNatAux k ps n := by
  intro k ps
  induction ps generalizing k with
  | nil =>
    intro qs hlen _
    cases qs with
    | nil => simp [dotNatAux]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro qs hlen hok
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [nCheckRem, Bool.and_eq_true] at hok
      have h0 : (if isOut k = true then g * wb k - lt - lo else g * wb k - lt) + q ≤ p := by
        have hle := Nat.le_of_ble_eq_true hok.1
        simpa only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using hle
      have hrest := ih (k + 1) qs hlen hok.2
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, dotNatAux]
      have hshift : (∑ i : Fin ps.length, n (k + (i.1 + 1)) *
          (if isOut (k + (i.1 + 1)) = true then g * wb (k + (i.1 + 1)) - lt - lo else g * wb (k + (i.1 + 1)) - lt)) =
          ∑ i : Fin ps.length, n (k + 1 + i.1) *
          (if isOut (k + 1 + i.1) = true then g * wb (k + 1 + i.1) - lt - lo else g * wb (k + 1 + i.1) - lt) :=
        sum_congr rfl fun i _ => by rw [show k + (i.1 + 1) = k + 1 + i.1 by omega]
      rw [hshift]
      have hhead : n k * (if isOut k = true then g * wb k - lt - lo else g * wb k - lt) + q * n k ≤ p * n k := by
        have := Nat.mul_le_mul_right (n k) h0
        simp only [Nat.add_mul] at this
        rw [Nat.mul_comm (n k)]
        exact this
      simp only [Nat.add_eq, Nat.mul_eq]
      by_cases hi : isOut k = true <;> simp only [hi, ite_true, ite_false] at hhead ⊢ <;> omega
private lemma k7LeafOk_sound (m : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (cs : List NRow) (lt lo g : ℕ) (ys : List (ℕ × ℕ))
    (hok : k7LeafOk m isOut wb capTot capOut rhs cs cs.length lt lo g ys = true)
    (n : ℕ → ℕ) (hcs : LinOk m cs n)
    (S : Block13) (vType : Fin 13 → Fin m)
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => isOut (vType v).1 = true).card ≤ capOut)
    (hcnt : ∀ t : Fin m, (S.filter fun v => vType v = t).card ≤ n t.1) :
    ∑ v ∈ S, wb (vType v).1 ≤ rhs := by
  dsimp only [k7LeafOk] at hok
  rw [Bool.and_eq_true] at hok
  have hcomb := nCombAcc_sound m cs n hcs ys hok.1 (nVecZero m) (nVecZero m) 0 0
    (nVecZero_len m) (nVecZero_len m) (by simp [dotNat, dotNatAux_zero])
  set res := nCombAcc cs ys (nVecZero m, nVecZero m, 0, 0)
  obtain ⟨hap, han, hle_comb⟩ := hcomb
  have hok2 := hok.2
  by_cases hg0 : g = 0
  · have hbeq : Nat.beq g 0 = true := (Iff.of_eq Nat.beq_eq).mpr hg0
    rw [if_pos hbeq, Bool.and_eq_true] at hok2
    have hnn := nAllLe_sound 0 res.2.1 res.1 n hok2.1
    have hrn : res.2.2.1 + 1 ≤ res.2.2.2 := Nat.le_of_ble_eq_true hok2.2
    change dotNat res.2.1 n ≤ dotNat res.1 n at hnn
    omega
  · have hbeq : Nat.beq g 0 = false := by cases h : Nat.beq g 0; rfl; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hg0
    rw [if_neg (by rw [hbeq]; exact Bool.false_ne_true), Bool.and_eq_true] at hok2
    have hrem_sum := nCheckRem_sound isOut wb lt lo g n 0 res.1 res.2.1 (hap.trans han.symm) hok2.1
    have hrhs : lt * capTot + lo * capOut + res.2.2.1 ≤ g * rhs + res.2.2.2 := by
      have hle := Nat.le_of_ble_eq_true hok2.2
      simpa only [Nat.add_eq, Nat.mul_eq] using hle
    let rem (t : Fin m) : ℕ := if isOut t.1 = true then g * wb t.1 - lt - lo else g * wb t.1 - lt
    have hrem_m : (∑ t : Fin m, n t.1 * rem t) + dotNat res.2.1 n ≤ dotNat res.1 n := by
      have hbij : (∑ t : Fin m, n t.1 * rem t) =
          ∑ i : Fin res.1.length, n (0 + i.1) * (if isOut (0 + i.1) = true then g * wb (0 + i.1) - lt - lo else g * wb (0 + i.1) - lt) :=
        sum_bij (fun t _ => ⟨t.1, hap.symm ▸ t.2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, hap ▸ i.2⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp [rem])
      rw [hbij]; exact hrem_sum
    have hsum_by_type : ∑ v ∈ S, rem (vType v) ≤ ∑ t : Fin m, n t.1 * rem t := by
      have hpart : ∑ v ∈ S, rem (vType v) = ∑ t : Fin m, ∑ v ∈ S.filter (fun v => vType v = t), rem (vType v) := by
        rw [← sum_biUnion]
        · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 =>
            hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hpart]
      refine sum_le_sum fun t _ => ?_
      calc ∑ v ∈ S.filter (fun v => vType v = t), rem (vType v)
          = ∑ _v ∈ S.filter (fun v => vType v = t), rem t := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
        _ = (S.filter fun v => vType v = t).card * rem t := by rw [sum_const, smul_eq_mul]
        _ ≤ n t.1 * rem t := Nat.mul_le_mul_right _ (hcnt t)
    have hpt : ∀ v ∈ S, g * wb (vType v).1 ≤ lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v) := fun v _ => by
      dsimp only [rem]; split_ifs <;> omega
    have hnat : g * ∑ v ∈ S, wb (vType v).1 ≤ lt * capTot + lo * capOut + ∑ t : Fin m, n t.1 * rem t := by
      have h1 : g * ∑ v ∈ S, wb (vType v).1 ≤
          lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
        rw [mul_sum]
        calc ∑ v ∈ S, g * wb (vType v).1
            ≤ ∑ v ∈ S, (lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v)) := sum_le_sum hpt
          _ = (∑ _v ∈ S, lt) + (∑ v ∈ S, if isOut (vType v).1 = true then lo else 0) + ∑ v ∈ S, rem (vType v) := by
              rw [sum_add_distrib, sum_add_distrib]
          _ = lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
              rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
      have h4 : lt * S.card ≤ lt * capTot := Nat.mul_le_mul_left _ hScard
      have h5 : lo * (S.filter fun v => isOut (vType v).1 = true).card ≤ lo * capOut := Nat.mul_le_mul_left _ hSout
      omega
    have hfin : g * ∑ v ∈ S, wb (vType v).1 ≤ g * rhs := by omega
    exact Nat.le_of_mul_le_mul_left hfin (Nat.pos_of_ne_zero hg0)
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
private def pairGPrevBound {m : ℕ} (allow pairG : Finset (Fin m)) (c : Fin m) : ℕ :=
  let bef := (allow.filter fun j => j.1 < c.1).card
  let befPG := (allow.filter fun j => j.1 < c.1 ∧ j ∈ pairG).card
  if c ∈ pairG then bef - befPG else (bef - befPG) + min 1 befPG
private lemma future_slack_pairgroup {m : ℕ} (Sch allow pairG : Finset (Fin m)) (nd : ℕ) (c : Fin m)
    (hsub : Sch ⊆ allow) (hcard : Sch.card = nd) (hpg : (Sch ∩ pairG).card ≤ 1) (hc : c ∈ Sch) :
    nd - 1 - (Sch.filter fun j => c.1 < j.1).card ≤ min (nd - 1) (pairGPrevBound allow pairG c) := by
  let Slt := Sch.filter fun j => j.1 < c.1
  let Sgt := Sch.filter fun j => c.1 < j.1
  have hpart_Sch : Slt.card + 1 + Sgt.card = Sch.card := by
    have hdj1 : Disjoint Slt {c} := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_filter.mp h1).2; rw [mem_singleton.mp h2] at this; omega
    have hdj2 : Disjoint (Slt ∪ {c}) Sgt := disjoint_left.mpr fun j h1 h2 => by
      have hgt := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hlt | heq
      · have := (mem_filter.mp hlt).2; omega
      · rw [mem_singleton.mp heq] at hgt; omega
    have hu : (Slt ∪ {c}) ∪ Sgt = Sch := by
      ext j; simp only [Slt, Sgt, mem_union, mem_filter, mem_singleton]
      constructor
      · rintro ((⟨hj, _⟩ | rfl) | ⟨hj, _⟩); exact hj; exact hc; exact hj
      · intro hj
        rcases lt_trichotomy j.1 c.1 with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · exact Or.inl (Or.inr (Fin.ext h2))
        · exact Or.inr ⟨hj, h3⟩
    rw [← hu, card_union_of_disjoint hdj2, card_union_of_disjoint hdj1, card_singleton]
  have hSlt_eq : nd - 1 - Sgt.card = Slt.card := by omega
  rw [hSlt_eq]
  refine le_min (by omega) ?_
  have hpart_lt : (Slt \ pairG).card + (Slt ∩ pairG).card = Slt.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have hA_part : (allow.filter fun j => j.1 < c.1 ∧ j ∉ pairG).card +
      (allow.filter fun j => j.1 < c.1 ∧ j ∈ pairG).card =
      (allow.filter fun j => j.1 < c.1).card := by
    have hd : Disjoint (allow.filter fun j => j.1 < c.1 ∧ j ∉ pairG)
        (allow.filter fun j => j.1 < c.1 ∧ j ∈ pairG) :=
      disjoint_left.mpr fun j h1 h2 => (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    rw [← card_union_of_disjoint hd]; congr 1
    ext j; simp only [mem_union, mem_filter]; tauto
  have h1 : (Slt \ pairG).card ≤ (allow.filter fun j => j.1 < c.1 ∧ j ∉ pairG).card :=
    card_le_card fun j hj => by
      have hjS := (mem_sdiff.mp hj).1; have hjnp := (mem_sdiff.mp hj).2
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hjS).1, (mem_filter.mp hjS).2, hjnp⟩
  dsimp only [pairGPrevBound]
  split_ifs with hcpg
  · have h2 : (Slt ∩ pairG).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro j hj
      have hjlt : j.1 < c.1 := (mem_filter.mp (mem_inter.mp hj).1).2
      have hne : j ≠ c := fun h => by rw [h] at hjlt; omega
      have hsub2 : ({j, c} : Finset (Fin m)) ⊆ Sch ∩ pairG :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1, (mem_inter.mp hj).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc, hcpg⟩))
      have := (card_pair hne).symm ▸ card_le_card hsub2; omega
    omega
  · have h2a : (Slt ∩ pairG).card ≤ 1 :=
      (card_le_card fun j hj => mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hj).1).1, (mem_inter.mp hj).2⟩).trans hpg
    have h2b : (Slt ∩ pairG).card ≤ (allow.filter fun j => j.1 < c.1 ∧ j ∈ pairG).card :=
      card_le_card fun j hj => mem_filter.mpr ⟨hsub (mem_filter.mp (mem_inter.mp hj).1).1,
        (mem_filter.mp (mem_inter.mp hj).1).2, (mem_inter.mp hj).2⟩
    omega
private def pow2Nat : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32
private def bitIn5 (mask c : ℕ) : Bool := Nat.beq ((mask / pow2Nat c) % 2) 1
private def popcount5 (mask : ℕ) : ℕ := sumN 5 fun c => if bitIn5 mask c then 1 else 0
private def maskOfFinset (F : Finset (Fin 5)) : ℕ :=
  ∑ i : Fin 5, if i ∈ F then pow2Nat i.1 else 0
private lemma bitIn5_maskOfFinset (F : Finset (Fin 5)) (i : Fin 5) :
    bitIn5 (maskOfFinset F) i.1 = decide (i ∈ F) := by
  have hsum : maskOfFinset F =
      (if (0 : Fin 5) ∈ F then 1 else 0) +
      (if (1 : Fin 5) ∈ F then 2 else 0) +
      (if (2 : Fin 5) ∈ F then 4 else 0) +
      (if (3 : Fin 5) ∈ F then 8 else 0) +
      (if (4 : Fin 5) ∈ F then 16 else 0) := by
    simp only [maskOfFinset, Fin.sum_univ_five]; rfl
  rw [hsum]
  fin_cases i
  all_goals
    (first
      | change bitIn5 _ 0 = decide ((0 : Fin 5) ∈ F)
      | change bitIn5 _ 1 = decide ((1 : Fin 5) ∈ F)
      | change bitIn5 _ 2 = decide ((2 : Fin 5) ∈ F)
      | change bitIn5 _ 3 = decide ((3 : Fin 5) ∈ F)
      | change bitIn5 _ 4 = decide ((4 : Fin 5) ∈ F))
    by_cases h0 : (0 : Fin 5) ∈ F <;> by_cases h1 : (1 : Fin 5) ∈ F <;>
    by_cases h2 : (2 : Fin 5) ∈ F <;> by_cases h3 : (3 : Fin 5) ∈ F <;>
    by_cases h4 : (4 : Fin 5) ∈ F <;>
    simp only [h0, h1, h2, h3, h4, ↓reduceIte, decide_true, decide_false] <;> rfl
private lemma maskOfFinset_lt32 (F : Finset (Fin 5)) : maskOfFinset F < 32 := by
  have hsum : maskOfFinset F =
      (if (0 : Fin 5) ∈ F then 1 else 0) +
      (if (1 : Fin 5) ∈ F then 2 else 0) +
      (if (2 : Fin 5) ∈ F then 4 else 0) +
      (if (3 : Fin 5) ∈ F then 8 else 0) +
      (if (4 : Fin 5) ∈ F then 16 else 0) := by
    simp only [maskOfFinset, Fin.sum_univ_five]; rfl
  rw [hsum]; split_ifs <;> omega
private lemma popcount5_maskOfFinset (F : Finset (Fin 5)) : popcount5 (maskOfFinset F) = F.card := by
  dsimp only [popcount5]
  rw [sumN_eq_sum_fin]
  have hcongr : ∑ i : Fin 5, (if bitIn5 (maskOfFinset F) i.1 = true then 1 else 0) =
      ∑ i : Fin 5, (if i ∈ F then 1 else 0) :=
    sum_congr rfl fun i _ => by rw [bitIn5_maskOfFinset]; simp
  rw [hcongr, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1; ext i; simp
private def t4D2 : ℕ → ℕ
  | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 9 | 5 => 10 | 6 => 10 | 7 => 9 | 8 => 9
  | 9 => 8 | 10 => 8 | 11 => 7 | 12 => 8 | 13 => 8 | 14 => 7 | 15 => 6
  | 16 => 8 | 17 => 8 | 18 => 8 | 19 => 8 | 20 => 7 | 21 => 7 | 22 => 6 | _ => 0
private def t4D3 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1
  | 9 => 2 | 10 => 2 | 11 => 2 | 12 => 2 | 13 => 2 | 14 => 2 | 15 => 3
  | 16 => 2 | 17 => 2 | 18 => 2 | 19 => 2 | 20 => 2 | 21 => 2 | 22 => 3 | _ => 0
private def t4D4 : ℕ → ℕ
  | 3 | 4 | 7 | 8 | 11 | 14 | 20 | 21 => 1 | _ => 0
private def t4Sl : ℕ → ℕ
  | 1 | 12 | 13 | 14 | 15 | 16 | 17 | 20 | 22 => 1 | _ => 0
private def t4Nd : ℕ → ℕ
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 3 | 7 => 3 | 8 => 2
  | 9 => 2 | 10 => 1 | 11 => 1 | 12 => 3 | 13 => 2 | 14 => 2 | 15 => 1
  | 16 => 2 | 17 => 3 | 18 => 1 | 19 => 2 | 20 => 2 | 21 => 1 | 22 => 1 | _ => 0
private def t4In0 : ℕ → ℕ
  | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => 1 | _ => 0
private def t4IsOut (t : ℕ) : Bool := Nat.beq (t4D4 t) 0
private def k3Of (sz wc : ℕ) : ℕ :=
  let n4c := wc - 3 * sz
  (sz - n4c) * (1 + n4c)
private def validF4 (w0 : ℕ) (has4 non4 : ℕ → Bool) (t mask : ℕ) : Bool :=
  let d3 := t4D3 t
  let sl := t4Sl t
  let in0 := t4In0 t
  if Nat.blt d3 (sl + in0) then false
  else
    let d3_15 := d3 - sl - in0
    if !Nat.beq (popcount5 mask) d3_15 then false
    else if Nat.beq in0 0 && Nat.beq w0 13 then false
    else if (Nat.beq t 7 || Nat.beq t 8 || Nat.beq t 14) && Nat.beq w0 12 then false
    else if Nat.beq (t4D4 t) 0 then
      allN 5 fun c => !bitIn5 mask c || non4 c
    else if Nat.beq d3_15 1 && (Nat.beq in0 0 || Nat.beq w0 12) then
      allN 5 fun c => !bitIn5 mask c || has4 c
    else if Nat.beq d3_15 2 then
      (anyN 5 fun c => bitIn5 mask c && has4 c) && (anyN 5 fun c => bitIn5 mask c && non4 c)
    else true
private def avf4 (w0 : ℕ) (w15 sz15 : ℕ → ℕ) (has4 : ℕ → Bool) (t mask c : ℕ) : ℕ :=
  let d2 := t4D2 t
  let d4 := t4D4 t
  let sl := t4Sl t
  let in0 := t4In0 t
  let nHas4 := sumN 5 fun f => if bitIn5 mask f && has4 f then 1 else 0
  let c0_is_4 := Nat.beq in0 1 && Nat.beq w0 13 && Nat.beq d4 1 && Nat.beq nHas4 0
  let b0 := if Nat.beq in0 1 &&
      ((Nat.beq w0 12 && Nat.ble 11 (w15 c)) || (c0_is_4 && Nat.ble 10 (w15 c)))
      then 1 else 0
  let c0_has4 := Nat.beq in0 1 && Nat.beq w0 13
  let bonus := sl + b0 + sumN 5 fun f =>
    if bitIn5 mask f &&
      (Nat.ble (w15 f) (w15 c + (if Nat.beq d4 1 && !c0_has4 && has4 f && Nat.beq nHas4 1 then 3 else 2)) ||
       Nat.beq (sz15 f) 1) then 1 else 0
  d2 + bonus - w15 c
private def sc4Of (w0 : ℕ) (w15 sz15 : ℕ → ℕ) (has4 : ℕ → Bool) (allowM pairGM : ℕ → Bool) (t mask c : ℕ) : ℕ :=
  if !allowM c then 0
  else
    let av := avf4 w0 w15 sz15 has4 t mask c
    let bef := sumN c fun j => if allowM j then 1 else 0
    let befPG := sumN c fun j => if allowM j && pairGM j then 1 else 0
    let prev := if pairGM c then bef - befPG else (bef - befPG) + min 1 befPG
    av - min (t4Nd t - 1) prev
private def k7Max4ModeActiveT (w0 m t : ℕ) : Bool :=
  if Nat.beq w0 13 && Nat.beq (t4In0 t) 0 then false
  else if Nat.beq w0 12 && (Nat.beq t 7 || Nat.beq t 8 || Nat.beq t 14) then false
  else match m with
  | 0  => Nat.beq t 0 || Nat.beq t 5 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 15
  | 1  => Nat.beq t 1 || Nat.beq t 5 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 15
  | 2  => Nat.beq t 2 || Nat.beq t 5 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 15
  | 3  => Nat.beq t 6 || Nat.beq t 5 || Nat.beq t 7 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 14 || Nat.beq t 15 ||
          Nat.beq t 4 || Nat.beq t 17 || Nat.beq t 19 || Nat.beq t 20 || Nat.beq t 21 || Nat.beq t 22
  | 4  => Nat.beq t 3 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 15
  | 5  => Nat.beq t 8 || Nat.beq t 7 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 14 || Nat.beq t 15
  | 9  => Nat.beq t 16 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 15
  | 10 => Nat.beq t 18 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 15
  | 6  => Nat.beq t 13 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 12 || Nat.beq t 14 || Nat.beq t 15 ||
          Nat.beq t 20 || Nat.beq t 21 || Nat.beq t 22
  | 7  => Nat.beq t 10 || Nat.beq t 9 || Nat.beq t 11 || Nat.beq t 14 || Nat.beq t 15 ||
          Nat.beq t 20 || Nat.beq t 21 || Nat.beq t 22
  | 8  => Nat.beq t 11 || Nat.beq t 14 || Nat.beq t 15 ||
          Nat.beq t 20 || Nat.beq t 21 || Nat.beq t 22
  | _  => false
private def k7Max4RowsOk (w0 : ℕ) (w15 sz15 : ℕ → ℕ) (has4 non4 : ℕ → Bool)
    (Dm : ℕ → ℕ)
    (allowM pairGM : ℕ → ℕ → ℕ → ℕ → Bool)
    (Xtbl : ℕ → ℕ → ℕ → ℕ → ℕ)
    (Mtbl : ℕ → ℕ → ℕ → ℕ → ℕ) : Bool :=
  allN 11 fun m =>
    if Nat.beq w0 13 && (Nat.beq m 0 || Nat.beq m 1 || Nat.beq m 2 || Nat.beq m 4 || Nat.beq m 9 || Nat.beq m 10) then true
    else if Nat.beq w0 12 && Nat.beq m 5 then true
    else
      let D := Dm m
      Nat.blt 0 D &&
      allN 23 fun t =>
        if !k7Max4ModeActiveT w0 m t then true
        else allN 32 fun mask =>
          if !validF4 w0 has4 non4 t mask then true
          else
            let al := allowM m t mask
            let pg := pairGM m t mask
            let xv := Xtbl m t mask
            allN 5 (fun c =>
              Nat.ble (xv c) D &&
              (al c || Nat.beq (xv c) 0) &&
              (!al c || !bitIn5 mask c) &&
              (!pg c || al c) &&
              (!al c ||
                let s := sc4Of w0 w15 sz15 has4 al pg t mask c
                Nat.blt 0 s &&
                allN 13 fun b => if Nat.ble s b then Nat.ble (xv c) (Mtbl m t c b) else true)) &&
            Nat.ble (sumN 5 fun c => if pg c then xv c else 0) D &&
            Nat.ble (D * t4Nd t) (sumN 5 xv)
private def m4VT      : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
private def m4VD3     : List ℕ := [0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,3,2,2,2,2,2,2,3]
private def m4VD4     : List ℕ := [0,0,0,1,1,0,0,1,1,0,0,1,0,0,1,0,0,0,0,0,1,1,0]
private def m4VSl     : List ℕ := [0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,0,1,0,1]
private def m4VOut    : List ℕ := [1,1,1,0,0,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,0,0,1]
private def m4VOutD3  : List ℕ := [0,1,1,0,0,1,1,0,0,2,2,0,2,2,0,3,2,2,2,2,0,0,3]
private def m4VSlDeg  : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,1,0,0,1,0,2]
private def m4VD315_0 : List ℕ := [1,1,0,0,0,1,1,1,1,0,0,0,1,1,1,0,0,0,0,0,0,0,0]
private def m4VQ      : List ℕ := [1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]
private def m4V78     : List ℕ := [0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def m4VT7     : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,0]
private def m4VD3_7   : List ℕ := [0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,0,2,2,2,2,2,2,0]
private def m4VT8     : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,0,1,1,0,0,1,1,1,1,0,0,0]
private def m4VD3_8   : List ℕ := [0,1,1,1,1,1,1,1,1,2,2,0,2,2,0,0,2,2,2,2,0,0,0]
private def m4VD4_8   : List ℕ := [0,0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def m4VInact (w0 m : ℕ) : List ℕ :=
  [if k7Max4ModeActiveT w0 m 0 then 0 else 1, if k7Max4ModeActiveT w0 m 1 then 0 else 1,
   if k7Max4ModeActiveT w0 m 2 then 0 else 1, if k7Max4ModeActiveT w0 m 3 then 0 else 1,
   if k7Max4ModeActiveT w0 m 4 then 0 else 1, if k7Max4ModeActiveT w0 m 5 then 0 else 1,
   if k7Max4ModeActiveT w0 m 6 then 0 else 1, if k7Max4ModeActiveT w0 m 7 then 0 else 1,
   if k7Max4ModeActiveT w0 m 8 then 0 else 1, if k7Max4ModeActiveT w0 m 9 then 0 else 1,
   if k7Max4ModeActiveT w0 m 10 then 0 else 1, if k7Max4ModeActiveT w0 m 11 then 0 else 1,
   if k7Max4ModeActiveT w0 m 12 then 0 else 1, if k7Max4ModeActiveT w0 m 13 then 0 else 1,
   if k7Max4ModeActiveT w0 m 14 then 0 else 1, if k7Max4ModeActiveT w0 m 15 then 0 else 1,
   if k7Max4ModeActiveT w0 m 16 then 0 else 1, if k7Max4ModeActiveT w0 m 17 then 0 else 1,
   if k7Max4ModeActiveT w0 m 18 then 0 else 1, if k7Max4ModeActiveT w0 m 19 then 0 else 1,
   if k7Max4ModeActiveT w0 m 20 then 0 else 1, if k7Max4ModeActiveT w0 m 21 then 0 else 1,
   if k7Max4ModeActiveT w0 m 22 then 0 else 1]
private def m4VsT (m : ℕ) : Option ℕ := match m with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 6 | 4 => some 3
  | 5 => some 8 | 6 => some 13 | 7 => some 10 | 8 => none | 9 => some 16 | 10 => some 18 | _ => none
private def max4BaseRows (L3 w0 outCap minOutD3 : ℕ) (w15 : ℕ → ℕ) (m : ℕ) : List NRow :=
  let w01 := w0 + w15 0
  let w02 := w01 + w15 1
  let w03 := w02 + w15 2
  let w04 := w03 + w15 3
  let w05 := w04 + w15 4
  let core : List NRow := [
    ⟨m4VT, [], 13, 0⟩,
    ⟨m4VD3, [], 3 * L3 + 2, 0⟩,
    ⟨m4VD4, [], 8, 0⟩,
    ⟨nVecScale 5 m4VT, m4VD3, 63, 3 * L3⟩,
    ⟨m4VT, m4VD4, 6, 0⟩,
    ⟨nVecAdd (nVecScale 2 m4VD3) m4VD4, nVecAdd (nVecScale 6 m4VT) m4VSl, 6 * L3, 69⟩,
    ⟨m4VSl, [], 3, 0⟩,
    ⟨nVecScale 4 m4VSl, m4VSlDeg, 6, 0⟩,
    ⟨m4VOut, [], outCap, 0⟩,
    ⟨nVecScale 5 m4VOut, m4VOutD3, 5 * outCap, minOutD3⟩,
    ⟨m4VD315_0, [], 13 - w15 0, 0⟩,
    ⟨m4VT, m4VD3, 13, w0⟩,
    ⟨nVecScale 2 m4VT, m4VD3, 26, w01⟩,
    ⟨nVecScale 3 m4VT, m4VD3, 39, w02⟩,
    ⟨nVecScale 4 m4VT, m4VD3, 52, w03⟩,
    ⟨nVecScale 5 m4VT, m4VD3, 65, w04⟩,
    ⟨nVecScale 6 m4VT, m4VD3, 78, w05⟩,
    ⟨m4VQ, [], if Nat.beq w0 13 then 0 else 1, 0⟩,
    ⟨nVecUnit 14 1, [], if Nat.beq w0 13 then 1 else 0, 0⟩,
    ⟨m4V78, [], if Nat.beq w0 13 then 3 else 0, 0⟩,
    ⟨m4VInact w0 m, [], 0, 0⟩
  ]
  match m4VsT m with
  | none => core
  | some u => core ++ [⟨nVecUnit u 1, [], 1, 0⟩, ⟨[], nVecUnit u 1, 0, 1⟩]
private def max4SecHRows (L3 a b : ℕ) : List NRow :=
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  [ ⟨m4VT, [], 13, a⟩,
    ⟨[], m4VT, b, 13⟩,
    ⟨nVecScale s m4VT, nVecScale 2 m4VD3, Nat.add (Nat.mul 2 L3) (Nat.mul 13 s), Nat.add (Nat.mul 2 (Nat.add (Nat.mul 3 L3) 2)) ab⟩,
    ⟨nVecScale s m4VT, nVecAdd (nVecScale 4 m4VD3) (nVecScale 2 m4VD4), Nat.mul 13 s, Nat.add (Nat.add (Nat.mul 6 L3) 12) ab⟩ ]
private def max4SecH7Rows (L3 a b : ℕ) : List NRow :=
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  [ ⟨m4VT7, [], 13, a⟩,
    ⟨[], m4VT7, b, 13⟩,
    ⟨nVecScale s m4VT7, nVecAdd (nVecScale 4 m4VD3_7) (nVecScale 2 m4VD4), Nat.mul 13 s, Nat.add (Nat.add (Nat.mul 6 L3) 12) ab⟩ ]
private def max4SecH8Rows (L3 a b : ℕ) : List NRow :=
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  [ ⟨m4VT8, [], 13, a⟩,
    ⟨[], m4VT8, b, 13⟩,
    ⟨nVecScale s m4VT8, nVecAdd (nVecScale 4 m4VD3_8) (nVecScale 2 m4VD4_8), Nat.mul 13 s, Nat.add (Nat.add (Nat.mul 6 L3) 12) ab⟩ ]
private inductive Max4CapCert where
  | leaf (lt lo g : ℕ) (ys : List (ℕ × ℕ))
  | splitVar (t v : ℕ) (cLe cGe : Max4CapCert)
  | secH (a b : ℕ) (cLt cMid cGt : Max4CapCert)
  | secH7 (a b : ℕ) (cLt cMid cGt : Max4CapCert)
  | secH8 (a b : ℕ) (cLt cMid cGt : Max4CapCert)
private def max4CapCertOk (L3 : ℕ) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (cs : List NRow) (csLen : ℕ) : Max4CapCert → Bool
  | .leaf lt lo g ys => k7LeafOk 23 t4IsOut wb capTot capOut rhs cs csLen lt lo g ys
  | .splitVar t v cLe cGe =>
      Nat.blt t 23 &&
      let u := nVecUnit t 1
      max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨u, [], v, 0⟩]) (Nat.add csLen 1) cLe &&
      max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨[], u, 0, Nat.add v 1⟩]) (Nat.add csLen 1) cGe
  | .secH a b cLt cMid cGt =>
      (Nat.beq a 0 || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨[], m4VT, a, 14⟩]) (Nat.add csLen 1) cLt) &&
      max4CapCertOk L3 wb capTot capOut rhs (cs ++ max4SecHRows L3 a b) (Nat.add csLen 4) cMid &&
      (Nat.ble 13 b || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨m4VT, [], 13, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)
  | .secH7 a b cLt cMid cGt =>
      (Nat.beq a 0 || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨[], m4VT7, a, 14⟩]) (Nat.add csLen 1) cLt) &&
      max4CapCertOk L3 wb capTot capOut rhs (cs ++ max4SecH7Rows L3 a b) (Nat.add csLen 3) cMid &&
      (Nat.ble 13 b || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨m4VT7, [], 13, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)
  | .secH8 a b cLt cMid cGt =>
      (Nat.beq a 0 || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨[], m4VT8, a, 14⟩]) (Nat.add csLen 1) cLt) &&
      max4CapCertOk L3 wb capTot capOut rhs (cs ++ max4SecH8Rows L3 a b) (Nat.add csLen 3) cMid &&
      (Nat.ble 13 b || max4CapCertOk L3 wb capTot capOut rhs (cs ++ [⟨m4VT8, [], 13, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)
private structure Max4QuadOk (L3 : ℕ) (n : ℕ → ℕ) : Prop where
  hT_le : dotNat m4VT n ≤ 13
  hT7_le : dotNat m4VT7 n ≤ 13
  hT8_le : dotNat m4VT8 n ≤ 13
  hH_deg : let H := 13 - dotNat m4VT n
    2 * (3 * L3 + 2) ≤ 2 * dotNat m4VD3 n + 2 * L3 + H * (H - 1)
  hH_pair : let H := 13 - dotNat m4VT n
    6 * L3 + 12 ≤ H * (H - 1) + 4 * dotNat m4VD3 n + 2 * dotNat m4VD4 n
  hH7_pair : let H7 := 13 - dotNat m4VT7 n
    6 * L3 + 12 ≤ H7 * (H7 - 1) + 4 * dotNat m4VD3_7 n + 2 * dotNat m4VD4 n
  hH8_pair : let H8 := 13 - dotNat m4VT8 n
    6 * L3 + 12 ≤ H8 * (H8 - 1) + 4 * dotNat m4VD3_8 n + 2 * dotNat m4VD4_8 n
private lemma m4_quad_sec (x a b : ℕ) (ha : a ≤ x) (hb : x ≤ b) :
    x * (x - 1) + a * b ≤ (a + b - 1) * x := by
  by_cases hx0 : x = 0
  · subst hx0
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  · have hx1 : 1 ≤ x := by omega
    have hpos : 1 ≤ a + b := by omega
    zify [ha, hb, hx1, hpos]
    nlinarith
set_option maxHeartbeats 2400000 in
private lemma max4CapCertOk_sound (L3 : ℕ) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (n : ℕ → ℕ) (hq : Max4QuadOk L3 n)
    (S : Block13) (vType : Fin 13 → Fin 23)
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => t4IsOut (vType v).1 = true).card ≤ capOut)
    (hcnt : ∀ t : Fin 23, (S.filter fun v => vType v = t).card ≤ n t.1) :
    ∀ (cert : Max4CapCert) (cs : List NRow),
      LinOk 23 cs n →
      max4CapCertOk L3 wb capTot capOut rhs cs cs.length cert = true →
      ∑ v ∈ S, wb (vType v).1 ≤ rhs := by
  intro cert
  induction cert with
  | leaf lt lo g ys =>
    intro cs hcs hok
    exact k7LeafOk_sound 23 t4IsOut wb capTot capOut rhs cs lt lo g ys hok n hcs S vType hScard hSout hcnt
  | splitVar t v cLe cGe ihLe ihGe =>
    intro cs hcs hok
    simp only [max4CapCertOk, Bool.and_eq_true] at hok
    have ht : t < 23 := (Iff.of_eq Nat.blt_eq).mp hok.1
    by_cases hle : n t ≤ v
    · refine ihLe (cs ++ [⟨nVecUnit t 1, [], v, 0⟩]) ?_ (by simpa [List.length_append] using hok.2.1)
      intro r hr; rcases List.mem_append.mp hr with hr | hr
      · exact hcs r hr
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨by rw [nVecUnit_len]; omega, by simp, ?_⟩
        rw [dotNat_unit]; simp [dotNat, dotNatAux]; omega
    · refine ihGe (cs ++ [⟨[], nVecUnit t 1, 0, v + 1⟩]) ?_ (by simpa [List.length_append] using hok.2.2)
      intro r hr; rcases List.mem_append.mp hr with hr | hr
      · exact hcs r hr
      · simp only [List.mem_singleton] at hr; subst hr
        refine ⟨by simp, by rw [nVecUnit_len]; omega, ?_⟩
        rw [dotNat_unit]; simp [dotNat, dotNatAux]; omega
  | secH a b cLt cMid cGt ihLt ihMid ihGt =>
    intro cs hcs hok
    simp only [max4CapCertOk, Bool.and_eq_true, Bool.or_eq_true] at hok
    let H := 13 - dotNat m4VT n
    have hT_le := hq.hT_le
    by_cases hlt : H < a
    · rcases hok.1.1 with ha0 | hokLt
      · have := Nat.eq_of_beq_eq_true ha0; omega
      · refine ihLt (cs ++ [⟨[], m4VT, a, 14⟩]) ?_ (by simpa [List.length_append] using hokLt)
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨by simp, by simp [m4VT], ?_⟩
          have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
    · by_cases hgt : b < H
      · rcases hok.2 with hb13 | hokGt
        · have := Nat.le_of_ble_eq_true hb13; dsimp only [H] at hgt; omega
        · refine ihGt (cs ++ [⟨m4VT, [], 13, b + 1⟩]) ?_ (by simpa [List.length_append] using hokGt)
          intro r hr; rcases List.mem_append.mp hr with hr | hr
          · exact hcs r hr
          · simp only [List.mem_singleton] at hr; subst hr
            refine ⟨by simp [m4VT], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
      · refine ihMid (cs ++ max4SecHRows L3 a b) ?_ (by simpa [List.length_append, max4SecHRows] using hok.1.2)
        have hsec := m4_quad_sec H a b (by omega) (by omega)
        have hdeg := hq.hH_deg; have hpair := hq.hH_pair
        dsimp only [H] at hsec hdeg hpair ⊢
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [max4SecHRows, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · refine ⟨by simp [m4VT], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp, by simp [m4VT], ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp [nVecScale_len, m4VT], by simp [nVecScale_len, m4VD3], ?_⟩
            rw [dotNat_scale, dotNat_scale]
            have hmul : (a + b - 1) * H + (a + b - 1) * dotNat m4VT n = 13 * (a + b - 1) := by
              have h13 : H + dotNat m4VT n = 13 := by omega
              rw [← Nat.mul_add, h13, Nat.mul_comm]
            dsimp only [H] at hmul
            change (a + b - 1) * dotNat m4VT n + (2 * (3 * L3 + 2) + a * b) ≤ 2 * dotNat m4VD3 n + (2 * L3 + 13 * (a + b - 1))
            omega
          · refine ⟨by simp [nVecScale_len, m4VT], by simp [nVecAdd_len, nVecScale_len, m4VD3, m4VD4], ?_⟩
            rw [dotNat_scale, dotNat_add, dotNat_scale, dotNat_scale]
            have hmul : (a + b - 1) * H + (a + b - 1) * dotNat m4VT n = 13 * (a + b - 1) := by
              have h13 : H + dotNat m4VT n = 13 := by omega
              rw [← Nat.mul_add, h13, Nat.mul_comm]
            dsimp only [H] at hmul
            change (a + b - 1) * dotNat m4VT n + (6 * L3 + 12 + a * b) ≤ 4 * dotNat m4VD3 n + 2 * dotNat m4VD4 n + 13 * (a + b - 1)
            omega
  | secH7 a b cLt cMid cGt ihLt ihMid ihGt =>
    intro cs hcs hok
    simp only [max4CapCertOk, Bool.and_eq_true, Bool.or_eq_true] at hok
    let H7 := 13 - dotNat m4VT7 n
    have hT7_le := hq.hT7_le
    by_cases hlt : H7 < a
    · rcases hok.1.1 with ha0 | hokLt
      · have := Nat.eq_of_beq_eq_true ha0; omega
      · refine ihLt (cs ++ [⟨[], m4VT7, a, 14⟩]) ?_ (by simpa [List.length_append] using hokLt)
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨by simp, by simp [m4VT7], ?_⟩
          have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
    · by_cases hgt : b < H7
      · rcases hok.2 with hb13 | hokGt
        · have := Nat.le_of_ble_eq_true hb13; dsimp only [H7] at hgt; omega
        · refine ihGt (cs ++ [⟨m4VT7, [], 13, b + 1⟩]) ?_ (by simpa [List.length_append] using hokGt)
          intro r hr; rcases List.mem_append.mp hr with hr | hr
          · exact hcs r hr
          · simp only [List.mem_singleton] at hr; subst hr
            refine ⟨by simp [m4VT7], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
      · refine ihMid (cs ++ max4SecH7Rows L3 a b) ?_ (by simpa [List.length_append, max4SecH7Rows] using hok.1.2)
        have hsec := m4_quad_sec H7 a b (by omega) (by omega)
        have hpair := hq.hH7_pair
        dsimp only [H7] at hsec hpair ⊢
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [max4SecH7Rows, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨by simp [m4VT7], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp, by simp [m4VT7], ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp [nVecScale_len, m4VT7], by simp [nVecAdd_len, nVecScale_len, m4VD3_7, m4VD4], ?_⟩
            rw [dotNat_scale, dotNat_add, dotNat_scale, dotNat_scale]
            have hmul : (a + b - 1) * H7 + (a + b - 1) * dotNat m4VT7 n = 13 * (a + b - 1) := by
              have h13 : H7 + dotNat m4VT7 n = 13 := by omega
              rw [← Nat.mul_add, h13, Nat.mul_comm]
            dsimp only [H7] at hmul
            change (a + b - 1) * dotNat m4VT7 n + (6 * L3 + 12 + a * b) ≤ 4 * dotNat m4VD3_7 n + 2 * dotNat m4VD4 n + 13 * (a + b - 1)
            omega
  | secH8 a b cLt cMid cGt ihLt ihMid ihGt =>
    intro cs hcs hok
    simp only [max4CapCertOk, Bool.and_eq_true, Bool.or_eq_true] at hok
    let H8 := 13 - dotNat m4VT8 n
    have hT8_le := hq.hT8_le
    by_cases hlt : H8 < a
    · rcases hok.1.1 with ha0 | hokLt
      · have := Nat.eq_of_beq_eq_true ha0; omega
      · refine ihLt (cs ++ [⟨[], m4VT8, a, 14⟩]) ?_ (by simpa [List.length_append] using hokLt)
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [List.mem_singleton] at hr; subst hr
          refine ⟨by simp, by simp [m4VT8], ?_⟩
          have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
    · by_cases hgt : b < H8
      · rcases hok.2 with hb13 | hokGt
        · have := Nat.le_of_ble_eq_true hb13; dsimp only [H8] at hgt; omega
        · refine ihGt (cs ++ [⟨m4VT8, [], 13, b + 1⟩]) ?_ (by simpa [List.length_append] using hokGt)
          intro r hr; rcases List.mem_append.mp hr with hr | hr
          · exact hcs r hr
          · simp only [List.mem_singleton] at hr; subst hr
            refine ⟨by simp [m4VT8], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
      · refine ihMid (cs ++ max4SecH8Rows L3 a b) ?_ (by simpa [List.length_append, max4SecH8Rows] using hok.1.2)
        have hsec := m4_quad_sec H8 a b (by omega) (by omega)
        have hpair := hq.hH8_pair
        dsimp only [H8] at hsec hpair ⊢
        intro r hr; rcases List.mem_append.mp hr with hr | hr
        · exact hcs r hr
        · simp only [max4SecH8Rows, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨by simp [m4VT8], by simp, ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp, by simp [m4VT8], ?_⟩
            have hz : dotNat [] n = 0 := rfl; dsimp only at *; rw [hz]; omega
          · refine ⟨by simp [nVecScale_len, m4VT8], by simp [nVecAdd_len, nVecScale_len, m4VD3_8, m4VD4_8], ?_⟩
            rw [dotNat_scale, dotNat_add, dotNat_scale, dotNat_scale]
            have hmul : (a + b - 1) * H8 + (a + b - 1) * dotNat m4VT8 n = 13 * (a + b - 1) := by
              have h13 : H8 + dotNat m4VT8 n = 13 := by omega
              rw [← Nat.mul_add, h13, Nat.mul_comm]
            dsimp only [H8] at hmul
            change (a + b - 1) * dotNat m4VT8 n + (6 * L3 + 12 + a * b) ≤ 4 * dotNat m4VD3_8 n + 2 * dotNat m4VD4_8 n + 13 * (a + b - 1)
            omega
private def k7Max4FarkasCapsOk (L3 w0 outCap minOutD3 : ℕ) (w15 sz15 : ℕ → ℕ)
    (Dm : ℕ → ℕ) (Mtbl : ℕ → ℕ → ℕ → ℕ → ℕ) (certs : ℕ → ℕ → ℕ → Max4CapCert) : Bool :=
  allN 11 fun m =>
    if Nat.beq w0 13 && (Nat.beq m 0 || Nat.beq m 1 || Nat.beq m 2 || Nat.beq m 4 || Nat.beq m 9 || Nat.beq m 10) then true
    else if Nat.beq w0 12 && Nat.beq m 5 then true
    else
      let D := Dm m
      let cs := max4BaseRows L3 w0 outCap minOutD3 w15 m
      let csLen := cs.length
      allN 5 fun c =>
        let capTot := 13 - w15 c
        let capOut := outCap - k3Of (sz15 c) (w15 c)
        allN capTot fun b =>
          if Nat.beq b 0 then true
          else if Nat.beq (capTot % 2) 0 && Nat.beq b (capTot - 1) then true
          else max4CapCertOk L3 (fun t => Mtbl m t c b) capTot capOut (D * b) cs csLen (certs m c b)
private lemma t4Sl_le1 (t : ℕ) : t4Sl t ≤ 1 := by dsimp only [t4Sl]; split <;> decide
private lemma t4In0_le1 (t : ℕ) : t4In0 t ≤ 1 := by dsimp only [t4In0]; split <;> decide
private lemma t4D4_le1 (t : ℕ) : t4D4 t ≤ 1 := by dsimp only [t4D4]; split <;> decide
private lemma t4_in0_zero_of_d4_f2 : ∀ k < 23, t4D4 k = 1 → t4D3 k - t4Sl k - t4In0 k = 2 → t4In0 k = 0 := by
  intro k hk; interval_cases k <;> decide
private lemma m4VsT_lt23 (m u : ℕ) (h : m4VsT m = some u) : u < 23 := by
  dsimp only [m4VsT] at h; split at h <;> cases h <;> decide
set_option maxHeartbeats 800000 in
private lemma avf4_le_avail (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hwsq : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A, c3 A = c₁ →
      (colorSupp c3 c₁).card ≤ (colorSupp c3 c₂).card + A.1.card - 1 →
      ∃ B, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty)
    (c0 c_last : Fin 7) (hc0l : c0 ≠ c_last)
    (cAct : Fin 5 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c_last)
    (w0 : ℕ) (hw0 : (colorSupp c3 c0).card = w0) (hw0_1213 : w0 = 12 ∨ w0 = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (w15 sz15 : ℕ → ℕ)
    (hw15 : ∀ i : Fin 5, (colorSupp c3 (cAct i)).card = w15 i.1)
    (hsz15 : ∀ i : Fin 5, (Finset.univ.filter fun X => c3 X = cAct i).card = sz15 i.1)
    (has4 : ℕ → Bool)
    (hhas4_iff : ∀ i : Fin 5, has4 i.1 = true ↔ 0 < w15 i.1 - 3 * sz15 i.1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (v : Fin 13) (t : ℕ) (c : Fin 5)
    (hd2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = t4D2 t)
    (hd4 : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = t4D4 t)
    (hsl : (v ∈ colorSupp c3 c_last) ↔ t4Sl t = 1)
    (hin0 : (v ∈ colorSupp c3 c0) ↔ t4In0 t = 1)
    (hvc_not : v ∉ colorSupp c3 (cAct c)) :
    let F : Finset (Fin 5) := Finset.univ.filter fun f => v ∈ colorSupp c3 (cAct f)
    avf4 w0 w15 sz15 has4 t (maskOfFinset F) c.1 ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 (cAct c))).card := by
  intro F
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sc := colorSupp c3 (cAct c)
  have hblk_hits : ∀ (A : ↑L3), c3 A ≠ cAct c →
      ((colorSupp c3 (c3 A)).card ≤ w15 c.1 + A.1.card - 1 ∨
       (Finset.univ.filter fun X => c3 X = c3 A).card = 1) →
      (A.1 ∩ Sc).Nonempty := by
    intro A hne hcond
    rcases hcond with hle | hsz1
    · obtain ⟨B, hBc, hint⟩ := hwsq (c3 A) (cAct c) hne A rfl (by rw [hw15 c]; exact hle)
      obtain ⟨u, hu⟩ := hint
      exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
    · have hA_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c3 A) = {A} := by
        obtain ⟨Y, hY⟩ := card_eq_one.mp hsz1
        have hA_in : A ∈ Finset.univ.filter fun Z => c3 Z = c3 A := mem_filter.mpr ⟨mem_univ _, rfl⟩
        rw [hY, mem_singleton] at hA_in
        ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
        have := Finset.ext_iff.mp hY X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this
        rw [this, hA_in]
      obtain ⟨B, hBc, hint⟩ := non6col_singleton_hits_all c3 hc3 hno6 (c3 A) A hA_att
        (cAct c) hne.symm
      obtain ⟨u, hu⟩ := hint
      exact ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_colorSupp.mpr ⟨B, hBc, (mem_inter.mp hu).2⟩⟩⟩
  let nHas4 := sumN 5 fun f => if bitIn5 (maskOfFinset F) f && has4 f then 1 else 0
  let c0_has4 : Bool := Nat.beq (t4In0 t) 1 && Nat.beq w0 13
  let c0_is_4 : Bool := Nat.beq (t4In0 t) 1 && Nat.beq w0 13 && Nat.beq (t4D4 t) 1 && Nat.beq nHas4 0
  let Fgood : Finset (Fin 5) := F.filter fun f =>
    (Nat.ble (w15 f.1) (w15 c.1 + (if Nat.beq (t4D4 t) 1 && !c0_has4 && has4 f.1 && Nat.beq nHas4 1 then 3 else 2)) ||
     Nat.beq (sz15 f.1) 1) = true
  let pickF (f : Fin 5) : Block13 :=
    if h : f ∈ Fgood then (mem_colorSupp.mp (mem_filter.mp (mem_filter.mp h).1).2).choose.1 else ∅
  have hpickF_spec : ∀ f, (hf : f ∈ Fgood) →
      ∃ (A : ↑L3), A.1 = pickF f ∧ c3 A = cAct f ∧ v ∈ A.1 := fun f hf => by
    have hmem := (mem_filter.mp (mem_filter.mp hf).1).2
    refine ⟨(mem_colorSupp.mp hmem).choose, ?_, (mem_colorSupp.mp hmem).choose_spec.1, (mem_colorSupp.mp hmem).choose_spec.2⟩
    dsimp only [pickF]; rw [dif_pos hf]
  let b0Flag : Bool := Nat.beq (t4In0 t) 1 &&
    ((Nat.beq w0 12 && Nat.ble 11 (w15 c.1)) || (c0_is_4 && Nat.ble 10 (w15 c.1)))
  let S_sl : Finset Block13 := if h : v ∈ colorSupp c3 c_last then {(mem_colorSupp.mp h).choose.1} else ∅
  let S_c0 : Finset Block13 := if h : b0Flag = true ∧ v ∈ colorSupp c3 c0 then {(mem_colorSupp.mp h.2).choose.1} else ∅
  let Fhit : Finset Block13 := Fgood.image pickF ∪ S_sl ∪ S_c0
  have h4blk_col : ∀ B : ↑L3, B.1.card = 4 → v ∈ B.1 →
      (c3 B = c0 ∧ w0 = 13) ∨ ∃ f ∈ F, c3 B = cAct f ∧ has4 f.1 = true := by
    intro B hB4 hvB
    have hfin7 : c3 B = c0 ∨ c3 B = c_last ∨ ∃ f : Fin 5, c3 B = cAct f := by
      let S7 : Finset (Fin 7) := {c0, c_last} ∪ Finset.univ.image cAct
      have hdj : Disjoint ({c0, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
        disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h2
          rcases mem_insert.mp h1 with h | h
          · exact (hcAct_ne i).1 h
          · exact (hcAct_ne i).2 (mem_singleton.mp h)
      have hc : S7.card = 7 := by
        rw [card_union_of_disjoint hdj, card_pair hc0l, card_image_of_injective _ hcAct_inj, card_univ, Fintype.card_fin]
      have heq : S7 = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hc, card_univ, Fintype.card_fin])
      have hm : c3 B ∈ S7 := heq ▸ mem_univ _
      rcases mem_union.mp hm with h | h
      · rcases mem_insert.mp h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl (mem_singleton.mp h2))
      · obtain ⟨i, _, hi⟩ := mem_image.mp h; exact Or.inr (Or.inr ⟨i, hi.symm⟩)
    rcases hfin7 with h0 | hl | ⟨f, hf⟩
    · left; refine ⟨h0, ?_⟩
      have hsum0 := colorSupp_card_eq_sum c3 hc3 c0
      let cls0 := Finset.univ.filter fun X => c3 X = c0
      have hBin : B ∈ cls0 := mem_filter.mpr ⟨mem_univ _, h0⟩
      have hrest : 3 * (cls0.erase B).card ≤ ∑ X ∈ cls0.erase B, X.1.card := by
        calc 3 * (cls0.erase B).card = ∑ _X ∈ cls0.erase B, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ X ∈ cls0.erase B, X.1.card := sum_le_sum fun X _ => (mem_filter.mp X.2).2
      rw [card_erase_of_mem hBin, hsz0] at hrest
      have hadd := add_sum_erase cls0 (fun X : ↑L3 => X.1.card) hBin
      have h13 : 13 ≤ w0 := by rw [← hw0, hsum0]; change 13 ≤ ∑ X ∈ cls0, X.1.card; omega
      omega
    · exfalso
      have hsub : B.1 ⊆ colorSupp c3 c_last := fun u hu => mem_colorSupp.mpr ⟨B, hl, hu⟩
      have := card_le_card hsub; omega
    · right
      have hfF : f ∈ F := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨B, hf, hvB⟩⟩
      refine ⟨f, hfF, hf, (hhas4_iff f).mpr ?_⟩
      have hsumf := colorSupp_card_eq_sum c3 hc3 (cAct f)
      let clsf := Finset.univ.filter fun X => c3 X = cAct f
      have hBin : B ∈ clsf := mem_filter.mpr ⟨mem_univ _, hf⟩
      have hrest : 3 * (clsf.erase B).card ≤ ∑ X ∈ clsf.erase B, X.1.card := by
        calc 3 * (clsf.erase B).card = ∑ _X ∈ clsf.erase B, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ X ∈ clsf.erase B, X.1.card := sum_le_sum fun X _ => (mem_filter.mp X.2).2
      rw [card_erase_of_mem hBin, hsz15 f] at hrest
      have hadd := add_sum_erase clsf (fun X : ↑L3 => X.1.card) hBin
      have hgt : 3 * sz15 f.1 < w15 f.1 := by
        rw [← hw15 f, hsumf]; change 3 * sz15 f.1 < ∑ X ∈ clsf, X.1.card
        have hpos : 1 ≤ sz15 f.1 := by rw [← hsz15 f]; exact card_pos.mpr ⟨B, hBin⟩
        omega
      omega
  have hnHas4_eq : nHas4 = (F.filter fun f : Fin 5 => has4 f.1 = true).card := by
    dsimp only [nHas4]; rw [sumN_eq_sum_fin]
    have hcongr : ∑ f : Fin 5, (if (bitIn5 (maskOfFinset F) f.1 && has4 f.1) = true then 1 else 0) =
        ∑ f : Fin 5, (if f ∈ F ∧ has4 f.1 = true then 1 else 0) :=
      sum_congr rfl fun f _ => by rw [bitIn5_maskOfFinset]; by_cases h1 : f ∈ F <;> by_cases h2 : has4 f.1 = true <;> simp [h1, h2]
    rw [hcongr, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext f; simp
  have hpickF_inj : Set.InjOn pickF (Fgood : Set (Fin 5)) := fun f1 h1 f2 h2 heq => by
    obtain ⟨A1, hA1e, hA1c, _⟩ := hpickF_spec f1 (Finset.mem_coe.mp h1)
    obtain ⟨A2, hA2e, hA2c, _⟩ := hpickF_spec f2 (Finset.mem_coe.mp h2)
    have hAeq : A1 = A2 := Subtype.ext (hA1e.trans (heq.trans hA2e.symm))
    exact hcAct_inj (hA1c.symm.trans ((congrArg c3 hAeq).trans hA2c))
  have hdj_F_sl : Disjoint (Fgood.image pickF) S_sl := disjoint_left.mpr fun B h1 h2 => by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp h1
    obtain ⟨A, hAe, hAc, _⟩ := hpickF_spec f hf
    dsimp only [S_sl] at h2; split_ifs at h2 with hsl'
    · have hBeq : A = (mem_colorSupp.mp hsl').choose := Subtype.ext (hAe.trans (mem_singleton.mp h2))
      exact (hcAct_ne f).2 (hAc.symm.trans ((congrArg c3 hBeq).trans (mem_colorSupp.mp hsl').choose_spec.1))
    · exact notMem_empty _ h2
  have hdj_Fsl_c0 : Disjoint (Fgood.image pickF ∪ S_sl) S_c0 := disjoint_left.mpr fun B h1 h2 => by
    dsimp only [S_c0] at h2; split_ifs at h2 with hc0'
    · have hB0 := mem_singleton.mp h2
      rcases mem_union.mp h1 with hF | hSl
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hF
        obtain ⟨A, hAe, hAc, _⟩ := hpickF_spec f hf
        have hBeq : A = (mem_colorSupp.mp hc0'.2).choose := Subtype.ext (hAe.trans hB0)
        exact (hcAct_ne f).1 (hAc.symm.trans ((congrArg c3 hBeq).trans (mem_colorSupp.mp hc0'.2).choose_spec.1))
      · dsimp only [S_sl] at hSl; split_ifs at hSl with hsl'
        · have hBeq : (mem_colorSupp.mp hsl').choose = (mem_colorSupp.mp hc0'.2).choose :=
            Subtype.ext ((mem_singleton.mp hSl).symm.trans hB0)
          exact hc0l ((mem_colorSupp.mp hc0'.2).choose_spec.1.symm.trans
            ((congrArg c3 hBeq.symm).trans (mem_colorSupp.mp hsl').choose_spec.1))
        · exact notMem_empty _ hSl
    · exact notMem_empty _ h2
  have hFhit_sub : Fhit ⊆ L3.filter fun b => v ∈ b := fun B hB => by
    rcases mem_union.mp hB with h1 | h2
    · rcases mem_union.mp h1 with hF | hSl
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hF
        obtain ⟨A, hAe, _, hvA⟩ := hpickF_spec f hf
        exact mem_filter.mpr ⟨hAe ▸ A.2, hAe ▸ hvA⟩
      · dsimp only [S_sl] at hSl; split_ifs at hSl with hsl'
        · rw [mem_singleton.mp hSl]
          exact mem_filter.mpr ⟨(mem_colorSupp.mp hsl').choose.2, (mem_colorSupp.mp hsl').choose_spec.2⟩
        · exact absurd hSl (notMem_empty _)
    · dsimp only [S_c0] at h2; split_ifs at h2 with hc0'
      · rw [mem_singleton.mp h2]
        exact mem_filter.mpr ⟨(mem_colorSupp.mp hc0'.2).choose.2, (mem_colorSupp.mp hc0'.2).choose_spec.2⟩
      · exact absurd h2 (notMem_empty _)
  have hFhit_hits : ∀ B ∈ Fhit, (B ∩ Sc).Nonempty := by
    intro B hB
    rcases mem_union.mp hB with h1 | h2
    · rcases mem_union.mp h1 with hF | hSl
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hF
        obtain ⟨A, hAe, hAc, hvA⟩ := hpickF_spec f hf
        rw [← hAe]
        have hfc : f ≠ c := fun h => hvc_not (h ▸ (mem_filter.mp (mem_filter.mp hf).1).2)
        have hne : c3 A ≠ cAct c := fun h => hfc (hcAct_inj (hAc.symm.trans h))
        refine hblk_hits A hne ?_
        have hcond := (mem_filter.mp hf).2
        rw [Bool.or_eq_true] at hcond
        rcases hcond with hble | hsz1
        · left
          rw [hAc, hw15 f]
          have hle := Nat.le_of_ble_eq_true hble
          by_cases h4flag : (Nat.beq (t4D4 t) 1 && !c0_has4 && has4 f.1 && Nat.beq nHas4 1) = true
          · rw [if_pos h4flag] at hle
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4flag
            have hd4_1 : t4D4 t = 1 := Nat.eq_of_beq_eq_true h4flag.1.1.1
            have hc0_no4 : c0_has4 = false := h4flag.1.1.2
            have hf4 : has4 f.1 = true := h4flag.1.2
            have hn1 : nHas4 = 1 := Nat.eq_of_beq_eq_true h4flag.2
            have h4pos : 0 < ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card := by omega
            obtain ⟨B4, hB4⟩ := card_pos.mp h4pos
            have hB4L : B4 ∈ L := (mem_filter.mp (mem_filter.mp hB4).1).1
            have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
            have hvB4 : v ∈ B4 := (mem_filter.mp hB4).2
            have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
            rcases h4blk_col ⟨B4, hB4L3⟩ hB4c hvB4 with ⟨hc0B, hw13⟩ | ⟨f', hf'F, hcf', hf'4⟩
            · exfalso
              have hv0 : v ∈ colorSupp c3 c0 := mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hc0B, hvB4⟩
              have hin0_1 : t4In0 t = 1 := hin0.mp hv0
              dsimp only [c0_has4] at hc0_no4
              rw [hin0_1, hw13] at hc0_no4; simp at hc0_no4
            · have hf_eq : f' = f := by
                have hcard1 : (F.filter fun x : Fin 5 => has4 x.1 = true).card = 1 := by rw [← hnHas4_eq]; exact hn1
                obtain ⟨g, hg⟩ := card_eq_one.mp hcard1
                have h1 : f ∈ F.filter fun x : Fin 5 => has4 x.1 = true := mem_filter.mpr ⟨(mem_filter.mp hf).1, hf4⟩
                have h2 : f' ∈ F.filter fun x : Fin 5 => has4 x.1 = true := mem_filter.mpr ⟨hf'F, hf'4⟩
                rw [hg, mem_singleton] at h1 h2; exact h2.trans h1.symm
              have hAB4 : A = ⟨B4, hB4L3⟩ := by
                by_contra hneAB
                exact hc3 A ⟨B4, hB4L3⟩ hneAB ⟨v, mem_inter.mpr ⟨hvA, hvB4⟩⟩ (hAc.trans (hf_eq ▸ hcf').symm)
              have hA4 : A.1.card = 4 := by rw [hAB4]; exact hB4c
              omega
          · rw [if_neg h4flag] at hle
            have hA3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
            omega
        · right; rw [hAc, hsz15 f]; exact Nat.eq_of_beq_eq_true hsz1
      · dsimp only [S_sl] at hSl; split_ifs at hSl with hsl'
        · rw [mem_singleton.mp hSl]
          have hA_c := (mem_colorSupp.mp hsl').choose_spec.1
          exact hblk_hits (mem_colorSupp.mp hsl').choose (hA_c.symm ▸ (hcAct_ne c).2.symm)
            (Or.inr (by rw [hA_c]; exact hBl_sz1))
        · exact absurd hSl (notMem_empty _)
    · dsimp only [S_c0] at h2; split_ifs at h2 with hc0'
      · rw [mem_singleton.mp h2]
        have hA_c := (mem_colorSupp.mp hc0'.2).choose_spec.1
        have hA_v := (mem_colorSupp.mp hc0'.2).choose_spec.2
        refine hblk_hits (mem_colorSupp.mp hc0'.2).choose (hA_c.symm ▸ (hcAct_ne c).1.symm) (Or.inl ?_)
        rw [hA_c, hw0]
        have hbf := hc0'.1
        dsimp only [b0Flag] at hbf
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hbf
        rcases hbf.2 with ⟨h12, hw11⟩ | ⟨hc4, hw10⟩
        · have hw0_12 : w0 = 12 := Nat.eq_of_beq_eq_true h12
          have hwc11 : 11 ≤ w15 c.1 := Nat.le_of_ble_eq_true hw11
          have hA3 : 3 ≤ (mem_colorSupp.mp hc0'.2).choose.1.card := (mem_filter.mp (mem_colorSupp.mp hc0'.2).choose.2).2
          omega
        · dsimp only [c0_is_4] at hc4
          simp only [Bool.and_eq_true] at hc4
          have hw0_13 : w0 = 13 := Nat.eq_of_beq_eq_true hc4.1.1.2
          have hd4_1 : t4D4 t = 1 := Nat.eq_of_beq_eq_true hc4.1.2
          have hn0 : nHas4 = 0 := Nat.eq_of_beq_eq_true hc4.2
          have hwc10 : 10 ≤ w15 c.1 := Nat.le_of_ble_eq_true hw10
          have h4pos : 0 < ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card := by omega
          obtain ⟨B4, hB4⟩ := card_pos.mp h4pos
          have hB4L : B4 ∈ L := (mem_filter.mp (mem_filter.mp hB4).1).1
          have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
          have hvB4 : v ∈ B4 := (mem_filter.mp hB4).2
          have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
          rcases h4blk_col ⟨B4, hB4L3⟩ hB4c hvB4 with ⟨hc0B, _⟩ | ⟨f', hf'F, _, hf'4⟩
          · have hAB4 : (mem_colorSupp.mp hc0'.2).choose = ⟨B4, hB4L3⟩ := by
              by_contra hneAB
              exact hc3 _ _ hneAB ⟨v, mem_inter.mpr ⟨hA_v, hvB4⟩⟩ (hA_c.trans hc0B.symm)
            have hA4 : (mem_colorSupp.mp hc0'.2).choose.1.card = 4 := by rw [hAB4]; exact hB4c
            omega
          · exfalso
            have hpos : 0 < (F.filter fun f : Fin 5 => has4 f.1 = true).card :=
              card_pos.mpr ⟨f', mem_filter.mpr ⟨hf'F, hf'4⟩⟩
            rw [← hnHas4_eq] at hpos; omega
      · exact absurd h2 (notMem_empty _)
  have hlb := avail_lb_of_hit_blocks hlin c3 (cAct c) v hvc_not Fhit hFhit_sub hFhit_hits
  rw [hw15 c, hd2] at hlb
  have hFhit_card : Fhit.card = t4Sl t + (if b0Flag = true then 1 else 0) + Fgood.card := by
    dsimp only [Fhit]
    rw [card_union_of_disjoint hdj_Fsl_c0, card_union_of_disjoint hdj_F_sl, card_image_of_injOn hpickF_inj]
    have hSl_card : S_sl.card = t4Sl t := by
      dsimp only [S_sl]; split_ifs with h
      · rw [card_singleton]; exact (hsl.mp h).symm
      · rw [card_empty]
        have hle1 : t4Sl t ≤ 1 := t4Sl_le1 t
        by_contra hne; exact h (hsl.mpr (by omega))
    have hC0_card : S_c0.card = if b0Flag = true then 1 else 0 := by
      dsimp only [S_c0]
      by_cases hb : b0Flag = true
      · have hin0_1 : t4In0 t = 1 := by
          dsimp only [b0Flag] at hb; rw [Bool.and_eq_true] at hb; exact Nat.eq_of_beq_eq_true hb.1
        rw [dif_pos ⟨hb, hin0.mpr hin0_1⟩, if_pos hb, card_singleton]
      · rw [dif_neg (fun h => hb h.1), if_neg hb, card_empty]
    rw [hSl_card, hC0_card]; omega
  have hFgood_card : Fgood.card = sumN 5 fun f =>
      if bitIn5 (maskOfFinset F) f &&
        (Nat.ble (w15 f) (w15 c.1 + (if Nat.beq (t4D4 t) 1 && !c0_has4 && has4 f && Nat.beq nHas4 1 then 3 else 2)) ||
         Nat.beq (sz15 f) 1) then 1 else 0 := by
    rw [sumN_eq_sum_fin]
    have hcongr : ∑ f : Fin 5, (if (bitIn5 (maskOfFinset F) f.1 &&
        (Nat.ble (w15 f.1) (w15 c.1 + (if Nat.beq (t4D4 t) 1 && !c0_has4 && has4 f.1 && Nat.beq nHas4 1 then 3 else 2)) ||
         Nat.beq (sz15 f.1) 1)) = true then 1 else 0) =
        ∑ f : Fin 5, (if f ∈ Fgood then 1 else 0) :=
      sum_congr rfl fun f _ => by
        dsimp only [Fgood]; rw [bitIn5_maskOfFinset]
        by_cases h1 : f ∈ F <;> simp [h1]
    rw [hcongr, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext f; simp
  dsimp only [avf4]
  change t4D2 t + (t4Sl t + (if b0Flag = true then 1 else 0) +
    sumN 5 fun f => if bitIn5 (maskOfFinset F) f &&
      (Nat.ble (w15 f) (w15 c.1 + (if Nat.beq (t4D4 t) 1 && !c0_has4 && has4 f && Nat.beq nHas4 1 then 3 else 2)) ||
       Nat.beq (sz15 f) 1) then 1 else 0) - w15 c.1 ≤ _
  omega
set_option maxHeartbeats 800000 in
private lemma validF4_of_active (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c_last : Fin 7) (hc0l : c0 ≠ c_last)
    (cAct : Fin 5 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c_last)
    (w0 : ℕ) (hw0 : (colorSupp c3 c0).card = w0) (hw0_1213 : w0 = 12 ∨ w0 = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (w15 sz15 : ℕ → ℕ)
    (hw15 : ∀ i : Fin 5, (colorSupp c3 (cAct i)).card = w15 i.1)
    (hsz15 : ∀ i : Fin 5, (Finset.univ.filter fun X => c3 X = cAct i).card = sz15 i.1)
    (has4 non4 : ℕ → Bool)
    (hhas4_iff : ∀ i : Fin 5, has4 i.1 = true ↔ 0 < w15 i.1 - 3 * sz15 i.1)
    (hnon4_iff : ∀ i : Fin 5, non4 i.1 = true ↔ w15 i.1 - 3 * sz15 i.1 < sz15 i.1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (v : Fin 13) (t : ℕ) (ht : t < 23)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = t4D3 t)
    (hd4 : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = t4D4 t)
    (hsl : (v ∈ colorSupp c3 c_last) ↔ t4Sl t = 1)
    (hin0 : (v ∈ colorSupp c3 c0) ↔ t4In0 t = 1) :
    let F : Finset (Fin 5) := Finset.univ.filter fun f => v ∈ colorSupp c3 (cAct f)
    validF4 w0 has4 non4 t (maskOfFinset F) = true := by
  intro F
  let L3 := L.filter fun b => 3 ≤ b.card
  have hfin7 : ∀ c : Fin 7, c = c0 ∨ c = c_last ∨ ∃ i : Fin 5, c = cAct i := by
    let S7 : Finset (Fin 7) := {c0, c_last} ∪ Finset.univ.image cAct
    have hdj : Disjoint ({c0, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
      disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        rcases mem_insert.mp h1 with h | h
        · exact (hcAct_ne i).1 h
        · exact (hcAct_ne i).2 (mem_singleton.mp h)
    have hc : S7.card = 7 := by
      rw [card_union_of_disjoint hdj, card_pair hc0l, card_image_of_injective _ hcAct_inj, card_univ, Fintype.card_fin]
    have heq : S7 = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hc, card_univ, Fintype.card_fin])
    intro c; have hm : c ∈ S7 := heq ▸ mem_univ c
    rcases mem_union.mp hm with h | h
    · rcases mem_insert.mp h with rfl | h2; exact Or.inl rfl; exact Or.inr (Or.inl (mem_singleton.mp h2))
    · obtain ⟨i, _, hi⟩ := mem_image.mp h; exact Or.inr (Or.inr ⟨i, hi.symm⟩)
  have hd3_eq_cols : ((L3.filter fun b => v ∈ b).card) =
      F.card + (if v ∈ colorSupp c3 c_last then 1 else 0) + (if v ∈ colorSupp c3 c0 then 1 else 0) := by
    let C := Finset.univ.filter fun c : Fin 7 => v ∈ colorSupp c3 c
    have hbij : (L3.filter fun b => v ∈ b).card = C.card := by
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩) ?_ ?_ ?_
      · intro b hb; exact mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩
      · intro a ha b hb heq
        by_contra hne
        exact hc3 ⟨a, (mem_filter.mp ha).1⟩ ⟨b, (mem_filter.mp hb).1⟩ (fun h => hne (congrArg Subtype.val h))
          ⟨v, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ heq
      · intro c hc
        obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hc).2
        exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, hAc⟩
    rw [hbij]
    have hpart : C = F.image cAct ∪ (if v ∈ colorSupp c3 c_last then {c_last} else ∅) ∪
        (if v ∈ colorSupp c3 c0 then {c0} else ∅) := by
      ext c; simp only [C, F, mem_union, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hvc
        rcases hfin7 c with rfl | rfl | ⟨i, rfl⟩
        · exact Or.inr (by rw [if_pos hvc]; exact mem_singleton_self _)
        · exact Or.inl (Or.inr (by rw [if_pos hvc]; exact mem_singleton_self _))
        · exact Or.inl (Or.inl ⟨i, hvc, rfl⟩)
      · rintro ((⟨i, hvi, rfl⟩ | hsl') | hc0')
        · exact hvi
        · split_ifs at hsl' with h; rw [mem_singleton.mp hsl']; exact h; exact absurd hsl' (notMem_empty _)
        · split_ifs at hc0' with h; rw [mem_singleton.mp hc0']; exact h; exact absurd hc0' (notMem_empty _)
    have hdj1 : Disjoint (F.image cAct) (if v ∈ colorSupp c3 c_last then {c_last} else ∅) :=
      disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp h1
        split_ifs at h2; exact (hcAct_ne i).2 (mem_singleton.mp h2); exact notMem_empty _ h2
    have hdj2 : Disjoint (F.image cAct ∪ (if v ∈ colorSupp c3 c_last then {c_last} else ∅))
        (if v ∈ colorSupp c3 c0 then {c0} else ∅) :=
      disjoint_left.mpr fun c h1 h2 => by
        split_ifs at h2 with h0
        · have heq := mem_singleton.mp h2
          rcases mem_union.mp h1 with hF | hSl
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hF; exact (hcAct_ne i).1 heq
          · split_ifs at hSl; exact hc0l.symm ((mem_singleton.mp hSl).symm.trans heq); exact notMem_empty _ hSl
        · exact notMem_empty _ h2
    rw [hpart, card_union_of_disjoint hdj2, card_union_of_disjoint hdj1, card_image_of_injective _ hcAct_inj]
    congr 1; · congr 1; split_ifs <;> simp
    · split_ifs <;> simp
  have hFcard : F.card = t4D3 t - t4Sl t - t4In0 t := by
    have h1 : (if v ∈ colorSupp c3 c_last then 1 else 0) = t4Sl t := by
      have hle1 : t4Sl t ≤ 1 := t4Sl_le1 t
      split_ifs with h; exact (hsl.mp h).symm; by_contra hne; exact h (hsl.mpr (by omega))
    have h2 : (if v ∈ colorSupp c3 c0 then 1 else 0) = t4In0 t := by
      have hle1 : t4In0 t ≤ 1 := t4In0_le1 t
      split_ifs with h; exact (hin0.mp h).symm; by_contra hne; exact h (hin0.mpr (by omega))
    rw [h1, h2] at hd3_eq_cols
    have hd3' : (L3.filter fun b => v ∈ b).card = t4D3 t := hd3
    omega
  have hd3_ge : t4Sl t + t4In0 t ≤ t4D3 t := by
    have h1 : (if v ∈ colorSupp c3 c_last then 1 else 0) = t4Sl t := by
      have hle1 : t4Sl t ≤ 1 := t4Sl_le1 t
      split_ifs with h; exact (hsl.mp h).symm; by_contra hne; exact h (hsl.mpr (by omega))
    have h2 : (if v ∈ colorSupp c3 c0 then 1 else 0) = t4In0 t := by
      have hle1 : t4In0 t ≤ 1 := t4In0_le1 t
      split_ifs with h; exact (hin0.mp h).symm; by_contra hne; exact h (hin0.mpr (by omega))
    rw [h1, h2] at hd3_eq_cols
    have hd3' : (L3.filter fun b => v ∈ b).card = t4D3 t := hd3
    omega
  have h3_non4 : ∀ f : Fin 5, ∀ B : ↑L3, c3 B = cAct f → B.1.card = 3 → non4 f.1 = true := by
    intro f B hBc hB3
    refine (hnon4_iff f).mpr ?_
    have hsumf := colorSupp_card_eq_sum c3 hc3 (cAct f)
    let clsf := Finset.univ.filter fun X => c3 X = cAct f
    have hclsf_card : clsf.card = sz15 f.1 := hsz15 f
    have hBin : B ∈ clsf := mem_filter.mpr ⟨mem_univ _, hBc⟩
    have hsum_eq : w15 f.1 = ∑ X ∈ clsf, X.1.card := by
      rw [← hw15 f, hsumf]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext X; simp [clsf]
    have hrest : ∑ X ∈ clsf.erase B, X.1.card ≤ 4 * (clsf.erase B).card := by
      calc ∑ X ∈ clsf.erase B, X.1.card ≤ ∑ _X ∈ clsf.erase B, 4 := sum_le_sum fun X _ => by
            by_cases e1 : X.1 = b₁; exact e1 ▸ hb1c.le
            by_cases e2 : X.1 = b₂; exact e2 ▸ hb2c.le
            exact (hb3 X.1 (mem_filter.mp X.2).1 e1 e2).trans (by omega)
        _ = 4 * (clsf.erase B).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_erase_of_mem hBin, hclsf_card] at hrest
    have hadd := add_sum_erase clsf (fun X : ↑L3 => X.1.card) hBin
    have hpos : 1 ≤ sz15 f.1 := by rw [← hclsf_card]; exact card_pos.mpr ⟨B, hBin⟩
    omega
  have h4_has4 : ∀ f : Fin 5, ∀ B : ↑L3, c3 B = cAct f → B.1.card = 4 → has4 f.1 = true := by
    intro f B hBc hB4
    refine (hhas4_iff f).mpr ?_
    have hsumf := colorSupp_card_eq_sum c3 hc3 (cAct f)
    let clsf := Finset.univ.filter fun X => c3 X = cAct f
    have hclsf_card : clsf.card = sz15 f.1 := hsz15 f
    have hBin : B ∈ clsf := mem_filter.mpr ⟨mem_univ _, hBc⟩
    have hsum_eq : w15 f.1 = ∑ X ∈ clsf, X.1.card := by
      rw [← hw15 f, hsumf]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext X; simp [clsf]
    have hrest : 3 * (clsf.erase B).card ≤ ∑ X ∈ clsf.erase B, X.1.card := by
      calc 3 * (clsf.erase B).card = ∑ _X ∈ clsf.erase B, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ X ∈ clsf.erase B, X.1.card := sum_le_sum fun X _ => (mem_filter.mp X.2).2
    rw [card_erase_of_mem hBin, hclsf_card] at hrest
    have hadd := add_sum_erase clsf (fun X : ↑L3 => X.1.card) hBin
    have hpos : 1 ≤ sz15 f.1 := by rw [← hclsf_card]; exact card_pos.mpr ⟨B, hBin⟩
    omega
  have hc0_w12_no4 : w0 = 12 → ∀ B : ↑L3, c3 B = c0 → B.1.card ≠ 4 := fun hw12 B hBc hB4 => by
    have hsum0 := colorSupp_card_eq_sum c3 hc3 c0
    let cls0 := Finset.univ.filter fun X => c3 X = c0
    have hBin : B ∈ cls0 := mem_filter.mpr ⟨mem_univ _, hBc⟩
    have hsum_eq : 12 = ∑ X ∈ cls0, X.1.card := by
      rw [← hw12, ← hw0, hsum0]; refine sum_congr ?_ (fun _ _ => rfl); ext X; simp [cls0]
    have hrest : 3 * (cls0.erase B).card ≤ ∑ X ∈ cls0.erase B, X.1.card := by
      calc 3 * (cls0.erase B).card = ∑ _X ∈ cls0.erase B, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ X ∈ cls0.erase B, X.1.card := sum_le_sum fun X _ => (mem_filter.mp X.2).2
    rw [card_erase_of_mem hBin, hsz0] at hrest
    have hadd := add_sum_erase cls0 (fun X : ↑L3 => X.1.card) hBin
    omega
  dsimp only [validF4]
  rw [if_neg (by rw [Nat.blt_eq]; omega)]
  have hne_pop : ¬ (!Nat.beq (popcount5 (maskOfFinset F)) (t4D3 t - t4Sl t - t4In0 t)) = true := by
    intro h
    have hf : Nat.beq (popcount5 (maskOfFinset F)) (t4D3 t - t4Sl t - t4In0 t) = false := by simpa using h
    rw [popcount5_maskOfFinset, hFcard] at hf; simp at hf
  rw [if_neg hne_pop]
  have hnot_in0_w13 : ¬ (Nat.beq (t4In0 t) 1 = false ∧ Nat.beq w0 13 = true) := by
    rintro ⟨h0, h13⟩
    have hw13 : w0 = 13 := Nat.eq_of_beq_eq_true h13
    have hS0 : colorSupp c3 c0 = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [hw0, hw13, card_univ, Fintype.card_fin])
    have hin1 := hin0.mp (hS0 ▸ mem_univ v)
    rw [hin1] at h0; simp at h0
  rw [if_neg (by
    intro h; rw [Bool.and_eq_true] at h
    exact hnot_in0_w13 ⟨by have := Nat.eq_of_beq_eq_true h.1; rw [this]; rfl, h.2⟩)]
  have hnot_7814_w12 : ¬ ((Nat.beq t 7 || Nat.beq t 8 || Nat.beq t 14) && Nat.beq w0 12) = true := by
    intro h; rw [Bool.and_eq_true] at h
    have hw12 : w0 = 12 := Nat.eq_of_beq_eq_true h.2
    have ht_cases : t = 7 ∨ t = 8 ∨ t = 14 := by
      simp only [Bool.or_eq_true, Nat.beq_eq] at h
      rcases h.1 with (h7 | h8) | h14
      · exact Or.inl h7
      · exact Or.inr (Or.inl h8)
      · exact Or.inr (Or.inr h14)
    have hd4_1 : t4D4 t = 1 := by rcases ht_cases with rfl | rfl | rfl <;> rfl
    have hF0 : F.card = 0 := by rw [hFcard]; rcases ht_cases with rfl | rfl | rfl <;> rfl
    obtain ⟨B4, hB4⟩ := card_pos.mp (by omega : 0 < ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card)
    have hB4L := (mem_filter.mp (mem_filter.mp hB4).1).1
    have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
    have hvB4 := (mem_filter.mp hB4).2
    have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
    rcases hfin7 (c3 ⟨B4, hB4L3⟩) with hc0B | hclB | ⟨f, hcf⟩
    · exact hc0_w12_no4 hw12 ⟨B4, hB4L3⟩ hc0B hB4c
    · have hsub : B4 ⊆ colorSupp c3 c_last := fun u hu => mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hclB, hu⟩
      have := card_le_card hsub; omega
    · have hfF : f ∈ F := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hcf, hvB4⟩⟩
      have := card_pos.mpr ⟨f, hfF⟩; omega
  rw [if_neg hnot_7814_w12]
  by_cases hd4_0 : Nat.beq (t4D4 t) 0 = true
  · rw [if_pos hd4_0, allN_true_iff]
    intro c hc5
    let fc : Fin 5 := ⟨c, hc5⟩
    change (!bitIn5 (maskOfFinset F) fc.1 || non4 fc.1) = true
    rw [bitIn5_maskOfFinset, Bool.or_eq_true]
    by_cases hmem : fc ∈ F
    · right
      obtain ⟨B, hBc, hvB⟩ := mem_colorSupp.mp (mem_filter.mp hmem).2
      have hB3 : B.1.card = 3 := by
        have hge3 : 3 ≤ B.1.card := (mem_filter.mp B.2).2
        have hle4 : B.1.card ≤ 4 := by
          by_cases e1 : B.1 = b₁; exact e1 ▸ hb1c.le
          by_cases e2 : B.1 = b₂; exact e2 ▸ hb2c.le
          exact (hb3 B.1 (mem_filter.mp B.2).1 e1 e2).trans (by omega)
        by_contra hne3
        have hB4 : B.1.card = 4 := by omega
        have hpos : 0 < ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
          card_pos.mpr ⟨B.1, mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B.2).1, hB4⟩, hvB⟩⟩
        have h0 := Nat.eq_of_beq_eq_true hd4_0; omega
      exact h3_non4 fc B hBc hB3
    · left; simp [hmem]
  · rw [if_neg hd4_0]
    have hd4_1 : t4D4 t = 1 := by
      have hle1 : t4D4 t ≤ 1 := t4D4_le1 t
      have hne0 : t4D4 t ≠ 0 := fun h => hd4_0 (by rw [h]; rfl)
      omega
    obtain ⟨B4, hB4⟩ := card_pos.mp (by omega : 0 < ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card)
    have hB4L := (mem_filter.mp (mem_filter.mp hB4).1).1
    have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
    have hvB4 := (mem_filter.mp hB4).2
    have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
    by_cases h1 : (Nat.beq (t4D3 t - t4Sl t - t4In0 t) 1 && (Nat.beq (t4In0 t) 0 || Nat.beq w0 12)) = true
    · rw [if_pos h1, allN_true_iff]
      rw [Bool.and_eq_true, Bool.or_eq_true] at h1
      have hF1 : F.card = 1 := by rw [hFcard]; exact Nat.eq_of_beq_eq_true h1.1
      intro c hc5
      let fc : Fin 5 := ⟨c, hc5⟩
      change (!bitIn5 (maskOfFinset F) fc.1 || has4 fc.1) = true
      rw [bitIn5_maskOfFinset, Bool.or_eq_true]
      by_cases hmem : fc ∈ F
      · right
        rcases hfin7 (c3 ⟨B4, hB4L3⟩) with hc0B | hclB | ⟨f', hcf'⟩
        · exfalso
          rcases h1.2 with hin0_0 | hw12
          · have hv0 : v ∈ colorSupp c3 c0 := mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hc0B, hvB4⟩
            have := hin0.mp hv0; have := Nat.eq_of_beq_eq_true hin0_0; omega
          · exact hc0_w12_no4 (Nat.eq_of_beq_eq_true hw12) ⟨B4, hB4L3⟩ hc0B hB4c
        · exfalso; have := card_le_card (show B4 ⊆ colorSupp c3 c_last from fun u hu => mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hclB, hu⟩); omega
        · have hf'F : f' ∈ F := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hcf', hvB4⟩⟩
          obtain ⟨g, hg⟩ := card_eq_one.mp hF1
          have hfeq : fc = f' := by rw [hg, mem_singleton] at hmem hf'F; exact hmem.trans hf'F.symm
          exact h4_has4 fc ⟨B4, hB4L3⟩ (hfeq ▸ hcf') hB4c
      · left; simp [hmem]
    · rw [if_neg h1]
      by_cases h2 : Nat.beq (t4D3 t - t4Sl t - t4In0 t) 2 = true
      · rw [if_pos h2, Bool.and_eq_true, anyN_true_iff, anyN_true_iff]
        have hF2 : F.card = 2 := by rw [hFcard]; exact Nat.eq_of_beq_eq_true h2
        have hin0_0 : t4In0 t = 0 :=
          t4_in0_zero_of_d4_f2 t ht hd4_1 (Nat.eq_of_beq_eq_true h2)
        rcases hfin7 (c3 ⟨B4, hB4L3⟩) with hc0B | hclB | ⟨f4, hcf4⟩
        · exfalso; have := hin0.mp (mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hc0B, hvB4⟩); omega
        · exfalso; have := card_le_card (show B4 ⊆ colorSupp c3 c_last from fun u hu => mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hclB, hu⟩); omega
        · have hf4F : f4 ∈ F := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨B4, hB4L3⟩, hcf4, hvB4⟩⟩
          have hf4_h4 : has4 f4.1 = true := h4_has4 f4 ⟨B4, hB4L3⟩ hcf4 hB4c
          have her_pos : 0 < (F.erase f4).card := by rw [card_erase_of_mem hf4F, hF2]; omega
          obtain ⟨f3, hf3_er⟩ := card_pos.mp her_pos
          have hf3ne : f3 ≠ f4 := (mem_erase.mp hf3_er).1
          have hf3F : f3 ∈ F := (mem_erase.mp hf3_er).2
          obtain ⟨B3, hB3c, hvB3⟩ := mem_colorSupp.mp (mem_filter.mp hf3F).2
          have hB3ne : B3.1 ≠ B4 := fun h => hf3ne (hcAct_inj (hB3c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hcf4)))
          have hB3_3 : B3.1.card = 3 := by
            have hge3 : 3 ≤ B3.1.card := (mem_filter.mp B3.2).2
            have hle4 : B3.1.card ≤ 4 := by
              by_cases e1 : B3.1 = b₁; exact e1 ▸ hb1c.le
              by_cases e2 : B3.1 = b₂; exact e2 ▸ hb2c.le
              exact (hb3 B3.1 (mem_filter.mp B3.2).1 e1 e2).trans (by omega)
            by_contra hne3
            have hB3_4 : B3.1.card = 4 := by omega
            have hsub2 : ({B3.1, B4} : Finset Block13) ⊆ (L.filter fun b => b.card = 4).filter fun b => v ∈ b :=
              insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp B3.2).1, hB3_4⟩, hvB3⟩)
                (singleton_subset_iff.mpr hB4)
            have := (card_pair hB3ne).symm ▸ card_le_card hsub2; omega
          have hf3_n4 : non4 f3.1 = true := h3_non4 f3 B3 hB3c hB3_3
          refine ⟨⟨f4.1, f4.2, ?_⟩, ⟨f3.1, f3.2, ?_⟩⟩
          · rw [Bool.and_eq_true]; exact ⟨by rw [bitIn5_maskOfFinset]; simp [hf4F], hf4_h4⟩
          · rw [Bool.and_eq_true]; exact ⟨by rw [bitIn5_maskOfFinset]; simp [hf3F], hf3_n4⟩
      · rw [if_neg h2]
set_option maxHeartbeats 600000 in
private lemma k7_H_bounds_sl (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (c_last : Fin 7) (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (T : Block13)
    (hH_d2_sl : ∀ v : Fin 13, v ∉ T →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ if v ∈ colorSupp c3 c_last then 5 else 6) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let slT := (T.filter fun v => v ∈ colorSupp c3 c_last).card
    6 * H.card + (3 - slT) ≤ 2 * (3 * L3.card + 2 - ∑ v ∈ T, d3 v) + (8 - ∑ v ∈ T, d4 v) := by
  intro L3 H d3 d4 slT
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hdisj : Disjoint T H := disjoint_sdiff_self_right
  have hun : T ∪ H = Finset.univ := union_sdiff_of_subset (subset_univ T)
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hL4_eq : L.filter (fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hbL, hc4⟩; by_contra hne; push Not at hne; have := hb3 b hbL hne.1 hne.2; omega
    · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
  have hsum_d3_all : ∑ v : Fin 13, d3 v = 3 * L3.card + 2 := by
    calc ∑ v : Fin 13, d3 v = ∑ v : Fin 13, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      _ = ∑ b ∈ L3, (3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0)) := sum_congr rfl fun b hb => by
          by_cases h1 : b = b₁; subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
          by_cases h2 : b = b₂; subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2
          rw [if_neg h1, if_neg h2]; omega
      _ = 3 * L3.card + 2 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
          simp [hb1L3, hb2L3]; omega
  have hsum_d4_all : ∑ v : Fin 13, d4 v = 8 := by
    have hpt : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
      dsimp only [d4]; rw [hL4_eq]
      by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]; rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_pair hb12, if_pos h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [heq, card_singleton, if_pos h1, if_neg h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [heq, card_singleton, if_neg h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]; rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_empty, if_neg h1, if_neg h2]
    rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib]
    have hc : ∀ b : Block13, (∑ v : Fin 13, if v ∈ b then 1 else 0) = b.card := fun b => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
    rw [hc b₁, hc b₂, hb1c, hb2c]
  have hd3_split : (∑ v ∈ T, d3 v) + ∑ v ∈ H, d3 v = 3 * L3.card + 2 := by
    rw [← sum_union hdisj, hun]; exact hsum_d3_all
  have hd4_split : (∑ v ∈ T, d4 v) + ∑ v ∈ H, d4 v = 8 := by
    rw [← sum_union hdisj, hun]; exact hsum_d4_all
  have hsl_split : slT + (H.filter fun v => v ∈ colorSupp c3 c_last).card = 3 := by
    have hd : Disjoint (T.filter fun v => v ∈ colorSupp c3 c_last) (H.filter fun v => v ∈ colorSupp c3 c_last) :=
      disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj (mem_filter.mp h1).1 (mem_filter.mp h2).1
    rw [← card_union_of_disjoint hd]
    have heq : (T.filter fun v => v ∈ colorSupp c3 c_last) ∪ (H.filter fun v => v ∈ colorSupp c3 c_last) =
        colorSupp c3 c_last := by
      ext v; simp only [H, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      by_cases hv : v ∈ T <;> simp [hv]
    rw [heq, hBl_w3]
  have hpt : ∀ v ∈ H, 6 + (if v ∈ colorSupp c3 c_last then 1 else 0) ≤ 2 * d3 v + d4 v := fun v hv => by
    have hvnot : v ∉ T := (mem_sdiff.mp hv).2
    have h12 := d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
    have hd2 := hH_d2_sl v hvnot
    split_ifs at hd2 ⊢ <;> dsimp only [d3, d4, L3] at ⊢ <;> omega
  have hsum_H : 6 * H.card + (H.filter fun v => v ∈ colorSupp c3 c_last).card ≤
      2 * (∑ v ∈ H, d3 v) + ∑ v ∈ H, d4 v := by
    calc 6 * H.card + (H.filter fun v => v ∈ colorSupp c3 c_last).card
        = ∑ v ∈ H, (6 + if v ∈ colorSupp c3 c_last then 1 else 0) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ H, (2 * d3 v + d4 v) := sum_le_sum hpt
      _ = 2 * (∑ v ∈ H, d3 v) + ∑ v ∈ H, d4 v := by rw [sum_add_distrib, mul_sum]
  omega
set_option maxHeartbeats 600000 in
private lemma k7_sl_deg_ge6 (L : Finset Block13)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (T : Block13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let Slast := colorSupp c3 c_last
    6 ≤ (∑ v ∈ T.filter (fun v => v ∈ Slast), (d3 v - 1)) +
        4 * (3 - (T.filter fun v => v ∈ Slast).card) := by
  intro L3 d3 Slast
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last := (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hBl_att : (L.filter fun b => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {Bl} := by
    ext X; simp only [mem_filter, mem_attach, true_and, mem_singleton]
    have := Finset.ext_iff.mp hBl_eq X; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  let otherCols : Finset (Fin 7) := Finset.univ.erase c_last
  have hhit : ∀ c ∈ otherCols, ∃ B : ↑L3, c3 B = c ∧ (Bl.1 ∩ B.1).Nonempty := fun c hc =>
    non6col_singleton_hits_all c3 hc3 hno6 c_last Bl hBl_att c (mem_erase.mp hc).1
  let pickB (c : Fin 7) : Block13 := if h : c ∈ otherCols then (hhit c h).choose.1 else ∅
  let hitV (c : Fin 7) : Fin 13 := if h : c ∈ otherCols then (hhit c h).choose_spec.2.choose else 0
  have h6 : 6 ≤ ∑ v ∈ Slast, (d3 v - 1) := by
    have hcard_oc : otherCols.card = 6 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hsum_v : ∑ v ∈ Slast, (d3 v - 1) = ∑ v ∈ Slast, ((L3.erase Bl.1).filter fun b => v ∈ b).card :=
      sum_congr rfl fun v hv => by
        have hmem : Bl.1 ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hv⟩
        have heq : (L3.erase Bl.1).filter (fun b => v ∈ b) = (L3.filter fun b => v ∈ b).erase Bl.1 := by
          ext b; simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem hmem]
    rw [hsum_v, ← hcard_oc]
    have hpart : otherCols.card = ∑ v ∈ Slast, (otherCols.filter fun c => hitV c = v).card := by
      rw [← card_biUnion]
      · congr 1; ext c; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hc
          refine ⟨hitV c, ?_, hc, rfl⟩
          rw [hSlast_eq]; dsimp only [hitV]; rw [dif_pos hc]
          exact (mem_inter.mp (hhit c hc).choose_spec.2.choose_spec).1
        · rintro ⟨_, _, hc, _⟩; exact hc
      · intro u _ v _ huv; exact disjoint_left.mpr fun c h1 h2 =>
          huv ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    refine sum_le_sum fun v _ => ?_
    have hinj : Set.InjOn pickB ((otherCols.filter fun c => hitV c = v) : Set (Fin 7)) := by
      intro c1 h1 c2 h2 heq
      have hc1 := (mem_filter.mp (Finset.mem_coe.mp h1)).1
      have hc2 := (mem_filter.mp (Finset.mem_coe.mp h2)).1
      dsimp only [pickB] at heq; rw [dif_pos hc1, dif_pos hc2] at heq
      have hBeq : (hhit c1 hc1).choose = (hhit c2 hc2).choose := Subtype.ext heq
      exact (hhit c1 hc1).choose_spec.1.symm.trans ((congrArg c3 hBeq).trans (hhit c2 hc2).choose_spec.1)
    have himg : (otherCols.filter fun c => hitV c = v).image pickB ⊆ (L3.erase Bl.1).filter fun b => v ∈ b := by
      intro b hb; obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
      have hco := (mem_filter.mp hc).1; have hhv := (mem_filter.mp hc).2
      dsimp only [pickB]; rw [dif_pos hco]
      have hneBl : (hhit c hco).choose.1 ≠ Bl.1 := fun h =>
        (mem_erase.mp hco).1 ((hhit c hco).choose_spec.1.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBl_c))
      have hvb : v ∈ (hhit c hco).choose.1 := by
        rw [← hhv]; dsimp only [hitV]; rw [dif_pos hco]
        exact (mem_inter.mp (hhit c hco).choose_spec.2.choose_spec).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hneBl, (hhit c hco).choose.2⟩, hvb⟩
    rw [← card_image_of_injOn hinj]; exact card_le_card himg
  have hsplit : Slast = (T.filter fun v => v ∈ Slast) ∪ (Slast \ T) := by
    ext v; simp only [mem_union, mem_filter, mem_sdiff]
    by_cases hv : v ∈ T <;> simp [hv]
  have hdj : Disjoint (T.filter fun v => v ∈ Slast) (Slast \ T) :=
    disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_filter.mp h1).1
  have hcard_rest : (Slast \ T).card = 3 - (T.filter fun v => v ∈ Slast).card := by
    have := card_union_of_disjoint hdj; rw [← hsplit, hBl_w3] at this; omega
  have hrest_le : ∑ v ∈ Slast \ T, (d3 v - 1) ≤ 4 * (3 - (T.filter fun v => v ∈ Slast).card) := by
    rw [← hcard_rest]
    calc ∑ v ∈ Slast \ T, (d3 v - 1) ≤ ∑ _v ∈ Slast \ T, 4 := sum_le_sum fun v _ => by have := hle5 v; dsimp only [d3, L3]; omega
      _ = 4 * (Slast \ T).card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hsplit, sum_union hdj] at h6
  omega
set_option maxHeartbeats 600000 in
private lemma k7_w0_13_b4_hit (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 : Fin 7) (hw0 : (colorSupp c3 c0).card = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    (Finset.univ.filter fun v : Fin 13 => d3 v = 1 ∧ d4 v = 1).card ≤ 3 := by
  intro L3 d3 d4
  let cls0 := Finset.univ.filter fun X : ↑L3 => c3 X = c0
  have hsum0 : ∑ X ∈ cls0, X.1.card = 13 := by
    have h1 := colorSupp_card_eq_sum c3 hc3 c0
    rw [hw0] at h1
    exact (sum_congr (by ext X; simp [cls0]) fun _ _ => rfl).trans h1.symm
  have hex4 : ∃ B0 ∈ cls0, B0.1.card = 4 := by
    by_contra hno; push Not at hno
    have hle : ∑ X ∈ cls0, X.1.card ≤ 12 := by
      calc ∑ X ∈ cls0, X.1.card ≤ ∑ _X ∈ cls0, 3 := sum_le_sum fun X hX => by
            have h4 : X.1.card ≤ 4 := by
              by_cases e1 : X.1 = b₁; exact e1 ▸ hb1c.le
              by_cases e2 : X.1 = b₂; exact e2 ▸ hb2c.le
              exact (hb3 X.1 (mem_filter.mp X.2).1 e1 e2).trans (by omega)
            have := hno X hX; omega
        _ = 3 * cls0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 12 := by rw [hsz0]
    omega
  obtain ⟨B0, hB0_cls, hB0_4⟩ := hex4
  have hB0_12 : B0.1 = b₁ ∨ B0.1 = b₂ := by
    by_contra hne; push Not at hne; have := hb3 B0.1 (mem_filter.mp B0.2).1 hne.1 hne.2; omega
  let Bother : Block13 := if B0.1 = b₁ then b₂ else b₁
  have hBoL : Bother ∈ L := by dsimp only [Bother]; split_ifs <;> assumption
  have hBo4 : Bother.card = 4 := by dsimp only [Bother]; split_ifs <;> assumption
  have hBo_ne : Bother ≠ B0.1 := by
    dsimp only [Bother]; rcases hB0_12 with h1 | h2
    · rw [if_pos h1, h1]; exact hb12.symm
    · rw [if_neg (h2 ▸ hb12.symm), h2]; exact hb12
  have hBo_not_cls : ∀ X ∈ cls0, X.1 ≠ Bother := fun X hX hXe => by
    have hneX : X ≠ B0 := fun h => hBo_ne (hXe.symm.trans (congrArg Subtype.val h))
    have hsub2 : ({X, B0} : Finset ↑L3) ⊆ cls0 := insert_subset hX (singleton_subset_iff.mpr hB0_cls)
    have hrest : 3 * (cls0 \ {X, B0}).card ≤ ∑ Y ∈ cls0 \ {X, B0}, Y.1.card := by
      calc 3 * (cls0 \ {X, B0}).card = ∑ _Y ∈ cls0 \ {X, B0}, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Y ∈ cls0 \ {X, B0}, Y.1.card := sum_le_sum fun Y _ => (mem_filter.mp Y.2).2
    have hcard_diff : (cls0 \ {X, B0}).card = 2 := by rw [card_sdiff, inter_eq_left.mpr hsub2, card_pair hneX, hsz0]
    have hsp : (∑ Y ∈ {X, B0}, Y.1.card) + ∑ Y ∈ cls0 \ {X, B0}, Y.1.card = ∑ Y ∈ cls0, Y.1.card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub2]
    rw [sum_pair hneX, hXe, hBo4, hB0_4, hsum0] at hsp
    omega
  have hS0_univ : colorSupp c3 c0 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hw0, card_univ, Fintype.card_fin])
  have hmeet : (Bother ∩ B0.1).Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty] at hno
    have hcov_Bo : Bother ⊆ (cls0.erase B0).biUnion fun X => Bother ∩ X.1 := by
      intro v hv
      obtain ⟨X, hXc, hvX⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
      have hXcls : X ∈ cls0 := mem_filter.mpr ⟨mem_univ _, hXc⟩
      have hXne : X ≠ B0 := fun h => by
        have hv0 : v ∈ Bother ∩ B0.1 := mem_inter.mpr ⟨hv, h ▸ hvX⟩
        rw [hno] at hv0; exact notMem_empty _ hv0
      exact mem_biUnion.mpr ⟨X, mem_erase.mpr ⟨hXne, hXcls⟩, mem_inter.mpr ⟨hv, hvX⟩⟩
    have hle : Bother.card ≤ ∑ X ∈ cls0.erase B0, (Bother ∩ X.1).card :=
      (card_le_card hcov_Bo).trans card_biUnion_le
    have hle3 : ∑ X ∈ cls0.erase B0, (Bother ∩ X.1).card ≤ 3 := by
      calc ∑ X ∈ cls0.erase B0, (Bother ∩ X.1).card
          ≤ ∑ _X ∈ cls0.erase B0, 1 := sum_le_sum fun X hX =>
            hlin Bother hBoL X.1 (mem_filter.mp X.2).1 (hBo_not_cls X (mem_erase.mp hX).2).symm
        _ = (cls0.erase B0).card := by rw [sum_const, smul_eq_mul, mul_one]
        _ = 3 := by rw [card_erase_of_mem hB0_cls, hsz0]
    omega
  obtain ⟨u, hu⟩ := hmeet
  have huBo : u ∈ Bother := (mem_inter.mp hu).1
  have huB0 : u ∈ B0.1 := (mem_inter.mp hu).2
  have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 1 ∧ d4 v = 1) ⊆ B0.1.erase u := by
    intro v hv
    have hd3_1 := (mem_filter.mp hv).2.1
    have hd4_1 := (mem_filter.mp hv).2.2
    obtain ⟨X, hXc, hvX⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
    obtain ⟨B4, hB4⟩ := card_pos.mp (by omega : 0 < d4 v)
    have hB4L : B4 ∈ L := (mem_filter.mp (mem_filter.mp hB4).1).1
    have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
    have hvB4 : v ∈ B4 := (mem_filter.mp hB4).2
    have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
    have hXB4 : X.1 = B4 := by
      obtain ⟨Y, hY⟩ := card_eq_one.mp hd3_1
      have h1 : X.1 ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨X.2, hvX⟩
      have h2 : B4 ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨hB4L3, hvB4⟩
      rw [hY, mem_singleton] at h1 h2; exact h1.trans h2.symm
    have hX_eq_B0 : X = B0 := by
      have hXcls : X ∈ cls0 := mem_filter.mpr ⟨mem_univ _, hXc⟩
      have hX4 : X.1.card = 4 := hXB4 ▸ hB4c
      have hX12 : X.1 = b₁ ∨ X.1 = b₂ := by
        by_contra hne; push Not at hne; have := hb3 X.1 (mem_filter.mp X.2).1 hne.1 hne.2; omega
      by_contra hne
      have hXBo : X.1 = Bother := by
        dsimp only [Bother]; rcases hB0_12 with h1 | h2
        · rw [if_pos h1]; rcases hX12 with hx1 | hx2; exact absurd (Subtype.ext (hx1.trans h1.symm)) hne; exact hx2
        · rw [if_neg (h2 ▸ hb12.symm)]; rcases hX12 with hx1 | hx2; exact hx1; exact absurd (Subtype.ext (hx2.trans h2.symm)) hne
      exact hBo_not_cls X hXcls hXBo
    have hvB0 : v ∈ B0.1 := hX_eq_B0 ▸ hvX
    have hv_ne_u : v ≠ u := fun heq => by
      subst heq
      have hsub2 : ({Bother, B0.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨hBoL, by omega⟩, huBo⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨B0.2, huB0⟩))
      have := (card_pair hBo_ne).symm ▸ card_le_card hsub2
      dsimp only [d3] at hd3_1; omega
    exact mem_erase.mpr ⟨hv_ne_u, hvB0⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem huB0, hB0_4])
set_option maxHeartbeats 600000 in
private lemma k7_w0_13_sl7_le1 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c0 c_last : Fin 7) (hc0l : c0 ≠ c_last)
    (hw0 : (colorSupp c3 c0).card = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ d4 v = 1 ∧ v ∈ colorSupp c3 c_last).card ≤ 1 := by
  intro L3 d3 d4
  let cls0 := Finset.univ.filter fun X : ↑L3 => c3 X = c0
  have hsum0 : ∑ X ∈ cls0, X.1.card = 13 := by
    have h1 := colorSupp_card_eq_sum c3 hc3 c0; rw [hw0] at h1
    exact (sum_congr (by ext X; simp [cls0]) fun _ _ => rfl).trans h1.symm
  have hex4 : ∃ B0 ∈ cls0, B0.1.card = 4 := by
    by_contra hno; push Not at hno
    have hle : ∑ X ∈ cls0, X.1.card ≤ 12 := by
      calc ∑ X ∈ cls0, X.1.card ≤ ∑ _X ∈ cls0, 3 := sum_le_sum fun X hX => by
            have h4 : X.1.card ≤ 4 := by
              by_cases e1 : X.1 = b₁; exact e1 ▸ hb1c.le
              by_cases e2 : X.1 = b₂; exact e2 ▸ hb2c.le
              exact (hb3 X.1 (mem_filter.mp X.2).1 e1 e2).trans (by omega)
            have := hno X hX; omega
        _ = 3 * cls0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 12 := by rw [hsz0]
    omega
  obtain ⟨B0, hB0_cls, hB0_4⟩ := hex4
  have hB0_uniq : ∀ X ∈ cls0, X.1.card = 4 → X = B0 := fun X hX hX4 => by
    by_contra hne
    have hsub2 : ({X, B0} : Finset ↑L3) ⊆ cls0 := insert_subset hX (singleton_subset_iff.mpr hB0_cls)
    have hrest : 3 * (cls0 \ {X, B0}).card ≤ ∑ Y ∈ cls0 \ {X, B0}, Y.1.card := by
      calc 3 * (cls0 \ {X, B0}).card = ∑ _Y ∈ cls0 \ {X, B0}, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Y ∈ cls0 \ {X, B0}, Y.1.card := sum_le_sum fun Y _ => (mem_filter.mp Y.2).2
    have hcard_diff : (cls0 \ {X, B0}).card = 2 := by rw [card_sdiff, inter_eq_left.mpr hsub2, card_pair hne, hsz0]
    have hsp : (∑ Y ∈ {X, B0}, Y.1.card) + ∑ Y ∈ cls0 \ {X, B0}, Y.1.card = ∑ Y ∈ cls0, Y.1.card := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hsub2]
    rw [sum_pair hne, hX4, hB0_4, hsum0] at hsp; omega
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last := (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : colorSupp c3 c_last = Bl.1 := by
    ext v; simp only [mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  have hBl_3 : Bl.1.card = 3 := hSlast_eq ▸ hBl_w3
  have hS0_univ : colorSupp c3 c0 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hw0, card_univ, Fintype.card_fin])
  have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ d4 v = 1 ∧ v ∈ colorSupp c3 c_last) ⊆ Bl.1 ∩ B0.1 := by
    intro v hv
    have hd3_2 := (mem_filter.mp hv).2.1
    have hd4_1 := (mem_filter.mp hv).2.2.1
    have hvSl := (mem_filter.mp hv).2.2.2
    have hvBl : v ∈ Bl.1 := hSlast_eq ▸ hvSl
    obtain ⟨X, hXc, hvX⟩ := mem_colorSupp.mp (hS0_univ ▸ mem_univ v)
    have hXneBl : X.1 ≠ Bl.1 := fun h => hc0l (hXc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBl_c))
    have hpair_eq : ({X.1, Bl.1} : Finset Block13) = L3.filter fun b => v ∈ b :=
      eq_of_subset_of_card_le
        (insert_subset (mem_filter.mpr ⟨X.2, hvX⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hvBl⟩)))
        (by rw [card_pair hXneBl]; exact hd3_2.le)
    obtain ⟨B4, hB4⟩ := card_pos.mp (by omega : 0 < d4 v)
    have hB4L : B4 ∈ L := (mem_filter.mp (mem_filter.mp hB4).1).1
    have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
    have hvB4 : v ∈ B4 := (mem_filter.mp hB4).2
    have hB4in : B4 ∈ ({X.1, Bl.1} : Finset Block13) := hpair_eq ▸ mem_filter.mpr ⟨mem_filter.mpr ⟨hB4L, by omega⟩, hvB4⟩
    have hXB4 : X.1 = B4 := by
      rcases mem_insert.mp hB4in with h | h
      · exact h.symm
      · exfalso; rw [mem_singleton.mp h] at hB4c; omega
    have hXB0 : X = B0 := hB0_uniq X (mem_filter.mpr ⟨mem_univ _, hXc⟩) (hXB4 ▸ hB4c)
    exact mem_inter.mpr ⟨hvBl, hXB0 ▸ hvX⟩
  have hne : Bl.1 ≠ B0.1 := fun h => by rw [h] at hBl_3; omega
  exact (card_le_card hsub).trans (hlin Bl.1 (mem_filter.mp Bl.2).1 B0.1 (mem_filter.mp B0.2).1 hne)
private lemma dotNat_m4VT (n : ℕ → ℕ) : dotNat m4VT n = sumN 23 n := by
  dsimp only [dotNat, dotNatAux, m4VT, sumN]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD3 (n : ℕ → ℕ) : dotNat m4VD3 n = sumN 23 fun t => n t * t4D3 t := by
  dsimp only [dotNat, dotNatAux, m4VD3, sumN, t4D3]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD4 (n : ℕ → ℕ) : dotNat m4VD4 n = sumN 23 fun t => n t * t4D4 t := by
  dsimp only [dotNat, dotNatAux, m4VD4, sumN, t4D4]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VSl (n : ℕ → ℕ) : dotNat m4VSl n = sumN 23 fun t => n t * t4Sl t := by
  dsimp only [dotNat, dotNatAux, m4VSl, sumN, t4Sl]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VOut (n : ℕ → ℕ) : dotNat m4VOut n = sumN 23 fun t => if t4IsOut t then n t else 0 := by
  dsimp only [dotNat, dotNatAux, m4VOut, sumN, t4IsOut, t4D4]
  simp only [Nat.beq_eq, ite_true, ite_false, show ¬ (1 = 0) by decide, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VOutD3 (n : ℕ → ℕ) : dotNat m4VOutD3 n = sumN 23 fun t => if t4IsOut t then n t * t4D3 t else 0 := by
  dsimp only [dotNat, dotNatAux, m4VOutD3, sumN, t4IsOut, t4D4, t4D3]
  simp only [Nat.beq_eq, ite_true, ite_false, show ¬ (1 = 0) by decide, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VSlDeg (n : ℕ → ℕ) : dotNat m4VSlDeg n = sumN 23 fun t => n t * (if Nat.beq (t4Sl t) 1 then t4D3 t - 1 else 0) := by
  dsimp only [dotNat, dotNatAux, m4VSlDeg, sumN, t4Sl, t4D3]
  simp only [Nat.beq_eq, ite_true, ite_false, show ¬ (0 = 1) by decide, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD315_0 (n : ℕ → ℕ) : dotNat m4VD315_0 n = n 0 + n 1 + n 5 + n 6 + n 7 + n 8 + n 12 + n 13 + n 14 := by
  dsimp only [dotNat, dotNatAux, m4VD315_0]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VQ (n : ℕ → ℕ) : dotNat m4VQ n = sumN 23 fun t => n t * (if Nat.beq (t4In0 t) 0 then 1 else 0) := by
  dsimp only [dotNat, dotNatAux, m4VQ, sumN, t4In0]
  simp only [Nat.beq_eq, ite_true, ite_false, show ¬ (1 = 0) by decide, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4V78 (n : ℕ → ℕ) : dotNat m4V78 n = n 7 + n 8 := by
  dsimp only [dotNat, dotNatAux, m4V78]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VT7 (n : ℕ → ℕ) : dotNat m4VT7 n + n 15 + n 22 = dotNat m4VT n := by
  dsimp only [dotNat, dotNatAux, m4VT7, m4VT]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD3_7 (n : ℕ → ℕ) : dotNat m4VD3_7 n + 3 * (n 15 + n 22) = dotNat m4VD3 n := by
  dsimp only [dotNat, dotNatAux, m4VD3_7, m4VD3]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VT8 (n : ℕ → ℕ) : dotNat m4VT8 n + n 15 + n 22 + n 11 + n 14 + n 20 + n 21 = dotNat m4VT n := by
  dsimp only [dotNat, dotNatAux, m4VT8, m4VT]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD3_8 (n : ℕ → ℕ) : dotNat m4VD3_8 n + 3 * (n 15 + n 22) + 2 * (n 11 + n 14 + n 20 + n 21) = dotNat m4VD3 n := by
  dsimp only [dotNat, dotNatAux, m4VD3_8, m4VD3]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma dotNat_m4VD4_8 (n : ℕ → ℕ) : dotNat m4VD4_8 n + (n 11 + n 14 + n 20 + n 21) = dotNat m4VD4 n := by
  dsimp only [dotNat, dotNatAux, m4VD4_8, m4VD4]; simp only [Nat.add_eq, Nat.mul_eq, Nat.reduceAdd]; omega
private lemma max4BaseRows_linOk (L3c w0 outCap minOutD3 : ℕ) (w15 : ℕ → ℕ) (m : ℕ) (n : ℕ → ℕ)
    (hT : dotNat m4VT n ≤ 13)
    (hD3 : dotNat m4VD3 n ≤ 3 * L3c + 2)
    (hD4 : dotNat m4VD4 n ≤ 8)
    (h5H : 3 * L3c + 2 - dotNat m4VD3 n ≤ 5 * (13 - dotNat m4VT n))
    (hH4 : 8 - dotNat m4VD4 n ≤ (13 - dotNat m4VT n) + 1)
    (hHsl : 6 * (13 - dotNat m4VT n) + (3 - dotNat m4VSl n) ≤
      2 * (3 * L3c + 2 - dotNat m4VD3 n) + (8 - dotNat m4VD4 n))
    (hSl : dotNat m4VSl n ≤ 3)
    (hSlDeg : 6 ≤ dotNat m4VSlDeg n + 4 * (3 - dotNat m4VSl n))
    (hOut : dotNat m4VOut n ≤ outCap)
    (hOutD3 : minOutD3 ≤ dotNat m4VOutD3 n + 5 * (outCap - dotNat m4VOut n))
    (hD315 : dotNat m4VD315_0 n ≤ 13 - w15 0)
    (hp1 : w0 ≤ 1 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hp2 : w0 + w15 0 ≤ 2 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hp3 : w0 + w15 0 + w15 1 ≤ 3 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hp4 : w0 + w15 0 + w15 1 + w15 2 ≤ 4 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hp5 : w0 + w15 0 + w15 1 + w15 2 + w15 3 ≤ 5 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hp6 : w0 + w15 0 + w15 1 + w15 2 + w15 3 + w15 4 ≤ 6 * (13 - dotNat m4VT n) + dotNat m4VD3 n)
    (hQ : dotNat m4VQ n ≤ if Nat.beq w0 13 then 0 else 1)
    (h14 : n 14 ≤ if Nat.beq w0 13 then 1 else 0)
    (h78 : dotNat m4V78 n ≤ if Nat.beq w0 13 then 3 else 0)
    (hInact : dotNat (m4VInact w0 m) n = 0)
    (hvs : ∀ u, m4VsT m = some u → n u = 1) :
    LinOk 23 (max4BaseRows L3c w0 outCap minOutD3 w15 m) n := by
  have hz : dotNat [] n = 0 := rfl
  have hcore : LinOk 23 [⟨m4VT, [], 13, 0⟩, ⟨m4VD3, [], 3 * L3c + 2, 0⟩, ⟨m4VD4, [], 8, 0⟩,
      ⟨nVecScale 5 m4VT, m4VD3, 63, 3 * L3c⟩, ⟨m4VT, m4VD4, 6, 0⟩,
      ⟨nVecAdd (nVecScale 2 m4VD3) m4VD4, nVecAdd (nVecScale 6 m4VT) m4VSl, 6 * L3c, 69⟩,
      ⟨m4VSl, [], 3, 0⟩, ⟨nVecScale 4 m4VSl, m4VSlDeg, 6, 0⟩,
      ⟨m4VOut, [], outCap, 0⟩, ⟨nVecScale 5 m4VOut, m4VOutD3, 5 * outCap, minOutD3⟩,
      ⟨m4VD315_0, [], 13 - w15 0, 0⟩,
      ⟨m4VT, m4VD3, 13, w0⟩, ⟨nVecScale 2 m4VT, m4VD3, 26, w0 + w15 0⟩,
      ⟨nVecScale 3 m4VT, m4VD3, 39, w0 + w15 0 + w15 1⟩,
      ⟨nVecScale 4 m4VT, m4VD3, 52, w0 + w15 0 + w15 1 + w15 2⟩,
      ⟨nVecScale 5 m4VT, m4VD3, 65, w0 + w15 0 + w15 1 + w15 2 + w15 3⟩,
      ⟨nVecScale 6 m4VT, m4VD3, 78, w0 + w15 0 + w15 1 + w15 2 + w15 3 + w15 4⟩,
      ⟨m4VQ, [], if Nat.beq w0 13 then 0 else 1, 0⟩,
      ⟨nVecUnit 14 1, [], if Nat.beq w0 13 then 1 else 0, 0⟩,
      ⟨m4V78, [], if Nat.beq w0 13 then 3 else 0, 0⟩,
      ⟨m4VInact w0 m, [], 0, 0⟩] n := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals dsimp only
    · exact ⟨by simp [m4VT], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [m4VD3], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [m4VD4], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [m4VT], by simp [m4VD4], by omega⟩
    · exact ⟨by simp [nVecAdd_len, nVecScale_len, m4VD3, m4VD4], by simp [nVecAdd_len, nVecScale_len, m4VT, m4VSl],
        by rw [dotNat_add, dotNat_scale, dotNat_add, dotNat_scale]; omega⟩
    · exact ⟨by simp [m4VSl], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VSl], by simp [m4VSlDeg], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [m4VOut], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VOut], by simp [m4VOutD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [m4VD315_0], by simp, by rw [hz]; omega⟩
    · exact ⟨by simp [m4VT], by simp [m4VD3], by omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [nVecScale_len, m4VT], by simp [m4VD3], by rw [dotNat_scale]; omega⟩
    · exact ⟨by simp [m4VQ], by simp, by rw [hz]; omega⟩
    · exact ⟨by rw [nVecUnit_len]; omega, by simp, by rw [dotNat_unit, hz]; omega⟩
    · exact ⟨by simp [m4V78], by simp, by rw [hz]; omega⟩
    · exact ⟨by dsimp only [m4VInact]; simp only [List.length_cons, List.length_nil]; omega, by simp, by rw [hz]; omega⟩
  intro r hr
  dsimp only [max4BaseRows] at hr
  cases hvs_m : m4VsT m with
  | none => rw [hvs_m] at hr; exact hcore r hr
  | some u =>
    rw [hvs_m] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hcore r h1
    · have hu23 : u < 23 := m4VsT_lt23 m u hvs_m
      have hnu := hvs u hvs_m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨by rw [nVecUnit_len]; omega, by simp, by dsimp only; rw [dotNat_unit, hz]; omega⟩
      · exact ⟨by simp, by rw [nVecUnit_len]; omega, by dsimp only; rw [dotNat_unit, hz]; omega⟩
set_option maxHeartbeats 2400000 in
private lemma close_k7_max4_mode (L : Finset Block13)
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
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hwsq : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A, c3 A = c₁ →
      (colorSupp c3 c₁).card ≤ (colorSupp c3 c₂).card + A.1.card - 1 →
      ∃ B, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty)
    (c0 c_last : Fin 7) (hc0l : c0 ≠ c_last)
    (cAct : Fin 5 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c_last)
    (w0 : ℕ) (hw0 : (colorSupp c3 c0).card = w0) (hw0_1213 : w0 = 12 ∨ w0 = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (w15 sz15 : ℕ → ℕ)
    (hw15 : ∀ i : Fin 5, (colorSupp c3 (cAct i)).card = w15 i.1)
    (hsz15 : ∀ i : Fin 5, (Finset.univ.filter fun X => c3 X = cAct i).card = sz15 i.1)
    (has4 non4 : ℕ → Bool)
    (hhas4_iff : ∀ i : Fin 5, has4 i.1 = true ↔ 0 < w15 i.1 - 3 * sz15 i.1)
    (hnon4_iff : ∀ i : Fin 5, non4 i.1 = true ↔ w15 i.1 - 3 * sz15 i.1 < sz15 i.1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (outCap : ℕ) (houtCap : (Finset.univ \ (b₁ ∪ b₂)).card ≤ outCap)
    (minOutD3 : ℕ) (hminOutD3 : minOutD3 = k3Of 4 w0 + k3Of 1 3 + sumN 5 fun c => k3Of (sz15 c) (w15 c))
    (m D : ℕ) (hDpos : 0 < D)
    (allowM pairGM : ℕ → ℕ → ℕ → Bool)
    (Xtbl Mtbl : ℕ → ℕ → ℕ → ℕ)
    (hRowOk : ∀ t < 23, k7Max4ModeActiveT w0 m t = true → ∀ mask < 32, validF4 w0 has4 non4 t mask = true →
      (∀ c < 5, Xtbl t mask c ≤ D ∧ (allowM t mask c = true ∨ Xtbl t mask c = 0) ∧
        (allowM t mask c = true → bitIn5 mask c = false) ∧
        (pairGM t mask c = true → allowM t mask c = true) ∧
        (allowM t mask c = true →
          0 < sc4Of w0 w15 sz15 has4 (allowM t mask) (pairGM t mask) t mask c ∧
          ∀ b < 13, sc4Of w0 w15 sz15 has4 (allowM t mask) (pairGM t mask) t mask c ≤ b →
            Xtbl t mask c ≤ Mtbl t c b)) ∧
      (sumN 5 fun c => if pairGM t mask c then Xtbl t mask c else 0) ≤ D ∧
      D * t4Nd t ≤ sumN 5 (Xtbl t mask))
    (vstar : Option (Fin 13))
    (Tset : Block13)
    (hTset_def : Tset = Finset.univ.filter fun v : Fin 13 =>
      if v ∈ colorSupp c3 c_last then 6 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
      else 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card)
    (hTpos : 0 < Tset.card)
    (typ : Fin 13 → ℕ)
    (htyp_lt : ∀ v ∈ Tset, typ v < 23)
    (htyp_act : ∀ v ∈ Tset, k7Max4ModeActiveT w0 m (typ v) = true)
    (htyp_d2 : ∀ v ∈ Tset, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = t4D2 (typ v))
    (htyp_d3 : ∀ v ∈ Tset, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = t4D3 (typ v))
    (htyp_d4 : ∀ v ∈ Tset, ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = t4D4 (typ v))
    (htyp_sl : ∀ v ∈ Tset, (v ∈ colorSupp c3 c_last) ↔ t4Sl (typ v) = 1)
    (htyp_in0 : ∀ v ∈ Tset, (v ∈ colorSupp c3 c0) ↔ t4In0 (typ v) = 1)
    (htyp_nd : ∀ v ∈ Tset, t4Nd (typ v) =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card -
        (if vstar = some v then (if v ∈ colorSupp c3 c_last then 6 else 7)
         else (if v ∈ colorSupp c3 c_last then 5 else 6)))
    (n : ℕ → ℕ) (hn_eq : ∀ t < 23, n t = (Tset.filter fun v => typ v = t).card)
    (hq_le : (Tset.filter fun v => v ∉ colorSupp c3 c0).card ≤ if Nat.beq w0 13 then 0 else 1)
    (h14_le : n 14 ≤ if Nat.beq w0 13 then 1 else 0)
    (h78_le : n 7 + n 8 ≤ if Nat.beq w0 13 then 3 else 0)
    (hvs_n : ∀ u, m4VsT m = some u → n u = 1)
    (certs : ℕ → ℕ → Max4CapCert)
    (hCerts : ∀ c < 5, ∀ b < 13 - w15 c, 0 < b → ¬ ((13 - w15 c) % 2 = 0 ∧ b = 13 - w15 c - 1) →
      max4CapCertOk (L.filter fun b => 3 ≤ b.card).card (fun t => Mtbl t c b)
        (13 - w15 c) (outCap - k3Of (sz15 c) (w15 c)) (D * b)
        (max4BaseRows (L.filter fun b => 3 ≤ b.card).card w0 outCap minOutD3 w15 m)
        (max4BaseRows (L.filter fun b => 3 ≤ b.card).card w0 outCap minOutD3 w15 m).length
        (certs c b) = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Slast := colorSupp c3 c_last
  let S0 := colorSupp c3 c0
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  let d2 (v : Fin 13) := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let Hset := Finset.univ \ Tset
  have hH_card : Hset.card = 13 - Tset.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hT_le13 : Tset.card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hsum_by_t : ∀ g : ℕ → ℕ, (∑ v ∈ Tset, g (typ v)) = sumN 23 fun t => n t * g t := fun g => by
    rw [sumN_eq_sum_fin]
    have hpart : ∑ v ∈ Tset, g (typ v) = ∑ t : Fin 23, ∑ v ∈ Tset.filter (fun v => typ v = t.1), g (typ v) := by
      rw [← sum_biUnion]
      · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hv => ⟨⟨typ v, htyp_lt v hv⟩, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 =>
          hab (Fin.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [hpart]
    refine sum_congr rfl fun t _ => ?_
    rw [hn_eq t.1 t.2]
    calc ∑ v ∈ Tset.filter (fun v => typ v = t.1), g (typ v)
        = ∑ _v ∈ Tset.filter (fun v => typ v = t.1), g t.1 := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
      _ = (Tset.filter fun v => typ v = t.1).card * g t.1 := by rw [sum_const, smul_eq_mul]
  have hsum_n : sumN 23 n = Tset.card := by
    have := hsum_by_t (fun _ => 1)
    simp only [mul_one, sum_const, smul_eq_mul] at this
    exact this.symm
  have hd3T_eq : (sumN 23 fun t => n t * t4D3 t) = ∑ v ∈ Tset, d3 v := by
    rw [← hsum_by_t t4D3]; exact sum_congr rfl fun v hv => (htyp_d3 v hv).symm
  have hd4T_eq : (sumN 23 fun t => n t * t4D4 t) = ∑ v ∈ Tset, d4 v := by
    rw [← hsum_by_t t4D4]; exact sum_congr rfl fun v hv => (htyp_d4 v hv).symm
  have hslT_eq : (sumN 23 fun t => n t * t4Sl t) = (Tset.filter fun v => v ∈ Slast).card := by
    rw [← hsum_by_t t4Sl]
    have hcongr : ∑ v ∈ Tset, t4Sl (typ v) = ∑ v ∈ Tset, (if v ∈ Slast then 1 else 0) :=
      sum_congr rfl fun v hv => by
        have hle1 : t4Sl (typ v) ≤ 1 := t4Sl_le1 (typ v)
        split_ifs with h; exact (htyp_sl v hv).mp h; by_contra hne; exact h ((htyp_sl v hv).mpr (by omega))
    rw [hcongr, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hH_d2_sl : ∀ v : Fin 13, v ∉ Tset → d2 v ≤ if v ∈ Slast then 5 else 6 := fun v hv => by
    rw [hTset_def, mem_filter] at hv; push Not at hv
    have := hv (mem_univ v); split_ifs at this ⊢ <;> dsimp only [d2] at ⊢ <;> omega
  have hHb := k7_H_bounds L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 Tset 6
    (fun v hv => (hH_d2_sl v hv).trans (by split_ifs <;> omega))
  have hHsl := k7_H_bounds_sl L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 c_last hBl_w3 Tset hH_d2_sl
  have hpc_T := k7_strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 Tset
  let Tset7 := Tset.filter fun v => typ v ≠ 15 ∧ typ v ≠ 22
  have hpc_T7 := k7_strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 Tset7
  let Tset8 := Tset7.filter fun v => typ v ≠ 11 ∧ typ v ≠ 14 ∧ typ v ≠ 20 ∧ typ v ≠ 21
  have hpc_T8 := k7_strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 Tset8
  have hT7_card : Tset7.card = Tset.card - n 15 - n 22 := by
    have hdj : Disjoint (Tset.filter fun v => typ v = 15) (Tset.filter fun v => typ v = 22) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hdj2 : Disjoint Tset7 ((Tset.filter fun v => typ v = 15) ∪ (Tset.filter fun v => typ v = 22)) :=
      disjoint_left.mpr fun v h1 h2 => by
        have a := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h | h; exact a.1 (mem_filter.mp h).2; exact a.2 (mem_filter.mp h).2
    have hu : Tset7 ∪ ((Tset.filter fun v => typ v = 15) ∪ (Tset.filter fun v => typ v = 22)) = Tset := by
      ext v; simp only [Tset7, mem_union, mem_filter]
      by_cases h15 : typ v = 15 <;> by_cases h22 : typ v = 22 <;> simp [h15, h22]
    have hc := card_union_of_disjoint hdj2
    rw [hu, card_union_of_disjoint hdj, ← hn_eq 15 (by omega), ← hn_eq 22 (by omega)] at hc; omega
  have hT7_d3 : (∑ v ∈ Tset7, d3 v) = (∑ v ∈ Tset, d3 v) - 3 * (n 15 + n 22) := by
    have hdj : Disjoint (Tset.filter fun v => typ v = 15) (Tset.filter fun v => typ v = 22) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hdj2 : Disjoint Tset7 ((Tset.filter fun v => typ v = 15) ∪ (Tset.filter fun v => typ v = 22)) :=
      disjoint_left.mpr fun v h1 h2 => by
        have a := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with h | h; exact a.1 (mem_filter.mp h).2; exact a.2 (mem_filter.mp h).2
    have hu : Tset7 ∪ ((Tset.filter fun v => typ v = 15) ∪ (Tset.filter fun v => typ v = 22)) = Tset := by
      ext v; simp only [Tset7, mem_union, mem_filter]
      by_cases h15 : typ v = 15 <;> by_cases h22 : typ v = 22 <;> simp [h15, h22]
    have hs := sum_union hdj2 (f := d3)
    rw [hu, sum_union hdj] at hs
    have hs15 : ∑ v ∈ Tset.filter (fun v => typ v = 15), d3 v = 3 * n 15 := by
      rw [hn_eq 15 (by omega)]
      calc ∑ v ∈ Tset.filter (fun v => typ v = 15), d3 v = ∑ _v ∈ Tset.filter (fun v => typ v = 15), 3 :=
            sum_congr rfl fun v hv => by dsimp only [d3, L3]; rw [htyp_d3 v (mem_filter.mp hv).1, (mem_filter.mp hv).2]; rfl
        _ = 3 * (Tset.filter fun v => typ v = 15).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hs22 : ∑ v ∈ Tset.filter (fun v => typ v = 22), d3 v = 3 * n 22 := by
      rw [hn_eq 22 (by omega)]
      calc ∑ v ∈ Tset.filter (fun v => typ v = 22), d3 v = ∑ _v ∈ Tset.filter (fun v => typ v = 22), 3 :=
            sum_congr rfl fun v hv => by dsimp only [d3, L3]; rw [htyp_d3 v (mem_filter.mp hv).1, (mem_filter.mp hv).2]; rfl
        _ = 3 * (Tset.filter fun v => typ v = 22).card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hT7_d4 : (∑ v ∈ Tset7, d4 v) = ∑ v ∈ Tset, d4 v := by
    refine sum_subset (filter_subset _ _) fun v hv hnot => ?_
    have h1522 : typ v = 15 ∨ typ v = 22 := by
      simp only [Tset7, mem_filter] at hnot
      by_cases h15 : typ v = 15; exact Or.inl h15
      by_cases h22 : typ v = 22; exact Or.inr h22
      exact absurd ⟨hv, h15, h22⟩ hnot
    dsimp only [d4]; rw [htyp_d4 v hv]; rcases h1522 with h | h <;> rw [h] <;> rfl
  let S7rm := Tset.filter fun v => typ v = 11 ∨ typ v = 14 ∨ typ v = 20 ∨ typ v = 21
  have hS7rm_card : S7rm.card = n 11 + n 14 + n 20 + n 21 := by
    have hsplit : S7rm = (Tset.filter fun v => typ v = 11) ∪ (Tset.filter fun v => typ v = 14) ∪
        (Tset.filter fun v => typ v = 20) ∪ (Tset.filter fun v => typ v = 21) := by
      ext v; simp only [S7rm, mem_union, mem_filter]
      by_cases h : v ∈ Tset <;> simp [h, or_assoc]
    rw [hsplit, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
        ← hn_eq 11 (by omega), ← hn_eq 14 (by omega), ← hn_eq 20 (by omega), ← hn_eq 21 (by omega)]
    · exact disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    · exact disjoint_left.mpr fun v h1 h2 => by
        have b := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    · exact disjoint_left.mpr fun v h1 h2 => by
        have b := (mem_filter.mp h2).2
        rcases mem_union.mp h1 with h1' | h
        · rcases mem_union.mp h1' with h | h <;> (have := (mem_filter.mp h).2; omega)
        · have := (mem_filter.mp h).2; omega
  have hdj_8 : Disjoint Tset8 S7rm := disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨h11, h14, h20, h21⟩ := (mem_filter.mp h1).2
    rcases (mem_filter.mp h2).2 with h | h | h | h
    · exact h11 h
    · exact h14 h
    · exact h20 h
    · exact h21 h
  have hu_8 : Tset8 ∪ S7rm = Tset7 := by
    ext v; simp only [Tset8, Tset7, S7rm, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨hv, h15, h22⟩, _⟩ | ⟨hv, h⟩)
      · exact ⟨hv, h15, h22⟩
      · exact ⟨hv, by rcases h with h | h | h | h <;> omega, by rcases h with h | h | h | h <;> omega⟩
    · rintro ⟨hv, h15, h22⟩; by_cases h : typ v = 11 ∨ typ v = 14 ∨ typ v = 20 ∨ typ v = 21
      · exact Or.inr ⟨hv, h⟩
      · push Not at h; exact Or.inl ⟨⟨hv, h15, h22⟩, h⟩
  have hT8_card : Tset8.card = Tset7.card - (n 11 + n 14 + n 20 + n 21) := by
    have := card_union_of_disjoint hdj_8; rw [hu_8, hS7rm_card] at this; omega
  have hT8_d3 : (∑ v ∈ Tset8, d3 v) = (∑ v ∈ Tset7, d3 v) - 2 * (n 11 + n 14 + n 20 + n 21) := by
    have hs := sum_union hdj_8 (f := d3); rw [hu_8] at hs
    have hsr : ∑ v ∈ S7rm, d3 v = 2 * S7rm.card := by
      calc ∑ v ∈ S7rm, d3 v = ∑ _v ∈ S7rm, 2 := sum_congr rfl fun v hv => by
            dsimp only [d3, L3]; rw [htyp_d3 v (mem_filter.mp hv).1]
            rcases (mem_filter.mp hv).2 with h | h | h | h <;> rw [h] <;> rfl
        _ = 2 * S7rm.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hsr, hS7rm_card] at hs; omega
  have hT8_d4 : (∑ v ∈ Tset8, d4 v) = (∑ v ∈ Tset7, d4 v) - (n 11 + n 14 + n 20 + n 21) := by
    have hs := sum_union hdj_8 (f := d4); rw [hu_8] at hs
    have hsr : ∑ v ∈ S7rm, d4 v = S7rm.card := by
      calc ∑ v ∈ S7rm, d4 v = ∑ _v ∈ S7rm, 1 := sum_congr rfl fun v hv => by
            dsimp only [d4]; rw [htyp_d4 v (mem_filter.mp hv).1]
            rcases (mem_filter.mp hv).2 with h | h | h | h <;> rw [h] <;> rfl
        _ = S7rm.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [hsr, hS7rm_card] at hs; omega
  have hpref_col : ∀ Scols : Finset (Fin 7),
      ∑ c ∈ Scols, (colorSupp c3 c).card ≤ Scols.card * Hset.card + ∑ v ∈ Tset, d3 v := fun Scols => by
    have hcol_lb : ∀ c : Fin 7, (colorSupp c3 c).card ≤ (Tset.filter fun v => v ∈ colorSupp c3 c).card + Hset.card := fun c => by
      have hsub : colorSupp c3 c ⊆ (Tset.filter fun v => v ∈ colorSupp c3 c) ∪ Hset := fun v hv => by
        by_cases hT : v ∈ Tset
        · exact mem_union_left _ (mem_filter.mpr ⟨hT, hv⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hT⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hpt : ∀ v ∈ Tset, (Scols.filter fun c => v ∈ colorSupp c3 c).card ≤ d3 v := fun v _ => by
      let pick (c : Fin 7) : Block13 := if h : v ∈ colorSupp c3 c then (mem_colorSupp.mp h).choose.1 else ∅
      have hinj : Set.InjOn pick ((Scols.filter fun c => v ∈ colorSupp c3 c) : Set (Fin 7)) := by
        intro c1 h1 c2 h2 heq
        have hv1 := (mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hv2 := (mem_filter.mp (Finset.mem_coe.mp h2)).2
        dsimp only [pick] at heq; rw [dif_pos hv1, dif_pos hv2] at heq
        exact (mem_colorSupp.mp hv1).choose_spec.1.symm.trans
          ((congrArg c3 (Subtype.ext heq)).trans (mem_colorSupp.mp hv2).choose_spec.1)
      have himg : (Scols.filter fun c => v ∈ colorSupp c3 c).image pick ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        have hvc := (mem_filter.mp hc).2
        dsimp only [pick]; rw [dif_pos hvc]
        exact mem_filter.mpr ⟨(mem_colorSupp.mp hvc).choose.2, (mem_colorSupp.mp hvc).choose_spec.2⟩
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    calc ∑ c ∈ Scols, (colorSupp c3 c).card
        ≤ ∑ c ∈ Scols, ((Tset.filter fun v => v ∈ colorSupp c3 c).card + Hset.card) := sum_le_sum fun c _ => hcol_lb c
      _ = (∑ c ∈ Scols, (Tset.filter fun v => v ∈ colorSupp c3 c).card) + Scols.card * Hset.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ = Scols.card * Hset.card + ∑ v ∈ Tset, (Scols.filter fun c => v ∈ colorSupp c3 c).card := by
            rw [add_comm]; apply congrArg (Scols.card * Hset.card + ·)
            calc ∑ c ∈ Scols, (Tset.filter fun v => v ∈ colorSupp c3 c).card
                = ∑ c ∈ Scols, ∑ v ∈ Tset, (if v ∈ colorSupp c3 c then 1 else 0) :=
                    sum_congr rfl fun c _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
              _ = ∑ v ∈ Tset, ∑ c ∈ Scols, (if v ∈ colorSupp c3 c then 1 else 0) := Finset.sum_comm
              _ = ∑ v ∈ Tset, (Scols.filter fun c => v ∈ colorSupp c3 c).card :=
                    sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ ≤ Scols.card * Hset.card + ∑ v ∈ Tset, d3 v := Nat.add_le_add_left (sum_le_sum hpt) _
  have hpref1 : w0 ≤ 1 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have := hpref_col {c0}; simpa [hw0] using this
  have hpref2 : w0 + w15 0 ≤ 2 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have h := hpref_col {c0, cAct 0}
    have hne : c0 ≠ cAct 0 := (hcAct_ne 0).1.symm
    rw [card_pair hne, sum_pair hne, hw0, hw15 0] at h; exact h
  have hpref3 : w0 + w15 0 + w15 1 ≤ 3 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have h := hpref_col {c0, cAct 0, cAct 1}
    have h01 : c0 ≠ cAct 0 := (hcAct_ne 0).1.symm
    have h02 : c0 ≠ cAct 1 := (hcAct_ne 1).1.symm
    have h12 : cAct 0 ≠ cAct 1 := fun e => by have := hcAct_inj e; simp at this
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12,
        sum_insert (by simp [h01, h02]), sum_pair h12, hw0, hw15 0, hw15 1] at h
    change w0 + (w15 0 + w15 1) ≤ (2 + 1) * Hset.card + ∑ v ∈ Tset, d3 v at h; omega
  have hpref4 : w0 + w15 0 + w15 1 + w15 2 ≤ 4 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have h := hpref_col {c0, cAct 0, cAct 1, cAct 2}
    have hne : ∀ i j : Fin 5, i ≠ j → cAct i ≠ cAct j := fun i j hij e => hij (hcAct_inj e)
    have h0n : ∀ i : Fin 5, c0 ≠ cAct i := fun i => (hcAct_ne i).1.symm
    rw [card_insert_of_notMem (by simp [h0n]), card_insert_of_notMem (by simp [hne]),
        card_pair (hne 1 2 (by decide)),
        sum_insert (by simp [h0n]), sum_insert (by simp [hne]), sum_pair (hne 1 2 (by decide)),
        hw0, hw15 0, hw15 1, hw15 2] at h
    change w0 + (w15 0 + (w15 1 + w15 2)) ≤ (2 + 1 + 1) * Hset.card + ∑ v ∈ Tset, d3 v at h; omega
  have hpref5 : w0 + w15 0 + w15 1 + w15 2 + w15 3 ≤ 5 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have h := hpref_col {c0, cAct 0, cAct 1, cAct 2, cAct 3}
    have hne : ∀ i j : Fin 5, i ≠ j → cAct i ≠ cAct j := fun i j hij e => hij (hcAct_inj e)
    have h0n : ∀ i : Fin 5, c0 ≠ cAct i := fun i => (hcAct_ne i).1.symm
    rw [card_insert_of_notMem (by simp [h0n]), card_insert_of_notMem (by simp [hne]),
        card_insert_of_notMem (by simp [hne]), card_pair (hne 2 3 (by decide)),
        sum_insert (by simp [h0n]), sum_insert (by simp [hne]), sum_insert (by simp [hne]),
        sum_pair (hne 2 3 (by decide)), hw0, hw15 0, hw15 1, hw15 2, hw15 3] at h
    change w0 + (w15 0 + (w15 1 + (w15 2 + w15 3))) ≤ (2 + 1 + 1 + 1) * Hset.card + ∑ v ∈ Tset, d3 v at h; omega
  have hpref6 : w0 + w15 0 + w15 1 + w15 2 + w15 3 + w15 4 ≤ 6 * Hset.card + ∑ v ∈ Tset, d3 v := by
    have h := hpref_col {c0, cAct 0, cAct 1, cAct 2, cAct 3, cAct 4}
    have hne : ∀ i j : Fin 5, i ≠ j → cAct i ≠ cAct j := fun i j hij e => hij (hcAct_inj e)
    have h0n : ∀ i : Fin 5, c0 ≠ cAct i := fun i => (hcAct_ne i).1.symm
    rw [card_insert_of_notMem (by simp [h0n]), card_insert_of_notMem (by simp [hne]),
        card_insert_of_notMem (by simp [hne]), card_insert_of_notMem (by simp [hne]),
        card_pair (hne 3 4 (by decide)),
        sum_insert (by simp [h0n]), sum_insert (by simp [hne]), sum_insert (by simp [hne]),
        sum_insert (by simp [hne]), sum_pair (hne 3 4 (by decide)),
        hw0, hw15 0, hw15 1, hw15 2, hw15 3, hw15 4] at h
    change w0 + (w15 0 + (w15 1 + (w15 2 + (w15 3 + w15 4)))) ≤ (2 + 1 + 1 + 1 + 1) * Hset.card + ∑ v ∈ Tset, d3 v at h; omega
  have hd315_zero_le : n 0 + n 1 + n 5 + n 6 + n 7 + n 8 + n 12 + n 13 + n 14 ≤ 13 - w15 0 := by
    let Z : Block13 := Tset.filter fun v =>
      typ v = 0 ∨ typ v = 1 ∨ typ v = 5 ∨ typ v = 6 ∨ typ v = 7 ∨ typ v = 8 ∨ typ v = 12 ∨ typ v = 13 ∨ typ v = 14
    have hZsub : Z ⊆ Finset.univ \ colorSupp c3 (cAct 0) := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have htp := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hvc0 => ?_⟩
      have hvF := validF4_of_active L b₁ b₂ hb1c hb2c hb3 c3 hc3 c0 c_last hc0l cAct hcAct_inj hcAct_ne
        w0 hw0 hw0_1213 hsz0 w15 sz15 hw15 hsz15 has4 non4 hhas4_iff hnon4_iff hBl_w3
        v (typ v) (htyp_lt v hvT) (htyp_d3 v hvT) (htyp_d4 v hvT) (htyp_sl v hvT) (htyp_in0 v hvT)
      have h0in : (0 : Fin 5) ∈ Finset.univ.filter (fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)) :=
        mem_filter.mpr ⟨mem_univ _, hvc0⟩
      have hpos : 0 < (Finset.univ.filter fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)).card := card_pos.mpr ⟨0, h0in⟩
      dsimp only [validF4] at hvF
      have hzero : t4D3 (typ v) - t4Sl (typ v) - t4In0 (typ v) = 0 := by
        rcases htp with h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
      have hge : ¬ Nat.blt (t4D3 (typ v)) (t4Sl (typ v) + t4In0 (typ v)) = true := by
        rcases htp with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      rw [if_neg hge] at hvF
      rw [hzero, popcount5_maskOfFinset] at hvF
      have hne0 : (!Nat.beq (Finset.univ.filter fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)).card 0) = true := by
        have h0 : Nat.beq (Finset.univ.filter fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)).card 0 = false := by
          cases h : (Finset.univ.filter fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)).card with
          | zero => omega
          | succ _ => rfl
        rw [h0]; rfl
      rw [if_pos hne0] at hvF; exact Bool.false_ne_true hvF
    have hZcard : Z.card = n 0 + n 1 + n 5 + n 6 + n 7 + n 8 + n 12 + n 13 + n 14 := by
      let isZ : ℕ → ℕ := fun t => match t with
        | 0 | 1 | 5 | 6 | 7 | 8 | 12 | 13 | 14 => 1
        | _ => 0
      have h1 : Z.card = ∑ v ∈ Tset, isZ (typ v) := by
        calc Z.card = ∑ v ∈ Tset, (if typ v = 0 ∨ typ v = 1 ∨ typ v = 5 ∨ typ v = 6 ∨ typ v = 7 ∨
            typ v = 8 ∨ typ v = 12 ∨ typ v = 13 ∨ typ v = 14 then 1 else 0) := by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          _ = ∑ v ∈ Tset, isZ (typ v) := sum_congr rfl fun v hv => by
              have hlt := htyp_lt v hv
              interval_cases (typ v) <;> simp [isZ]
      rw [h1, hsum_by_t isZ]
      dsimp only [sumN, isZ]
      simp only [mul_zero, mul_one, add_zero, zero_add]
      ac_rfl
    have hsc : (Finset.univ \ colorSupp c3 (cAct 0)).card = 13 - w15 0 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw15 0]; rfl
    exact hZcard ▸ hsc ▸ card_le_card hZsub
  have hv_out_iff : ∀ v ∈ Tset, v ∈ Out ↔ t4IsOut (typ v) = true := fun v hv => by
    have hd4v := htyp_d4 v hv
    simp only [Out, t4IsOut, Nat.beq_eq, mem_sdiff, mem_univ, true_and]
    constructor
    · intro hnot
      have h0 : d4 v = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro b hb
        have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
        have hb4 := (mem_filter.mp (mem_filter.mp hb).1).2
        have hvb := (mem_filter.mp hb).2
        by_cases e1 : b = b₁; exact hnot (mem_union_left _ (e1 ▸ hvb))
        by_cases e2 : b = b₂; exact hnot (mem_union_right _ (e2 ▸ hvb))
        have := hb3 b hbL e1 e2; omega
      exact hd4v.symm.trans h0
    · intro h0 hu
      rcases mem_union.mp hu with h1 | h2
      · have hpos : 0 < d4 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
        dsimp only [d4] at hpos; rw [hd4v, h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      · have hpos : 0 < d4 v := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
        dsimp only [d4] at hpos; rw [hd4v, h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  have houtT_eq : (sumN 23 fun t => if t4IsOut t then n t else 0) = (Tset ∩ Out).card := by
    have h1 := hsum_by_t (fun t => if t4IsOut t then 1 else 0)
    have h2 : (sumN 23 fun t => if t4IsOut t then n t else 0) = sumN 23 fun t => n t * (if t4IsOut t then 1 else 0) := by
      rw [sumN_eq_sum_fin, sumN_eq_sum_fin]; refine sum_congr rfl fun t _ => by split_ifs <;> omega
    rw [h2, ← h1]
    have h3 : ∑ v ∈ Tset, (if t4IsOut (typ v) = true then 1 else 0) = ∑ v ∈ Tset, (if v ∈ Out then 1 else 0) :=
      sum_congr rfl fun v hv => by
        by_cases h : v ∈ Out
        · rw [if_pos ((hv_out_iff v hv).mp h), if_pos h]
        · rw [if_neg (fun hm => h ((hv_out_iff v hv).mpr hm)), if_neg h]
    rw [h3, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card; ext v; simp only [mem_filter, mem_inter]
  have houtT_le : (Tset ∩ Out).card ≤ outCap := (card_le_card inter_subset_right).trans houtCap
  have hk3_all : ∀ c : Fin 7, let sz := (Finset.univ.filter fun X => c3 X = c).card;
      k3Of sz (colorSupp c3 c).card ≤ (Out ∩ colorSupp c3 c).card := fun c => by
    have h := k3_out_lb_gen L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c
    dsimp only at h
    have hsz_eq : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card =
        (Finset.univ.filter fun X => c3 X = c).card := by congr 1
    rw [hsz_eq] at h; exact h.2.2
  have hd3_outT_eq : (sumN 23 fun t => if t4IsOut t then n t * t4D3 t else 0) = ∑ v ∈ Tset ∩ Out, d3 v := by
    have h1 := hsum_by_t (fun t => if t4IsOut t then t4D3 t else 0)
    have h2 : (sumN 23 fun t => if t4IsOut t then n t * t4D3 t else 0) =
        sumN 23 fun t => n t * (if t4IsOut t then t4D3 t else 0) := by
      rw [sumN_eq_sum_fin, sumN_eq_sum_fin]; refine sum_congr rfl fun t _ => by split_ifs <;> omega
    rw [h2, ← h1]
    have h3 : ∑ v ∈ Tset, (if t4IsOut (typ v) = true then t4D3 (typ v) else 0) =
        ∑ v ∈ Tset, (if v ∈ Out then d3 v else 0) :=
      sum_congr rfl fun v hv => by
        by_cases h : v ∈ Out
        · rw [if_pos ((hv_out_iff v hv).mp h), if_pos h]; dsimp only [d3, L3]; exact (htyp_d3 v hv).symm
        · have hnf : ¬ t4IsOut (typ v) = true := fun hm => h ((hv_out_iff v hv).mpr hm)
          rw [if_neg hnf, if_neg h]
    rw [h3, ← sum_filter]; refine sum_congr (by ext v; simp only [mem_filter, mem_inter]) (fun _ _ => rfl)
  have hminOut_le : minOutD3 ≤ (∑ v ∈ Tset ∩ Out, d3 v) + 5 * (outCap - (Tset ∩ Out).card) := by
    have hfin7 : (Finset.univ : Finset (Fin 7)) = {c0, c_last} ∪ Finset.univ.image cAct := by
      have hdj : Disjoint ({c0, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
        disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h2
          rcases mem_insert.mp h1 with h | h; exact (hcAct_ne i).1 h; exact (hcAct_ne i).2 (mem_singleton.mp h)
      symm; refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_union_of_disjoint hdj, card_pair hc0l, card_image_of_injective _ hcAct_inj]
      simp only [card_univ, Fintype.card_fin]; omega
    have hsum_Out : ∑ c : Fin 7, (Out ∩ colorSupp c3 c).card = ∑ v ∈ Out, d3 v := by
      calc ∑ c : Fin 7, (Out ∩ colorSupp c3 c).card
          = ∑ c : Fin 7, ∑ v ∈ Out, (if v ∈ colorSupp c3 c then 1 else 0) := sum_congr rfl fun c _ => by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
              apply congrArg Finset.card; ext v; simp only [mem_inter, mem_filter]
        _ = ∑ v ∈ Out, ∑ c : Fin 7, (if v ∈ colorSupp c3 c then 1 else 0) := Finset.sum_comm
        _ = ∑ v ∈ Out, d3 v := sum_congr rfl fun v _ => by
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
              refine card_bij (fun c hc => (mem_colorSupp.mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
              · intro c hc; exact mem_filter.mpr ⟨(mem_colorSupp.mp (mem_filter.mp hc).2).choose.2,
                  (mem_colorSupp.mp (mem_filter.mp hc).2).choose_spec.2⟩
              · intro c1 h1 c2 h2 heq
                exact (mem_colorSupp.mp (mem_filter.mp h1).2).choose_spec.1.symm.trans
                  ((congrArg c3 (Subtype.ext heq)).trans (mem_colorSupp.mp (mem_filter.mp h2).2).choose_spec.1)
              · intro b hb; refine ⟨c3 ⟨b, (mem_filter.mp hb).1⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩, ?_⟩
                set A := (mem_colorSupp.mp (mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)).choose
                by_contra hne
                exact hc3 A ⟨b, (mem_filter.mp hb).1⟩ (fun h => hne (congrArg Subtype.val h))
                  ⟨v, mem_inter.mpr ⟨(mem_colorSupp.mp (mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)).choose_spec.2,
                    (mem_filter.mp hb).2⟩⟩
                  (mem_colorSupp.mp (mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)).choose_spec.1
    have hmin_le_Out : minOutD3 ≤ ∑ v ∈ Out, d3 v := by
      rw [← hsum_Out, hminOutD3, sumN_eq_sum_fin]
      have hdj : Disjoint ({c0, c_last} : Finset (Fin 7)) (Finset.univ.image cAct) :=
        disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp h2
          rcases mem_insert.mp h1 with h | h; exact (hcAct_ne i).1 h; exact (hcAct_ne i).2 (mem_singleton.mp h)
      rw [hfin7, sum_union hdj, sum_pair hc0l, sum_image (fun a _ b _ h => hcAct_inj h)]
      have h0 := hk3_all c0; rw [hsz0, hw0] at h0
      have hl := hk3_all c_last; rw [hBl_sz1, hBl_w3] at hl
      have ha : ∑ i : Fin 5, k3Of (sz15 i.1) (w15 i.1) ≤ ∑ i : Fin 5, (Out ∩ colorSupp c3 (cAct i)).card :=
        sum_le_sum fun i _ => by have hi := hk3_all (cAct i); rw [hsz15 i, hw15 i] at hi; exact hi
      omega
    have hsplit : Out = (Tset ∩ Out) ∪ (Out \ Tset) := by
      ext v; simp only [mem_union, mem_inter, mem_sdiff]
      by_cases hv : v ∈ Tset <;> simp [hv]
    have hdjO : Disjoint (Tset ∩ Out) (Out \ Tset) := disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
    have hcard_rest : (Out \ Tset).card ≤ outCap - (Tset ∩ Out).card := by
      have := card_union_of_disjoint hdjO; rw [← hsplit] at this; have hO : Out.card ≤ outCap := houtCap; omega
    have hrest : ∑ v ∈ Out \ Tset, d3 v ≤ 5 * (outCap - (Tset ∩ Out).card) := by
      calc ∑ v ∈ Out \ Tset, d3 v ≤ ∑ _v ∈ Out \ Tset, 5 := sum_le_sum fun v _ => hle5 v
        _ = 5 * (Out \ Tset).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 5 * (outCap - (Tset ∩ Out).card) := Nat.mul_le_mul_left _ hcard_rest
    rw [hsplit, sum_union hdjO] at hmin_le_Out; omega
  have hdot_T : dotNat m4VT n = Tset.card := (dotNat_m4VT n).trans hsum_n
  have hdot_D3 : dotNat m4VD3 n = ∑ v ∈ Tset, d3 v := (dotNat_m4VD3 n).trans hd3T_eq
  have hdot_D4 : dotNat m4VD4 n = ∑ v ∈ Tset, d4 v := (dotNat_m4VD4 n).trans hd4T_eq
  have hdot_Sl : dotNat m4VSl n = (Tset.filter fun v => v ∈ Slast).card := (dotNat_m4VSl n).trans hslT_eq
  have hdot_Out : dotNat m4VOut n = (Tset ∩ Out).card := (dotNat_m4VOut n).trans houtT_eq
  have hdot_OutD3 : dotNat m4VOutD3 n = ∑ v ∈ Tset ∩ Out, d3 v := (dotNat_m4VOutD3 n).trans hd3_outT_eq
  have hdot_SlDeg : dotNat m4VSlDeg n = ∑ v ∈ Tset.filter (fun v => v ∈ Slast), (d3 v - 1) := by
    rw [dotNat_m4VSlDeg n, ← hsum_by_t]
    have hcongr : ∑ v ∈ Tset, (if Nat.beq (t4Sl (typ v)) 1 = true then t4D3 (typ v) - 1 else 0) =
        ∑ v ∈ Tset, (if v ∈ Slast then d3 v - 1 else 0) :=
      sum_congr rfl fun v hv => by
        by_cases hsl : v ∈ Slast
        · rw [if_pos (by rw [(htyp_sl v hv).mp hsl]; rfl), if_pos hsl]; dsimp only [d3, L3]; rw [htyp_d3 v hv]
        · rw [if_neg (by rw [Nat.beq_eq]; intro h; exact hsl ((htyp_sl v hv).mpr h)), if_neg hsl]
    rw [hcongr, ← sum_filter]
  have hdot_D315 : dotNat m4VD315_0 n = n 0 + n 1 + n 5 + n 6 + n 7 + n 8 + n 12 + n 13 + n 14 := dotNat_m4VD315_0 n
  have hdot_Q : dotNat m4VQ n = (Tset.filter fun v => v ∉ S0).card := by
    rw [dotNat_m4VQ n, ← hsum_by_t]
    have hcongr : ∑ v ∈ Tset, (if Nat.beq (t4In0 (typ v)) 0 = true then 1 else 0) =
        ∑ v ∈ Tset, (if v ∉ S0 then 1 else 0) :=
      sum_congr rfl fun v hv => by
        have hle1 : t4In0 (typ v) ≤ 1 := t4In0_le1 (typ v)
        by_cases hs0 : v ∈ S0
        · rw [if_neg (by rw [Nat.beq_eq]; have := (htyp_in0 v hv).mp hs0; omega), if_neg (not_not.mpr hs0)]
        · have h0 : t4In0 (typ v) = 0 := by by_contra hne; exact hs0 ((htyp_in0 v hv).mpr (by omega))
          rw [if_pos (by rw [h0]; rfl), if_pos hs0]
    rw [hcongr, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hdot_78 : dotNat m4V78 n = n 7 + n 8 := dotNat_m4V78 n
  have hdot_T7 : dotNat m4VT7 n = Tset7.card := by have := dotNat_m4VT7 n; omega
  have hdot_D3_7 : dotNat m4VD3_7 n = ∑ v ∈ Tset7, d3 v := by have := dotNat_m4VD3_7 n; omega
  have hdot_T8 : dotNat m4VT8 n = Tset8.card := by have := dotNat_m4VT8 n; omega
  have hdot_D3_8 : dotNat m4VD3_8 n = ∑ v ∈ Tset8, d3 v := by have := dotNat_m4VD3_8 n; omega
  have hdot_D4_8 : dotNat m4VD4_8 n = ∑ v ∈ Tset8, d4 v := by have := dotNat_m4VD4_8 n; omega
  have hdot_Inact : dotNat (m4VInact w0 m) n = 0 := by
    have hz_t : ∀ t < 23, (if k7Max4ModeActiveT w0 m t then 0 else 1) * n t = 0 := fun t ht => by
      by_cases ha : k7Max4ModeActiveT w0 m t = true
      · rw [if_pos ha, zero_mul]
      · rw [if_neg ha, one_mul, hn_eq t ht, card_eq_zero, eq_empty_iff_forall_notMem]
        intro v hv; exact ha ((mem_filter.mp hv).2 ▸ htyp_act v (mem_filter.mp hv).1)
    dsimp only [dotNat, dotNatAux, m4VInact]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.add_zero]
    rw [hz_t 0 (by omega), hz_t 1 (by omega), hz_t 2 (by omega), hz_t 3 (by omega),
        hz_t 4 (by omega), hz_t 5 (by omega), hz_t 6 (by omega), hz_t 7 (by omega),
        hz_t 8 (by omega), hz_t 9 (by omega), hz_t 10 (by omega), hz_t 11 (by omega),
        hz_t 12 (by omega), hz_t 13 (by omega), hz_t 14 (by omega), hz_t 15 (by omega),
        hz_t 16 (by omega), hz_t 17 (by omega), hz_t 18 (by omega), hz_t 19 (by omega),
        hz_t 20 (by omega), hz_t 21 (by omega), hz_t 22 (by omega)]
  have hsl_deg_ge6 : 6 ≤ (∑ v ∈ Tset.filter (fun v => v ∈ Slast), (d3 v - 1)) +
      4 * (3 - (Tset.filter fun v => v ∈ Slast).card) :=
    k7_sl_deg_ge6 L hle5 hno6 c3 hc3 c_last hBl_sz1 hBl_w3 Tset
  have hslT_le3 : (Tset.filter fun v => v ∈ Slast).card ≤ 3 :=
    hBl_w3 ▸ card_le_card fun v hv => (mem_filter.mp hv).2
  have hQuad : Max4QuadOk L3.card n := by
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hdot_T, hdot_D3]; have h2 := hHb.2.2.2.1; dsimp only [Hset, d3, L3] at h2 hH_card ⊢; rw [hH_card] at h2; omega
    · dsimp only; rw [hdot_T, hdot_D3, hdot_D4]
      dsimp only [Hset, d3, d4, L3] at hpc_T hH_card ⊢
      rw [sum_add_distrib, ← mul_sum, hH_card] at hpc_T; omega
    · dsimp only; rw [hdot_T7, hdot_D3_7, hdot_D4]
      dsimp only [d3, d4, L3] at hpc_T7 hT7_d4 ⊢
      have hH7 : (Finset.univ \ Tset7).card = 13 - Tset7.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      rw [hH7, sum_add_distrib, ← mul_sum, hT7_d4] at hpc_T7; omega
    · dsimp only; rw [hdot_T8, hdot_D3_8, hdot_D4_8]
      dsimp only [d3, d4, L3] at hpc_T8 ⊢
      have hH8 : (Finset.univ \ Tset8).card = 13 - Tset8.card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      rw [hH8, sum_add_distrib, ← mul_sum] at hpc_T8; omega
  have hBase : LinOk 23 (max4BaseRows L3.card w0 outCap minOutD3 w15 m) n := by
    have hHb1 := hHb.1; have hHb2 := hHb.2.1; have hHb3 := hHb.2.2.1; have hHb5 := hHb.2.2.2.2.1
    dsimp only [Hset, d3, d4, L3] at hHb1 hHb2 hHb3 hHb5 hHsl hH_card hpref1 hpref2 hpref3 hpref4 hpref5 hpref6
    rw [hH_card] at hHb3 hHb5 hHsl hpref1 hpref2 hpref3 hpref4 hpref5 hpref6
    exact max4BaseRows_linOk L3.card w0 outCap minOutD3 w15 m n
      (hdot_T ▸ hT_le13) (hdot_D3 ▸ hHb2) (hdot_D4 ▸ hHb1)
      (by rw [hdot_T, hdot_D3]; exact hHb3) (by rw [hdot_T, hdot_D4]; exact hHb5)
      (by rw [hdot_T, hdot_D3, hdot_D4, hdot_Sl]; exact hHsl)
      (hdot_Sl ▸ hslT_le3) (by rw [hdot_Sl, hdot_SlDeg]; exact hsl_deg_ge6)
      (hdot_Out ▸ houtT_le) (by rw [hdot_Out, hdot_OutD3]; exact hminOut_le)
      (hdot_D315 ▸ hd315_zero_le)
      (by rw [hdot_T, hdot_D3]; exact hpref1) (by rw [hdot_T, hdot_D3]; exact hpref2)
      (by rw [hdot_T, hdot_D3]; exact hpref3) (by rw [hdot_T, hdot_D3]; exact hpref4)
      (by rw [hdot_T, hdot_D3]; exact hpref5) (by rw [hdot_T, hdot_D3]; exact hpref6)
      (hdot_Q ▸ hq_le) h14_le (hdot_78 ▸ h78_le) hdot_Inact hvs_n
  let need (v : Fin 13) : ℕ := if v ∈ Tset then t4Nd (typ v) else 0
  let Fv (v : Fin 13) : Finset (Fin 5) := Finset.univ.filter fun f : Fin 5 => v ∈ colorSupp c3 (cAct f)
  let allow (v : Fin 13) : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 =>
    v ∈ Tset ∧ allowM (typ v) (maskOfFinset (Fv v)) c.1 = true
  let forb (v : Fin 13) : Finset (Fin 5) := Finset.univ \ allow v
  let pairG (v : Fin 13) : Finset (Fin 5) := Finset.univ.filter fun c : Fin 5 =>
    v ∈ Tset ∧ pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true
  let sc (v : Fin 13) (c : Fin 5) : ℕ :=
    if v ∈ Tset then sc4Of w0 w15 sz15 has4 (allowM (typ v) (maskOfFinset (Fv v)))
      (pairGM (typ v) (maskOfFinset (Fv v))) (typ v) (maskOfFinset (Fv v)) c.1 else 13
  let evenFree (c : Fin 5) : ℕ := if (13 - w15 c.1) % 2 = 0 then 13 - w15 c.1 - 1 else 0
  let X (v : Fin 13) (c : Fin 5) : ℕ := if v ∈ Tset then Xtbl (typ v) (maskOfFinset (Fv v)) c.1 else 0
  have hRow_v : ∀ v ∈ Tset,
      (∀ c : Fin 5, X v c ≤ D ∧ (allowM (typ v) (maskOfFinset (Fv v)) c.1 = true ∨ X v c = 0) ∧
        (allowM (typ v) (maskOfFinset (Fv v)) c.1 = true → c ∉ Fv v) ∧
        (pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true → allowM (typ v) (maskOfFinset (Fv v)) c.1 = true) ∧
        (allowM (typ v) (maskOfFinset (Fv v)) c.1 = true →
          0 < sc v c ∧ ∀ b < 13, sc v c ≤ b → X v c ≤ Mtbl (typ v) c.1 b)) ∧
      (∑ c ∈ pairG v, X v c ≤ D) ∧
      (D * need v ≤ ∑ c : Fin 5, X v c) := fun v hv => by
    have hvf := validF4_of_active L b₁ b₂ hb1c hb2c hb3 c3 hc3 c0 c_last hc0l cAct hcAct_inj hcAct_ne
      w0 hw0 hw0_1213 hsz0 w15 sz15 hw15 hsz15 has4 non4 hhas4_iff hnon4_iff hBl_w3
      v (typ v) (htyp_lt v hv) (htyp_d3 v hv) (htyp_d4 v hv) (htyp_sl v hv) (htyp_in0 v hv)
    obtain ⟨hRc, hRpg, hRdem⟩ := hRowOk (typ v) (htyp_lt v hv) (htyp_act v hv)
      (maskOfFinset (Fv v)) (maskOfFinset_lt32 (Fv v)) hvf
    refine ⟨fun c => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hRc c.1 c.2
      dsimp only [X, sc]; rw [if_pos hv, if_pos hv]
      refine ⟨h1, h2, fun hal hcf => ?_, h4, h5⟩
      have hb := h3 hal; rw [bitIn5_maskOfFinset] at hb; simp [hcf] at hb
    · rw [sumN_eq_sum_fin] at hRpg
      have hcongr : ∑ c ∈ pairG v, X v c = ∑ c : Fin 5, (if pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true then Xtbl (typ v) (maskOfFinset (Fv v)) c.1 else 0) := by
        dsimp only [pairG]; rw [sum_filter]
        exact sum_congr rfl fun c _ => by dsimp only [X]; by_cases h : pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true <;> simp [hv, h]
      rw [hcongr]; exact hRpg
    · rw [sumN_eq_sum_fin] at hRdem
      dsimp only [need, X]; rw [if_pos hv]
      exact hRdem.trans (le_of_eq (sum_congr rfl fun c _ => by rw [if_pos hv]))
  have hX_zero_in_col : ∀ v (c : Fin 5), v ∈ colorSupp c3 (cAct c) → X v c = 0 := fun v c hvc => by
    by_cases hv : v ∈ Tset
    · obtain ⟨_, h2, h3, _, _⟩ := (hRow_v v hv).1 c
      rcases h2 with hal | hz
      · exact absurd (mem_filter.mpr ⟨mem_univ c, hvc⟩) (h3 hal)
      · exact hz
    · dsimp only [X]; rw [if_neg hv]
  have hX := exists_static_staircase_pairgroup_of_int_frac need forb pairG sc evenFree D hDpos X
    (fun v c => by by_cases hv : v ∈ Tset; exact ((hRow_v v hv).1 c).1; dsimp only [X]; rw [if_neg hv]; exact Nat.zero_le _)
    (fun v c hc => by
      by_cases hv : v ∈ Tset
      · obtain ⟨_, h2, _, _, _⟩ := (hRow_v v hv).1 c
        rcases h2 with hal | hz
        · exact absurd (mem_filter.mpr ⟨mem_univ _, hv, hal⟩) (mem_sdiff.mp hc).2
        · exact hz
      · dsimp only [X]; rw [if_neg hv])
    (fun v => by
      by_cases hv : v ∈ Tset
      · exact (hRow_v v hv).2.1
      · have hE : pairG v = ∅ := by rw [eq_empty_iff_forall_notMem]; intro c hc; exact hv (mem_filter.mp hc).2.1
        rw [hE, sum_empty]; exact Nat.zero_le _)
    (fun v => by
      by_cases hv : v ∈ Tset
      · exact (hRow_v v hv).2.2
      · dsimp only [need]; rw [if_neg hv, mul_zero]; exact Nat.zero_le _)
    (fun c b hb13 => by
      let S := (Finset.univ.filter fun v : Fin 13 => min 13 (sc v c) ≤ b).filter fun v => v ∈ Tset ∧ v ∉ colorSupp c3 (cAct c)
      have hS_sum : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v c) ≤ b), X v c = ∑ v ∈ S, X v c := by
        symm; refine sum_subset (filter_subset _ _) fun v hv hnot => ?_
        by_cases hvT : v ∈ Tset
        · by_cases hvc : v ∈ colorSupp c3 (cAct c)
          · exact hX_zero_in_col v c hvc
          · exact absurd (mem_filter.mpr ⟨hv, hvT, hvc⟩) hnot
        · dsimp only [X]; rw [if_neg hvT]
      rw [hS_sum]
      have hScard_le : S.card ≤ 13 - w15 c.1 := by
        have hsub : S ⊆ Finset.univ \ colorSupp c3 (cAct c) := fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
        have hc : (Finset.univ \ colorSupp c3 (cAct c)).card = 13 - w15 c.1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw15 c]
        exact hc ▸ card_le_card hsub
      have htriv : ∑ v ∈ S, X v c ≤ D * (13 - w15 c.1) := by
        calc ∑ v ∈ S, X v c ≤ ∑ _v ∈ S, D := sum_le_sum fun v hv => ((hRow_v v (mem_filter.mp hv).2.1).1 c).1
          _ = D * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ D * (13 - w15 c.1) := Nat.mul_le_mul_left _ hScard_le
      by_cases hb0 : b = 0
      · subst hb0
        have hzero : ∑ v ∈ S, X v c = 0 := sum_eq_zero fun v hv => by
          have hvT := (mem_filter.mp hv).2.1
          have hle0 := (mem_filter.mp (mem_filter.mp hv).1).2
          obtain ⟨_, h2, _, _, h5⟩ := (hRow_v v hvT).1 c
          rcases h2 with hal | hz
          · have hpos := (h5 hal).1; omega
          · exact hz
        rw [hzero]; exact Nat.zero_le _
      · by_cases hb_ge : 13 - w15 c.1 ≤ b
        · have hcum : 13 - w15 c.1 ≤ cumCap evenFree c b := by dsimp only [cumCap]; omega
          exact htriv.trans (Nat.mul_le_mul_left _ hcum)
        · by_cases hev : (13 - w15 c.1) % 2 = 0 ∧ b = 13 - w15 c.1 - 1
          · have hcum : 13 - w15 c.1 ≤ cumCap evenFree c b := by
              simp only [cumCap, evenFree, hev.1, ite_true]; split_ifs <;> omega
            exact htriv.trans (Nat.mul_le_mul_left _ hcum)
          · have hlt_cap : b < 13 - w15 c.1 := by omega
            have hblt13 : b < 13 := by omega
            have hc_ok := hCerts c.1 c.2 b hlt_cap (by omega) hev
            let vType : Fin 13 → Fin 23 := fun v => if h : v ∈ Tset then ⟨typ v, htyp_lt v h⟩ else ⟨0, by omega⟩
            have hS_le_M : ∑ v ∈ S, X v c ≤ ∑ v ∈ S, Mtbl (vType v).1 c.1 b := sum_le_sum fun v hv => by
              have hvT := (mem_filter.mp hv).2.1
              have hsc_le : sc v c ≤ b := by have := (mem_filter.mp (mem_filter.mp hv).1).2; omega
              dsimp only [vType]; rw [dif_pos hvT]
              obtain ⟨_, h2, _, _, h5⟩ := (hRow_v v hvT).1 c
              rcases h2 with hal | hz
              · exact (h5 hal).2 b hblt13 hsc_le
              · rw [hz]; exact Nat.zero_le _
            have hSout : (S.filter fun v => t4IsOut (vType v).1 = true).card ≤ outCap - k3Of (sz15 c.1) (w15 c.1) := by
              have hsub : (S.filter fun v => t4IsOut (vType v).1 = true) ⊆ Out \ colorSupp c3 (cAct c) := fun v hv => by
                have hvS := (mem_filter.mp hv).1
                have hvT := (mem_filter.mp hvS).2.1
                have hvnot := (mem_filter.mp hvS).2.2
                have hout := (mem_filter.mp hv).2
                dsimp only [vType] at hout; rw [dif_pos hvT] at hout
                exact mem_sdiff.mpr ⟨(hv_out_iff v hvT).mpr hout, hvnot⟩
              have hkc := hk3_all (cAct c); rw [hsz15 c, hw15 c] at hkc
              have hdiff : (Out \ colorSupp c3 (cAct c)).card + (Out ∩ colorSupp c3 (cAct c)).card = Out.card := by
                rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
              have := card_le_card hsub; have hO : Out.card ≤ outCap := houtCap; omega
            have hcnt : ∀ t : Fin 23, (S.filter fun v => vType v = t).card ≤ n t.1 := fun t => by
              rw [hn_eq t.1 t.2]
              exact card_le_card fun v hv => by
                have hvS := (mem_filter.mp hv).1; have hvT := (mem_filter.mp hvS).2.1
                have hvt := (mem_filter.mp hv).2; dsimp only [vType] at hvt; rw [dif_pos hvT] at hvt
                exact mem_filter.mpr ⟨hvT, congrArg Fin.val hvt⟩
            have hbound := max4CapCertOk_sound L3.card (fun t => Mtbl t c.1 b)
              (13 - w15 c.1) (outCap - k3Of (sz15 c.1) (w15 c.1)) (D * b) n hQuad S vType
              hScard_le hSout hcnt (certs c.1 b) (max4BaseRows L3.card w0 outCap minOutD3 w15 m) hBase hc_ok
            have hcum : b ≤ cumCap evenFree c b := by dsimp only [cumCap]; omega
            exact (hS_le_M.trans hbound).trans (Nat.mul_le_mul_left _ hcum))
  obtain ⟨Sch, hSch_card, hSch_disj, hSch_pg, hSch_cap⟩ := hX
  have hSch_allow : ∀ v, Sch v ⊆ allow v := fun v c hc => by
    have hnf : c ∉ forb v := disjoint_left.mp (hSch_disj v) hc
    by_contra hna; exact hnf (mem_sdiff.mpr ⟨mem_univ _, hna⟩)
  let A (c : Fin 5) : Block13 := Finset.univ.filter fun v : Fin 13 => c ∈ Sch v
  let avail (v : Fin 13) (c : Fin 5) : ℕ :=
    (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e (colorSupp c3 (cAct c))).card
  have hsc_le_dyn : ∀ (c : Fin 5) (v : Fin 13), c ∈ Sch v →
      0 < sc v c ∧
      sc v c ≤ avail v c - min (Finset.univ.filter fun t' : Fin 5 => t'.1 < c.1 ∧ v ∉ colorSupp c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin 5 => c.1 < t'.1 ∧ v ∈ A t').card) := fun c v hcSch => by
    have hcal : c ∈ allow v := hSch_allow v hcSch
    have hvT : v ∈ Tset := (mem_filter.mp hcal).2.1
    have halc : allowM (typ v) (maskOfFinset (Fv v)) c.1 = true := (mem_filter.mp hcal).2.2
    have hvc_not : v ∉ colorSupp c3 (cAct c) := fun h =>
      ((hRow_v v hvT).1 c).2.2.1 halc (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsc_pos : 0 < sc v c := (((hRow_v v hvT).1 c).2.2.2.2 halc).1
    refine ⟨hsc_pos, ?_⟩
    have hav := avf4_le_avail L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hno6 c3 hc3 hwsq
      c0 c_last hc0l cAct hcAct_inj hcAct_ne w0 hw0 hw0_1213 hsz0 w15 sz15 hw15 hsz15 has4 hhas4_iff
      hBl_sz1 hBl_w3 v (typ v) c (htyp_d2 v hvT) (htyp_d4 v hvT) (htyp_sl v hvT) (htyp_in0 v hvT) hvc_not
    have hfut := future_slack_pairgroup (Sch v) (allow v) (pairG v) (need v) c
      (hSch_allow v) (hSch_card v) (hSch_pg v) hcSch
    have hfut_eq : (Sch v).filter (fun j : Fin 5 => c.1 < j.1) =
        Finset.univ.filter fun t' : Fin 5 => c.1 < t'.1 ∧ v ∈ A t' := by
      ext j; simp only [A, mem_filter, mem_univ, true_and, and_comm]
    rw [hfut_eq] at hfut
    have hbef_eq : ((allow v).filter fun j : Fin 5 => j.1 < c.1).card =
        sumN c.1 fun j => if allowM (typ v) (maskOfFinset (Fv v)) j then 1 else 0 := by
      rw [sumN_eq_sum_fin, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      refine card_bij (fun j hj => (⟨j.1, (mem_filter.mp hj).2⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj; exact ⟨⟨j.1, by have := j.2; have := c.2; omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvT, (mem_filter.mp hj).2⟩, j.2⟩, Fin.ext rfl⟩
    have hbefPG_eq : ((allow v).filter fun j : Fin 5 => j.1 < c.1 ∧ j ∈ pairG v).card =
        sumN c.1 fun j => if allowM (typ v) (maskOfFinset (Fv v)) j && pairGM (typ v) (maskOfFinset (Fv v)) j then 1 else 0 := by
      rw [sumN_eq_sum_fin, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      refine card_bij (fun j hj => (⟨j.1, (mem_filter.mp hj).2.1⟩ : Fin c.1)) ?_ ?_ ?_
      · intro j hj; exact mem_filter.mpr ⟨mem_univ _, Bool.and_eq_true_iff.mpr
          ⟨(mem_filter.mp (mem_filter.mp hj).1).2.2, (mem_filter.mp (mem_filter.mp hj).2.2).2.2⟩⟩
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hba := Bool.and_eq_true_iff.mp (mem_filter.mp hj).2
        exact ⟨⟨j.1, by have := j.2; have := c.2; omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvT, hba.1⟩, j.2, mem_filter.mpr ⟨mem_univ _, hvT, hba.2⟩⟩, Fin.ext rfl⟩
    have hpg_iff : c ∈ pairG v ↔ pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true := by
      simp [pairG, hvT]
    have hsc_eq : sc v c = avf4 w0 w15 sz15 has4 (typ v) (maskOfFinset (Fv v)) c.1 -
        min (need v - 1) (pairGPrevBound (allow v) (pairG v) c) := by
      dsimp only [sc, need, sc4Of, pairGPrevBound]
      rw [if_pos hvT, if_pos hvT, halc, hbef_eq, hbefPG_eq]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hpg : pairGM (typ v) (maskOfFinset (Fv v)) c.1 = true
      · rw [if_pos hpg, if_pos (hpg_iff.mpr hpg)]
      · rw [if_neg hpg, if_neg (fun h => hpg (hpg_iff.mp h))]
    rw [hsc_eq]
    have hmin_le : min (Finset.univ.filter fun t' : Fin 5 => t'.1 < c.1 ∧ v ∉ colorSupp c3 (cAct t')).card
        (need v - 1 - (Finset.univ.filter fun t' : Fin 5 => c.1 < t'.1 ∧ v ∈ A t').card) ≤
        min (need v - 1) (pairGPrevBound (allow v) (pairG v) c) := (min_le_right _ _).trans hfut
    exact (Nat.sub_le_sub_right hav _).trans (Nat.sub_le_sub_left hmin_le _)
  have hprec := build_precover_dynamic_future_even L (colorSupp c3) cAct hcAct_inj need A
    (fun c => disjoint_left.mpr fun v hvA hvS => by
      have hcSch : c ∈ Sch v := (mem_filter.mp hvA).2
      have hcal : c ∈ allow v := hSch_allow v hcSch
      exact ((hRow_v v (mem_filter.mp hcal).2.1).1 c).2.2.1 (mem_filter.mp hcal).2.2 (mem_filter.mpr ⟨mem_univ _, hvS⟩))
    (fun v => by
      have : (Finset.univ.filter fun c : Fin 5 => v ∈ A c) = Sch v := by ext c; simp [A]
      rw [this, hSch_card v])
    (fun c => by
      let U := Finset.univ \ colorSupp c3 (cAct c)
      have hU_card : U.card = 13 - w15 c.1 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw15 c]
      have hAU : A c ⊆ U := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hvS => by
        have hcal := hSch_allow v (mem_filter.mp hv).2
        exact ((hRow_v v (mem_filter.mp hcal).2.1).1 c).2.2.1 (mem_filter.mp hcal).2.2 (mem_filter.mpr ⟨mem_univ _, hvS⟩)⟩
      by_cases hUev : U.card % 2 = 0
      · refine exists_staircase_enum_even (A c) U (fun v => sc v c) hAU hUev (fun b hb => by
          have h1 := hSch_cap c b
          have hblt : b < 13 - w15 c.1 - 1 := by rw [hU_card] at hb; omega
          have hev_c : (13 - w15 c.1) % 2 = 0 := hU_card ▸ hUev
          simp only [evenFree, cumCap, hev_c, ite_true] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have hfjA : f j ∈ A c := hAf ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩
            have h1 := hfsc j
            have ⟨hpos, hdyn⟩ := hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_pos hUev]
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct c))).card =
                avail (f j) c := by dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            have hle_sub := h1.trans hdyn
            have hmin_pos : 0 < min (j.1 + 1) (U.card - 1) := by
              have hUpos : 2 ≤ U.card := by
                have := card_pos.mpr ⟨f j, hAU hfjA⟩; omega
              omega
            exact (fun a b d (ha : 0 < a) (h : a ≤ d - b) => (by omega : a + b ≤ d)) _ _ _ hmin_pos hle_sub⟩
      · refine exists_staircase_enum (A c) (fun v => sc v c) (fun b => by
          have h1 := hSch_cap c b
          have hnev_c : ¬ (13 - w15 c.1) % 2 = 0 := hU_card ▸ hUev
          simp only [evenFree, cumCap, hnev_c, ite_false] at h1
          split_ifs at h1 <;> omega)
          |>.imp fun r ⟨f, hfi, hAf, hfsc⟩ => ⟨f, hfi, hAf, fun j => by
            have hfjA : f j ∈ A c := hAf ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩
            have h1 := hfsc j
            have ⟨_, hdyn⟩ := hsc_le_dyn c (f j) (mem_filter.mp hfjA).2
            rw [if_neg hUev]
            have hav_eq : ((L.filter fun e => e.card = 2 ∧ f j ∈ e).filter fun e => Disjoint e (colorSupp c3 (cAct c))).card =
                avail (f j) c := by dsimp only [avail]; apply congrArg Finset.card; ext e; simp only [mem_filter, and_assoc]
            rw [hav_eq]
            have hle_sub := h1.trans hdyn
            exact (fun a b d (ha : 0 < a) (h : a ≤ d - b) => (by omega : a + b ≤ d)) _ _ _ (Nat.succ_pos j.1) hle_sub⟩)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_empty, hN0_cov⟩ := hprec
  have hN0_last : N0 c_last = ∅ := hN0_empty c_last fun i => (hcAct_ne i).2
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c3 A) e he).symm.mono_left (fun x hx => mem_colorSupp.mpr ⟨A, rfl, hx⟩)
  have hrem_le : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
      d2 v - need v := fun v => by
    have hc := hN0_cov v
    have hpart : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card = d2 v := by
      rw [← card_union_of_disjoint (disjoint_sdiff_inter _ _), sdiff_union_inter]
    omega
  cases hvs : vstar with
  | none =>
    exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last (0 : Fin 13) N0
      hN0_sub hN0_match hN0_disjB hN0_last
      (fun v => by
        have h1 := hrem_le v
        by_cases hvT : v ∈ Tset
        · have hnd := htyp_nd v hvT; rw [hvs, if_neg (by simp)] at hnd
          dsimp only [need] at h1; rw [if_pos hvT, hnd] at h1
          split_ifs at h1 <;> dsimp only [d2] at h1 ⊢ <;> omega
        · have h2 := hH_d2_sl v hvT; split_ifs at h2 <;> dsimp only [d2] at h1 h2 ⊢ <;> omega)
      (fun A hAc v hv _ => by
        have h1 := hrem_le v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        by_cases hvT : v ∈ Tset
        · have hnd := htyp_nd v hvT; rw [hvs] at hnd
          dsimp only [need] at h1; rw [if_pos hvT, hnd, if_neg (by simp), if_pos hsl] at h1
          dsimp only [d2] at h1 ⊢; omega
        · have h2 := hH_d2_sl v hvT; rw [if_pos hsl] at h2; dsimp only [d2] at h1 h2 ⊢; omega)
  | some s =>
    by_cases hsSl : s ∈ Slast
    · exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last s N0
        hN0_sub hN0_match hN0_disjB hN0_last
        (fun v => by
          have h1 := hrem_le v
          by_cases hvT : v ∈ Tset
          · have hnd := htyp_nd v hvT; rw [hvs] at hnd
            dsimp only [need] at h1; rw [if_pos hvT, hnd] at h1
            by_cases hvs' : v = s
            · subst hvs'; rw [if_pos rfl, if_pos hsSl] at h1; dsimp only [d2] at h1 ⊢; omega
            · rw [if_neg (by simp [Ne.symm hvs'])] at h1; split_ifs at h1 <;> dsimp only [d2] at h1 ⊢ <;> omega
          · have h2 := hH_d2_sl v hvT; split_ifs at h2 <;> dsimp only [d2] at h1 h2 ⊢ <;> omega)
        (fun A hAc v hv hvs' => by
          have h1 := hrem_le v
          have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
          by_cases hvT : v ∈ Tset
          · have hnd := htyp_nd v hvT; rw [hvs] at hnd
            dsimp only [need] at h1; rw [if_pos hvT, hnd, if_neg (by simp [Ne.symm hvs']), if_pos hsl] at h1
            dsimp only [d2] at h1 ⊢; omega
          · have h2 := hH_d2_sl v hvT; rw [if_pos hsl] at h2; dsimp only [d2] at h1 h2 ⊢; omega)
    · exact close_of_k_sweep_star L hMcore 7 (by omega) c3 hc3 c_last s
        (fun A hAc hsA => hsSl (mem_colorSupp.mpr ⟨A, hAc, hsA⟩))
        (by
          have heq : (Finset.univ.filter fun v : Fin 13 => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1) = Slast := by
            ext v; simp only [mem_filter, mem_univ, true_and, Slast, mem_colorSupp]; rfl
          rw [heq, hBl_w3]; omega)
        N0 hN0_sub hN0_match hN0_disjB hN0_last
        (by
          have h1 := hrem_le s
          by_cases hsT : s ∈ Tset
          · have hnd := htyp_nd s hsT; rw [hvs] at hnd
            dsimp only [need] at h1; rw [if_pos hsT, hnd, if_pos rfl, if_neg hsSl] at h1
            dsimp only [d2] at h1 ⊢; omega
          · have h2 := hH_d2_sl s hsT; rw [if_neg hsSl] at h2; dsimp only [d2] at h1 h2 ⊢; omega)
        (fun v hvs' => by
          have h1 := hrem_le v
          by_cases hvT : v ∈ Tset
          · have hnd := htyp_nd v hvT; rw [hvs] at hnd
            dsimp only [need] at h1; rw [if_pos hvT, hnd, if_neg (by simp [Ne.symm hvs'])] at h1
            split_ifs at h1 <;> dsimp only [d2] at h1 ⊢ <;> omega
          · have h2 := hH_d2_sl v hvT; split_ifs at h2 <;> dsimp only [d2] at h1 h2 ⊢ <;> omega)
        (fun A hAc v hv => by
          have h1 := hrem_le v
          have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
          have hvs' : v ≠ s := fun heq => hsSl (heq ▸ hsl)
          by_cases hvT : v ∈ Tset
          · have hnd := htyp_nd v hvT; rw [hvs] at hnd
            dsimp only [need] at h1; rw [if_pos hvT, hnd, if_neg (by simp [Ne.symm hvs']), if_pos hsl] at h1
            dsimp only [d2] at h1 ⊢; omega
          · have h2 := hH_d2_sl v hvT; rw [if_pos hsl] at h2; dsimp only [d2] at h1 h2 ⊢; omega)
set_option maxHeartbeats 2400000 in
private lemma close_k7_max4_of_cert (L : Finset Block13)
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
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hwsq : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A, c3 A = c₁ →
      (colorSupp c3 c₁).card ≤ (colorSupp c3 c₂).card + A.1.card - 1 →
      ∃ B, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty)
    (c0 c_last : Fin 7) (hc0l : c0 ≠ c_last)
    (cAct : Fin 5 → Fin 7) (hcAct_inj : Function.Injective cAct)
    (hcAct_ne : ∀ i, cAct i ≠ c0 ∧ cAct i ≠ c_last)
    (w0 : ℕ) (hw0 : (colorSupp c3 c0).card = w0) (hw0_1213 : w0 = 12 ∨ w0 = 13)
    (hsz0 : (Finset.univ.filter fun X => c3 X = c0).card = 4)
    (w15 sz15 : ℕ → ℕ)
    (hw15 : ∀ i : Fin 5, (colorSupp c3 (cAct i)).card = w15 i.1)
    (hsz15 : ∀ i : Fin 5, (Finset.univ.filter fun X => c3 X = cAct i).card = sz15 i.1)
    (has4 non4 : ℕ → Bool)
    (hhas4_iff : ∀ i : Fin 5, has4 i.1 = true ↔ 0 < w15 i.1 - 3 * sz15 i.1)
    (hnon4_iff : ∀ i : Fin 5, non4 i.1 = true ↔ w15 i.1 - 3 * sz15 i.1 < sz15 i.1)
    (hBl_sz1 : (Finset.univ.filter fun X => c3 X = c_last).card = 1)
    (hBl_w3 : (colorSupp c3 c_last).card = 3)
    (outCap : ℕ) (houtCap : (Finset.univ \ (b₁ ∪ b₂)).card ≤ outCap)
    (minOutD3 : ℕ) (hminOutD3 : minOutD3 = k3Of 4 w0 + k3Of 1 3 + sumN 5 fun c => k3Of (sz15 c) (w15 c))
    (Dm : ℕ → ℕ)
    (allowM pairGM : ℕ → ℕ → ℕ → ℕ → Bool)
    (Xtbl Mtbl : ℕ → ℕ → ℕ → ℕ → ℕ)
    (certs : ℕ → ℕ → ℕ → Max4CapCert)
    (hRows : k7Max4RowsOk w0 w15 sz15 has4 non4 Dm allowM pairGM Xtbl Mtbl = true)
    (hCaps : k7Max4FarkasCapsOk (L.filter fun b => 3 ≤ b.card).card w0 outCap minOutD3 w15 sz15 Dm Mtbl certs = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let S0 := colorSupp c3 c0
  let Slast := colorSupp c3 c_last
  let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
  let d2 (v : Fin 13) := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let Tset : Block13 := Finset.univ.filter fun v => if v ∈ Slast then 6 ≤ d2 v else 7 ≤ d2 v
  by_cases hT0 : Tset.card = 0
  · have hTempty : Tset = ∅ := card_eq_zero.mp hT0
    exact close_of_k_sweep_singleton L hMcore 7 (by omega) c3 hc3 c_last (0 : Fin 13) (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) rfl
      (fun v => by
        have hvnot : v ∉ Tset := hTempty ▸ notMem_empty v
        simp only [Tset, mem_filter, mem_univ, true_and] at hvnot
        have he : (Finset.univ.biUnion fun _ : Fin 7 => (∅ : Finset Block13)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro e he; obtain ⟨_, _, h⟩ := mem_biUnion.mp he; exact notMem_empty _ h
        rw [he, sdiff_empty]
        split_ifs at hvnot <;> dsimp only [d2] at hvnot <;> omega)
      (fun A hAc v hv _ => by
        have hvnot : v ∉ Tset := hTempty ▸ notMem_empty v
        have hsl : v ∈ Slast := mem_colorSupp.mpr ⟨A, hAc, hv⟩
        simp only [Tset, mem_filter, mem_univ, true_and, if_pos hsl] at hvnot
        have he : (Finset.univ.biUnion fun _ : Fin 7 => (∅ : Finset Block13)) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro e he; obtain ⟨_, _, h⟩ := mem_biUnion.mp he; exact notMem_empty _ h
        rw [he, sdiff_empty]; dsimp only [d2] at hvnot; omega)
  have hTpos : 0 < Tset.card := by omega
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hd2_12 : ∀ v : Fin 13, d2 v + 2 * d3 v + d4 v = 12 := fun v =>
    d2_add_2d3_add_d4_eq12 L hsize hlin hcov hb4 v
  have hd4_le_d3 : ∀ v : Fin 13, d4 v ≤ d3 v := fun v =>
    card_le_card fun b hb => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, by
      have := (mem_filter.mp (mem_filter.mp hb).1).2; omega⟩, (mem_filter.mp hb).2⟩
  have hd4_le2 : ∀ v : Fin 13, d4 v ≤ 2 := fun v => by
    have hsub : (L.filter fun b => b.card = 4).filter (fun b => v ∈ b) ⊆ {b₁, b₂} := fun b hb => by
      have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
      have h4 := (mem_filter.mp (mem_filter.mp hb).1).2
      by_cases h1 : b = b₁; exact mem_insert.mpr (Or.inl h1)
      by_cases h2 : b = b₂; exact mem_insert_of_mem (mem_singleton.mpr h2)
      have := hb3 b hbL h1 h2; omega
    exact (card_le_card hsub).trans (card_pair hb12).le
  obtain ⟨Bl, hBl_eq⟩ := card_eq_one.mp hBl_sz1
  have hBl_c : c3 Bl = c_last := (mem_filter.mp (show Bl ∈ Finset.univ.filter (fun X => c3 X = c_last) by rw [hBl_eq]; simp)).2
  have hSlast_eq : Slast = Bl.1 := by
    ext v; simp only [Slast, mem_colorSupp]
    constructor
    · rintro ⟨A, hAc, hvA⟩
      have hAm : A ∈ Finset.univ.filter (fun X => c3 X = c_last) := mem_filter.mpr ⟨mem_univ _, hAc⟩
      rw [hBl_eq, mem_singleton] at hAm; exact hAm ▸ hvA
    · intro hv; exact ⟨Bl, hBl_c, hv⟩
  have hBl_3 : Bl.1.card = 3 := hSlast_eq ▸ hBl_w3
  have hd4_lt_d3_of_sl : ∀ v ∈ Slast, d4 v < d3 v := fun v hv => by
    have hBl_in : Bl.1 ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hv⟩
    have hBl_not4 : Bl.1 ∉ (L.filter fun b => b.card = 4).filter fun b => v ∈ b := fun h => by
      have := (mem_filter.mp (mem_filter.mp h).1).2; omega
    have hsub : (L.filter fun b => b.card = 4).filter (fun b => v ∈ b) ⊆ (L3.filter fun b => v ∈ b).erase Bl.1 := fun b hb =>
      mem_erase.mpr ⟨fun heq => hBl_not4 (heq ▸ hb), mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, by
        have := (mem_filter.mp (mem_filter.mp hb).1).2; omega⟩, (mem_filter.mp hb).2⟩⟩
    have hc := card_le_card hsub; rw [card_erase_of_mem hBl_in] at hc
    have hpos : 0 < d3 v := card_pos.mpr ⟨Bl.1, hBl_in⟩
    dsimp only [d3, d4, L3] at hc hpos ⊢; omega
  have hd3_s0 : ∀ v ∈ S0, 1 ≤ d3 v := fun v hv => by
    obtain ⟨A, _, hvA⟩ := mem_colorSupp.mp hv; exact card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
  have hd3_s0_sl : ∀ v ∈ S0, v ∈ Slast → 2 ≤ d3 v := fun v hv0 hvsl => by
    obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hv0
    have hne : A.1 ≠ Bl.1 := fun h => hc0l (hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBl_c))
    have hsub : ({A.1, Bl.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hvsl⟩))
    exact (card_pair hne).symm ▸ card_le_card hsub
  have hc0_w12_no4 : w0 = 12 → ∀ A : ↑L3, c3 A = c0 → A.1.card = 3 := fun hw12 A hAc => by
    have hsum0 := colorSupp_card_eq_sum c3 hc3 c0
    let cls0 := Finset.univ.filter fun X : ↑L3 => c3 X = c0
    have hBin : A ∈ cls0 := mem_filter.mpr ⟨mem_univ _, hAc⟩
    have hsum_eq : 12 = ∑ X ∈ cls0, X.1.card := by
      rw [← hw12, ← hw0, hsum0]; refine sum_congr ?_ (fun _ _ => rfl); ext X; simp [cls0]
    have hrest : 3 * (cls0.erase A).card ≤ ∑ X ∈ cls0.erase A, X.1.card := by
      calc 3 * (cls0.erase A).card = ∑ _X ∈ cls0.erase A, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ X ∈ cls0.erase A, X.1.card := sum_le_sum fun X _ => (mem_filter.mp X.2).2
    rw [card_erase_of_mem hBin, hsz0] at hrest
    have hadd := add_sum_erase cls0 (fun X : ↑L3 => X.1.card) hBin
    have h3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2; omega
  have hw0_12_d4_d3 : w0 = 12 → ∀ v ∈ S0, d4 v = 1 → (2 ≤ d3 v ∧ (v ∈ Slast → 3 ≤ d3 v)) := fun hw12 v hv0 hd4_1 => by
    obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hv0
    have hA3 := hc0_w12_no4 hw12 A hAc
    obtain ⟨B4, hB4⟩ := card_pos.mp (by omega : 0 < d4 v)
    have hB4L := (mem_filter.mp (mem_filter.mp hB4).1).1
    have hB4c : B4.card = 4 := (mem_filter.mp (mem_filter.mp hB4).1).2
    have hvB4 := (mem_filter.mp hB4).2
    have hB4L3 : B4 ∈ L3 := mem_filter.mpr ⟨hB4L, by omega⟩
    have hAB4 : A.1 ≠ B4 := fun h => by rw [h] at hA3; omega
    refine ⟨?_, fun hvsl => ?_⟩
    · have hsub : ({A.1, B4} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨A.2, hvA⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hB4L3, hvB4⟩))
      exact (card_pair hAB4).symm ▸ card_le_card hsub
    · have hABl : A.1 ≠ Bl.1 := fun h => hc0l (hAc.symm.trans ((congrArg c3 (Subtype.ext h)).trans hBl_c))
      have hB4Bl : B4 ≠ Bl.1 := fun h => by rw [h] at hB4c; omega
      have hsub : ({A.1, B4, Bl.1} : Finset Block13) ⊆ L3.filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨A.2, hvA⟩)
          (insert_subset (mem_filter.mpr ⟨hB4L3, hvB4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bl.2, hSlast_eq ▸ hvsl⟩)))
      have hc : ({A.1, B4, Bl.1} : Finset Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [hAB4, hABl]), card_pair hB4Bl]
      exact hc ▸ card_le_card hsub
  have hw0_13_all_S0 : w0 = 13 → ∀ v : Fin 13, v ∈ S0 := fun hw13 v => by
    have h := eq_of_subset_of_card_le (subset_univ S0) (by rw [hw0, hw13, card_univ, Fintype.card_fin])
    exact h ▸ mem_univ v
  have hw0_12_uniq_q : w0 = 12 → ∀ u v : Fin 13, u ∉ S0 → v ∉ S0 → u = v := fun hw12 u v hu hv => by
    have hc : (Finset.univ \ S0).card = 1 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw0, hw12]
    obtain ⟨q, hq⟩ := card_eq_one.mp hc
    have h1 : u ∈ Finset.univ \ S0 := mem_sdiff.mpr ⟨mem_univ _, hu⟩
    have h2 : v ∈ Finset.univ \ S0 := mem_sdiff.mpr ⟨mem_univ _, hv⟩
    rw [hq, mem_singleton] at h1 h2; exact h1.trans h2.symm
  let p0 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 12
  let p1 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 10 ∧ v ∈ Slast
  let p2 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 10 ∧ v ∉ Slast
  let p3 := ∃ v : Fin 13, v ∈ S0 ∧ d2 v = 10
  let p4 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 9
  let p5 := ∃ v : Fin 13, v ∈ S0 ∧ d2 v = 9
  let p9 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 8 ∧ v ∈ Slast
  let p10 := ∃ v : Fin 13, v ∉ S0 ∧ d2 v = 8 ∧ v ∉ Slast
  let p6 := ∃ v : Fin 13, v ∈ S0 ∧ d2 v = 8 ∧ v ∈ Slast
  let p7 := ∃ v : Fin 13, v ∈ S0 ∧ d2 v = 8 ∧ v ∉ Slast
  let mv : ℕ × Option (Fin 13) :=
    if h : p0 then (0, some h.choose)
    else if h : p1 then (1, some h.choose)
    else if h : p2 then (2, some h.choose)
    else if h : p3 then (3, some h.choose)
    else if h : p4 then (4, some h.choose)
    else if h : p5 then (5, some h.choose)
    else if h : p9 then (9, some h.choose)
    else if h : p10 then (10, some h.choose)
    else if h : p6 then (6, some h.choose)
    else if h : p7 then (7, some h.choose)
    else (8, none)
  let m : ℕ := mv.1
  let vstar : Option (Fin 13) := mv.2
  let typ (v : Fin 13) : ℕ :=
    if v ∉ S0 then
      if d2 v = 12 then 0
      else if d2 v = 10 then (if v ∈ Slast then 1 else 2)
      else if d2 v = 9 then (if vstar = some v then 3 else 4)
      else if d2 v = 8 then
        if v ∈ Slast then (if vstar = some v then 16 else 17)
        else (if vstar = some v then 18 else 19)
      else if d2 v = 7 then (if v ∈ Slast then 20 else 21)
      else 22
    else
      if d2 v = 10 then (if vstar = some v then 6 else 5)
      else if d2 v = 9 then (if vstar = some v then 8 else 7)
      else if d2 v = 8 then
        if v ∈ Slast then (if vstar = some v then 13 else 12)
        else (if vstar = some v then 10 else 9)
      else if d2 v = 7 then (if v ∈ Slast then 14 else 11)
      else 15
  have hT_d2_cases : ∀ v ∈ Tset, d2 v ∈ ({6, 7, 8, 9, 10, 12} : Finset ℕ) ∧
      (d2 v = 12 → d3 v = 0 ∧ d4 v = 0 ∧ v ∉ S0 ∧ v ∉ Slast) ∧
      (d2 v = 10 → d3 v = 1 ∧ d4 v = 0 ∧ ¬ (v ∈ S0 ∧ v ∈ Slast)) ∧
      (d2 v = 9 → d3 v = 1 ∧ d4 v = 1 ∧ v ∉ Slast ∧ (v ∈ S0 → w0 = 13)) ∧
      (d2 v = 8 → d3 v = 2 ∧ d4 v = 0) ∧
      (d2 v = 7 → d3 v = 2 ∧ d4 v = 1 ∧ (v ∈ S0 ∧ v ∈ Slast → w0 = 13)) ∧
      (d2 v = 6 → d3 v = 3 ∧ d4 v = 0 ∧ v ∈ Slast) := fun v hv => by
    have hT := (mem_filter.mp hv).2
    have h12 := hd2_12 v; have h43 := hd4_le_d3 v; have h42 := hd4_le2 v
    have hd2_ge6 : 6 ≤ d2 v := by split_ifs at hT <;> omega
    have hd2_ne11 : d2 v ≠ 11 := by omega
    have hd2_le12 : d2 v ≤ 12 := by omega
    refine ⟨by simp; omega, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h30 : d3 v = 0 := by omega
      have h40 : d4 v = 0 := by omega
      refine ⟨h30, h40, fun hs0 => by have := hd3_s0 v hs0; omega, fun hsl => by have := hd4_lt_d3_of_sl v hsl; omega⟩
    · have h31 : d3 v = 1 := by omega
      have h40 : d4 v = 0 := by omega
      exact ⟨h31, h40, fun ⟨hs0, hsl⟩ => by have := hd3_s0_sl v hs0 hsl; omega⟩
    · have h31 : d3 v = 1 := by omega
      have h41 : d4 v = 1 := by omega
      have hnsl : v ∉ Slast := fun hsl => by have := hd4_lt_d3_of_sl v hsl; omega
      refine ⟨h31, h41, hnsl, fun hs0 => ?_⟩
      rcases hw0_1213 with h12' | h13; · have := (hw0_12_d4_d3 h12' v hs0 h41).1; omega
      · exact h13
    · have h32 : d3 v = 2 := by omega
      have h40 : d4 v = 0 := by omega
      exact ⟨h32, h40⟩
    · have h32 : d3 v = 2 := by omega
      have h41 : d4 v = 1 := by omega
      refine ⟨h32, h41, fun ⟨hs0, hsl⟩ => ?_⟩
      rcases hw0_1213 with h12' | h13; · have := (hw0_12_d4_d3 h12' v hs0 h41).2 hsl; omega
      · exact h13
    · have hsl : v ∈ Slast := by by_contra hnsl; rw [if_neg hnsl] at hT; omega
      have hlt := hd4_lt_d3_of_sl v hsl
      have h33 : d3 v = 3 := by omega
      have h40 : d4 v = 0 := by omega
      exact ⟨h33, h40, hsl⟩
  have htyp_props : ∀ v ∈ Tset, typ v < 23 ∧ d2 v = t4D2 (typ v) ∧ d3 v = t4D3 (typ v) ∧
      d4 v = t4D4 (typ v) ∧ (v ∈ Slast ↔ t4Sl (typ v) = 1) ∧ (v ∈ S0 ↔ t4In0 (typ v) = 1) ∧
      t4Nd (typ v) = d2 v - (if vstar = some v then (if v ∈ Slast then 6 else 7) else (if v ∈ Slast then 5 else 6)) := by
    intro v hv
    obtain ⟨hmem, h12, h10, h9, h8, h7, h6⟩ := hT_d2_cases v hv
    have hq_12_vs : v ∉ S0 → d2 v = 12 → vstar = some v := fun hns0 hd => by
      have hp0 : p0 := ⟨v, hns0, hd⟩
      dsimp only [vstar, mv]; rw [dif_pos hp0]
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hns0
      exact congrArg some (hw0_12_uniq_q hw12 hp0.choose v hp0.choose_spec.1 hns0)
    have hq_10_vs : v ∉ S0 → d2 v = 10 → vstar = some v := fun hns0 hd => by
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hns0
      have hnp0 : ¬ p0 := fun ⟨u, hu0, hud⟩ => by have := hw0_12_uniq_q hw12 u v hu0 hns0; subst this; omega
      dsimp only [vstar, mv]; rw [dif_neg hnp0]
      by_cases hsl : v ∈ Slast
      · have hp1 : p1 := ⟨v, hns0, hd, hsl⟩; rw [dif_pos hp1]
        exact congrArg some (hw0_12_uniq_q hw12 hp1.choose v hp1.choose_spec.1 hns0)
      · have hnp1 : ¬ p1 := fun ⟨u, hu0, _, husl⟩ => by have := hw0_12_uniq_q hw12 u v hu0 hns0; subst this; exact hsl husl
        have hp2 : p2 := ⟨v, hns0, hd, hsl⟩; rw [dif_neg hnp1, dif_pos hp2]
        exact congrArg some (hw0_12_uniq_q hw12 hp2.choose v hp2.choose_spec.1 hns0)
    have hvs_d2_ge8 : ∀ s, vstar = some s → 8 ≤ d2 s := fun s hs => by
      dsimp only [vstar, mv] at hs
      by_cases h0 : p0; · rw [dif_pos h0] at hs; have := Option.some.inj hs ▸ h0.choose_spec.2; omega
      rw [dif_neg h0] at hs; by_cases h1 : p1; · rw [dif_pos h1] at hs; have := Option.some.inj hs ▸ h1.choose_spec.2.1; omega
      rw [dif_neg h1] at hs; by_cases h2 : p2; · rw [dif_pos h2] at hs; have := Option.some.inj hs ▸ h2.choose_spec.2.1; omega
      rw [dif_neg h2] at hs; by_cases h3 : p3; · rw [dif_pos h3] at hs; have := Option.some.inj hs ▸ h3.choose_spec.2; omega
      rw [dif_neg h3] at hs; by_cases h4 : p4; · rw [dif_pos h4] at hs; have := Option.some.inj hs ▸ h4.choose_spec.2; omega
      rw [dif_neg h4] at hs; by_cases h5 : p5; · rw [dif_pos h5] at hs; have := Option.some.inj hs ▸ h5.choose_spec.2; omega
      rw [dif_neg h5] at hs; by_cases h9' : p9; · rw [dif_pos h9'] at hs; have := Option.some.inj hs ▸ h9'.choose_spec.2.1; omega
      rw [dif_neg h9'] at hs; by_cases h10' : p10; · rw [dif_pos h10'] at hs; have := Option.some.inj hs ▸ h10'.choose_spec.2.1; omega
      rw [dif_neg h10'] at hs; by_cases h6' : p6; · rw [dif_pos h6'] at hs; have := Option.some.inj hs ▸ h6'.choose_spec.2.1; omega
      rw [dif_neg h6'] at hs; by_cases h7' : p7; · rw [dif_pos h7'] at hs; have := Option.some.inj hs ▸ h7'.choose_spec.2.1; omega
      rw [dif_neg h7'] at hs; cases hs
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with hd | hd | hd | hd | hd | hd
    ·
      obtain ⟨h3, h4, hsl⟩ := h6 hd
      have hne_vs : vstar ≠ some v := fun h => by have := hvs_d2_ge8 v h; omega
      dsimp only [typ]; by_cases hs0 : v ∈ S0
      · rw [if_neg (not_not.mpr hs0), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hne_vs, if_pos hsl, hd]; rfl⟩
      · rw [if_pos hs0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hne_vs, if_pos hsl, hd]; rfl⟩
    ·
      obtain ⟨h3, h4, _⟩ := h7 hd
      have hne_vs : vstar ≠ some v := fun h => by have := hvs_d2_ge8 v h; omega
      dsimp only [typ]; by_cases hs0 : v ∈ S0
      · rw [if_neg (not_not.mpr hs0), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hd]
        by_cases hsl : v ∈ Slast
        · rw [if_pos hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hne_vs, if_pos hsl, hd]; rfl⟩
        · rw [if_neg hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hne_vs, if_neg hsl, hd]; rfl⟩
      · rw [if_pos hs0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hd]
        by_cases hsl : v ∈ Slast
        · rw [if_pos hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hne_vs, if_pos hsl, hd]; rfl⟩
        · rw [if_neg hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hne_vs, if_neg hsl, hd]; rfl⟩
    ·
      obtain ⟨h3, h4⟩ := h8 hd
      dsimp only [typ]; by_cases hs0 : v ∈ S0
      · rw [if_neg (not_not.mpr hs0), if_neg (by omega), if_neg (by omega), if_pos hd]
        by_cases hsl : v ∈ Slast <;> by_cases hvs : vstar = some v
        · rw [if_pos hsl, if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_pos hvs, if_pos hsl, hd]; rfl⟩
        · rw [if_pos hsl, if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hvs, if_pos hsl, hd]; rfl⟩
        · rw [if_neg hsl, if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_pos hvs, if_neg hsl, hd]; rfl⟩
        · rw [if_neg hsl, if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hvs, if_neg hsl, hd]; rfl⟩
      · rw [if_pos hs0, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hd]
        by_cases hsl : v ∈ Slast <;> by_cases hvs : vstar = some v
        · rw [if_pos hsl, if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_pos hvs, if_pos hsl, hd]; rfl⟩
        · rw [if_pos hsl, if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hvs, if_pos hsl, hd]; rfl⟩
        · rw [if_neg hsl, if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_pos hvs, if_neg hsl, hd]; rfl⟩
        · rw [if_neg hsl, if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hvs, if_neg hsl, hd]; rfl⟩
    ·
      obtain ⟨h3, h4, hnsl, _⟩ := h9 hd
      dsimp only [typ]; by_cases hs0 : v ∈ S0
      · rw [if_neg (not_not.mpr hs0), if_neg (by omega), if_pos hd]
        by_cases hvs : vstar = some v
        · rw [if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_pos hvs, if_neg hnsl, hd]; rfl⟩
        · rw [if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hvs, if_neg hnsl, hd]; rfl⟩
      · rw [if_pos hs0, if_neg (by omega), if_neg (by omega), if_pos hd]
        by_cases hvs : vstar = some v
        · rw [if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_pos hvs, if_neg hnsl, hd]; rfl⟩
        · rw [if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_neg hvs, if_neg hnsl, hd]; rfl⟩
    ·
      obtain ⟨h3, h4, hnot_both⟩ := h10 hd
      dsimp only [typ]; by_cases hs0 : v ∈ S0
      · have hnsl : v ∉ Slast := fun h => hnot_both ⟨hs0, h⟩
        rw [if_neg (not_not.mpr hs0), if_pos hd]
        by_cases hvs : vstar = some v
        · rw [if_pos hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_pos hvs, if_neg hnsl, hd]; rfl⟩
        · rw [if_neg hvs]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun _ => rfl, fun _ => hs0⟩, by rw [if_neg hvs, if_neg hnsl, hd]; rfl⟩
      · have hvs := hq_10_vs hs0 hd
        rw [if_pos hs0, if_neg (by omega), if_pos hd]
        by_cases hsl : v ∈ Slast
        · rw [if_pos hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun _ => rfl, fun _ => hsl⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_pos hvs, if_pos hsl, hd]; rfl⟩
        · rw [if_neg hsl]
          refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hsl, fun h => by cases h⟩, ⟨fun h => absurd h hs0, fun h => by cases h⟩, by rw [if_pos hvs, if_neg hsl, hd]; rfl⟩
    ·
      obtain ⟨h3, h4, hns0, hnsl⟩ := h12 hd
      have hvs := hq_12_vs hns0 hd
      dsimp only [typ]; rw [if_pos hns0, if_pos hd]
      refine ⟨by omega, hd, h3, h4, ⟨fun h => absurd h hnsl, fun h => by cases h⟩, ⟨fun h => absurd h hns0, fun h => by cases h⟩, by rw [if_pos hvs, if_neg hnsl, hd]; rfl⟩
  have hm_lt11 : m < 11 := by
    dsimp only [m, mv]
    by_cases h0 : p0; · rw [dif_pos h0]; dsimp only; decide
    rw [dif_neg h0]; by_cases h1 : p1; · rw [dif_pos h1]; dsimp only; decide
    rw [dif_neg h1]; by_cases h2 : p2; · rw [dif_pos h2]; dsimp only; decide
    rw [dif_neg h2]; by_cases h3 : p3; · rw [dif_pos h3]; dsimp only; decide
    rw [dif_neg h3]; by_cases h4 : p4; · rw [dif_pos h4]; dsimp only; decide
    rw [dif_neg h4]; by_cases h5 : p5; · rw [dif_pos h5]; dsimp only; decide
    rw [dif_neg h5]; by_cases h9' : p9; · rw [dif_pos h9']; dsimp only; decide
    rw [dif_neg h9']; by_cases h10' : p10; · rw [dif_pos h10']; dsimp only; decide
    rw [dif_neg h10']; by_cases h6' : p6; · rw [dif_pos h6']; dsimp only; decide
    rw [dif_neg h6']; by_cases h7' : p7; · rw [dif_pos h7']; dsimp only; decide
    rw [dif_neg h7']; dsimp only; decide
  have hm_not_skip13 : ¬ (Nat.beq w0 13 && (Nat.beq m 0 || Nat.beq m 1 || Nat.beq m 2 || Nat.beq m 4 || Nat.beq m 9 || Nat.beq m 10)) = true := by
    intro h; rw [Bool.and_eq_true] at h
    have hw13 : w0 = 13 := Nat.eq_of_beq_eq_true h.1
    have hall := hw0_13_all_S0 hw13
    have hnp0 : ¬ p0 := fun ⟨v, hv, _⟩ => hv (hall v)
    have hnp1 : ¬ p1 := fun ⟨v, hv, _⟩ => hv (hall v)
    have hnp2 : ¬ p2 := fun ⟨v, hv, _⟩ => hv (hall v)
    have hnp4 : ¬ p4 := fun ⟨v, hv, _⟩ => hv (hall v)
    have hnp9 : ¬ p9 := fun ⟨v, hv, _⟩ => hv (hall v)
    have hnp10 : ¬ p10 := fun ⟨v, hv, _⟩ => hv (hall v)
    dsimp only [m, mv] at h
    rw [dif_neg hnp0, dif_neg hnp1, dif_neg hnp2] at h
    by_cases h3 : p3; · rw [dif_pos h3] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h3, dif_neg hnp4] at h
    by_cases h5 : p5; · rw [dif_pos h5] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h5, dif_neg hnp9, dif_neg hnp10] at h
    by_cases h6' : p6; · rw [dif_pos h6'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h6'] at h
    by_cases h7' : p7; · rw [dif_pos h7'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h7'] at h; dsimp only at h; exact absurd h.2 (by decide)
  have hm_not_skip12 : ¬ (Nat.beq w0 12 && Nat.beq m 5) = true := by
    intro h; rw [Bool.and_eq_true] at h
    have hw12 : w0 = 12 := Nat.eq_of_beq_eq_true h.1
    have hnp5 : ¬ p5 := fun ⟨v, hv0, hd9⟩ => by
      have hvT : v ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have := (hT_d2_cases v hvT).2.2.2.1 hd9 |>.2.2.2 hv0; omega
    dsimp only [m, mv] at h
    by_cases h0 : p0; · rw [dif_pos h0] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h0] at h; by_cases h1 : p1; · rw [dif_pos h1] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h1] at h; by_cases h2 : p2; · rw [dif_pos h2] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h2] at h; by_cases h3 : p3; · rw [dif_pos h3] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h3] at h; by_cases h4 : p4; · rw [dif_pos h4] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h4, dif_neg hnp5] at h
    by_cases h9' : p9; · rw [dif_pos h9'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h9'] at h; by_cases h10' : p10; · rw [dif_pos h10'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h10'] at h; by_cases h6' : p6; · rw [dif_pos h6'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h6'] at h; by_cases h7' : p7; · rw [dif_pos h7'] at h; dsimp only at h; exact absurd h.2 (by decide)
    rw [dif_neg h7'] at h; dsimp only at h; exact absurd h.2 (by decide)
  have hRows_m := (allN_true_iff 11 _).mp hRows m hm_lt11
  rw [if_neg hm_not_skip13, if_neg hm_not_skip12] at hRows_m
  simp only [Bool.and_eq_true] at hRows_m
  have hDpos : 0 < Dm m := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hRows_m.1)
  have hRowOk : ∀ t < 23, k7Max4ModeActiveT w0 m t = true → ∀ mask < 32, validF4 w0 has4 non4 t mask = true →
      (∀ c < 5, Xtbl m t mask c ≤ Dm m ∧ (allowM m t mask c = true ∨ Xtbl m t mask c = 0) ∧
        (allowM m t mask c = true → bitIn5 mask c = false) ∧
        (pairGM m t mask c = true → allowM m t mask c = true) ∧
        (allowM m t mask c = true →
          0 < sc4Of w0 w15 sz15 has4 (allowM m t mask) (pairGM m t mask) t mask c ∧
          ∀ b < 13, sc4Of w0 w15 sz15 has4 (allowM m t mask) (pairGM m t mask) t mask c ≤ b →
            Xtbl m t mask c ≤ Mtbl m t c b)) ∧
      (sumN 5 fun c => if pairGM m t mask c then Xtbl m t mask c else 0) ≤ Dm m ∧
      Dm m * t4Nd t ≤ sumN 5 (Xtbl m t mask) := by
    intro t ht hact mask hmask hvf
    have ht' := (allN_true_iff 23 _).mp hRows_m.2 t ht
    rw [if_neg (by simp [hact])] at ht'
    have hm' := (allN_true_iff 32 _).mp ht' mask hmask
    rw [if_neg (by simp [hvf])] at hm'
    simp only [Bool.and_eq_true] at hm'
    refine ⟨fun c hc => ?_, Nat.le_of_ble_eq_true hm'.1.2, Nat.le_of_ble_eq_true hm'.2⟩
    have hc' := (allN_true_iff 5 _).mp hm'.1.1 c hc
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hc'
    refine ⟨Nat.le_of_ble_eq_true hc'.1.1.1.1,
      hc'.1.1.1.2.imp id (fun h => Nat.eq_of_beq_eq_true h),
      fun hal => by rcases hc'.1.1.2 with h1 | h2; simp [hal] at h1; simpa using h2,
      fun hpg => by rcases hc'.1.2 with h1 | h2; simp [hpg] at h1; exact h2,
      fun hal => ?_⟩
    rcases hc'.2 with h1 | h2; · simp [hal] at h1
    · refine ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h2.1), fun b hb hsb => ?_⟩
      have hb' := (allN_true_iff 13 _).mp h2.2 b hb
      rw [if_pos (Nat.ble_eq_true_of_le hsb)] at hb'
      exact Nat.le_of_ble_eq_true hb'
  have hCerts_m : ∀ c < 5, ∀ b < 13 - w15 c, 0 < b → ¬ ((13 - w15 c) % 2 = 0 ∧ b = 13 - w15 c - 1) →
      max4CapCertOk L3.card (fun t => Mtbl m t c b) (13 - w15 c) (outCap - k3Of (sz15 c) (w15 c)) (Dm m * b)
        (max4BaseRows L3.card w0 outCap minOutD3 w15 m)
        (max4BaseRows L3.card w0 outCap minOutD3 w15 m).length (certs m c b) = true := by
    have hm' := (allN_true_iff 11 _).mp hCaps m hm_lt11
    rw [if_neg hm_not_skip13, if_neg hm_not_skip12] at hm'
    intro c hc b hb hbpos hne_ev
    have hc' := (allN_true_iff 5 _).mp hm' c hc
    have hb' := (allN_true_iff (13 - w15 c) _).mp hc' b hb
    rw [if_neg (by rw [Nat.beq_eq]; omega)] at hb'
    rw [if_neg (by intro h; rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h; exact hne_ev h)] at hb'
    exact hb'
  let vs_t : Option ℕ := m4VsT m
  have hvs_spec : (vstar = none ↔ vs_t = none) ∧
      ∀ s, vstar = some s → s ∈ Tset ∧ vs_t = some (typ s) ∧
        ∀ v ∈ Tset, typ v = typ s → v = s := by
    dsimp only [vs_t, m, vstar, mv]
    by_cases h0 : p0
    · rw [dif_pos h0]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h0.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h0.choose = 0 := by dsimp only [typ]; rw [if_pos h0.choose_spec.1, if_pos h0.choose_spec.2]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by
        have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h0.choose hv0 h0.choose_spec.1
    rw [dif_neg h0]; by_cases h1 : p1
    · rw [dif_pos h1]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h1.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h1.choose = 1 := by
        dsimp only [typ]; rw [if_pos h1.choose_spec.1, if_neg (by omega), if_pos h1.choose_spec.2.1, if_pos h1.choose_spec.2.2]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h1.choose hv0 h1.choose_spec.1
    rw [dif_neg h1]; by_cases h2 : p2
    · rw [dif_pos h2]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h2.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h2.choose = 2 := by
        dsimp only [typ]; rw [if_pos h2.choose_spec.1, if_neg (by omega), if_pos h2.choose_spec.2.1, if_neg h2.choose_spec.2.2]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h2.choose hv0 h2.choose_spec.1
    rw [dif_neg h2]; by_cases h3 : p3
    · rw [dif_pos h3]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h3.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h3.choose = 6 := by
        have hvs_eq : vstar = some h3.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
        dsimp only [typ]; rw [hvs_eq]
        rw [if_neg (not_not.mpr h3.choose_spec.1), if_pos h3.choose_spec.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt; have hvs_eq : vstar = some h3.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
      dsimp only [typ] at hvt; rw [hvs_eq] at hvt
      by_contra hne
      have hvne : some h3.choose ≠ some v := fun h => hne (Option.some.inj h).symm
      split_ifs at hvt <;> omega
    rw [dif_neg h3]; by_cases h4 : p4
    · rw [dif_pos h4]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h4.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h4.choose = 3 := by
        have hvs_eq : vstar = some h4.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
        dsimp only [typ]; rw [hvs_eq]
        rw [if_pos h4.choose_spec.1, if_neg (by omega), if_neg (by omega), if_pos h4.choose_spec.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h4.choose hv0 h4.choose_spec.1
    rw [dif_neg h4]; by_cases h5 : p5
    · rw [dif_pos h5]; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h5.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h5.choose = 8 := by
        have hvs_eq : vstar = some h5.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
        dsimp only [typ]; rw [hvs_eq]
        rw [if_neg (not_not.mpr h5.choose_spec.1), if_neg (by omega), if_pos h5.choose_spec.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt; have hvs_eq : vstar = some h5.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
      dsimp only [typ] at hvt; rw [hvs_eq] at hvt
      by_contra hne
      have hvne : some h5.choose ≠ some v := fun h => hne (Option.some.inj h).symm
      split_ifs at hvt <;> omega
    rw [dif_neg h5]; by_cases h9' : p9
    · rw [dif_pos h9']; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h9'.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h9'.choose = 16 := by
        have hvs_eq : vstar = some h9'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h9']
        dsimp only [typ]; rw [hvs_eq]
        rw [if_pos h9'.choose_spec.1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h9'.choose_spec.2.1,
            if_pos h9'.choose_spec.2.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h9'.choose hv0 h9'.choose_spec.1
    rw [dif_neg h9']; by_cases h10' : p10
    · rw [dif_pos h10']; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h10'.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h10'.choose = 18 := by
        have hvs_eq : vstar = some h10'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_pos h10']
        dsimp only [typ]; rw [hvs_eq]
        rw [if_pos h10'.choose_spec.1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h10'.choose_spec.2.1,
            if_neg h10'.choose_spec.2.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt
      have hv0 : v ∉ S0 := by have := (htyp_props v hv).2.2.2.2.2.1; rw [hvt] at this; simp [t4In0] at this; exact this
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h v) hv0
      exact hw0_12_uniq_q hw12 v h10'.choose hv0 h10'.choose_spec.1
    rw [dif_neg h10']; by_cases h6' : p6
    · rw [dif_pos h6']; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h6'.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h6'.choose = 13 := by
        have hvs_eq : vstar = some h6'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_pos h6']
        dsimp only [typ]; rw [hvs_eq]
        rw [if_neg (not_not.mpr h6'.choose_spec.1), if_neg (by omega), if_neg (by omega), if_pos h6'.choose_spec.2.1,
            if_pos h6'.choose_spec.2.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt; have hvs_eq : vstar = some h6'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_pos h6']
      dsimp only [typ] at hvt; rw [hvs_eq] at hvt
      by_contra hne
      have hvne : some h6'.choose ≠ some v := fun h => hne (Option.some.inj h).symm
      split_ifs at hvt <;> omega
    rw [dif_neg h6']; by_cases h7' : p7
    · rw [dif_pos h7']; dsimp only [m4VsT]
      refine ⟨by simp, fun s hs => ?_⟩
      have hse := Option.some.inj hs; subst hse
      have hsT : h7'.choose ∈ Tset := mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩
      have hst : typ h7'.choose = 10 := by
        have hvs_eq : vstar = some h7'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_neg h6', dif_pos h7']
        dsimp only [typ]; rw [hvs_eq]
        rw [if_neg (not_not.mpr h7'.choose_spec.1), if_neg (by omega), if_neg (by omega), if_pos h7'.choose_spec.2.1,
            if_neg h7'.choose_spec.2.2, if_pos rfl]
      refine ⟨hsT, by rw [hst]; rfl, fun v hv hvt => ?_⟩
      rw [hst] at hvt; have hvs_eq : vstar = some h7'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_neg h6', dif_pos h7']
      dsimp only [typ] at hvt; rw [hvs_eq] at hvt
      by_contra hne
      have hvne : some h7'.choose ≠ some v := fun h => hne (Option.some.inj h).symm
      split_ifs at hvt <;> omega
    rw [dif_neg h7']; dsimp only [m4VsT]
    exact ⟨by simp, fun _ hs => absurd hs (by simp)⟩
  have htyp_act : ∀ v ∈ Tset, k7Max4ModeActiveT w0 m (typ v) = true := by
    intro v hv
    obtain ⟨hlt, hd2, hd3, hd4, hsl, hin0, _⟩ := htyp_props v hv
    obtain ⟨_, _, _, h9, h8, h7, _⟩ := hT_d2_cases v hv
    have hnot13 : ¬ (Nat.beq w0 13 && Nat.beq (t4In0 (typ v)) 0) = true := by
      intro h; rw [Bool.and_eq_true] at h
      have hw13 := Nat.eq_of_beq_eq_true h.1
      have := hin0.mp (hw0_13_all_S0 hw13 v); have := Nat.eq_of_beq_eq_true h.2; omega
    have hnot12 : ¬ (Nat.beq w0 12 && (Nat.beq (typ v) 7 || Nat.beq (typ v) 8 || Nat.beq (typ v) 14)) = true := by
      intro h; rw [Bool.and_eq_true] at h
      have hw12 := Nat.eq_of_beq_eq_true h.1
      have hcases : typ v = 7 ∨ typ v = 8 ∨ typ v = 14 := by
        simp only [Bool.or_eq_true, Nat.beq_eq] at h
        rcases h.2 with (h7' | h8') | h14'
        · exact Or.inl h7'
        · exact Or.inr (Or.inl h8')
        · exact Or.inr (Or.inr h14')
      rcases hcases with ht | ht | ht
      · have hs0 := hin0.mpr (by rw [ht]; rfl); have hd9' : d2 v = 9 := by rw [hd2, ht]; rfl
        have := (h9 hd9').2.2.2 hs0; omega
      · have hs0 := hin0.mpr (by rw [ht]; rfl); have hd9' : d2 v = 9 := by rw [hd2, ht]; rfl
        have := (h9 hd9').2.2.2 hs0; omega
      · have hs0 := hin0.mpr (by rw [ht]; rfl); have hsl' := hsl.mpr (by rw [ht]; rfl)
        have hd7' : d2 v = 7 := by rw [hd2, ht]; rfl
        have := (h7 hd7').2.2 ⟨hs0, hsl'⟩; omega
    dsimp only [k7Max4ModeActiveT]
    rw [if_neg hnot13, if_neg hnot12]
    dsimp only [m, mv]
    by_cases h0 : p0
    · rw [dif_pos h0]; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h0.choose) h0.choose_spec.1
      have hvs_eq : vstar = some h0.choose := by dsimp only [vstar, mv]; rw [dif_pos h0]
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h0.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have htp : typ v = 5 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0)]
          by_cases d10 : d2 v = 10; rw [if_pos d10, if_neg hne]; simp
          by_cases d9 : d2 v = 9; · exfalso; have := (h9 d9).2.2.2 hs0; omega
          by_cases d8 : d2 v = 8; rw [if_neg d10, if_neg d9, if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d10, if_neg d9, if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d10, if_neg d9, if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h0.choose := hw0_12_uniq_q hw12 v h0.choose hs0 h0.choose_spec.1
        have ht0 : typ v = 0 := by rw [hveq]; dsimp only [typ]; rw [if_pos h0.choose_spec.1, if_pos h0.choose_spec.2]
        rw [ht0]; decide
    rw [dif_neg h0]; by_cases h1 : p1
    · rw [dif_pos h1]; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h1.choose) h1.choose_spec.1
      have hvs_eq : vstar = some h1.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_pos h1]
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h1.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have htp : typ v = 5 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0)]
          by_cases d10 : d2 v = 10; rw [if_pos d10, if_neg hne]; simp
          by_cases d9 : d2 v = 9; · exfalso; have := (h9 d9).2.2.2 hs0; omega
          by_cases d8 : d2 v = 8
          · rw [if_neg d10, if_neg d9, if_pos d8]
            by_cases hsl' : v ∈ Slast
            · exfalso
              have hsl6 := k7_sl_deg_ge6 L hle5 hno6 c3 hc3 c_last hBl_sz1 hBl_w3 Slast
              dsimp only at hsl6
              have hsf : Slast.filter (fun u => u ∈ Slast) = Slast := by ext u; simp
              rw [hsf, hBl_w3] at hsl6
              have hvne1 : h1.choose ≠ v := fun h => h1.choose_spec.1 (h ▸ hs0)
              have hsub2 : ({h1.choose, v} : Block13) ⊆ Slast := insert_subset h1.choose_spec.2.2 (singleton_subset_iff.mpr hsl')
              have hsp := sum_union (s₁ := ({h1.choose, v} : Block13)) (s₂ := Slast \ {h1.choose, v})
                disjoint_sdiff_self_right (f := fun u => d3 u - 1)
              rw [union_sdiff_of_subset hsub2, sum_pair hvne1] at hsp
              have hq1_d3 : d3 h1.choose = 1 := by
                have h12 := hd2_12 h1.choose; have h4lt := hd4_lt_d3_of_sl h1.choose h1.choose_spec.2.2
                have := h1.choose_spec.2.1; omega
              have hv_d3 : d3 v = 2 := (h8 d8).1
              have hrest : ∑ u ∈ Slast \ {h1.choose, v}, (d3 u - 1) ≤ 4 := by
                calc ∑ u ∈ Slast \ {h1.choose, v}, (d3 u - 1) ≤ ∑ _u ∈ Slast \ {h1.choose, v}, 4 :=
                      sum_le_sum fun u _ => by have := hle5 u; dsimp only [d3, L3]; omega
                  _ = 4 * (Slast \ {h1.choose, v}).card := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ = 4 := by rw [card_sdiff, inter_eq_left.mpr hsub2, hBl_w3, card_pair hvne1]
              dsimp only [d3, L3] at hq1_d3 hv_d3 hrest hsl6 hsp; omega
            · rw [if_neg hsl', if_neg hne]; simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d10, if_neg d9, if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d10, if_neg d9, if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h1.choose := hw0_12_uniq_q hw12 v h1.choose hs0 h1.choose_spec.1
        have ht1 : typ v = 1 := by rw [hveq]; dsimp only [typ]; rw [if_pos h1.choose_spec.1, if_neg (by omega), if_pos h1.choose_spec.2.1, if_pos h1.choose_spec.2.2]
        rw [ht1]; decide
    rw [dif_neg h1]; by_cases h2 : p2
    · rw [dif_pos h2]; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h2.choose) h2.choose_spec.1
      have hvs_eq : vstar = some h2.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_pos h2]
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h2.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have htp : typ v = 5 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0)]
          by_cases d10 : d2 v = 10; rw [if_pos d10, if_neg hne]; simp
          by_cases d9 : d2 v = 9; · exfalso; have := (h9 d9).2.2.2 hs0; omega
          by_cases d8 : d2 v = 8; rw [if_neg d10, if_neg d9, if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d10, if_neg d9, if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d10, if_neg d9, if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h2.choose := hw0_12_uniq_q hw12 v h2.choose hs0 h2.choose_spec.1
        have ht2 : typ v = 2 := by rw [hveq]; dsimp only [typ]; rw [if_pos h2.choose_spec.1, if_neg (by omega), if_pos h2.choose_spec.2.1, if_neg h2.choose_spec.2.2]
        rw [ht2]; decide
    rw [dif_neg h2]; by_cases h3 : p3
    · rw [dif_pos h3]; dsimp only
      have hvs_eq : vstar = some h3.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
      by_cases hs0 : v ∈ S0
      · have htp : typ v = 6 ∨ typ v = 5 ∨ typ v = 7 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 14 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0)]
          by_cases d10 : d2 v = 10; rw [if_pos d10]; split_ifs <;> simp
          by_cases d9 : d2 v = 9
          · have hne : vstar ≠ some v := fun h => by have := Option.some.inj (hvs_eq.symm.trans h) ▸ h3.choose_spec.2; omega
            rw [if_neg d10, if_pos d9, if_neg hne]; simp
          by_cases d8 : d2 v = 8
          · have hne : vstar ≠ some v := fun h => by have := Option.some.inj (hvs_eq.symm.trans h) ▸ h3.choose_spec.2; omega
            rw [if_neg d10, if_neg d9, if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7; rw [if_neg d10, if_neg d9, if_neg d8, if_pos d7]; split_ifs <;> simp
          rw [if_neg d10, if_neg d9, if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      · have hne : vstar ≠ some v := fun h => hs0 (Option.some.inj (hvs_eq.symm.trans h) ▸ h3.choose_spec.1)
        have hd12 : d2 v ≠ 12 := fun h => h0 ⟨v, hs0, h⟩
        have hd10 : d2 v ≠ 10 := fun h => by by_cases hsl' : v ∈ Slast; exact h1 ⟨v, hs0, h, hsl'⟩; exact h2 ⟨v, hs0, h, hsl'⟩
        have htp : typ v = 4 ∨ typ v = 17 ∨ typ v = 19 ∨ typ v = 20 ∨ typ v = 21 ∨ typ v = 22 := by
          dsimp only [typ]; rw [if_pos hs0, if_neg hd12, if_neg hd10]
          split_ifs <;> simp
        rcases htp with h | h | h | h | h | h <;> rw [h] <;> decide
    rw [dif_neg h3]; by_cases h4 : p4
    · rw [dif_pos h4]; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h4.choose) h4.choose_spec.1
      have hvs_eq : vstar = some h4.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h4.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
        have htp : typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10]
          by_cases d9 : d2 v = 9; · exfalso; have := (h9 d9).2.2.2 hs0; omega
          by_cases d8 : d2 v = 8; rw [if_neg d9, if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d9, if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d9, if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h4.choose := hw0_12_uniq_q hw12 v h4.choose hs0 h4.choose_spec.1
        have ht3 : typ v = 3 := by rw [hveq]; dsimp only [typ]; rw [if_pos h4.choose_spec.1, if_neg (by omega), if_neg (by omega), if_pos h4.choose_spec.2, if_pos hvs_eq]
        rw [ht3]; decide
    rw [dif_neg h4]; by_cases h5 : p5
    · rw [dif_pos h5]; dsimp only
      have hw13 : w0 = 13 := (hT_d2_cases h5.choose (mem_filter.mpr ⟨mem_univ _, by split_ifs <;> omega⟩)).2.2.2.1 h5.choose_spec.2 |>.2.2.2 h5.choose_spec.1
      have hs0 : v ∈ S0 := hw0_13_all_S0 hw13 v
      have hvs_eq : vstar = some h5.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
      have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
      have htp : typ v = 8 ∨ typ v = 7 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 14 ∨ typ v = 15 := by
        dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10]
        by_cases d9 : d2 v = 9; rw [if_pos d9]; split_ifs <;> simp
        by_cases d8 : d2 v = 8
        · have hne : vstar ≠ some v := fun h => by have := Option.some.inj (hvs_eq.symm.trans h) ▸ h5.choose_spec.2; omega
          rw [if_neg d9, if_pos d8]; split_ifs <;> simp
        by_cases d7 : d2 v = 7; rw [if_neg d9, if_neg d8, if_pos d7]; split_ifs <;> simp
        rw [if_neg d9, if_neg d8, if_neg d7]; simp
      rcases htp with h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [dif_neg h5]; by_cases h9' : p9
    · rw [dif_pos h9']; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h9'.choose) h9'.choose_spec.1
      have hvs_eq : vstar = some h9'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h9']
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h9'.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
        have hd9 : d2 v ≠ 9 := fun h => h5 ⟨v, hs0, h⟩
        have htp : typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10, if_neg hd9]
          by_cases d8 : d2 v = 8; rw [if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h9'.choose := hw0_12_uniq_q hw12 v h9'.choose hs0 h9'.choose_spec.1
        have ht16 : typ v = 16 := by rw [hveq]; dsimp only [typ]; rw [if_pos h9'.choose_spec.1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h9'.choose_spec.2.1, if_pos h9'.choose_spec.2.2, if_pos hvs_eq]
        rw [ht16]; decide
    rw [dif_neg h9']; by_cases h10' : p10
    · rw [dif_pos h10']; dsimp only
      have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd (hw0_13_all_S0 h h10'.choose) h10'.choose_spec.1
      have hvs_eq : vstar = some h10'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_pos h10']
      by_cases hs0 : v ∈ S0
      · have hne : vstar ≠ some v := fun h => h10'.choose_spec.1 ((Option.some.inj (hvs_eq.symm.trans h)) ▸ hs0)
        have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
        have hd9 : d2 v ≠ 9 := fun h => h5 ⟨v, hs0, h⟩
        have htp : typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10, if_neg hd9]
          by_cases d8 : d2 v = 8; rw [if_pos d8]; split_ifs <;> simp
          by_cases d7 : d2 v = 7
          · rw [if_neg d8, if_pos d7]
            by_cases hsl' : v ∈ Slast; · exfalso; have := (h7 d7).2.2 ⟨hs0, hsl'⟩; omega
            · rw [if_neg hsl']; simp
          · rw [if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h <;> rw [h] <;> decide
      · have hveq : v = h10'.choose := hw0_12_uniq_q hw12 v h10'.choose hs0 h10'.choose_spec.1
        have ht18 : typ v = 18 := by rw [hveq]; dsimp only [typ]; rw [if_pos h10'.choose_spec.1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h10'.choose_spec.2.1, if_neg h10'.choose_spec.2.2, if_pos hvs_eq]
        rw [ht18]; decide
    rw [dif_neg h10']; by_cases h6' : p6
    · rw [dif_pos h6']; dsimp only
      have hvs_eq : vstar = some h6'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_pos h6']
      by_cases hs0 : v ∈ S0
      · have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
        have hd9 : d2 v ≠ 9 := fun h => h5 ⟨v, hs0, h⟩
        have htp : typ v = 13 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 12 ∨ typ v = 14 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10, if_neg hd9]
          by_cases d8 : d2 v = 8
          · rw [if_pos d8]; by_cases hsl' : v ∈ Slast; rw [if_pos hsl']; split_ifs <;> simp
            have hne : vstar ≠ some v := fun h => hsl' (Option.some.inj (hvs_eq.symm.trans h) ▸ h6'.choose_spec.2.2)
            rw [if_neg hsl', if_neg hne]; simp
          by_cases d7 : d2 v = 7; rw [if_neg d8, if_pos d7]; split_ifs <;> simp
          rw [if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h | h | h <;> rw [h] <;> decide
      · have hd12 : d2 v ≠ 12 := fun h => h0 ⟨v, hs0, h⟩
        have hd10 : d2 v ≠ 10 := fun h => by by_cases hsl' : v ∈ Slast; exact h1 ⟨v, hs0, h, hsl'⟩; exact h2 ⟨v, hs0, h, hsl'⟩
        have hd9 : d2 v ≠ 9 := fun h => h4 ⟨v, hs0, h⟩
        have hd8 : d2 v ≠ 8 := fun h => by by_cases hsl' : v ∈ Slast; exact h9' ⟨v, hs0, h, hsl'⟩; exact h10' ⟨v, hs0, h, hsl'⟩
        have htp : typ v = 20 ∨ typ v = 21 ∨ typ v = 22 := by
          dsimp only [typ]; rw [if_pos hs0, if_neg hd12, if_neg hd10, if_neg hd9, if_neg hd8]; split_ifs <;> simp
        rcases htp with h | h | h <;> rw [h] <;> decide
    rw [dif_neg h6']; by_cases h7' : p7
    · rw [dif_pos h7']; dsimp only
      have hvs_eq : vstar = some h7'.choose := by dsimp only [vstar, mv]; rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h9', dif_neg h10', dif_neg h6', dif_pos h7']
      by_cases hs0 : v ∈ S0
      · have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
        have hd9 : d2 v ≠ 9 := fun h => h5 ⟨v, hs0, h⟩
        have htp : typ v = 10 ∨ typ v = 9 ∨ typ v = 11 ∨ typ v = 14 ∨ typ v = 15 := by
          dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10, if_neg hd9]
          by_cases d8 : d2 v = 8
          · rw [if_pos d8]; have hnsl : v ∉ Slast := fun h => h6' ⟨v, hs0, d8, h⟩
            rw [if_neg hnsl]; split_ifs <;> simp
          by_cases d7 : d2 v = 7; rw [if_neg d8, if_pos d7]; split_ifs <;> simp
          rw [if_neg d8, if_neg d7]; simp
        rcases htp with h | h | h | h | h <;> rw [h] <;> decide
      · have hd12 : d2 v ≠ 12 := fun h => h0 ⟨v, hs0, h⟩
        have hd10 : d2 v ≠ 10 := fun h => by by_cases hsl' : v ∈ Slast; exact h1 ⟨v, hs0, h, hsl'⟩; exact h2 ⟨v, hs0, h, hsl'⟩
        have hd9 : d2 v ≠ 9 := fun h => h4 ⟨v, hs0, h⟩
        have hd8 : d2 v ≠ 8 := fun h => by by_cases hsl' : v ∈ Slast; exact h9' ⟨v, hs0, h, hsl'⟩; exact h10' ⟨v, hs0, h, hsl'⟩
        have htp : typ v = 20 ∨ typ v = 21 ∨ typ v = 22 := by
          dsimp only [typ]; rw [if_pos hs0, if_neg hd12, if_neg hd10, if_neg hd9, if_neg hd8]; split_ifs <;> simp
        rcases htp with h | h | h <;> rw [h] <;> decide
    rw [dif_neg h7']; dsimp only
    by_cases hs0 : v ∈ S0
    · have hd10 : d2 v ≠ 10 := fun h => h3 ⟨v, hs0, h⟩
      have hd9 : d2 v ≠ 9 := fun h => h5 ⟨v, hs0, h⟩
      have hd8 : d2 v ≠ 8 := fun h => by by_cases hsl' : v ∈ Slast; exact h6' ⟨v, hs0, h, hsl'⟩; exact h7' ⟨v, hs0, h, hsl'⟩
      have htp : typ v = 11 ∨ typ v = 14 ∨ typ v = 15 := by
        dsimp only [typ]; rw [if_neg (not_not.mpr hs0), if_neg hd10, if_neg hd9, if_neg hd8]; split_ifs <;> simp
      rcases htp with h | h | h <;> rw [h] <;> decide
    · have hd12 : d2 v ≠ 12 := fun h => h0 ⟨v, hs0, h⟩
      have hd10 : d2 v ≠ 10 := fun h => by by_cases hsl' : v ∈ Slast; exact h1 ⟨v, hs0, h, hsl'⟩; exact h2 ⟨v, hs0, h, hsl'⟩
      have hd9 : d2 v ≠ 9 := fun h => h4 ⟨v, hs0, h⟩
      have hd8 : d2 v ≠ 8 := fun h => by by_cases hsl' : v ∈ Slast; exact h9' ⟨v, hs0, h, hsl'⟩; exact h10' ⟨v, hs0, h, hsl'⟩
      have htp : typ v = 20 ∨ typ v = 21 ∨ typ v = 22 := by
        dsimp only [typ]; rw [if_pos hs0, if_neg hd12, if_neg hd10, if_neg hd9, if_neg hd8]; split_ifs <;> simp
      rcases htp with h | h | h <;> rw [h] <;> decide
  let n_act (t : ℕ) : ℕ := (Tset.filter fun v => typ v = t).card
  have hn_zero_of_inact : ∀ t < 23, k7Max4ModeActiveT w0 m t = false → n_act t = 0 := fun t _ hin => by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
    have := htyp_act v (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2, hin] at this; exact Bool.false_ne_true this
  have hq_le : (Tset.filter fun v => v ∉ S0).card ≤ if Nat.beq w0 13 then 0 else 1 := by
    by_cases hw13 : w0 = 13
    · rw [if_pos (by rw [hw13]; rfl)]
      exact Nat.le_zero.mpr (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
        (mem_filter.mp hv).2 (hw0_13_all_S0 hw13 v)))
    · have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd h hw13
      rw [if_neg (by rw [hw12]; decide)]
      exact card_le_one.mpr fun u hu v hv => hw0_12_uniq_q hw12 u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have h14_le : n_act 14 ≤ if Nat.beq w0 13 then 1 else 0 := by
    by_cases hw13 : w0 = 13
    · rw [if_pos (by rw [hw13]; rfl)]
      have hsub : Tset.filter (fun v => typ v = 14) ⊆ Finset.univ.filter fun v : Fin 13 => d3 v = 2 ∧ d4 v = 1 ∧ v ∈ Slast := fun v hv => by
        have hvT := (mem_filter.mp hv).1; have h14 := (mem_filter.mp hv).2
        obtain ⟨_, _, hd3, hd4, hsl, _, _⟩ := htyp_props v hvT
        exact mem_filter.mpr ⟨mem_univ _, by rw [hd3, h14]; rfl, by rw [hd4, h14]; rfl, hsl.mpr (by rw [h14]; rfl)⟩
      exact (card_le_card hsub).trans (k7_w0_13_sl7_le1 L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c0 c_last hc0l (hw0.trans hw13) hsz0 hBl_sz1 hBl_w3)
    · have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd h hw13
      rw [if_neg (by rw [hw12]; decide)]
      have hin : k7Max4ModeActiveT w0 m 14 = false := by dsimp only [k7Max4ModeActiveT]; rw [hw12]; rfl
      rw [hn_zero_of_inact 14 (by omega) hin]
  have h78_le : n_act 7 + n_act 8 ≤ if Nat.beq w0 13 then 3 else 0 := by
    by_cases hw13 : w0 = 13
    · rw [if_pos (by rw [hw13]; rfl)]
      have hdj : Disjoint (Tset.filter fun v => typ v = 7) (Tset.filter fun v => typ v = 8) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsub : (Tset.filter fun v => typ v = 7) ∪ (Tset.filter fun v => typ v = 8) ⊆
          Finset.univ.filter fun v : Fin 13 => d3 v = 1 ∧ d4 v = 1 := fun v hv => by
        rcases mem_union.mp hv with h | h
        · have hvT := (mem_filter.mp h).1; have ht := (mem_filter.mp h).2
          exact mem_filter.mpr ⟨mem_univ _, by rw [(htyp_props v hvT).2.2.1, ht]; rfl, by rw [(htyp_props v hvT).2.2.2.1, ht]; rfl⟩
        · have hvT := (mem_filter.mp h).1; have ht := (mem_filter.mp h).2
          exact mem_filter.mpr ⟨mem_univ _, by rw [(htyp_props v hvT).2.2.1, ht]; rfl, by rw [(htyp_props v hvT).2.2.2.1, ht]; rfl⟩
      exact (card_union_of_disjoint hdj).symm ▸ (card_le_card hsub).trans
        (k7_w0_13_b4_hit L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c0 (hw0.trans hw13) hsz0)
    · have hw12 : w0 = 12 := by rcases hw0_1213 with h | h; exact h; exact absurd h hw13
      rw [if_neg (by rw [hw12]; decide)]
      have hin7 : k7Max4ModeActiveT w0 m 7 = false := by dsimp only [k7Max4ModeActiveT]; rw [hw12]; rfl
      have hin8 : k7Max4ModeActiveT w0 m 8 = false := by dsimp only [k7Max4ModeActiveT]; rw [hw12]; rfl
      rw [hn_zero_of_inact 7 (by omega) hin7, hn_zero_of_inact 8 (by omega) hin8]
  have hvs_n : ∀ u, m4VsT m = some u → n_act u = 1 := fun u hu => by
    cases hvs : vstar with
    | none =>
      have hne : m4VsT m = none := hvs_spec.1.mp hvs
      rw [hne] at hu; cases hu
    | some s =>
      obtain ⟨hsT, hsu, huniq⟩ := hvs_spec.2 s hvs
      have hueq : typ s = u := Option.some.inj (hsu.symm.trans hu)
      have hsing : Tset.filter (fun v => typ v = u) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hvT, hvu⟩ => huniq v hvT (hvu.trans hueq.symm), fun h => ⟨h ▸ hsT, h ▸ hueq⟩⟩
      dsimp only [n_act]; rw [hsing, card_singleton]
  exact close_k7_max4_mode L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 hno6 c3 hc3 hwsq
    c0 c_last hc0l cAct hcAct_inj hcAct_ne w0 hw0 hw0_1213 hsz0 w15 sz15 hw15 hsz15 has4 non4 hhas4_iff hnon4_iff
    hBl_sz1 hBl_w3 outCap houtCap minOutD3 hminOutD3 m (Dm m) hDpos (allowM m) (pairGM m) (Xtbl m) (Mtbl m) hRowOk
    vstar Tset rfl hTpos typ
    (fun v hv => (htyp_props v hv).1) htyp_act
    (fun v hv => (htyp_props v hv).2.1) (fun v hv => (htyp_props v hv).2.2.1) (fun v hv => (htyp_props v hv).2.2.2.1)
    (fun v hv => (htyp_props v hv).2.2.2.2.1) (fun v hv => (htyp_props v hv).2.2.2.2.2.1)
    (fun v hv => (htyp_props v hv).2.2.2.2.2.2)
    n_act (fun _ _ => rfl) hq_le h14_le h78_le hvs_n (certs m) hCerts_m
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
private def k7Max4ProfileMatch (pred : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (w0 : ℕ) (allowed : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  ([1, 2, 3]).all fun s0 =>
  ([1, 2, 3]).all fun s1 =>
  ([1, 2, 3]).all fun s2 =>
  ([1, 2, 3]).all fun s3 =>
  ([1, 2, 3]).all fun s4 =>
    let n := 5 + s0 + s1 + s2 + s3 + s4
    if n > 13 then true else
    let ds := if w0 == 13 then [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
      else [(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),(0,0,0,0,2),
            (1,1,0,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,0,0,0,1),(0,1,1,0,0),
            (0,1,0,1,0),(0,1,0,0,1),(0,0,1,1,0),(0,0,1,0,1),(0,0,0,1,1)]
    ds.all fun (d0, d1, d2, d3, d4) =>
      let w0' := 3 * s0 + d0; let w1' := 3 * s1 + d1; let w2' := 3 * s2 + d2
      let w3' := 3 * s3 + d3; let w4' := 3 * s4 + d4
      if d0 ≤ s0 && d1 ≤ s1 && d2 ≤ s2 && d3 ≤ s3 && d4 ≤ s4 &&
         w1' ≤ w0' && w2' ≤ w1' && w3' ≤ w2' && w4' ≤ w3' &&
         pred n s0 s1 s2 s3 s4 w0' w1' w2' w3' w4' then
        allowed.any fun t => t == (n, s0, s1, s2, s3, s4, w0', w1', w2', w3', w4')
      else true
private lemma mem_ds1 (d0 d1 d2 d3 d4 : ℕ) (hs : d0 + d1 + d2 + d3 + d4 = 1) :
    (d0, d1, d2, d3, d4) ∈ [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] := by
  have h : ∀ a b c d e : Fin 2, a.1 + b.1 + c.1 + d.1 + e.1 = 1 →
      (a.1, b.1, c.1, d.1, e.1) ∈ [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)] := by decide
  exact h ⟨d0, by omega⟩ ⟨d1, by omega⟩ ⟨d2, by omega⟩ ⟨d3, by omega⟩ ⟨d4, by omega⟩ hs
private lemma mem_ds2 (d0 d1 d2 d3 d4 : ℕ) (hs : d0 + d1 + d2 + d3 + d4 = 2) :
    (d0, d1, d2, d3, d4) ∈
      [(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),(0,0,0,0,2),
       (1,1,0,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,0,0,0,1),(0,1,1,0,0),
       (0,1,0,1,0),(0,1,0,0,1),(0,0,1,1,0),(0,0,1,0,1),(0,0,0,1,1)] := by
  have h : ∀ a b c d e : Fin 3, a.1 + b.1 + c.1 + d.1 + e.1 = 2 →
      (a.1, b.1, c.1, d.1, e.1) ∈
      [(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),(0,0,0,0,2),
       (1,1,0,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,0,0,0,1),(0,1,1,0,0),
       (0,1,0,1,0),(0,1,0,0,1),(0,0,1,1,0),(0,0,1,0,1),(0,0,0,1,1)] := by decide
  exact h ⟨d0, by omega⟩ ⟨d1, by omega⟩ ⟨d2, by omega⟩ ⟨d3, by omega⟩ ⟨d4, by omega⟩ hs
private theorem k7Max4_enum_sound
    (pred : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (w0 : ℕ) (allowed : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hok : k7Max4ProfileMatch pred w0 allowed = true)
    (n s0 s1 s2 s3 s4 w0' w1' w2' w3' w4' : ℕ)
    (hw0 : w0 = 12 ∨ w0 = 13) (hn13 : n ≤ 13)
    (hsz : 4 + (s0 + s1 + s2 + s3 + s4) + 1 = n)
    (hw : w0 + (w0' + w1' + w2' + w3' + w4') + 3 = 3 * n + 2)
    (hd1 : w1' ≤ w0') (hd2 : w2' ≤ w1') (hd3 : w3' ≤ w2') (hd4 : w4' ≤ w3')
    (hs0 : 1 ≤ s0 ∧ s0 ≤ 3) (hs1 : 1 ≤ s1 ∧ s1 ≤ 3) (hs2 : 1 ≤ s2 ∧ s2 ≤ 3)
    (hs3 : 1 ≤ s3 ∧ s3 ≤ 3) (hs4 : 1 ≤ s4 ∧ s4 ≤ 3)
    (hb0 : 3 * s0 ≤ w0' ∧ w0' ≤ 4 * s0 ∧ w0' ≤ 3 * s0 + 2)
    (hb1 : 3 * s1 ≤ w1' ∧ w1' ≤ 4 * s1 ∧ w1' ≤ 3 * s1 + 2)
    (hb2 : 3 * s2 ≤ w2' ∧ w2' ≤ 4 * s2 ∧ w2' ≤ 3 * s2 + 2)
    (hb3 : 3 * s3 ≤ w3' ∧ w3' ≤ 4 * s3 ∧ w3' ≤ 3 * s3 + 2)
    (hb4 : 3 * s4 ≤ w4' ∧ w4' ≤ 4 * s4 ∧ w4' ≤ 3 * s4 + 2)
    (hp : pred n s0 s1 s2 s3 s4 w0' w1' w2' w3' w4' = true) :
    (n, s0, s1, s2, s3, s4, w0', w1', w2', w3', w4') ∈ allowed := by
  have hm : ∀ s, 1 ≤ s ∧ s ≤ 3 → s ∈ ([1, 2, 3] : List ℕ) := fun s ⟨h1, h2⟩ => by
    clear * - h1 h2; rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> decide
  have hn_eq : 5 + s0 + s1 + s2 + s3 + s4 = n := by clear * - hsz; omega
  have hnot_gt : ¬ n > 13 := by clear * - hn13; omega
  set d0 := w0' - 3 * s0; set d1 := w1' - 3 * s1; set d2 := w2' - 3 * s2
  set d3 := w3' - 3 * s3; set d4 := w4' - 3 * s4
  have hw0e : 3 * s0 + d0 = w0' := by clear * - hb0; omega
  have hw1e : 3 * s1 + d1 = w1' := by clear * - hb1; omega
  have hw2e : 3 * s2 + d2 = w2' := by clear * - hb2; omega
  have hw3e : 3 * s3 + d3 = w3' := by clear * - hb3; omega
  have hw4e : 3 * s4 + d4 = w4' := by clear * - hb4; omega
  have hd0s : d0 ≤ s0 := by clear * - hb0; omega
  have hd1s : d1 ≤ s1 := by clear * - hb1; omega
  have hd2s : d2 ≤ s2 := by clear * - hb2; omega
  have hd3s : d3 ≤ s3 := by clear * - hb3; omega
  have hd4s : d4 ≤ s4 := by clear * - hb4; omega
  have hds : (d0, d1, d2, d3, d4) ∈
      (if w0 == 13 then [(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1)]
       else [(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),(0,0,0,0,2),
             (1,1,0,0,0),(1,0,1,0,0),(1,0,0,1,0),(1,0,0,0,1),(0,1,1,0,0),
             (0,1,0,1,0),(0,1,0,0,1),(0,0,1,1,0),(0,0,1,0,1),(0,0,0,1,1)]) := by
    have hsum_d : d0 + d1 + d2 + d3 + d4 = 14 - w0 := by
      clear * - hw hsz hb0 hb1 hb2 hb3 hb4 hw0; omega
    rcases hw0 with rfl | rfl
    · rw [if_neg (by decide)]; exact mem_ds2 d0 d1 d2 d3 d4 hsum_d
    · rw [if_pos (by decide)]; exact mem_ds1 d0 d1 d2 d3 d4 hsum_d
  unfold k7Max4ProfileMatch at hok
  rw [List.all_eq_true] at hok; have h1 := hok s0 (hm s0 hs0)
  rw [List.all_eq_true] at h1; have h2 := h1 s1 (hm s1 hs1)
  rw [List.all_eq_true] at h2; have h3 := h2 s2 (hm s2 hs2)
  rw [List.all_eq_true] at h3; have h4 := h3 s3 (hm s3 hs3)
  rw [List.all_eq_true] at h4; have h5 := h4 s4 (hm s4 hs4)
  dsimp only at h5
  rw [hn_eq, if_neg hnot_gt] at h5
  rw [List.all_eq_true] at h5; have h6 := h5 (d0, d1, d2, d3, d4) hds
  dsimp only at h6
  rw [hw0e, hw1e, hw2e, hw3e, hw4e] at h6
  have hcond : (decide (d0 ≤ s0) && decide (d1 ≤ s1) && decide (d2 ≤ s2) && decide (d3 ≤ s3) && decide (d4 ≤ s4) &&
      decide (w1' ≤ w0') && decide (w2' ≤ w1') && decide (w3' ≤ w2') && decide (w4' ≤ w3') &&
      pred n s0 s1 s2 s3 s4 w0' w1' w2' w3' w4') = true := by
    simp [hd0s, hd1s, hd2s, hd3s, hd4s, hd1, hd2, hd3, hd4, hp]
  rw [if_pos hcond] at h6
  obtain ⟨t, ht_mem, ht_eq⟩ := List.any_eq_true.mp h6
  have heq : t = (n, s0, s1, s2, s3, s4, w0', w1', w2', w3', w4') := beq_iff_eq.mp ht_eq
  exact heq ▸ ht_mem

end

section

private def Z : Max4CapCert := .leaf 0 0 0 []
private def T : Max4CapCert := .leaf 0 0 1 []
private def I (ys : List (ℕ × ℕ)) : Max4CapCert := .leaf 0 0 0 ys
private def A (lt lo : ℕ) : Max4CapCert := .leaf lt lo 1 []
private def F (lt lo : ℕ) (ys : List (ℕ × ℕ)) : Max4CapCert := .leaf lt lo 1 ys
private def L (lt lo g : ℕ) (ys : List (ℕ × ℕ)) : Max4CapCert := .leaf lt lo g ys
private def V := Max4CapCert.splitVar
private def H := Max4CapCert.secH
private def H7 := Max4CapCert.secH7
private def H8 := Max4CapCert.secH8
private def lkp {α : Type} (d : α) (k : ℕ) : List (ℕ × α) → α
  | [] => d | (j, v) :: rs => match Nat.beq j k with | true => v | false => lkp d k rs
private def mkStep (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0 | (t, v) :: rs => match Nat.ble t b with | true => v | false => mkStep b rs
private def lget {α : Type} (d : α) : ℕ → List α → α
  | _, [] => d | 0, x :: _ => x | k + 1, _ :: xs => lget d k xs
private def gBit (tbl : List (ℕ × List (ℕ × List (ℕ × ℕ)))) (m t mask c : ℕ) : Bool :=
  bitIn5 (lkp 0 mask (lkp [] t (lkp [] m tbl))) c
private def gX (tbl : List (ℕ × List (ℕ × List (ℕ × List ℕ)))) (m t mask c : ℕ) : ℕ :=
  lget 0 c (lkp [] mask (lkp [] t (lkp [] m tbl)))
private def gM (tbl : List (ℕ × List (ℕ × List (ℕ × List (ℕ × ℕ))))) (m t c b : ℕ) : ℕ :=
  mkStep b (lkp [] c (lkp [] t (lkp [] m tbl)))
private def gC (tbl : List (ℕ × List (ℕ × List (ℕ × Max4CapCert)))) (m c b : ℕ) : Max4CapCert :=
  lkp Z b (lkp [] c (lkp [] m tbl))

private noncomputable def w15_P07 : ℕ → ℕ := fun c => lget 0 c [7, 6, 3, 3, 3]
private noncomputable def sz15_P07 : ℕ → ℕ := fun c => lget 0 c [2, 2, 1, 1, 1]
private noncomputable def h4_P07 : ℕ → Bool := fun c => lget false c [true,false,false,false,false]
private noncomputable def n4_P07 : ℕ → Bool := fun c => lget false c [true,true,true,true,true]
private noncomputable def Dm_P07 : ℕ → ℕ := fun m => lkp 1 m [(3,12),(5,12),(6,12),(7,12),(8,12)]
private noncomputable def al_P07 := gBit [(3,[(5,[(0,31)]),(6,[(0,31)]),(7,[(0,31)]),(9,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(4,27),(8,23),(16,15)])]),(5,[(7,[(0,31)]),(8,[(0,31)]),(9,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(4,27),(8,23),(16,15)])]),(6,[(9,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(13,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(4,27),(8,23),(16,15)])]),(7,[(9,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(10,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(14,[(0,31)]),(15,[(1,30),(2,29),(4,27),(8,23),(16,15)])]),(8,[(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(14,[(0,31)]),(15,[(1,30),(2,29),(4,27),(8,23),(16,15)])])]
private noncomputable def pg_P07 := gBit []
private noncomputable def X_P07 := gX [(3,[(5,[(0,[6,6,12,12,12])]),(6,[(0,[12,10,5,7,2])]),(7,[(0,[4,4,9,9,10])]),(9,[(1,[0,4,7,7,6]),(2,[4,0,7,7,6]),(4,[4,2,0,9,9]),(8,[4,2,9,0,9]),(16,[4,2,9,9])]),(11,[(1,[0,0,4,5,3]),(2,[0,0,4,5,3]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])]),(12,[(0,[4,4,10,8,10])]),(14,[(0,[2,3,7,6,6])]),(15,[(1,[0,2,4,3,3]),(2,[2,0,4,3,3]),(4,[2,2,0,4,4]),(8,[2,2,4,0,4]),(16,[2,2,4,4])])]),(5,[(7,[(0,[3,3,10,10,10])]),(8,[(0,[3,0,7,6,8])]),(9,[(1,[0,3,7,7,7]),(2,[3,0,7,7,7]),(4,[4,3,0,8,9]),(8,[4,3,8,0,9]),(16,[4,3,8,9])]),(11,[(1,[0,0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])]),(12,[(0,[4,5,9,9,9])]),(14,[(0,[3,3,6,6,6])]),(15,[(1,[0,3,3,3,3]),(2,[3,0,3,3,3]),(4,[3,3,0,3,3]),(8,[3,3,3,0,3]),(16,[3,3,3,3])])]),(6,[(9,[(1,[0,4,7,6,7]),(2,[4,0,7,6,7]),(4,[4,4,0,8,8]),(8,[4,4,8,0,8]),(16,[4,4,8,8])]),(11,[(1,[0,0,5,2,5]),(2,[1,0,5,1,5]),(4,[1,0,0,6,5]),(8,[1,0,6,0,5]),(16,[1,0,5,6])]),(12,[(0,[4,4,8,12,8])]),(13,[(0,[4,5,7,1,7])]),(14,[(0,[1,0,5,12,6])]),(15,[(1,[0,4,0,8]),(2,[0,0,4,8]),(4,[0,4,0,8]),(8,[0,4,8]),(16,[0,4,0,8])])]),(7,[(9,[(1,[0,4,5,7,8]),(2,[4,0,5,7,8]),(4,[4,4,0,8,8]),(8,[4,4,8,0,8]),(16,[4,4,8,8])]),(10,[(1,[0,4,0,4,4]),(2,[4,0,0,4,4]),(4,[4,4,0,4]),(8,[4,4,0,0,4]),(16,[4,4,0,4])]),(11,[(1,[0,1,5,4,2]),(2,[1,0,5,4,2]),(4,[1,1,0,5,5]),(8,[1,1,5,0,5]),(16,[1,1,5,5])]),(14,[(0,[1,2,9,6,6])]),(15,[(1,[0,1,3,4,4]),(2,[1,0,3,4,4]),(4,[1,3,0,4,4]),(8,[1,3,4,0,4]),(16,[1,3,4,4])])]),(8,[(11,[(1,[0,0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,1,0,6,5]),(8,[0,1,6,0,5]),(16,[0,1,6,5])]),(14,[(0,[0,0,0,12,12])]),(15,[(1,[0,0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])])])]
private noncomputable def M_P07 := gM [(3,[(5,[(0,[(3,6)]),(1,[(3,6)]),(2,[(5,12)]),(3,[(4,12)]),(4,[(4,12)])]),(6,[(0,[(3,12)]),(1,[(3,10)]),(2,[(5,5)]),(3,[(5,7)]),(4,[(5,2)])]),(7,[(0,[(2,4)]),(1,[(2,4)]),(2,[(4,9)]),(3,[(4,9)]),(4,[(4,10)])]),(9,[(0,[(2,4)]),(1,[(3,4),(2,2)]),(2,[(5,9),(4,7)]),(3,[(5,9),(4,7)]),(4,[(5,9),(4,6)])]),(11,[(2,[(5,6),(4,4)]),(3,[(5,6),(4,5)]),(4,[(5,6),(4,3)])]),(12,[(0,[(2,4)]),(1,[(2,4)]),(2,[(4,10)]),(3,[(4,8)]),(4,[(4,10)])]),(14,[(0,[(1,2)]),(1,[(1,3)]),(2,[(4,7)]),(3,[(4,6)]),(4,[(4,6)])]),(15,[(0,[(1,2)]),(1,[(2,2)]),(2,[(4,4)]),(3,[(5,4),(4,3)]),(4,[(5,4),(4,3)])])]),(5,[(7,[(0,[(2,3)]),(1,[(2,3)]),(2,[(4,10)]),(3,[(4,10)]),(4,[(4,10)])]),(8,[(0,[(2,3)]),(2,[(5,7)]),(3,[(5,6)]),(4,[(5,8)])]),(9,[(0,[(2,4)]),(1,[(2,3)]),(2,[(5,8),(4,7)]),(3,[(5,9),(4,7)]),(4,[(5,9),(4,7)])]),(11,[(2,[(5,6),(4,4)]),(3,[(5,6),(4,4)]),(4,[(5,6),(4,4)])]),(12,[(0,[(2,4)]),(1,[(2,5)]),(2,[(4,9)]),(3,[(4,9)]),(4,[(4,9)])]),(14,[(0,[(1,3)]),(1,[(1,3)]),(2,[(4,6)]),(3,[(4,6)]),(4,[(4,6)])]),(15,[(0,[(1,3)]),(1,[(2,3)]),(2,[(4,3)]),(3,[(4,3)]),(4,[(4,3)])])]),(6,[(9,[(0,[(2,4)]),(1,[(2,4)]),(2,[(5,8),(4,7)]),(3,[(5,8),(4,6)]),(4,[(5,8),(4,7)])]),(11,[(0,[(1,1)]),(2,[(5,6),(4,5)]),(3,[(5,6),(4,2)]),(4,[(4,5)])]),(12,[(0,[(2,4)]),(1,[(2,4)]),(2,[(4,8)]),(3,[(4,12)]),(4,[(4,8)])]),(13,[(0,[(2,4)]),(1,[(2,5)]),(2,[(5,7)]),(3,[(5,1)]),(4,[(5,7)])]),(14,[(0,[(1,1)]),(2,[(4,5)]),(3,[(4,12)]),(4,[(4,6)])]),(15,[(1,[(2,4)]),(2,[(5,8),(4,4)]),(3,[(4,8)])])]),(7,[(9,[(0,[(2,4)]),(1,[(2,4)]),(2,[(5,8),(4,5)]),(3,[(5,8),(4,7)]),(4,[(4,8)])]),(10,[(0,[(2,4)]),(1,[(3,4)]),(3,[(5,4)]),(4,[(5,4)])]),(11,[(0,[(1,1)]),(1,[(2,1)]),(2,[(4,5)]),(3,[(5,5),(4,4)]),(4,[(5,5),(4,2)])]),(14,[(0,[(1,1)]),(1,[(1,2)]),(2,[(4,9)]),(3,[(4,6)]),(4,[(4,6)])]),(15,[(0,[(1,1)]),(1,[(2,3)]),(2,[(5,4),(4,3)]),(3,[(4,4)]),(4,[(4,4)])])]),(8,[(11,[(1,[(2,1)]),(2,[(5,6),(4,4)]),(3,[(5,6),(4,4)]),(4,[(5,5),(4,4)])]),(14,[(3,[(4,12)]),(4,[(4,12)])]),(15,[(1,[(2,4)]),(2,[(4,4)]),(3,[(4,4)]),(4,[(4,4)])])])]
private noncomputable def certs_P07 := gC [(3,[(0,[(1,F 0 0 [(7,1)]),(2,A 4 0),(3,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 7 (I [(7,1),(22,2),(25,1),(27,11)]) (L 120 0 60 [(9,18),(21,360),(29,5),(30,24)]) (F 0 2 [(21,6),(27,4)])) (I [(22,1),(23,1)])),(4,F 4 2 [(21,6)])]),(1,[(1,F 0 0 [(18,3)]),(2,L 0 0 3 [(3,2),(7,2),(19,4),(22,8)]),(3,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 6 (I [(7,1),(22,2),(25,1),(27,11)]) (L 2 4 3 [(18,3),(21,12),(29,1),(30,1)]) (F 0 2 [(10,2),(21,4),(27,2)])) (I [(22,1),(23,1)])),(4,F 2 2 [(10,2),(21,4)]),(5,F 2 2 [(10,2),(21,4)]),(6,F 2 2 [(10,2),(21,4)])]),(2,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 2 [(7,2),(22,18),(28,12),(29,5)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 14 [(7,14),(9,2),(22,168),(27,41),(31,17)]) (F 0 0 [(7,1),(19,2),(22,7),(28,7)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 18 6 [(7,2),(22,58),(28,32),(29,17)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 18 12 [(7,4),(22,84),(27,63),(31,9)]) (L 0 0 4 [(9,3),(22,28),(28,36)]))) (I [(22,1),(23,1)])),(6,L 0 0 12 [(3,27),(7,4),(9,9),(22,84)]),(7,L 0 0 12 [(3,27),(7,4),(9,9),(22,84)]),(8,L 0 0 12 [(3,27),(7,4),(9,9),(22,84)])]),(3,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 0 396 [(7,132),(9,288),(22,4752),(28,1276),(29,825)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 18 [(7,4),(18,6),(22,216),(27,69),(31,21)]) (H 7 7 (I [(28,1),(29,1)]) (L 0 0 18 [(7,4),(18,6),(22,216),(28,27),(32,21)]) (L 0 0 4 [(9,3),(22,48),(29,36)])))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 2 [(22,14),(28,8),(29,5)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 6 4 [(22,20),(27,21),(31,3)]) (H 7 7 (I [(28,1),(29,1)]) (L 0 6 4 [(22,20),(28,15),(32,3)]) (L 0 0 4 [(9,3),(22,20),(29,36)])))) (I [(22,1),(23,1)])),(6,L 0 0 4 [(3,9),(9,3),(22,20)]),(7,L 0 0 4 [(3,9),(9,3),(22,20)]),(8,L 0 0 4 [(3,9),(9,3),(22,20)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 2 [(6,8),(22,20),(28,22),(29,7)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 16 [(7,20),(19,14),(22,192),(27,31),(31,23)]) (H 7 7 (I [(28,1),(29,1)]) (L 0 0 2 [(7,2),(22,26),(30,1),(32,3)]) (L 0 0 2 [(9,1),(22,24),(29,20)])))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 3 [(7,1),(9,1),(22,38),(28,14),(29,8)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 3 [(7,1),(9,1),(22,34),(27,15),(31,3)]) (L 0 0 2 [(9,1),(10,5),(22,20),(28,15)]))) (I [(22,1),(23,1)])),(6,L 0 0 6 [(3,15),(7,2),(9,3),(22,60)]),(7,L 0 0 6 [(3,15),(7,2),(9,3),(22,60)]),(8,L 0 0 6 [(3,15),(7,2),(9,3),(22,60)])])]),(5,[(0,[(1,L 0 0 2 [(7,3)]),(2,A 3 1),(3,A 3 1),(4,A 3 1)]),(1,[(1,F 0 0 [(18,3)]),(2,L 3 6 3 [(7,2),(19,6),(22,6)]),(3,L 3 6 3 [(7,2),(19,6),(22,6)]),(4,L 3 6 3 [(7,2),(19,6),(22,6)]),(5,L 3 6 3 [(7,2),(19,6),(22,6)]),(6,L 3 6 3 [(7,2),(19,6),(22,6)])]),(2,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 9 3 [(7,2),(19,2),(22,30),(28,20),(29,8)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 3 [(7,2),(19,1),(22,30),(27,9),(31,4)]) (L 0 0 3 [(7,2),(19,9),(22,30),(28,21)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 12 6 [(7,2),(22,28),(28,32),(29,17)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 3 [(7,1),(22,9),(27,15),(31,3)]) (L 0 0 3 [(7,1),(19,6),(22,9),(28,24)]))) (I [(22,1),(23,1)])),(6,L 0 6 3 [(3,6),(7,1),(19,6),(22,9)]),(7,L 0 6 3 [(3,6),(7,1),(19,6),(22,9)]),(8,L 0 6 3 [(3,6),(7,1),(19,6),(22,9)])]),(3,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 9 3 [(7,2),(19,2),(22,30),(28,20),(29,8)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 3 [(7,2),(19,1),(22,30),(27,9),(31,4)]) (L 0 0 3 [(7,2),(19,9),(22,30),(28,21)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (F 0 3 [(22,6),(28,6),(29,3)]) (H 6 6 (I [(27,1),(28,1)]) (F 0 1 [(22,4),(27,5),(31,1)]) (F 0 0 [(19,1),(22,4),(28,9)]))) (I [(22,1),(23,1)])),(6,F 0 3 [(3,2),(19,2),(22,4)]),(7,F 0 3 [(3,2),(19,2),(22,4)]),(8,F 0 3 [(3,2),(19,2),(22,4)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 9 3 [(7,2),(19,2),(22,30),(28,20),(29,8)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 3 [(7,2),(19,1),(22,30),(27,9),(31,4)]) (L 0 0 3 [(7,2),(19,9),(22,30),(28,21)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (F 0 3 [(22,4),(28,6),(29,3)]) (H 6 6 (I [(27,1),(28,1)]) (V 14 0 (V 11 0 (L 0 4 2 [(22,4),(27,5),(31,3),(32,4),(33,4)]) (L 0 0 2 [(22,4),(27,15),(31,1),(33,4)])) (L 0 0 2 [(22,4),(27,15),(31,1),(32,4)])) (F 0 0 [(19,1),(22,2),(28,9)]))) (I [(22,1),(23,1)])),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (F 0 3 [(22,4),(28,6),(29,3)]) (F 0 0 [(19,1),(22,2),(27,9)])) (I [(22,1),(23,1)])),(7,F 0 3 [(3,2),(19,2),(22,2)]),(8,F 0 3 [(3,2),(19,2),(22,2)])])]),(6,[(0,[(1,A 1 0),(2,A 1 3),(3,A 1 3),(4,A 1 3)]),(1,[(1,T),(2,F 0 4 [(21,1)]),(3,F 0 4 [(21,1)]),(4,F 0 4 [(21,1)]),(5,F 0 4 [(21,1)]),(6,F 0 4 [(21,1)])]),(2,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 0 33 [(7,11),(9,22),(22,264),(25,15)]) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (H 5 5 (I [(7,1),(22,3),(25,1),(27,11)]) (F 0 2 [(22,1),(27,6)]) (F 0 2 [(22,1),(27,6)])) (I [(22,1),(23,1)])),(6,F 0 2 [(3,2),(7,1),(22,4)]),(7,F 0 2 [(3,2),(7,1),(22,4)]),(8,F 0 2 [(3,2),(7,1),(22,4)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,2),(7,6),(9,4),(18,12),(22,36)]),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (H 5 5 (I [(7,1),(22,3),(25,1),(27,11)]) (L 0 3 3 [(7,4),(9,1),(18,6),(22,33),(27,18)]) (L 0 3 3 [(7,4),(9,1),(18,6),(22,33),(27,18)])) (I [(22,1),(23,1)])),(6,L 0 3 3 [(3,6),(7,4),(9,1),(18,6),(22,33)]),(7,L 0 3 3 [(3,6),(7,4),(9,1),(18,6),(22,33)]),(8,L 0 3 3 [(3,6),(7,4),(9,1),(18,6),(22,33)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 0 33 [(7,11),(9,22),(22,264),(25,15)]) (I [(22,1),(23,1)])),(5,L 0 9 3 [(3,5),(18,3),(22,3)]),(6,L 0 9 3 [(3,5),(18,3),(22,3)]),(7,L 0 9 3 [(3,5),(18,3),(22,3)]),(8,L 0 9 3 [(3,5),(18,3),(22,3)])])]),(7,[(0,[(1,A 1 0),(2,A 1 3),(3,A 1 3),(4,A 1 3)]),(1,[(1,F 0 0 [(18,2)]),(2,F 1 3 [(18,1)]),(3,F 1 3 [(18,1)]),(4,F 1 3 [(18,1)]),(5,F 1 3 [(18,1)]),(6,F 1 3 [(18,1)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,5),(18,12),(22,15)]),(5,L 0 0 3 [(3,5),(9,3),(18,12),(22,24)]),(6,L 0 0 3 [(3,5),(9,3),(18,12),(22,24)]),(7,L 0 0 3 [(3,5),(9,3),(18,12),(22,24)]),(8,L 0 0 3 [(3,5),(9,3),(18,12),(22,24)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(9,3),(18,6),(22,21)]),(5,L 0 9 3 [(3,5),(18,3),(22,12)]),(6,L 0 9 3 [(3,5),(18,3),(22,12)]),(7,L 0 9 3 [(3,5),(18,3),(22,12)]),(8,L 0 9 3 [(3,5),(18,3),(22,12)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,2),(9,6),(18,12),(22,24)]),(5,L 0 9 3 [(3,5),(18,3),(22,12)]),(6,L 0 9 3 [(3,5),(18,3),(22,12)]),(7,L 0 9 3 [(3,5),(18,3),(22,12)]),(8,L 0 9 3 [(3,5),(18,3),(22,12)])])]),(8,[(0,[(1,T),(2,T),(3,T),(4,T)]),(1,[(1,T),(2,L 2 0 2 [(7,3)]),(3,L 2 0 2 [(7,3)]),(4,L 2 0 2 [(7,3)]),(5,L 2 0 2 [(7,3)]),(6,L 2 0 2 [(7,3)])]),(2,[(1,T),(2,T),(3,T),(4,A 4 0),(5,F 0 0 [(3,2)]),(6,F 0 0 [(3,2)]),(7,F 0 0 [(3,2)]),(8,F 0 0 [(3,2)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(18,18)]),(5,F 0 0 [(3,2),(18,6)]),(6,F 0 0 [(3,2),(18,6)]),(7,F 0 0 [(3,2),(18,6)]),(8,F 0 0 [(3,2),(18,6)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(18,18)]),(5,L 0 0 3 [(3,5),(7,1),(18,18)]),(6,L 0 0 3 [(3,5),(7,1),(18,18)]),(7,L 0 0 3 [(3,5),(7,1),(18,18)]),(8,L 0 0 3 [(3,5),(7,1),(18,18)])])])]
set_option maxRecDepth 2000000 in
private lemma rows_ok_P07 : k7Max4RowsOk 13 w15_P07 sz15_P07 h4_P07 n4_P07 Dm_P07 al_P07 pg_P07 X_P07 M_P07 = true := rfl
set_option maxRecDepth 2000000 in
private lemma caps_ok_P07 : k7Max4FarkasCapsOk 12 13 6 14 w15_P07 sz15_P07 Dm_P07 M_P07 certs_P07 = true := rfl
private noncomputable def w15_P08 : ℕ → ℕ := fun c => lget 0 c [6, 6, 4, 3, 3]
private noncomputable def sz15_P08 : ℕ → ℕ := fun c => lget 0 c [2, 2, 1, 1, 1]
private noncomputable def h4_P08 : ℕ → Bool := fun c => lget false c [false,false,true,false,false]
private noncomputable def n4_P08 : ℕ → Bool := fun c => lget false c [true,true,false,true,true]
private noncomputable def Dm_P08 : ℕ → ℕ := fun m => lkp 1 m [(3,12),(5,12),(6,12),(7,12),(8,12)]
private noncomputable def al_P08 := gBit [(3,[(5,[(0,31)]),(6,[(0,31)]),(7,[(0,31)]),(9,[(1,30),(2,29),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(8,23),(16,15)])]),(5,[(7,[(0,31)]),(8,[(0,31)]),(9,[(1,30),(2,29),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(8,23),(16,15)])]),(6,[(9,[(1,30),(2,29),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(12,[(0,31)]),(13,[(0,31)]),(14,[(0,31)]),(15,[(1,30),(2,29),(8,23),(16,15)])]),(7,[(9,[(1,30),(2,29),(8,23),(16,15)]),(10,[(1,30),(2,29),(8,23),(16,15)]),(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(14,[(0,31)]),(15,[(1,30),(2,29),(8,23),(16,15)])]),(8,[(11,[(1,30),(2,29),(4,27),(8,23),(16,15)]),(14,[(0,31)]),(15,[(1,30),(2,29),(8,23),(16,15)])])]
private noncomputable def pg_P08 := gBit []
private noncomputable def X_P08 := gX [(3,[(5,[(0,[9,4,11,12,12])]),(6,[(0,[12,11,0,6,7])]),(7,[(0,[7,3,7,10,9])]),(9,[(1,[0,4,7,6,7]),(2,[5,0,7,6,6]),(8,[5,3,7,0,9]),(16,[5,3,7,9])]),(11,[(1,[0,2,4,3,3]),(2,[2,0,4,3,3]),(4,[2,1,0,5,4]),(8,[2,2,4,0,4]),(16,[2,2,4,4])]),(12,[(0,[7,4,7,9,9])]),(14,[(0,[4,2,7,6,5])]),(15,[(1,[0,2,4,3,3]),(2,[2,0,4,3,3]),(8,[2,2,4,0,4]),(16,[2,2,4,4])])]),(5,[(7,[(0,[5,4,9,9,9])]),(8,[(0,[0,0,2,11,11])]),(9,[(1,[0,5,7,6,6]),(2,[6,0,6,6,6]),(8,[7,3,8,0,6]),(16,[7,3,8,6])]),(11,[(1,[0,2,4,3,3]),(2,[2,0,4,3,3]),(4,[2,3,0,3,4]),(8,[2,3,3,0,4]),(16,[2,3,3,4])]),(12,[(0,[7,3,8,9,9])]),(14,[(0,[2,3,3,8,8])]),(15,[(1,[0,2,1,4,5]),(2,[3,0,0,4,5]),(8,[4,2,1,0,5]),(16,[4,2,1,5])])]),(6,[(9,[(1,[0,5,6,7,6]),(2,[7,0,4,7,6]),(8,[7,4,6,0,7]),(16,[7,4,6,7])]),(11,[(1,[0,0,6,1,5]),(2,[0,0,6,1,5]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])]),(12,[(0,[7,4,6,12,7])]),(13,[(0,[7,4,0,4,9])]),(14,[(0,[0,0,6,12,6])]),(15,[(1,[0,2,0,6,4]),(2,[2,0,0,6,4]),(8,[2,4,0,0,6]),(16,[2,4,0,6])])]),(7,[(9,[(1,[0,6,7,6,5]),(2,[6,0,7,6,5]),(8,[6,4,7,0,7]),(16,[6,4,7,7])]),(10,[(1,[0,0,12]),(2,[0,0,12]),(8,[0,0,12]),(16,[0,0,12])]),(11,[(1,[0,0,4,3,5]),(2,[0,0,4,3,5]),(4,[0,0,0,5,7]),(8,[1,0,4,0,7]),(16,[1,0,4,7])]),(14,[(0,[1,0,4,9,10])]),(15,[(1,[0,3,4,2,3]),(2,[3,0,4,2,3]),(8,[3,2,4,0,3]),(16,[3,3,4,2])])]),(8,[(11,[(1,[0,2,3,4,3]),(2,[2,0,3,4,3]),(4,[0,0,0,6,6]),(8,[2,2,2,0,6]),(16,[2,2,2,6])]),(14,[(0,[2,0,12,5,5])]),(15,[(1,[0,2,7,1,2]),(2,[2,0,7,1,2]),(8,[2,2,7,0,1]),(16,[2,2,7,1])])])]
private noncomputable def M_P08 := gM [(3,[(5,[(0,[(4,9)]),(1,[(3,4)]),(2,[(4,11)]),(3,[(4,12)]),(4,[(4,12)])]),(6,[(0,[(4,12)]),(1,[(3,11)]),(3,[(5,6)]),(4,[(5,7)])]),(7,[(0,[(3,7)]),(1,[(2,3)]),(2,[(3,7)]),(3,[(4,10)]),(4,[(4,9)])]),(9,[(0,[(3,5)]),(1,[(3,4),(2,3)]),(2,[(4,7)]),(3,[(5,9),(4,6)]),(4,[(5,9),(4,7)])]),(11,[(0,[(2,2)]),(1,[(2,2)]),(2,[(4,4)]),(3,[(5,5),(4,3)]),(4,[(5,4),(4,3)])]),(12,[(0,[(3,7)]),(1,[(2,4)]),(2,[(3,7)]),(3,[(4,9)]),(4,[(4,9)])]),(14,[(0,[(2,4)]),(1,[(1,2)]),(2,[(3,7)]),(3,[(4,6)]),(4,[(4,5)])]),(15,[(0,[(2,2)]),(1,[(2,2)]),(2,[(4,4)]),(3,[(5,4),(4,3)]),(4,[(5,4),(4,3)])])]),(5,[(7,[(0,[(3,5)]),(1,[(2,4)]),(2,[(3,9)]),(3,[(4,9)]),(4,[(4,9)])]),(8,[(2,[(4,2)]),(3,[(5,11)]),(4,[(5,11)])]),(9,[(0,[(3,7)]),(1,[(3,5),(2,3)]),(2,[(4,8)]),(3,[(4,6)]),(4,[(4,6)])]),(11,[(0,[(2,2)]),(1,[(2,3)]),(2,[(4,4)]),(3,[(5,4),(4,3)]),(4,[(5,4),(4,3)])]),(12,[(0,[(3,7)]),(1,[(2,3)]),(2,[(3,8)]),(3,[(4,9)]),(4,[(4,9)])]),(14,[(0,[(2,2)]),(1,[(1,3)]),(2,[(3,3)]),(3,[(4,8)]),(4,[(4,8)])]),(15,[(0,[(2,4)]),(1,[(2,2)]),(2,[(4,1)]),(3,[(5,5),(4,4)]),(4,[(4,5)])])]),(6,[(9,[(0,[(3,7)]),(1,[(3,5),(2,4)]),(2,[(4,6)]),(3,[(4,7)]),(4,[(5,7),(4,6)])]),(11,[(2,[(4,6)]),(3,[(5,6),(4,1)]),(4,[(5,6),(4,5)])]),(12,[(0,[(3,7)]),(1,[(2,4)]),(2,[(3,6)]),(3,[(4,12)]),(4,[(4,7)])]),(13,[(0,[(3,7)]),(1,[(2,4)]),(3,[(5,4)]),(4,[(5,9)])]),(14,[(2,[(3,6)]),(3,[(4,12)]),(4,[(4,6)])]),(15,[(0,[(2,2)]),(1,[(2,4)]),(3,[(4,6)]),(4,[(5,6),(4,4)])])]),(7,[(9,[(0,[(3,6)]),(1,[(3,6),(2,4)]),(2,[(4,7)]),(3,[(5,7),(4,6)]),(4,[(5,7),(4,5)])]),(10,[(2,[(5,12)])]),(11,[(0,[(2,1)]),(2,[(4,4)]),(3,[(5,7),(4,3)]),(4,[(5,7),(4,5)])]),(14,[(0,[(2,1)]),(2,[(3,4)]),(3,[(4,9)]),(4,[(4,10)])]),(15,[(0,[(2,3)]),(1,[(2,3)]),(2,[(4,4)]),(3,[(4,2)]),(4,[(4,3)])])]),(8,[(11,[(0,[(2,2)]),(1,[(2,2)]),(2,[(4,3)]),(3,[(5,6),(4,4)]),(4,[(5,6),(4,3)])]),(14,[(0,[(2,2)]),(2,[(3,12)]),(3,[(4,5)]),(4,[(4,5)])]),(15,[(0,[(2,2)]),(1,[(2,2)]),(2,[(4,7)]),(3,[(4,1)]),(4,[(4,2)])])])]
private noncomputable def certs_P08 := gC [(3,[(0,[(1,T),(2,F 2 0 [(18,2)]),(3,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 12 6 [(4,2),(7,4),(22,44),(28,36),(29,13)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 2 12 [(7,8),(22,110),(27,19),(31,13)]) (L 0 0 3 [(7,2),(19,6),(22,15),(28,15)]))) (I [(22,1),(23,1)])),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 6 (I [(7,1),(22,2),(25,1),(27,11)]) (L 76 32 54 [(7,36),(21,144),(29,23),(30,47)]) (H 7 7 (I [(27,1),(28,1)]) (L 0 2 12 [(7,8),(21,32),(29,7),(31,13)]) (F 0 2 [(21,3),(28,7)]))) (I [(22,1),(23,1)])),(5,L 0 8 4 [(3,7),(21,12)]),(6,L 0 8 4 [(3,7),(21,12)])]),(1,[(1,F 0 0 [(18,2)]),(2,L 0 9 12 [(3,9),(7,4),(22,36)]),(3,F 3 1 [(21,7)]),(4,F 3 1 [(21,7)]),(5,F 3 1 [(21,7)]),(6,F 3 1 [(21,7)])]),(2,[(1,T),(2,T),(3,L 0 0 3 [(7,7),(19,21)]),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 0 2 [(7,1),(9,2),(18,3),(22,22),(28,4),(29,3)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 10 [(7,5),(9,4),(18,15),(22,110),(27,31),(31,9)]) (F 0 0 [(9,1),(22,11),(28,7)]))) (I [(22,1),(23,1)])),(5,L 0 0 4 [(3,7),(9,4),(18,7),(22,44)]),(6,L 0 0 4 [(3,7),(9,4),(18,7),(22,44)]),(7,L 0 0 4 [(3,7),(9,4),(18,7),(22,44)]),(8,L 0 0 4 [(3,7),(9,4),(18,7),(22,44)])]),(3,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 6 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 0 2 [(7,3),(22,24),(29,2),(30,2)]) (H 7 7 (I [(27,1),(28,1)]) (L 0 0 154 [(7,88),(22,1958),(27,77),(31,210)]) (L 0 0 2 [(9,1),(22,24),(28,20)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 8 2 [(18,2),(22,16),(28,10),(29,5)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 6 4 [(18,4),(22,32),(27,15),(31,5)]) (H 7 7 (I [(28,1),(29,1)]) (F 0 1 [(22,7),(28,3),(32,1)]) (L 0 0 2 [(9,1),(22,12),(29,20)])))) (I [(22,1),(23,1)])),(6,L 0 0 2 [(3,5),(9,1),(22,12)]),(7,L 0 0 2 [(3,5),(9,1),(22,12)]),(8,L 0 0 2 [(3,5),(9,1),(22,12)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 6 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 0 33 [(7,22),(9,15),(22,407),(29,33),(30,24)]) (H 7 7 (I [(27,1),(28,1)]) (L 0 0 126 [(7,84),(9,18),(22,1512),(27,63),(31,154)]) (L 0 0 4 [(9,3),(22,48),(28,36)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 24 6 [(7,1),(9,2),(18,3),(22,44),(28,36),(29,15)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 10 4 [(18,4),(22,28),(27,11),(31,5)]) (H 7 7 (I [(28,1),(29,1)]) (F 0 2 [(22,6),(28,2),(32,1)]) (L 0 0 4 [(9,3),(22,20),(29,36)])))) (I [(22,1),(23,1)])),(6,L 0 0 4 [(3,9),(9,3),(22,20)]),(7,L 0 0 4 [(3,9),(9,3),(22,20)]),(8,L 0 0 4 [(3,9),(9,3),(22,20)])])]),(5,[(0,[(1,T),(2,F 2 0 [(7,1)]),(3,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 18 4 [(22,20),(28,10),(29,5)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 14 4 [(22,20),(27,5),(31,3)]) (F 0 2 [(22,5),(28,5)]))) (I [(22,1),(23,1)])),(4,F 2 5 [(19,3),(22,3)]),(5,F 2 5 [(19,3),(22,3)]),(6,F 2 5 [(19,3),(22,3)])]),(1,[(1,F 0 0 [(18,3)]),(2,F 3 0 [(19,1),(22,1)]),(3,F 3 2 [(19,1),(22,1)]),(4,F 3 2 [(19,1),(22,1)]),(5,F 3 2 [(19,1),(22,1)]),(6,F 3 2 [(19,1),(22,1)])]),(2,[(1,T),(2,T),(3,L 0 0 3 [(7,8),(19,27),(22,27)]),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 2 0 2 [(4,8),(22,18),(28,15),(29,7)]) (H 5 5 (I [(27,1),(28,1)]) (F 0 1 [(9,1),(22,8),(29,11),(30,3)]) (H 6 6 (I [(28,1),(29,1)]) (V 9 3 (V 11 0 (L 0 0 7 [(7,5),(22,49),(28,8),(32,11),(33,15),(34,9)]) (L 0 0 2 [(22,14),(28,13),(32,1),(34,6)])) (V 12 1 (V 9 4 (V 11 0 (H7 6 6 (I [(28,1),(37,1)]) (L 0 0 2 [(22,14),(28,2),(34,4),(35,4),(36,2),(37,1),(39,3)]) (F 0 0 [(22,7),(28,1),(33,1),(37,8)])) (F 0 0 [(22,7),(28,9),(33,1),(36,5)])) (V 9 5 (V 12 0 (V 11 0 (H7 6 6 (I [(28,1),(39,1)]) (L 0 0 2 [(22,14),(28,2),(36,4),(37,4),(38,2),(39,1),(41,3)]) (L 0 0 2 [(9,1),(22,14),(35,5),(39,18)])) (F 0 0 [(22,7),(29,9),(35,1),(38,5)])) (I [(9,1),(35,3),(37,3)])) (I [(9,1),(36,3)]))) (I [(9,1),(33,3),(34,3)]))) (F 0 0 [(19,1),(22,7),(29,8)])))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 2 0 2 [(4,8),(22,18),(28,15),(29,7)]) (F 0 0 [(19,1),(22,7),(27,8)])) (I [(22,1),(23,1)])),(6,L 0 0 12 [(3,27),(9,5),(22,84)]),(7,L 0 0 12 [(3,27),(9,5),(22,84)]),(8,L 0 0 12 [(3,27),(9,5),(22,84)])]),(3,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 9 3 [(7,5),(19,2),(22,27),(28,23),(29,8)]) (F 0 0 [(7,1),(19,3),(22,9),(27,6)])) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 4 2 [(6,8),(21,4),(28,12),(29,5)]) (F 0 0 [(7,1),(19,3),(21,2),(27,6)])) (I [(22,1),(23,1)])),(6,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)]),(7,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)]),(8,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 18 6 [(7,10),(19,10),(22,54),(28,34),(29,13)]) (F 0 0 [(7,1),(19,3),(22,9),(27,6)])) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 4 2 [(6,8),(21,4),(28,12),(29,5)]) (F 0 0 [(7,1),(19,3),(21,2),(27,6)])) (I [(22,1),(23,1)])),(6,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)]),(7,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)]),(8,L 0 3 3 [(3,5),(7,3),(19,7),(21,6)])])]),(6,[(0,[(1,T),(2,F 0 0 [(7,1),(22,3)]),(3,A 0 7),(4,A 0 7),(5,A 0 7),(6,A 0 7)]),(1,[(1,T),(2,A 0 4),(3,A 0 5),(4,A 0 5),(5,A 0 5),(6,A 0 5)]),(2,[(1,T),(2,T),(3,F 0 0 [(7,2),(22,6)]),(4,F 0 0 [(3,2),(22,6)]),(5,F 0 0 [(3,2),(22,6)]),(6,F 0 0 [(3,2),(22,6)]),(7,F 0 0 [(3,2),(22,6)]),(8,F 0 0 [(3,2),(22,6)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,1),(7,5),(9,6),(18,18),(22,36)]),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 33 33 [(7,55),(18,33),(22,264),(25,18)]) (I [(22,1),(23,1)])),(6,L 0 3 3 [(3,6),(7,5),(18,3),(22,24)]),(7,L 0 3 3 [(3,6),(7,5),(18,3),(22,24)]),(8,L 0 3 3 [(3,6),(7,5),(18,3),(22,24)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,5),(7,1),(9,1),(22,21)]),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 924 924 [(7,77),(21,1716),(25,504)]) (I [(22,1),(23,1)])),(6,L 0 2 2 [(3,4),(7,1),(21,1)]),(7,L 0 2 2 [(3,4),(7,1),(21,1)]),(8,L 0 2 2 [(3,4),(7,1),(21,1)])])]),(7,[(0,[(1,T),(2,F 1 0 [(7,1)]),(3,A 1 5),(4,A 1 5),(5,A 1 5),(6,A 1 5)]),(1,[(1,T),(2,A 0 4),(3,A 0 6),(4,A 0 6),(5,A 0 6),(6,A 0 6)]),(2,[(1,T),(2,T),(3,F 0 0 [(18,4)]),(4,L 0 0 3 [(3,4),(9,3),(22,21)]),(5,F 4 0 [(9,1),(21,5)]),(6,F 4 0 [(9,1),(21,5)]),(7,F 4 0 [(9,1),(21,5)]),(8,F 4 0 [(9,1),(21,5)])]),(3,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(9,1),(18,6),(22,6)]),(5,L 0 0 3 [(3,7),(18,6),(22,21)]),(6,L 0 0 3 [(3,7),(18,6),(22,21)]),(7,L 0 0 3 [(3,7),(18,6),(22,21)]),(8,L 0 0 3 [(3,7),(18,6),(22,21)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,5),(18,15),(22,15)]),(5,L 0 0 3 [(3,7),(18,9),(22,21)]),(6,L 0 0 3 [(3,7),(18,9),(22,21)]),(7,L 0 0 3 [(3,7),(18,9),(22,21)]),(8,L 0 0 3 [(3,7),(18,9),(22,21)])])]),(8,[(0,[(1,T),(2,A 2 0),(3,A 2 0),(4,A 2 0),(5,A 2 0),(6,A 2 0)]),(1,[(1,T),(2,A 2 0),(3,A 2 0),(4,A 2 0),(5,A 2 0),(6,A 2 0)]),(2,[(1,T),(2,T),(3,F 0 0 [(18,12)]),(4,F 3 0 [(7,2),(18,3)]),(5,F 3 0 [(7,2),(18,3)]),(6,F 3 0 [(7,2),(18,3)]),(7,F 3 0 [(7,2),(18,3)]),(8,F 3 0 [(7,2),(18,3)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 2 [(2,5),(3,1),(18,2)]),(5,L 0 0 2 [(2,9),(3,1)]),(6,L 0 0 2 [(2,9),(3,1)]),(7,L 0 0 2 [(2,9),(3,1)]),(8,L 0 0 2 [(2,9),(3,1)])]),(4,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(18,2)]),(5,F 0 0 [(2,3),(3,1)]),(6,F 0 0 [(2,3),(3,1)]),(7,F 0 0 [(2,3),(3,1)]),(8,F 0 0 [(2,3),(3,1)])])])]
set_option maxRecDepth 2000000 in
private lemma rows_ok_P08 : k7Max4RowsOk 13 w15_P08 sz15_P08 h4_P08 n4_P08 Dm_P08 al_P08 pg_P08 X_P08 M_P08 = true := rfl
set_option maxRecDepth 2000000 in
private lemma caps_ok_P08 : k7Max4FarkasCapsOk 12 13 6 13 w15_P08 sz15_P08 Dm_P08 M_P08 certs_P08 = true := rfl
private noncomputable def w15_P13 : ℕ → ℕ := fun c => lget 0 c [10, 3, 3, 3, 3]
private noncomputable def sz15_P13 : ℕ → ℕ := fun c => lget 0 c [3, 1, 1, 1, 1]
private noncomputable def h4_P13 : ℕ → Bool := fun c => lget false c [true,false,false,false,false]
private noncomputable def n4_P13 : ℕ → Bool := fun c => lget false c [true,true,true,true,true]
private noncomputable def Dm_P13 : ℕ → ℕ := fun m => lkp 1 m [(3,12),(5,12),(6,12),(7,12),(8,12)]
private noncomputable def al_P13 := gBit [(3,[(5,[(0,30)]),(6,[(0,30)]),(7,[(0,30)]),(9,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(2,28),(4,26),(8,22),(16,14)])]),(5,[(7,[(0,30)]),(8,[(0,30)]),(9,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(2,28),(4,26),(8,22),(16,14)])]),(6,[(9,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(13,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(2,28),(4,26),(8,22),(16,14)])]),(7,[(9,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(10,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(14,[(0,30)]),(15,[(1,30),(2,28),(4,26),(8,22),(16,14)])]),(8,[(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(14,[(0,30)]),(15,[(1,30),(2,28),(4,26),(8,22),(16,14)])])]
private noncomputable def pg_P13 := gBit []
private noncomputable def X_P13 := gX [(3,[(5,[(0,[0,12,12,12,12])]),(6,[(0,[0,12,12,4,8])]),(7,[(0,[0,12,12,10,2])]),(9,[(1,[0,4,8,4,8]),(2,[0,0,8,8,8]),(4,[0,8,0,8,8]),(8,[0,8,8,0,8]),(16,[0,8,8,8])]),(11,[(1,[0,4,1,4,3]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(12,[(0,[0,12,12,10,2])]),(14,[(0,[0,12,5,4,3])]),(15,[(1,[0,4,4,0,4]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])])]),(5,[(7,[(0,[0,10,10,8,8])]),(8,[(0,[0,7,3,7,7])]),(9,[(1,[0,9,6,3,6]),(2,[0,0,10,7,7]),(4,[0,10,0,7,7]),(8,[0,10,7,0,7]),(16,[0,10,7,7])]),(11,[(1,[0,0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(12,[(0,[0,10,10,8,8])]),(14,[(0,[0,4,8,6,6])]),(15,[(1,[0,4,1,4,3]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])])]),(6,[(9,[(1,[0,7,5,6,6]),(2,[0,0,10,7,7]),(4,[0,10,0,7,7]),(8,[0,10,7,0,7]),(16,[0,10,7,7])]),(11,[(1,[0,0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(12,[(0,[0,12,12,5,7])]),(13,[(0,[0,6,3,8,7])]),(14,[(0,[0,6,9,4,5])]),(15,[(1,[0,12]),(2,[0,0,12]),(4,[0,12]),(8,[0,12]),(16,[0,0,12])])]),(7,[(9,[(1,[0,7,6,4,7]),(2,[0,0,10,7,7]),(4,[0,10,0,7,7]),(8,[0,10,7,0,7]),(16,[0,10,7,7])]),(10,[(1,[0,0,6,0,6]),(2,[0,0,6,6]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])]),(11,[(1,[0,4,3,4,1]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(14,[(0,[0,12,0,12])]),(15,[(1,[0,4,4,4]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])])]),(8,[(11,[(1,[0,4,4,3,1]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(14,[(0,[0,12,0,0,12])]),(15,[(1,[0,3,4,4,1]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])])])]
private noncomputable def M_P13 := gM [(3,[(5,[(1,[(7,12)]),(2,[(6,12)]),(3,[(5,12)]),(4,[(4,12)])]),(6,[(1,[(7,12)]),(2,[(6,12)]),(3,[(5,4)]),(4,[(5,8)])]),(7,[(1,[(6,12)]),(2,[(5,12)]),(3,[(4,10)]),(4,[(4,2)])]),(9,[(1,[(6,8),(5,4)]),(2,[(4,8)]),(3,[(5,8),(4,4)]),(4,[(4,8)])]),(11,[(1,[(4,4)]),(2,[(5,4),(4,1)]),(3,[(4,4)]),(4,[(5,4),(4,3)])]),(12,[(1,[(6,12)]),(2,[(5,12)]),(3,[(4,10)]),(4,[(4,2)])]),(14,[(1,[(5,12)]),(2,[(4,5)]),(3,[(4,4)]),(4,[(4,3)])]),(15,[(1,[(4,4)]),(2,[(4,4)]),(3,[(5,4)]),(4,[(4,4)])])]),(5,[(7,[(1,[(6,10)]),(2,[(5,10)]),(3,[(4,8)]),(4,[(4,8)])]),(8,[(1,[(6,7)]),(2,[(5,3)]),(3,[(5,7)]),(4,[(5,7)])]),(9,[(1,[(6,10),(5,9)]),(2,[(6,10),(5,7),(4,6)]),(3,[(5,7),(4,3)]),(4,[(5,7),(4,6)])]),(11,[(1,[(5,4)]),(2,[(4,4)]),(3,[(4,4)]),(4,[(4,4)])]),(12,[(1,[(6,10)]),(2,[(5,10)]),(3,[(4,8)]),(4,[(4,8)])]),(14,[(1,[(5,4)]),(2,[(4,8)]),(3,[(4,6)]),(4,[(4,6)])]),(15,[(1,[(4,4)]),(2,[(5,4),(4,1)]),(3,[(4,4)]),(4,[(5,4),(4,3)])])]),(6,[(9,[(1,[(6,10),(5,7)]),(2,[(6,10),(5,7),(4,5)]),(3,[(5,7),(4,6)]),(4,[(5,7),(4,6)])]),(11,[(1,[(5,4)]),(2,[(4,4)]),(3,[(4,4)]),(4,[(4,4)])]),(12,[(1,[(6,12)]),(2,[(5,12)]),(3,[(4,5)]),(4,[(4,7)])]),(13,[(1,[(6,6)]),(2,[(5,3)]),(3,[(5,8)]),(4,[(5,7)])]),(14,[(1,[(5,6)]),(2,[(4,9)]),(3,[(4,4)]),(4,[(4,5)])]),(15,[(1,[(4,12)]),(2,[(5,12)])])]),(7,[(9,[(1,[(6,10),(5,7)]),(2,[(6,10),(5,7),(4,6)]),(3,[(5,7),(4,4)]),(4,[(4,7)])]),(10,[(2,[(5,6)]),(3,[(6,6)]),(4,[(5,6)])]),(11,[(1,[(4,4)]),(2,[(5,4),(4,3)]),(3,[(4,4)]),(4,[(5,4),(4,1)])]),(14,[(1,[(5,12)]),(3,[(4,12)])]),(15,[(1,[(4,4)]),(2,[(4,4)]),(3,[(4,4)]),(4,[(5,4)])])]),(8,[(11,[(1,[(4,4)]),(2,[(4,4)]),(3,[(5,4),(4,3)]),(4,[(5,4),(4,1)])]),(14,[(1,[(5,12)]),(4,[(4,12)])]),(15,[(1,[(5,4),(4,3)]),(2,[(4,4)]),(3,[(4,4)]),(4,[(5,4),(4,1)])])])]
private noncomputable def certs_P13 := gC [(3,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(22,16)]),(5,L 0 0 3 [(3,4),(7,2),(18,18),(22,16)]),(6,L 0 0 3 [(3,4),(9,4),(10,20),(18,4),(22,52)]),(7,L 0 0 3 [(3,4),(9,4),(10,20),(18,4),(22,16)]),(8,L 0 0 3 [(3,4),(9,4),(10,20),(18,4),(22,16)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,1),(9,7),(18,12),(22,32)]),(5,L 0 0 3 [(3,4),(9,4),(10,20),(22,52)]),(6,L 0 0 3 [(3,4),(9,4),(10,16),(12,4),(22,16)]),(7,L 0 0 3 [(3,4),(9,4),(10,16),(12,4),(22,16)]),(8,L 0 0 3 [(3,4),(9,4),(10,16),(12,4),(22,16)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(10,18),(22,34)]),(5,L 0 0 3 [(3,4),(9,4),(10,14),(22,34)]),(6,L 0 0 3 [(3,4),(9,4),(10,14),(22,34)]),(7,L 0 0 3 [(3,4),(9,4),(10,14),(22,34)]),(8,L 0 0 3 [(3,4),(9,4),(10,14),(22,34)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,3),(9,5),(10,4),(22,36)]),(5,L 0 0 3 [(3,4),(9,4),(10,4),(22,12)]),(6,L 0 0 3 [(3,4),(9,4),(10,4),(22,12)]),(7,L 0 0 3 [(3,4),(9,4),(10,4),(22,12)]),(8,L 0 0 3 [(3,4),(9,4),(10,4),(22,12)])])]),(5,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,F 0 0 [(7,2)]),(5,L 0 15 3 [(3,4),(22,16)]),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 16 4 [(9,2),(22,12),(28,26),(29,11)]) (F 0 0 [(22,3),(27,10)])) (I [(22,1),(23,1)])),(7,L 0 18 3 [(3,4),(19,14),(22,9)]),(8,L 0 18 3 [(3,4),(19,14),(22,9)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 6 3 [(3,4),(18,12),(22,16)]),(5,L 0 9 3 [(3,4),(10,12),(19,2),(22,21)]),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 16 4 [(9,2),(18,14),(22,28),(28,26),(29,11)]) (F 0 0 [(22,7),(27,10)])) (I [(22,1),(23,1)])),(7,L 0 18 3 [(3,4),(10,12),(19,2),(22,21)]),(8,L 0 18 3 [(3,4),(10,12),(19,2),(22,21)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(10,8),(22,24)]),(5,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(6,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(7,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(8,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 6 3 [(3,4),(10,6),(19,2),(22,24)]),(5,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(6,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(7,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)]),(8,L 0 9 3 [(3,4),(10,6),(19,2),(22,3)])])]),(6,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,F 0 0 [(7,6),(22,18)]),(5,L 0 0 3 [(3,4),(7,11),(9,3),(22,54)]),(6,L 0 18 3 [(3,4),(7,5),(22,27)]),(7,L 0 18 3 [(3,4),(7,5),(22,27)]),(8,L 0 18 3 [(3,4),(7,5),(22,27)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(9,1),(18,15),(22,15)]),(5,L 0 18 6 [(3,8),(7,19),(22,81)]),(6,L 0 18 6 [(3,8),(7,13),(9,6),(22,81)]),(7,L 0 18 6 [(3,8),(7,13),(9,6),(22,81)]),(8,L 0 18 6 [(3,8),(7,13),(9,6),(22,81)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(9,2),(22,18)]),(5,L 0 9 3 [(3,4),(21,3)]),(6,L 0 9 3 [(3,4),(21,3)]),(7,L 0 9 3 [(3,4),(21,3)]),(8,L 0 9 3 [(3,4),(21,3)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,1),(9,2),(22,21)]),(5,L 0 9 3 [(3,4),(18,3)]),(6,L 0 9 3 [(3,4),(18,3)]),(7,L 0 9 3 [(3,4),(18,3)]),(8,L 0 9 3 [(3,4),(18,3)])])]),(7,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(22,12)]),(5,L 0 0 3 [(3,4),(9,3),(18,24),(22,21)]),(6,L 0 0 3 [(3,4),(9,6),(18,24),(22,30)]),(7,L 0 0 3 [(3,4),(9,6),(18,24),(22,30)]),(8,L 0 0 3 [(3,4),(9,6),(18,24),(22,30)])]),(2,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(9,1),(22,6)]),(5,L 0 9 3 [(3,4),(22,3)]),(6,L 0 12 3 [(3,4),(9,2),(22,12)]),(7,L 0 12 3 [(3,4),(9,2),(22,12)]),(8,L 0 12 3 [(3,4),(9,2),(22,12)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(7,2),(18,18),(22,12)]),(5,L 0 0 3 [(3,4),(9,3),(18,24),(22,21)]),(6,L 0 9 3 [(3,4),(18,24),(22,3)]),(7,L 0 9 3 [(3,4),(18,24),(22,3)]),(8,L 0 9 3 [(3,4),(18,24),(22,3)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,1),(9,6),(22,21)]),(5,L 0 9 3 [(3,4),(22,3)]),(6,L 0 9 3 [(3,4),(22,3)]),(7,L 0 9 3 [(3,4),(22,3)]),(8,L 0 9 3 [(3,4),(22,3)])])]),(8,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,F 1 0 [(3,1)]),(5,L 0 0 3 [(3,4),(7,2),(18,18)]),(6,L 0 0 3 [(3,4),(7,2),(18,18)]),(7,L 0 0 3 [(3,4),(7,2),(18,18)]),(8,L 0 0 3 [(3,4),(7,2),(18,18)])]),(2,[(1,T),(2,T),(3,T),(4,A 4 0),(5,A 4 0),(6,A 4 0),(7,A 4 0),(8,A 4 0)]),(3,[(1,T),(2,T),(3,T),(4,L 6 0 2 [(7,1)]),(5,A 4 0),(6,A 4 0),(7,A 4 0),(8,A 4 0)]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 6 [(3,2),(7,1),(18,63)]),(5,L 0 0 3 [(3,4),(7,2),(18,18)]),(6,L 0 0 3 [(3,4),(7,2),(18,18)]),(7,L 0 0 3 [(3,4),(7,2),(18,18)]),(8,L 0 0 3 [(3,4),(7,2),(18,18)])])])]
set_option maxRecDepth 2000000 in
private lemma rows_ok_P13 : k7Max4RowsOk 13 w15_P13 sz15_P13 h4_P13 n4_P13 Dm_P13 al_P13 pg_P13 X_P13 M_P13 = true := rfl
set_option maxRecDepth 2000000 in
private lemma caps_ok_P13 : k7Max4FarkasCapsOk 12 13 6 15 w15_P13 sz15_P13 Dm_P13 M_P13 certs_P13 = true := rfl
private noncomputable def w15_P14 : ℕ → ℕ := fun c => lget 0 c [9, 4, 3, 3, 3]
private noncomputable def sz15_P14 : ℕ → ℕ := fun c => lget 0 c [3, 1, 1, 1, 1]
private noncomputable def h4_P14 : ℕ → Bool := fun c => lget false c [false,true,false,false,false]
private noncomputable def n4_P14 : ℕ → Bool := fun c => lget false c [true,false,true,true,true]
private noncomputable def Dm_P14 : ℕ → ℕ := fun m => lkp 1 m [(3,12),(5,12),(6,12),(7,12),(8,12)]
private noncomputable def al_P14 := gBit [(3,[(5,[(0,31)]),(6,[(0,30)]),(7,[(0,30)]),(9,[(1,30),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(4,26),(8,22),(16,14)])]),(5,[(7,[(0,30)]),(8,[(0,30)]),(9,[(1,30),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(4,26),(8,22),(16,14)])]),(6,[(9,[(1,30),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(12,[(0,30)]),(13,[(0,30)]),(14,[(0,30)]),(15,[(1,30),(4,26),(8,22),(16,14)])]),(7,[(9,[(1,30),(4,26),(8,22),(16,14)]),(10,[(1,30),(4,26),(8,22),(16,14)]),(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(14,[(0,30)]),(15,[(1,30),(4,26),(8,22),(16,14)])]),(8,[(11,[(1,30),(2,28),(4,26),(8,22),(16,14)]),(14,[(0,30)]),(15,[(1,30),(4,26),(8,22),(16,14)])])]
private noncomputable def pg_P14 := gBit []
private noncomputable def X_P14 := gX [(3,[(5,[(0,[0,12,12,12,12])]),(6,[(0,[0,12,12,6,6])]),(7,[(0,[0,9,10,8,9])]),(9,[(1,[0,5,6,7,6]),(4,[0,8,0,8,8]),(8,[0,8,8,0,8]),(16,[0,8,8,8])]),(11,[(1,[0,2,4,3,3]),(2,[0,0,4,4,4]),(4,[0,4,0,4,4]),(8,[0,4,4,0,4]),(16,[0,4,4,4])]),(12,[(0,[0,11,11,7,7])]),(14,[(0,[0,10,7,3,4])]),(15,[(1,[0,5,3,2,2]),(4,[0,5,0,3,4]),(8,[0,5,3,0,4]),(16,[0,5,4,3])])]),(5,[(7,[(0,[0,11,8,9,8])]),(8,[(0,[0,0,9,7,8])]),(9,[(1,[0,7,7,4,6]),(4,[0,10,0,7,7]),(8,[0,10,7,0,7]),(16,[0,10,7,7])]),(11,[(1,[0,2,0,5,5]),(2,[0,0,2,5,5]),(4,[0,2,0,5,5]),(8,[0,2,5,0,5]),(16,[0,2,5,5])]),(12,[(0,[0,11,8,8,9])]),(14,[(0,[0,4,6,8,6])]),(15,[(1,[0,3,4,0,5]),(4,[0,3,0,4,5]),(8,[0,3,4,0,5]),(16,[0,3,4,5])])]),(6,[(9,[(1,[0,9,5,6,4]),(4,[0,12,0,6,6]),(8,[0,12,6,0,6]),(16,[0,12,6,6])]),(11,[(1,[0,0,6,4,2]),(2,[0,0,5,1,6]),(4,[0,1,0,5,6]),(8,[0,1,5,0,6]),(16,[0,1,5,6])]),(12,[(0,[0,12,6,6,12])]),(13,[(0,[0,0,10,10,4])]),(14,[(0,[0,1,6,6,11])]),(15,[(1,[0,0,6,6]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])])]),(7,[(9,[(1,[0,7,6,5,6]),(4,[0,10,0,7,7]),(8,[0,10,7,0,7]),(16,[0,10,7,7])]),(10,[(1,[0,0,4,4,4]),(4,[0,0,0,6,6]),(8,[0,0,6,0,6]),(16,[0,0,6,6])]),(11,[(1,[0,2,3,4,3]),(2,[0,0,2,5,5]),(4,[0,2,0,5,5]),(8,[0,2,5,0,5]),(16,[0,2,5,5])]),(14,[(0,[0,3,7,7,7])]),(15,[(1,[0,3,2,3,4]),(4,[0,2,0,5,5]),(8,[0,2,5,0,5]),(16,[0,2,5,5])])]),(8,[(11,[(1,[0,0,5,3,4]),(2,[0,0,2,5,5]),(4,[0,2,0,5,5]),(8,[0,2,5,0,5]),(16,[0,2,5,5])]),(14,[(0,[0,12,0,11,1])]),(15,[(1,[0,7,1,2,2]),(4,[0,9,0,1,2]),(8,[0,9,1,0,2]),(16,[0,9,1,2])])])]
private noncomputable def M_P14 := gM [(3,[(5,[(1,[(5,12)]),(2,[(5,12)]),(3,[(4,12)]),(4,[(4,12)])]),(6,[(1,[(6,12)]),(2,[(6,12)]),(3,[(5,6)]),(4,[(5,6)])]),(7,[(1,[(5,9)]),(2,[(5,10)]),(3,[(4,8)]),(4,[(4,9)])]),(9,[(1,[(5,8),(4,5)]),(2,[(5,8),(4,6)]),(3,[(5,8),(4,7)]),(4,[(5,8),(4,6)])]),(11,[(1,[(4,4),(3,2)]),(2,[(4,4)]),(3,[(5,4),(4,3)]),(4,[(5,4),(4,3)])]),(12,[(1,[(5,11)]),(2,[(5,11)]),(3,[(4,7)]),(4,[(4,7)])]),(14,[(1,[(4,10)]),(2,[(4,7)]),(3,[(4,3)]),(4,[(4,4)])]),(15,[(1,[(3,5)]),(2,[(5,4),(4,3)]),(3,[(5,3),(4,2)]),(4,[(5,4),(4,2)])])]),(5,[(7,[(1,[(5,11)]),(2,[(5,8)]),(3,[(4,9)]),(4,[(4,8)])]),(8,[(2,[(5,9)]),(3,[(5,7)]),(4,[(5,8)])]),(9,[(1,[(5,10),(4,7)]),(2,[(4,7)]),(3,[(5,7),(4,4)]),(4,[(5,7),(4,6)])]),(11,[(1,[(3,2)]),(2,[(5,5)]),(3,[(4,5)]),(4,[(4,5)])]),(12,[(1,[(5,11)]),(2,[(5,8)]),(3,[(4,8)]),(4,[(4,9)])]),(14,[(1,[(4,4)]),(2,[(4,6)]),(3,[(4,8)]),(4,[(4,6)])]),(15,[(1,[(3,3)]),(2,[(4,4)]),(3,[(5,5)]),(4,[(4,5)])])]),(6,[(9,[(1,[(5,12),(4,9)]),(2,[(5,6),(4,5)]),(3,[(4,6)]),(4,[(5,6),(4,4)])]),(11,[(1,[(4,1)]),(2,[(4,6)]),(3,[(5,6),(4,4)]),(4,[(5,6),(4,2)])]),(12,[(1,[(5,12)]),(2,[(5,6)]),(3,[(4,6)]),(4,[(4,12)])]),(13,[(2,[(5,10)]),(3,[(5,10)]),(4,[(5,4)])]),(14,[(1,[(4,1)]),(2,[(4,6)]),(3,[(4,6)]),(4,[(4,11)])]),(15,[(2,[(4,6)]),(3,[(4,6)]),(4,[(5,6)])])]),(7,[(9,[(1,[(5,10),(4,7)]),(2,[(5,7),(4,6)]),(3,[(5,7),(4,5)]),(4,[(5,7),(4,6)])]),(10,[(2,[(6,6),(5,4)]),(3,[(6,6),(5,4)]),(4,[(6,6),(5,4)])]),(11,[(1,[(3,2)]),(2,[(5,5),(4,3)]),(3,[(5,5),(4,4)]),(4,[(5,5),(4,3)])]),(14,[(1,[(4,3)]),(2,[(4,7)]),(3,[(4,7)]),(4,[(4,7)])]),(15,[(1,[(3,3)]),(2,[(5,5),(4,2)]),(3,[(5,5),(4,3)]),(4,[(5,5),(4,4)])])]),(8,[(11,[(1,[(4,2)]),(2,[(4,5)]),(3,[(5,5),(4,3)]),(4,[(5,5),(4,4)])]),(14,[(1,[(4,12)]),(3,[(4,11)]),(4,[(4,1)])]),(15,[(1,[(4,9),(3,7)]),(2,[(4,1)]),(3,[(4,2)]),(4,[(4,2)])])])]
private noncomputable def certs_P14 := gC [(3,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,L 0 0 6 [(3,4),(7,11),(22,16)]),(4,L 0 0 6 [(3,8),(7,5),(9,2),(18,21),(22,40)]),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 0 2 [(4,8),(6,12),(22,34),(28,19),(29,9)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 0 6 [(7,10),(9,8),(18,6),(22,86),(29,51),(30,15)]) (L 0 0 4 [(9,3),(10,13),(18,4),(22,48),(28,23)]))) (I [(22,1),(23,1)])),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 8 2 2 [(4,6),(6,12),(22,10),(28,27),(29,9)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 0 6 [(7,10),(9,8),(18,6),(22,14),(29,51),(30,15)]) (L 0 0 4 [(9,3),(10,13),(18,4),(28,23)]))) (I [(22,1),(23,1)])),(7,L 0 0 6 [(3,9),(9,7),(10,18),(18,15),(22,10)]),(8,L 0 0 6 [(3,9),(9,7),(10,18),(18,15),(22,10)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(9,2),(18,9),(22,24)]),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (F 0 4 [(7,1),(22,10),(28,8),(29,3)]) (L 0 0 2 [(9,1),(10,7),(22,24),(27,13)])) (I [(22,1),(23,1)])),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (L 0 18 7 [(3,1),(10,21),(22,14),(26,5)]) (I [(22,1),(23,1)])),(7,L 0 11 4 [(3,7),(10,12),(22,3)]),(8,L 0 11 4 [(3,7),(10,12),(22,3)])]),(3,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 4 2 [(4,4),(22,20),(28,14),(29,5)]) (H 6 6 (I [(27,1),(28,1)]) (L 0 0 7 [(9,3),(22,84),(27,16),(31,8)]) (F 0 0 [(9,1),(10,4),(22,12),(28,4)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (L 0 12 5 [(10,4),(22,30),(26,4)]) (I [(22,1),(23,1)])),(6,L 0 12 3 [(3,4),(10,8),(22,18)]),(7,L 0 12 3 [(3,4),(10,8),(22,18)]),(8,L 0 12 3 [(3,4),(10,8),(22,18)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (F 0 2 [(4,1),(6,2),(22,10),(28,9),(29,3)]) (L 0 0 4 [(9,3),(10,21),(22,48),(27,15)])) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 8 2 [(6,2),(22,14),(28,12),(29,5)]) (F 0 3 [(10,4),(22,6),(27,5)])) (I [(22,1),(23,1)])),(6,L 0 9 3 [(3,5),(10,7),(22,18)]),(7,L 0 9 3 [(3,5),(10,7),(22,18)]),(8,L 0 9 3 [(3,5),(10,7),(22,18)])])]),(5,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,L 0 0 6 [(3,4),(7,5),(22,16)]),(4,L 0 0 3 [(3,2),(9,5),(18,6),(22,8)]),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 2 [(4,10),(7,2),(22,22),(28,23),(29,9)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 18 6 [(4,22),(7,2),(22,66),(29,95),(30,23)]) (H 6 6 (I [(28,1),(29,1)]) (H7 6 6 (I [(28,1),(33,1)]) (V 14 0 (V 9 3 (L 0 0 4 [(7,6),(22,44),(28,9),(32,9),(34,10),(37,14)]) (V 12 1 (L 0 0 12 [(9,14),(22,132),(28,35),(32,27),(34,38),(36,24),(38,12)]) (I [(9,1),(37,3),(38,3)]))) (L 0 0 6 [(7,2),(22,66),(28,14),(33,37),(35,3),(36,36)])) (F 0 0 [(10,1),(22,11),(28,3),(33,7)])) (F 0 0 [(10,1),(22,11),(29,10)])))) (I [(22,1),(23,1)])),(6,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 2 [(4,10),(7,2),(22,22),(28,23),(29,9)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 18 6 [(4,22),(7,2),(22,66),(29,95),(30,23)]) (F 0 0 [(10,1),(22,11),(28,10)]))) (I [(22,1),(23,1)])),(7,L 0 0 6 [(3,15),(9,5),(10,6),(22,66)]),(8,L 0 0 6 [(3,15),(9,5),(10,6),(22,66)])]),(2,[(1,T),(2,T),(3,T),(4,F 0 7 [(18,6)]),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 5 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 12 6 [(7,2),(21,2),(28,14),(29,11)]) (F 0 0 [(10,1),(21,1),(27,7)])) (I [(22,1),(23,1)])),(6,L 0 6 3 [(3,5),(10,3),(19,1),(21,3)]),(7,L 0 6 3 [(3,5),(10,3),(19,1),(21,3)]),(8,L 0 6 3 [(3,5),(10,3),(19,1),(21,3)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 9 [(3,15),(7,2),(10,21),(22,81)]),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 4 2 [(6,6),(22,6),(28,5),(29,5)]) (H 5 5 (I [(27,1),(28,1)]) (F 0 2 [(7,1),(22,2),(29,5),(30,2)]) (F 0 0 [(10,1),(19,1),(22,2),(28,7)]))) (I [(22,1),(23,1)])),(6,F 0 1 [(3,2),(10,1),(18,1),(22,2)]),(7,F 0 1 [(3,2),(10,1),(18,1),(22,2)]),(8,F 0 1 [(3,2),(10,1),(18,1),(22,2)])]),(4,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 2 2 [(7,2),(22,16),(23,1),(29,3)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 2 2 [(7,2),(22,16),(29,5),(30,3)]) (L 0 0 3 [(7,1),(10,6),(22,24),(28,18)]))) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,2),(23,6)]) (H 4 4 (I [(7,1),(22,2),(25,1),(27,11)]) (L 0 6 3 [(7,2),(22,1),(29,5)]) (H 5 5 (I [(27,1),(28,1)]) (L 0 6 3 [(7,2),(22,1),(29,10),(30,5)]) (L 0 0 3 [(7,1),(10,3),(28,21)]))) (I [(22,1),(23,1)])),(6,L 0 18 9 [(3,15),(7,2),(10,12)]),(7,L 0 18 9 [(3,15),(7,2),(10,12)]),(8,L 0 18 9 [(3,15),(7,2),(10,12)])])]),(6,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,1),(9,8),(22,27)]),(5,L 0 0 3 [(3,1),(9,11),(22,36)]),(6,L 0 0 3 [(3,1),(9,11),(22,36)]),(7,L 0 0 3 [(3,1),(9,11),(22,36)]),(8,L 0 0 3 [(3,1),(9,11),(22,36)])]),(2,[(1,T),(2,T),(3,T),(4,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 0 11 [(7,6),(22,84),(25,6)]) (I [(22,1),(23,1)])),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 0 11 [(7,6),(21,26),(25,6)]) (I [(22,1),(23,1)])),(6,F 0 0 [(3,2),(7,1),(21,1)]),(7,F 0 0 [(3,2),(7,1),(21,1)]),(8,F 0 0 [(3,2),(7,1),(21,1)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 6 3 [(3,4),(7,2),(22,18)]),(5,H 4 12 (I [(3,2),(7,1),(22,3),(23,6)]) (L 0 0 11 [(7,6),(21,26),(25,6)]) (I [(22,1),(23,1)])),(6,F 0 0 [(3,2),(7,1),(21,1)]),(7,F 0 0 [(3,2),(7,1),(21,1)]),(8,F 0 0 [(3,2),(7,1),(21,1)])]),(4,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,2),(7,8),(9,2),(18,3),(22,36)]),(5,F 0 0 [(3,2),(7,2),(22,8)]),(6,F 0 0 [(3,2),(7,2),(22,8)]),(7,F 0 0 [(3,2),(7,2),(22,8)]),(8,F 0 0 [(3,2),(7,2),(22,8)])])]),(7,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,L 0 0 6 [(3,4),(7,5),(22,12)]),(4,L 0 0 3 [(3,2),(9,5),(18,3),(22,21)]),(5,L 0 0 3 [(3,2),(9,8),(18,3),(22,30)]),(6,L 0 0 3 [(3,2),(9,8),(18,3),(22,30)]),(7,L 0 0 3 [(3,2),(9,8),(18,3),(22,30)]),(8,L 0 0 3 [(3,2),(9,8),(18,3),(22,30)])]),(2,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(9,1),(18,4),(22,6)]),(5,L 0 6 3 [(3,5),(18,6),(22,9)]),(6,L 0 6 3 [(3,5),(18,6),(22,3)]),(7,L 0 6 3 [(3,5),(18,6),(22,3)]),(8,L 0 6 3 [(3,5),(18,6),(22,3)])]),(3,[(1,T),(2,T),(3,T),(4,L 0 0 3 [(3,4),(9,1),(18,9),(22,15)]),(5,L 0 6 3 [(3,5),(18,6),(22,9)]),(6,L 0 6 3 [(3,5),(18,6),(22,3)]),(7,L 0 6 3 [(3,5),(18,6),(22,3)]),(8,L 0 6 3 [(3,5),(18,6),(22,3)])]),(4,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(9,1),(18,4),(22,6)]),(5,L 0 6 3 [(3,5),(18,6),(22,9)]),(6,L 0 6 3 [(3,5),(18,6),(22,3)]),(7,L 0 6 3 [(3,5),(18,6),(22,3)]),(8,L 0 6 3 [(3,5),(18,6),(22,3)])])]),(8,[(0,[(1,T),(2,T)]),(1,[(1,T),(2,T),(3,L 0 0 2 [(7,7)]),(4,L 4 0 2 [(7,7)]),(5,L 4 0 2 [(7,7)]),(6,L 4 0 2 [(7,7)]),(7,L 4 0 2 [(7,7)]),(8,L 4 0 2 [(7,7)])]),(2,[(1,T),(2,T),(3,T),(4,L 0 0 2 [(2,7),(3,1)]),(5,L 0 0 2 [(2,7),(3,1)]),(6,L 0 0 2 [(2,7),(3,1)]),(7,L 0 0 2 [(2,7),(3,1)]),(8,L 0 0 2 [(2,7),(3,1)])]),(3,[(1,T),(2,T),(3,T),(4,F 0 0 [(3,1),(18,8)]),(5,F 0 0 [(2,2),(3,1),(18,6)]),(6,F 0 0 [(2,2),(3,1),(18,6)]),(7,F 0 0 [(2,2),(3,1),(18,6)]),(8,F 0 0 [(2,2),(3,1),(18,6)])]),(4,[(1,T),(2,T),(3,T),(4,F 0 0 [(2,1),(3,1)]),(5,F 0 0 [(2,2),(3,1)]),(6,F 0 0 [(2,2),(3,1)]),(7,F 0 0 [(2,2),(3,1)]),(8,F 0 0 [(2,2),(3,1)])])])]
set_option maxRecDepth 2000000 in
private lemma rows_ok_P14 : k7Max4RowsOk 13 w15_P14 sz15_P14 h4_P14 n4_P14 Dm_P14 al_P14 pg_P14 X_P14 M_P14 = true := rfl
set_option maxRecDepth 2000000 in
private lemma caps_ok_P14 : k7Max4FarkasCapsOk 12 13 6 13 w15_P14 sz15_P14 Dm_P14 M_P14 certs_P14 = true := rfl

private def pred_leaf (n s0 s1 s2 s3 s4 w0 w1 w2 w3 w4 : ℕ) : Bool := decide (n = 12)
private lemma profs_ok_leaf : k7Max4ProfileMatch pred_leaf 13 [(12,2,2,1,1,1,7,6,3,3,3),(12,2,2,1,1,1,6,6,4,3,3),(12,3,1,1,1,1,10,3,3,3,3),(12,3,1,1,1,1,9,4,3,3,3)] = true := rfl

end

section

open Finset
open scoped Classical

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3_12 ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩ hle5 hno6 ⟨c3, hc3, hwsq, ⟨huniq, ⟨c13, hc13sz, hc13w⟩⟩⟩
  have hsupp_eq : ∀ c : Fin 7, (L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c).biUnion id = colorSupp c3 c := fun c => by
    ext v; simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and, id, Subtype.exists]
    exact ⟨fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨b, hb, hc, hv⟩, fun ⟨b, hb, hc, hv⟩ => ⟨b, ⟨hb, hb, hc⟩, hv⟩⟩
  dsimp only at *
  simp only [hsupp_eq] at *
  have hwsq' : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑({b ∈ L | 3 ≤ b.card}), c3 A = c₁ →
      (colorSupp c3 c₁).card ≤ (colorSupp c3 c₂).card + A.1.card - 1 →
      ∃ B : ↑({b ∈ L | 3 ≤ b.card}), c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty := hwsq
  have hL3_le13 : L3.card ≤ 13 := le_of_eq_of_le hL3_12 (by decide)
  obtain ⟨c0, c_last, cAct, hc0l, hcAct_inj, hcAct_ne, hsz0, _hw0_1213, hcl_sz, hcl_w, hact_bds,
      _hd0, hd1, hd2, hd3, hd4, hsum_sz, hsum_w, hOut6, hOut5⟩ :=
    k7_max4_canonical_colors L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hL3_le13 hno6 c3 hc3 ⟨(huniq.exists).choose, (huniq.exists).choose_spec⟩
  dsimp only at hsz0 _hw0_1213 hcl_sz hcl_w hact_bds _hd0 hd1 hd2 hd3 hd4 hsum_sz hsum_w hOut6 hOut5
  change (Finset.univ.filter fun X : ↑L3 => c3 X = c0).card = 4 at hsz0
  change (Finset.univ.filter fun X : ↑L3 => c3 X = c_last).card = 1 at hcl_sz
  have hact_bds' : ∀ i : Fin 5,
      1 ≤ (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card ∧
      (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card ≤ 4 ∧
      3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card ≤ (colorSupp c3 (cAct i)).card ∧
      (colorSupp c3 (cAct i)).card ≤ 4 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card ∧
      (colorSupp c3 (cAct i)).card ≤ 3 * (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card + 2 := hact_bds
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
  have hw0_eq : (colorSupp c3 c0).card = 13 := by rw [← huniq.unique hsz0 hc13sz] at hc13w; exact hc13w
  have hact_le3 : ∀ i : Fin 5, (Finset.univ.filter fun X : ↑L3 => c3 X = cAct i).card ≤ 3 := fun i =>
    Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hact_bds' i).2.1 fun h => (hcAct_ne i).1 (huniq.unique h hsz0))
  rw [Fin.sum_univ_five] at hsum_sz hsum_w
  rw [hw0_eq] at hsum_w
  have hmem := k7Max4_enum_sound pred_leaf 13 [(12,2,2,1,1,1,7,6,3,3,3),(12,2,2,1,1,1,6,6,4,3,3),(12,3,1,1,1,1,10,3,3,3,3),(12,3,1,1,1,1,9,4,3,3,3)] profs_ok_leaf
    L3.card _ _ _ _ _ _ _ _ _ _ (Or.inr rfl) hL3_le13 hsum_sz hsum_w hd1 hd2 hd3 hd4
    ⟨(hact_bds' 0).1, hact_le3 0⟩ ⟨(hact_bds' 1).1, hact_le3 1⟩ ⟨(hact_bds' 2).1, hact_le3 2⟩
    ⟨(hact_bds' 3).1, hact_le3 3⟩ ⟨(hact_bds' 4).1, hact_le3 4⟩
    ⟨(hact_bds' 0).2.2.1, (hact_bds' 0).2.2.2.1, (hact_bds' 0).2.2.2.2⟩ ⟨(hact_bds' 1).2.2.1, (hact_bds' 1).2.2.2.1, (hact_bds' 1).2.2.2.2⟩
    ⟨(hact_bds' 2).2.2.1, (hact_bds' 2).2.2.2.1, (hact_bds' 2).2.2.2.2⟩ ⟨(hact_bds' 3).2.2.1, (hact_bds' 3).2.2.2.1, (hact_bds' 3).2.2.2.2⟩
    ⟨(hact_bds' 4).2.2.1, (hact_bds' 4).2.2.2.1, (hact_bds' 4).2.2.2.2⟩
    (decide_eq_true hL3_12)
  rcases List.mem_cons.mp hmem with hcur | hmem
  · simp only [Prod.mk.injEq] at hcur; rcases hcur with ⟨hL3eq, hs0, hs1, hs2, hs3, hs4, hw_0, hw_1, hw_2, hw_3, hw_4⟩
    exact close_k7_max4_of_cert L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 hno6 c3 hc3 hwsq'
      c0 c_last hc0l cAct hcAct_inj hcAct_ne 13 hw0_eq (by decide) hsz0 w15_P07 sz15_P07
      (fun | 0 => hw_0 | 1 => hw_1 | 2 => hw_2 | 3 => hw_3 | 4 => hw_4)
      (fun | 0 => hs0 | 1 => hs1 | 2 => hs2 | 3 => hs3 | 4 => hs4)
      h4_P07 n4_P07 (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      hcl_sz hcl_w 6 hOut6 14 (by decide)
      Dm_P07 al_P07 pg_P07 X_P07 M_P07 certs_P07 rows_ok_P07
      (by rw [hL3eq]; exact caps_ok_P07)
  rcases List.mem_cons.mp hmem with hcur | hmem
  · simp only [Prod.mk.injEq] at hcur; rcases hcur with ⟨hL3eq, hs0, hs1, hs2, hs3, hs4, hw_0, hw_1, hw_2, hw_3, hw_4⟩
    exact close_k7_max4_of_cert L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 hno6 c3 hc3 hwsq'
      c0 c_last hc0l cAct hcAct_inj hcAct_ne 13 hw0_eq (by decide) hsz0 w15_P08 sz15_P08
      (fun | 0 => hw_0 | 1 => hw_1 | 2 => hw_2 | 3 => hw_3 | 4 => hw_4)
      (fun | 0 => hs0 | 1 => hs1 | 2 => hs2 | 3 => hs3 | 4 => hs4)
      h4_P08 n4_P08 (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      hcl_sz hcl_w 6 hOut6 13 (by decide)
      Dm_P08 al_P08 pg_P08 X_P08 M_P08 certs_P08 rows_ok_P08
      (by rw [hL3eq]; exact caps_ok_P08)
  rcases List.mem_cons.mp hmem with hcur | hmem
  · simp only [Prod.mk.injEq] at hcur; rcases hcur with ⟨hL3eq, hs0, hs1, hs2, hs3, hs4, hw_0, hw_1, hw_2, hw_3, hw_4⟩
    exact close_k7_max4_of_cert L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 hno6 c3 hc3 hwsq'
      c0 c_last hc0l cAct hcAct_inj hcAct_ne 13 hw0_eq (by decide) hsz0 w15_P13 sz15_P13
      (fun | 0 => hw_0 | 1 => hw_1 | 2 => hw_2 | 3 => hw_3 | 4 => hw_4)
      (fun | 0 => hs0 | 1 => hs1 | 2 => hs2 | 3 => hs3 | 4 => hs4)
      h4_P13 n4_P13 (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      hcl_sz hcl_w 6 hOut6 15 (by decide)
      Dm_P13 al_P13 pg_P13 X_P13 M_P13 certs_P13 rows_ok_P13
      (by rw [hL3eq]; exact caps_ok_P13)
  have hcur := List.mem_singleton.mp hmem
  simp only [Prod.mk.injEq] at hcur; rcases hcur with ⟨hL3eq, hs0, hs1, hs2, hs3, hs4, hw_0, hw_1, hw_2, hw_3, hw_4⟩
  exact close_k7_max4_of_cert L hsize hlin hcov hMcore b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 hno6 c3 hc3 hwsq'
    c0 c_last hc0l cAct hcAct_inj hcAct_ne 13 hw0_eq (by decide) hsz0 w15_P14 sz15_P14
    (fun | 0 => hw_0 | 1 => hw_1 | 2 => hw_2 | 3 => hw_3 | 4 => hw_4)
    (fun | 0 => hs0 | 1 => hs1 | 2 => hs2 | 3 => hs3 | 4 => hs4)
    h4_P14 n4_P14 (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    hcl_sz hcl_w 6 hOut6 13 (by decide)
    Dm_P14 al_P14 pg_P14 X_P14 M_P14 certs_P14 rows_ok_P14
    (by rw [hL3eq]; exact caps_ok_P14)

end
