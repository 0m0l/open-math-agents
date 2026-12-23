import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace E19Univ

open Finset
open scoped Classical


/-- General pair-degree upper bound: `d_2(v) + 2 d_{L_3}(v) ≤ 12` for any linear space on `Fin 13`. -/
lemma deg_le_12_any (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 12 := by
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
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  change B2.card + 2 * B3.card ≤ 12; omega

/-- Exact pair-degree identity when all blocks have size at most 4:
`d_2(v) + 2 d_{L_3}(v) + d_4(v) = 12`. -/
lemma deg_eq_12_le4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 12 := by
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

/-- Staircase matching theorem. -/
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
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : (Finset (Fin 13)) := univ.image f'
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
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : (Finset (Fin 13))) : (Finset (Fin 13)) := if e ⊆ A' then e else e \ A'
      let BAD : (Finset (Fin 13)) := M'.biUnion badPart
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
        have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : (Finset (Fin 13)) := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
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
    {k m : ℕ} (S : Fin k → (Finset (Fin 13)))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → (Finset (Fin 13)))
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
    let usedE : Finset (Finset (Fin 13)) := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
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

lemma acyclic_of_card_le_two (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : (Finset (Fin 13))) (hT : T.card ≤ 2) :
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

lemma star_acyclic (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : (Finset (Fin 13))) (s : Fin 13)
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

/-- Close `hMcore` from a `k = 7` precover on `P = {v | d_{L3}(v) ≤ 2}` leaving at most 1 tight vertex `s`.
Works for ANY linear space on `Fin 13` (any `n_4`)! -/
lemma close_of_k7_precover_any (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
  let rem (N : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin 7 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Q m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Q m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩, hNmax⟩ := hmax_ex
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_le_12_any L hsize hlin hcov v
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
      have := card_le_card hsub
      change rem N v ≤ _ at this; change _ + 2 * d3 v ≤ 12 at h12; omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v
    let C3 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin 7) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsum7 : CF.card + C3.card + C2.card = 7 := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin 7, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_match _ e1 (hex_c e1 h1).choose_spec e2 (heq ▸ (hex_c e2 h2).choose_spec) hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ c hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsum7
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v => rem N v = 6) → s ∈ e := by
    intro e he heT
    by_contra hsnot
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
    have huT : rem N u = 6 := (mem_filter.mp (heT (mem_insert_self u {w}))).2
    have hwT : rem N w = 6 := (mem_filter.mp (heT (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have hdu3 : 3 ≤ d3 u := by
      by_contra hlt; have hdu2 : d3 u ≤ 2 := by omega
      have := (hN_P u hdu2).trans (hP5 u hdu2 hus); omega
    have hdw3 : 3 ≤ d3 w := by
      by_contra hlt; have hdw2 : d3 w ≤ 2 := by omega
      have := (hN_P w hdw2).trans (hP5 w hdw2 hws); omega
    let Fu := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fw := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e' ∈ N c, w ∉ e')
    have hfu : 4 ≤ Fu.card := by
      have hfc := hfree_card u
      have h12 := deg_le_12_any L hsize hlin hcov u
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * d3 u ≤ 12 at h12
      change _ + rem N u = _ at hsp
      change Fu.card + d3 u + _ = 7 at hfc; omega
    have hfw : 4 ≤ Fw.card := by
      have hfc := hfree_card w
      have h12 := deg_le_12_any L hsize hlin hcov w
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * d3 w ≤ 12 at h12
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
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'; exact Or.inl rfl; exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp⟩
        · by_cases h : c = c0
          · subst h; exact ⟨c, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h; exact insert_subset heL2 (hN_sub c0); exact hN_sub c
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
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huA A h hxA; exact hwA A h hxA
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact disjoint_insert_left.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h3; exact disjoint_insert_right.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
        exact (card_le_card hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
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
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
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

lemma exists_staircase_enum (At : (Finset (Fin 13))) (score : Fin 13 → ℕ)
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
  let sub : (Finset (Fin 13)) := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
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

/-- Weighted shortest-augmenting-path cut lemma for `(E_1, E_2)` lexicographic minimization. -/
private lemma weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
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
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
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
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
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
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- Lexicographically minimized weighted schedule: minimizes primary energy `∑ (a(c) + weight c)^2`,
and among primary minimizers minimizes secondary penalty `∑ i, ∑ c ∈ S i, pen i c`. -/
lemma exists_weighted_lex_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let E2 := fun S : Fin m → Finset (Fin k) =>
    ∑ i : Fin m, ∑ c ∈ S i, pen i c
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)


/-- Consequence of `(E_1, E_2)`-minimality from `exists_weighted_lex_schedule`:
if `c₁ ∈ S v`, `c₂ ∉ S v`, `c₂ ∉ forbid v`, and `pen v c₂ < pen v c₁`, then `load c₁ ≤ load c₂`. -/
lemma lex_swap_load_le {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (hcut : ∀ c_hi c_lo : Fin k,
      ((univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
        (univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
      ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
          (univ.filter fun i => c ∈ S i).card + weight c) ∧
        (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i))
    (hmin2 : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
      ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c)
    (v : Fin m) (c₁ c₂ : Fin k)
    (hc₁ : c₁ ∈ S v) (hc₂notS : c₂ ∉ S v) (hc₂notF : c₂ ∉ forbid v)
    (hpen : pen v c₂ < pen v c₁) :
    (univ.filter fun i => c₁ ∈ S i).card + weight c₁ ≤
    (univ.filter fun i => c₂ ∈ S i).card + weight c₂ := by
  let load (c : Fin k) : ℕ := (univ.filter fun i => c ∈ S i).card + weight c
  have hle1 : load c₁ ≤ load c₂ + 1 := by
    by_contra hgt
    obtain ⟨R, h1R, h2nR, _, hRc⟩ := hcut c₁ c₂ (by dsimp only [load] at hgt; omega)
    rcases hRc c₁ h1R v hc₁ c₂ h2nR with h | h
    · exact hc₂notS h
    · exact hc₂notF h
  by_contra hgt
  have heq1 : load c₁ = load c₂ + 1 := by
    have : ¬ (load c₁ ≤ load c₂) := hgt
    omega
  have hne : c₁ ≠ c₂ := fun h => hc₂notS (h ▸ hc₁)
  let S' : Fin m → Finset (Fin k) := Function.update S v (insert c₂ ((S v).erase c₁))
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    dsimp only [S']; by_cases hi : i = v
    · subst hi; rw [Function.update_self]
      have hnot : c₂ ∉ (S i).erase c₁ := fun h => hc₂notS (mem_of_mem_erase h)
      rw [card_insert_of_notMem hnot, card_erase_of_mem hc₁, hSc i]
      have := card_pos.mpr ⟨c₁, hc₁⟩; rw [hSc i] at this; omega
    · rw [Function.update_of_ne hi, hSc i]
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    dsimp only [S']; by_cases hi : i = v
    · subst hi; rw [Function.update_self]
      exact disjoint_insert_left.mpr ⟨hc₂notF, (hSd i).mono_left (erase_subset _ _)⟩
    · rw [Function.update_of_ne hi]; exact hSd i
  have hcnt_other : ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ →
      (univ.filter fun i => c ∈ S' i) = (univ.filter fun i => c ∈ S i) := fun c h1 h2 => by
    ext i; simp only [mem_filter, mem_univ, true_and, S']
    by_cases hi : i = v
    · subst hi; rw [Function.update_self, mem_insert, mem_erase]; simp [h1, h2]
    · rw [Function.update_of_ne hi]
  have hcnt_c1 : (univ.filter fun i => c₁ ∈ S' i).card + 1 = (univ.filter fun i => c₁ ∈ S i).card := by
    have heq : (univ.filter fun i => c₁ ∈ S' i) = (univ.filter fun i => c₁ ∈ S i).erase v := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_erase, S']
      by_cases hi : i = v
      · subst hi; rw [Function.update_self, mem_insert, mem_erase]; simp [hne]
      · rw [Function.update_of_ne hi]; simp [hi]
    have hmem_v : v ∈ univ.filter fun i => c₁ ∈ S i := mem_filter.mpr ⟨mem_univ v, hc₁⟩
    rw [heq, card_erase_of_mem hmem_v]
    have := card_pos.mpr ⟨v, hmem_v⟩; omega
  have hcnt_c2 : (univ.filter fun i => c₂ ∈ S' i).card = (univ.filter fun i => c₂ ∈ S i).card + 1 := by
    have heq : (univ.filter fun i => c₂ ∈ S' i) = insert v (univ.filter fun i => c₂ ∈ S i) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, S']
      by_cases hi : i = v
      · subst hi; rw [Function.update_self, mem_insert]; simp
      · rw [Function.update_of_ne hi]; simp [hi]
    have hnot_v : v ∉ univ.filter fun i => c₂ ∈ S i := fun h => hc₂notS (mem_filter.mp h).2
    rw [heq, card_insert_of_notMem hnot_v]
  have hE1_eq : ∑ c : Fin k, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
      ∑ c : Fin k, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 := by
    have hsplit : ∀ f : Fin k → ℕ, ∑ c : Fin k, f c = f c₁ + f c₂ + ∑ c ∈ (univ.erase c₁).erase c₂, f c := fun f => by
      rw [← add_sum_erase univ f (mem_univ c₁)]
      rw [← add_sum_erase (univ.erase c₁) f (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩)]
      ring
    rw [hsplit, hsplit]
    have hrest : ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
        ∑ c ∈ (univ.erase c₁).erase c₂, ((univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hcnt_other c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    rw [hrest]
    have h1 : (univ.filter fun i => c₁ ∈ S' i).card + weight c₁ = load c₂ := by dsimp only [load] at heq1 ⊢; omega
    have h2 : (univ.filter fun i => c₂ ∈ S' i).card + weight c₂ = load c₁ := by dsimp only [load] at heq1 ⊢; omega
    rw [h1, h2]; dsimp only [load]; ring
  have hE2 := hmin2 S' hS'c hS'd hE1_eq
  rw [← add_sum_erase univ (fun i => ∑ c ∈ S i, pen i c) (mem_univ v),
      ← add_sum_erase univ (fun i => ∑ c ∈ S' i, pen i c) (mem_univ v)] at hE2
  have hrest2 : ∑ i ∈ univ.erase v, ∑ c ∈ S' i, pen i c = ∑ i ∈ univ.erase v, ∑ c ∈ S i, pen i c :=
    sum_congr rfl fun i hi => by dsimp only [S']; rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hrest2] at hE2
  have hv_le : ∑ c ∈ S v, pen v c ≤ ∑ c ∈ S' v, pen v c := by omega
  dsimp only [S'] at hv_le; rw [Function.update_self] at hv_le
  have hnot2 : c₂ ∉ (S v).erase c₁ := fun h => hc₂notS (mem_of_mem_erase h)
  rw [sum_insert hnot2, ← add_sum_erase (S v) (pen v) hc₁] at hv_le
  omega

/-- Generic back-to-front peeling: if every nonempty `U ⊆ univ` contains a color `c ∈ U`
that can be placed at the back of `U`, then there is a bijection `ord : Fin m ≃ Fin m`
putting each `ord t` at the back of `{ord j | j ≤ t}`. -/
lemma exists_peel_order {m : ℕ} (CanLast : Finset (Fin m) → Fin m → Prop)
    (hpeel : ∀ U : Finset (Fin m), U.Nonempty → ∃ c ∈ U, CanLast U c) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ t : Fin m, CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin m)), U.card = r →
      ∃ f : Fin r → Fin m, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h m univ (by simp)
    have hbij : Function.Bijective f :=
      ⟨hfinj, fun y => by
        have hy : y ∈ univ.image f := hfimg.symm ▸ mem_univ y
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩⟩
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin m, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle; exact ⟨ord.symm c, hle, ord.apply_symm_apply c⟩
      · rintro ⟨j, hle, rfl⟩
        have : ord.symm (f j) = j := ord.symm_apply_apply j
        rw [this]; exact hle
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU
    obtain ⟨c_last, hcU, hcan⟩ := hpeel U (card_pos.mp (by omega))
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (mem_erase.mp hm).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact ⟨(⟨j.1, by omega⟩ : Fin (r + 1)), by dsimp only [f]; rw [dif_pos j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hle, rfl⟩
          have hjr : j.1 < r := by omega
          exact ⟨⟨j.1, hjr⟩, hle, by dsimp only [f]; rw [dif_pos hjr]⟩
        · rintro ⟨j, hle, rfl⟩
          exact ⟨⟨j.1, by omega⟩, hle, by dsimp only [f]; rw [dif_pos j.2]⟩
      rw [heq]; dsimp only [f]; rw [dif_pos hi]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
      rw [heq]; dsimp only [f]; rw [dif_neg hi]; exact hcan


end E19Univ

namespace E19Univ

open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
/-- Universal `k`-color precover closer (`1 ≤ k ≤ 13`):
Given ANY proper `k`-coloring `c3 : ↑L3 → Fin k`, ONE vertex `s : Fin 13`, and a partial precover
`N0 : Fin k → Finset (Finset (Fin 13))` such that:
- `rem N0 s ≤ 13 - k`,
- for every `v ≠ s` with `13 - k < d2(v)`, `rem N0 v ≤ 12 - k` (vertices with `d2(v) ≤ 13 - k` need ZERO precovering!),
then `hMcore` yields `False`.
Works for ANY `k` (`3, 4, 5, 6, 7`), ANY `n_4`, and ANY linear space on `Fin 13`! -/
lemma close_of_k_precover_universal (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin k → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13)
    (hPs : ((L.filter fun e => e.card = 2 ∧ s ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hPother : ∀ v : Fin 13, v ≠ s →
      13 - k < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let rem (N : Fin k → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin k → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Q m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Q m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_mono⟩, hNmax⟩ := hmax_ex
  have hrem_le : ∀ v : Fin 13, rem N v ≤ 13 - k := fun v => by
    by_cases hvs : v = s
    · subst hvs; exact (hN_mono v).trans hPs
    · by_cases hbig : 13 - k < d2 v
      · exact (hN_mono v).trans ((hPother v hvs hbig).trans (by omega))
      · have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
            L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
        exact (card_le_card hsub).trans (by change d2 v ≤ 13 - k; omega)
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let C3 : Finset (Fin k) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin k) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin k) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsumk : CF.card + C3.card + C2.card = k := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin k, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          have hm1 := (hex_c e1 h1).choose_spec
          have hm2 := (hex_c e2 h2).choose_spec
          rw [← heq] at hm2
          exact disjoint_left.mp (hN_match _ e1 hm1 e2 hm2 hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ _ hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsumk
  have htight_star : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      (∀ v ∈ e, rem N v = 13 - k) → s ∈ e := by
    intro e he htight
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    by_contra hsnot
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {v})
    have hvs : v ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self v))
    have htu : rem N u = 13 - k := htight u (mem_insert_self u {v})
    have htv : rem N v = 13 - k := htight v (mem_insert_of_mem (mem_singleton_self v))
    have h2d3_le : ∀ w : Fin 13, w ≠ s → rem N w = 13 - k →
        2 * d3 w ≤ k - 1 ∧ ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card = 0 := by
      intro w hws htw
      have hd2_le : d2 w ≤ 13 - k := by
        by_contra hgt
        push Not at hgt
        have h1 := (hN_mono w).trans (hPother w hws hgt)
        omega
      have hpart := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      have h12 := deg_le_12_any L hsize hlin hcov w
      dsimp only [rem, d2, d3, L3] at htw hd2_le ⊢
      omega
    obtain ⟨hdu, hiu⟩ := h2d3_le u hus htu
    obtain ⟨hdv, hiv⟩ := h2d3_le v hvs htv
    let Fu := Finset.univ.filter fun c : Fin k => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fv := Finset.univ.filter fun c : Fin k => (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e' ∈ N c, v ∉ e')
    have hFu : Fu.card + d3 u = k := by have := hfree_card u; change Fu.card + d3 u + _ = k at this; omega
    have hFv : Fv.card + d3 v = k := by have := hfree_card v; change Fv.card + d3 v + _ = k at this; omega
    have hcommon : (Fu ∩ Fv).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter Fu Fv
      have hle : (Fu ∪ Fv).card ≤ k := (card_le_card (subset_univ _)).trans (by simp)
      have hk1 : 1 ≤ k := by
        have h12u := deg_le_12_any L hsize hlin hcov u
        have hsubu : (L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N ⊆ L.filter fun e => e.card = 2 ∧ u ∈ e := sdiff_subset
        have hcu2 := card_le_card hsubu
        dsimp only [rem] at htu; omega
      omega
    obtain ⟨c0, hc0⟩ := hcommon
    have hc0u := (mem_filter.mp (mem_inter.mp hc0).1).2
    have hc0v := (mem_filter.mp (mem_inter.mp hc0).2).2
    let N' : Fin k → Finset (Finset (Fin 13)) := fun c => if c = c0 then insert {u, v} (N c) else N c
    have hN'_bi : Finset.univ.biUnion N' = insert {u, v} (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with hcc0
        · rcases mem_insert.mp hc with rfl | h
          · exact Or.inl rfl
          · exact Or.inr ⟨c, h⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by rw [if_pos rfl]; exact mem_insert_self _ _⟩
        · refine ⟨c, ?_⟩; split_ifs; exact mem_insert_of_mem hc; exact hc
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs
        · exact insert_subset heL2 (hN_sub c)
        · exact hN_sub c
      · intro c e1 h1 e2 h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hcc0
        · subst hcc0
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · refine disjoint_left.mpr fun x hx1 hx2 => ?_
            rcases mem_insert.mp hx1 with rfl | hx1'
            · exact hc0u.2 e2 h2' hx2
            · have hx_eq := mem_singleton.mp hx1'; subst hx_eq; exact hc0v.2 e2 h2' hx2
          · refine disjoint_right.mpr fun x hx2 hx1 => ?_
            rcases mem_insert.mp hx2 with rfl | hx2'
            · exact hc0u.2 e1 h1' hx1
            · have hx_eq := mem_singleton.mp hx2'; subst hx_eq; exact hc0v.2 e1 h1' hx1
          · exact hN_match c e1 h1' e2 h2' hne
        · exact hN_match c e1 h1 e2 h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with hcc0
        · rcases mem_insert.mp he' with rfl | he'
          · refine disjoint_right.mpr fun x hxe hxA => ?_
            rcases mem_insert.mp hxe with rfl | hxe'
            · exact hc0u.1 A hcc0 hxA
            · have hx_eq := mem_singleton.mp hxe'; subst hx_eq; exact hc0v.1 A hcc0 hxA
          · exact hN_disjB A e' he'
        · exact hN_disjB A e' he'
      · intro c1 c2 hne; dsimp only [N']
        by_cases h1 : c1 = c0 <;> by_cases h2 : c2 = c0
        · exact absurd (h1.trans h2.symm) hne
        · rw [if_pos h1, if_neg h2]; subst h1
          refine disjoint_left.mpr fun e' he1 he2 => ?_
          rcases mem_insert.mp he1 with rfl | he1'
          · exact henotN (mem_biUnion.mpr ⟨c2, mem_univ _, he2⟩)
          · exact disjoint_left.mp (hN_pdisj c1 c2 hne) he1' he2
        · rw [if_neg h1, if_pos h2]; subst h2
          refine disjoint_right.mpr fun e' he2 he1 => ?_
          rcases mem_insert.mp he2 with rfl | he2'
          · exact henotN (mem_biUnion.mpr ⟨c1, mem_univ _, he1⟩)
          · exact disjoint_left.mp (hN_pdisj c1 c2 hne) he1 he2'
        · rw [if_neg h1, if_neg h2]; exact hN_pdisj c1 c2 hne
      · intro w; change ((L.filter fun e' => e'.card = 2 ∧ w ∈ e') \ Finset.univ.biUnion N').card ≤ rem N0 w
        rw [hN'_bi]
        exact (card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))).trans (hN_mono w)
    have hlt := hNmax N' hVN'
    rw [hN'_bi, card_insert_of_notMem henotN] at hlt
    omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨k, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le v; omega
  · let Tset := Finset.univ.filter fun v : Fin 13 =>
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    refine star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) Tset s ?_
    intro e he heT
    have heL2 : e ∈ L2 \ Finset.univ.biUnion N :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp (mem_sdiff.mp he).1).1,
        (mem_filter.mp (mem_sdiff.mp he).1).2⟩, (mem_sdiff.mp he).2⟩
    refine htight_star e heL2 fun v hv => ?_
    have h13 := (mem_filter.mp (heT hv)).2
    have h1 := hM_le v; have h2 := hrem_le v; omega

set_option maxHeartbeats 800000 in
/-- Universal `k`-color sweep closer with reserved singleton color `c_last` and star center `s0`:
Given a proper `k`-coloring `c3 : ↑L3 → Fin k`, a color `c_last : Fin k`, a vertex `s0 : Fin 13`,
and a partial precover `N0` with `N0 c_last = ∅` such that:
- `∀ v, rem N0 v ≤ 13 - k`,
- `∀ v ∈ S_{c_last}, v ≠ s0 → rem N0 v ≤ 12 - k`,
then adding a maximal matching in color `c_last` on tight vertices outside `S_{c_last}` makes the
remaining tight set a star at `s0`, contradicting `hMcore`! -/
lemma close_of_k_sweep_singleton (L : Finset (Finset (Fin 13)))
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
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin k) (s0 : Fin 13)
    (N0 : Fin k → Finset (Finset (Fin 13)))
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
  let Slast : (Finset (Fin 13)) := Finset.univ.filter fun v => ∃ A : ↑L3, c3 A = c_last ∧ v ∈ A.1
  let T0 : (Finset (Fin 13)) := Finset.univ.filter fun v => v ∉ Slast ∧ rem0 v = 13 - k
  let Eavail : Finset (Finset (Fin 13)) := (L2 \ Finset.univ.biUnion N0).filter fun e => e ⊆ T0
  let IsMatch (Mset : Finset (Finset (Fin 13))) : Prop :=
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
  let N : Fin k → Finset (Finset (Fin 13)) := fun c => if c = c_last then Mlast else N0 c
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

/-- Linear-hypergraph Cauchy-Schwarz on any vertex subset `H` and block family `F`:
`S^2 ≤ |F| * (S + |H| * (|H| - 1))` where `S = ∑ v ∈ H, deg_F(v)`. -/
lemma cauchy_schwarz_vertex_subset (F : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (H : (Finset (Fin 13))) :
    let S := ∑ v ∈ H, (F.filter fun b => v ∈ b).card
    S * S ≤ F.card * (S + H.card * (H.card - 1)) := by
  intro S
  have hS_eq : S = ∑ b ∈ F, (b ∩ H).card := by
    dsimp only [S]
    calc ∑ v ∈ H, (F.filter fun b => v ∈ b).card
        = ∑ v ∈ H, ∑ b ∈ F, if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_; rw [card_filter]
      _ = ∑ b ∈ F, ∑ v ∈ H, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ F, (b ∩ H).card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← card_filter]; congr 1; ext v; simp [mem_inter, and_comm]
  have hpairs : ∑ b ∈ F, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
    have hpw : (F : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => (b ∩ H).offDiag) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun p hpa hpb => ?_
      obtain ⟨h1a, h2a, hpne⟩ := mem_offDiag.mp hpa
      obtain ⟨h1b, h2b, _⟩ := mem_offDiag.mp hpb
      have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp h1a).1, (mem_inter.mp h1b).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h2a).1, (mem_inter.mp h2b).1⟩))
      have hle := (card_le_card hsub).trans (hlin a ha b hb hne)
      rw [card_pair hpne] at hle; omega
    have hsub : F.biUnion (fun b => (b ∩ H).offDiag) ⊆ H.offDiag := by
      intro p hp
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
      obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hpb
      exact mem_offDiag.mpr ⟨(mem_inter.mp h1).2, (mem_inter.mp h2).2, hne⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, offDiag_card] at hc
    have hcard_eq : ∀ b ∈ F, ((b ∩ H).offDiag).card = (b ∩ H).card * ((b ∩ H).card - 1) := fun b _ => by
      rw [offDiag_card]; cases (b ∩ H).card with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
    rw [sum_congr rfl hcard_eq] at hc
    have hH_eq : H.card * H.card - H.card = H.card * (H.card - 1) := by
      cases H.card with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
    omega
  have hsq_eq : ∑ b ∈ F, (b ∩ H).card * (b ∩ H).card =
      (∑ b ∈ F, (b ∩ H).card * ((b ∩ H).card - 1)) + ∑ b ∈ F, (b ∩ H).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    cases (b ∩ H).card with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
  have hCS_int : (∑ b ∈ F, ((b ∩ H).card : ℤ)) ^ 2 ≤ (F.card : ℤ) * ∑ b ∈ F, ((b ∩ H).card : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ F, ∑ b ∈ F, (((a ∩ H).card : ℤ) - ((b ∩ H).card : ℤ)) ^ 2 :=
      sum_nonneg fun a _ => sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a ∈ F, ∑ b ∈ F, (((a ∩ H).card : ℤ) - ((b ∩ H).card : ℤ)) ^ 2 =
        2 * ((F.card : ℤ) * ∑ b ∈ F, ((b ∩ H).card : ℤ) ^ 2 - (∑ b ∈ F, ((b ∩ H).card : ℤ)) ^ 2) := by
      have h1 : ∀ a ∈ F, ∑ b ∈ F, (((a ∩ H).card : ℤ) - ((b ∩ H).card : ℤ)) ^ 2 =
          (F.card : ℤ) * ((a ∩ H).card : ℤ) ^ 2 - 2 * ((a ∩ H).card : ℤ) * (∑ b ∈ F, ((b ∩ H).card : ℤ)) +
          ∑ b ∈ F, ((b ∩ H).card : ℤ) ^ 2 := fun a _ => by
        calc ∑ b ∈ F, (((a ∩ H).card : ℤ) - ((b ∩ H).card : ℤ)) ^ 2
            = ∑ b ∈ F, ((((a ∩ H).card : ℤ) ^ 2 - 2 * ((a ∩ H).card : ℤ) * ((b ∩ H).card : ℤ)) + ((b ∩ H).card : ℤ) ^ 2) :=
              sum_congr rfl fun b _ => by ring
          _ = (∑ _b ∈ F, ((a ∩ H).card : ℤ) ^ 2) - (∑ b ∈ F, 2 * ((a ∩ H).card : ℤ) * ((b ∩ H).card : ℤ)) +
              ∑ b ∈ F, ((b ∩ H).card : ℤ) ^ 2 := by rw [sum_add_distrib, sum_sub_distrib]
          _ = (F.card : ℤ) * ((a ∩ H).card : ℤ) ^ 2 - 2 * ((a ∩ H).card : ℤ) * (∑ b ∈ F, ((b ∩ H).card : ℤ)) +
              ∑ b ∈ F, ((b ∩ H).card : ℤ) ^ 2 := by rw [sum_const, nsmul_eq_mul, ← mul_sum]
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    linarith
  have hsq1 : S * S ≤ F.card * ∑ b ∈ F, (b ∩ H).card * (b ∩ H).card := by
    rw [hS_eq]
    have h2 : (∑ b ∈ F, (b ∩ H).card) ^ 2 ≤ F.card * ∑ b ∈ F, (b ∩ H).card ^ 2 := by
      exact_mod_cast hCS_int
    simpa [sq] using h2
  have hbound : ∑ b ∈ F, (b ∩ H).card * (b ∩ H).card ≤ S + H.card * (H.card - 1) := by
    rw [hsq_eq, ← hS_eq]; omega
  exact hsq1.trans (Nat.mul_le_mul_left F.card hbound)

set_option maxHeartbeats 800000 in
/-- Super-universal `k`-color clique-star precover closer (`k ≤ 12`):
Given a proper `k`-coloring `c3`, ONE vertex `s : Fin 13`, an `L_3`-clique `Q : (Finset (Fin 13))`
(no pair in `Q` is an `L_2`-edge) such that every `u ∈ Q \ {s}` satisfies
`d2(u) + d3(u) + d3(w) < 13` against every `w ∉ insert s Q` with `d2(w) = 13 - k`,
and a partial precover `N0` with `rem N0 v ≤ 13 - k` on `insert s Q` and
`rem N0 v ≤ 12 - k` on `{v ∉ insert s Q | 13 - k < d2(v)}`, `hMcore` yields `False`. -/
lemma close_of_k_clique_star (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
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
    (k : ℕ) (hk : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin k → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13) (Q : (Finset (Fin 13)))
    (hQ_clique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : (Finset (Fin 13))) ∉ L.filter fun e => e.card = 2)
    (hQ_deg : ∀ u ∈ Q, u ≠ s → ∀ w : Fin 13, w ≠ s → w ∉ Q →
      (L.filter fun e => e.card = 2 ∧ w ∈ e).card = 13 - k →
      (L.filter fun e => e.card = 2 ∧ u ∈ e).card +
      ((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).card +
      ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card < 13)
    (hPsQ : ∀ v ∈ insert s Q,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hPother : ∀ v : Fin 13, v ∉ insert s Q →
      13 - k < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let rem (N : Fin k → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin k → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ => le_rfl⟩
  let Qm : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Qm m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Qm m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Qm m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_mono⟩, hNmax⟩ := hmax_ex
  have hrem_le : ∀ v : Fin 13, rem N v ≤ 13 - k := fun v => by
    by_cases hv : v ∈ insert s Q
    · exact (hN_mono v).trans (hPsQ v hv)
    · by_cases hbig : 13 - k < d2 v
      · exact (hN_mono v).trans ((hPother v hv hbig).trans (by omega))
      · have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
            L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
        exact (card_le_card hsub).trans (by change d2 v ≤ 13 - k; omega)
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let C3 : Finset (Fin k) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin k) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin k) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsumk : CF.card + C3.card + C2.card = k := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin k, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          have hm1 := (hex_c e1 h1).choose_spec
          have hm2 := (hex_c e2 h2).choose_spec
          rw [← heq] at hm2
          exact disjoint_left.mp (hN_match _ e1 hm1 e2 hm2 hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ _ hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsumk
  have htight_star : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      (∀ v ∈ e, rem N v = 13 - k) → s ∈ e := by
    intro e he htight
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he2
    by_contra hsnot
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {v})
    have hvs : v ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self v))
    have htu : rem N u = 13 - k := htight u (mem_insert_self u {v})
    have htv : rem N v = 13 - k := htight v (mem_insert_of_mem (mem_singleton_self v))
    have hnotQ_prop : ∀ w : Fin 13, w ≠ s → w ∉ Q → rem N w = 13 - k →
        d2 w = 13 - k ∧ 2 * d3 w ≤ k - 1 ∧
        ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card = 0 := by
      intro w hws hwQ htw
      have hwnot : w ∉ insert s Q := fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact hws rfl
        · exact hwQ h'
      have hd2_le : d2 w ≤ 13 - k := by
        by_contra hgt; push Not at hgt
        have h1 := (hN_mono w).trans (hPother w hwnot hgt); omega
      have hpart := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      have h12 := deg_le_12_any L hsize hlin hcov w
      dsimp only [rem, d2, d3, L3] at htw hd2_le ⊢
      omega
    let Fu := Finset.univ.filter fun c : Fin k => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fv := Finset.univ.filter fun c : Fin k => (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e' ∈ N c, v ∉ e')
    have hFu_full : Fu.card + d3 u + ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion N).card = k :=
      hfree_card u
    have hFv_full : Fv.card + d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k :=
      hfree_card v
    have hpart_u := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
    have hpart_v := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N)
    have hk1 : 1 ≤ k := by
      have h12u := deg_le_12_any L hsize hlin hcov u
      have hcu2 := card_le_card (sdiff_subset : (L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N ⊆ _)
      dsimp only [rem] at htu; omega
    have hsum_gt : k < Fu.card + Fv.card := by
      by_cases huQ : u ∈ Q
      · by_cases hvQ : v ∈ Q
        · exact absurd heL2 (hQ_clique u huQ v hvQ huv)
        · obtain ⟨hd2v, _, hiv⟩ := hnotQ_prop v hvs hvQ htv
          have hlt := hQ_deg u huQ hus v hvs hvQ hd2v
          dsimp only [rem, d2, d3, L3] at htu hpart_u hFu_full hFv_full hlt ⊢; omega
      · by_cases hvQ : v ∈ Q
        · obtain ⟨hd2u, _, hiu⟩ := hnotQ_prop u hus huQ htu
          have hlt := hQ_deg v hvQ hvs u hus huQ hd2u
          dsimp only [rem, d2, d3, L3] at htv hpart_v hFu_full hFv_full hlt ⊢; omega
        · obtain ⟨_, hdu, hiu⟩ := hnotQ_prop u hus huQ htu
          obtain ⟨_, hdv, hiv⟩ := hnotQ_prop v hvs hvQ htv
          omega
    have hcommon : (Fu ∩ Fv).Nonempty := by
      rw [← card_pos]
      have hcu := card_union_add_card_inter Fu Fv
      have hle : (Fu ∪ Fv).card ≤ k := (card_le_card (subset_univ _)).trans (by simp)
      omega
    obtain ⟨c0, hc0⟩ := hcommon
    have hc0u := (mem_filter.mp (mem_inter.mp hc0).1).2
    have hc0v := (mem_filter.mp (mem_inter.mp hc0).2).2
    let N' : Fin k → Finset (Finset (Fin 13)) := fun c => if c = c0 then insert {u, v} (N c) else N c
    have hN'_bi : Finset.univ.biUnion N' = insert {u, v} (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with hcc0
        · rcases mem_insert.mp hc with rfl | h
          · exact Or.inl rfl
          · exact Or.inr ⟨c, h⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by rw [if_pos rfl]; exact mem_insert_self _ _⟩
        · refine ⟨c, ?_⟩; split_ifs; exact mem_insert_of_mem hc; exact hc
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs
        · exact insert_subset heL2 (hN_sub c)
        · exact hN_sub c
      · intro c e1 h1 e2 h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with hcc0
        · subst hcc0
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · refine disjoint_left.mpr fun x hx1 hx2 => ?_
            rcases mem_insert.mp hx1 with rfl | hx1'
            · exact hc0u.2 e2 h2' hx2
            · have hx_eq := mem_singleton.mp hx1'; subst hx_eq; exact hc0v.2 e2 h2' hx2
          · refine disjoint_right.mpr fun x hx2 hx1 => ?_
            rcases mem_insert.mp hx2 with rfl | hx2'
            · exact hc0u.2 e1 h1' hx1
            · have hx_eq := mem_singleton.mp hx2'; subst hx_eq; exact hc0v.2 e1 h1' hx1
          · exact hN_match c e1 h1' e2 h2' hne
        · exact hN_match c e1 h1 e2 h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with hcc0
        · rcases mem_insert.mp he' with rfl | he'
          · refine disjoint_right.mpr fun x hxe hxA => ?_
            rcases mem_insert.mp hxe with rfl | hxe'
            · exact hc0u.1 A hcc0 hxA
            · have hx_eq := mem_singleton.mp hxe'; subst hx_eq; exact hc0v.1 A hcc0 hxA
          · exact hN_disjB A e' he'
        · exact hN_disjB A e' he'
      · intro c1 c2 hne; dsimp only [N']; split_ifs with h1 h2 h2'
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          refine disjoint_left.mpr fun e' he1 he2 => ?_
          rcases mem_insert.mp he1 with rfl | he1'
          · exact henotN (mem_biUnion.mpr ⟨c2, mem_univ _, he2⟩)
          · exact disjoint_left.mp (hN_pdisj _ _ hne) he1' he2
        · subst h2'
          refine disjoint_right.mpr fun e' he2 he1 => ?_
          rcases mem_insert.mp he2 with rfl | he2'
          · exact henotN (mem_biUnion.mpr ⟨c1, mem_univ _, he1⟩)
          · exact disjoint_left.mp (hN_pdisj _ _ hne) he1 he2'
        · exact hN_pdisj c1 c2 hne
      · intro w
        have hsub : (L.filter fun e' => e'.card = 2 ∧ w ∈ e') \ Finset.univ.biUnion N' ⊆
            (L.filter fun e' => e'.card = 2 ∧ w ∈ e') \ Finset.univ.biUnion N := by
          rw [hN'_bi]; intro e' he'
          exact mem_sdiff.mpr ⟨(mem_sdiff.mp he').1, fun h => (mem_sdiff.mp he').2 (mem_insert_of_mem h)⟩
        exact (card_le_card hsub).trans (hN_mono w)
    have hle := hNmax N' hVN'
    rw [hN'_bi, card_insert_of_notMem henotN] at hle
    omega
  obtain ⟨M, hML, _, _, hMno⟩ := hMcore
  apply hMno
  refine ⟨k, c3, N, hc3, hN_match, hN_disjB, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
    have h1 := (card_le_card hsub).trans (hrem_le v)
    omega
  · intro B hB hBne
    have hstar : ∀ e ∈ (M.filter fun e => e.card = 2) \ Finset.univ.biUnion N, e ⊆ B → s ∈ e := by
      intro e he heB
      have heM := (mem_sdiff.mp he).1
      have heL2 : e ∈ L2 := mem_filter.mpr ⟨hML (mem_filter.mp heM).1, (mem_filter.mp heM).2⟩
      refine htight_star e (mem_sdiff.mpr ⟨heL2, (mem_sdiff.mp he).2⟩) fun v hv => ?_
      have hvT := (mem_filter.mp (hB (heB hv))).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
      have h1 := card_le_card hsub
      have h2 := hrem_le v
      dsimp only [rem] at h2 ⊢; omega
    exact star_acyclic ((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N)
      (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) B s hstar B subset_rfl hBne

/-- Specialized `k = 6` clique-star closer with `Q = B4` (any 4-block `B4 ∈ L`):
every `v ∈ insert s B4` only needs `rem N0 v ≤ 7`, and every other `v` with `d2(v) ≥ 8`
needs `rem N0 v ≤ 6`. -/
lemma close_of_k6_block4_star (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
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
    (N0 : Fin 6 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13) (B4 : (Finset (Fin 13))) (hB4L : B4 ∈ L) (hB4c : B4.card = 4)
    (hPsQ : ∀ v ∈ insert s B4,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7)
    (hPother : ∀ v : Fin 13, v ∉ insert s B4 →
      7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6) :
    False := by
  refine close_of_k_clique_star L hsize hlin hcov hMcore 6 (by omega) c3 hc3 N0
    hN0_sub hN0_match hN0_disjB hN0_pdisj s B4 ?_ ?_ hPsQ hPother
  · intro u hu v hv huv he
    have heL : ({u, v} : (Finset (Fin 13))) ∈ L := (mem_filter.mp he).1
    have hne : ({u, v} : (Finset (Fin 13))) ≠ B4 := fun h => by
      have hc := congrArg Finset.card h; rw [card_pair huv, hB4c] at hc; omega
    have hsub : ({u, v} : (Finset (Fin 13))) ⊆ ({u, v} : (Finset (Fin 13))) ∩ B4 := fun x hx =>
      mem_inter.mpr ⟨hx, by rcases mem_insert.mp hx with rfl | hx'; exact hu; rw [mem_singleton.mp hx']; exact hv⟩
    have hle := hlin _ heL _ hB4L hne
    have h2 : 2 ≤ (({u, v} : (Finset (Fin 13))) ∩ B4).card := by
      have := card_le_card hsub; rw [card_pair huv] at this; exact this
    omega
  · intro u hu _ w _ _ hd2w
    have h12u := deg_eq_12_le4 L hsize hlin hcov hb4 u
    have h12w := deg_eq_12_le4 L hsize hlin hcov hb4 w
    have hq4u : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => u ∈ b).card :=
      card_pos.mpr ⟨B4, mem_filter.mpr ⟨mem_filter.mpr ⟨hB4L, hB4c⟩, hu⟩⟩
    have hq4_le : ∀ x : Fin 13,
        ((L.filter fun b => b.card = 4).filter fun b => x ∈ b).card ≤
        ((L.filter fun b => 3 ≤ b.card).filter fun b => x ∈ b).card := fun x =>
      card_le_card (filter_subset_filter _ fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩)
    have hq4u_le := hq4_le u
    have hq4w := hq4_le w
    omega

end E19Univ

namespace E19NoK7

open Finset E19Univ
open scoped Classical

/-- Residual edge for an integer flow `f` bounded by capacity `cap`. -/
private def ResEdge {N : ℕ} (cap f : Fin N → Fin N → ℕ) (u v : Fin N) : Prop :=
  f u v < cap u v ∨ 0 < f v u

/-- Net outflow of vertex `x` under flow `f`, in `ℤ`. -/
private def netFlow {N : ℕ} (f : Fin N → Fin N → ℕ) (x : Fin N) : ℤ :=
  (∑ y : Fin N, (f x y : ℤ)) - (∑ y : Fin N, (f y x : ℤ))

/-- Augment a single residual edge `(u, v)` by 1 unit. -/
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

/-- Augment along a vertex-disjoint residual path `p`. -/
private noncomputable def augPath {N : ℕ} (cap f : Fin N → Fin N → ℕ) :
    List (Fin N) → (Fin N → Fin N → ℕ)
  | [] => f
  | [_] => f
  | u :: v :: rest => augPath cap (augOne cap f u v) (v :: rest)

/-- Validity of a residual path starting at `a` and ending at `b`. -/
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
  -- Extract a repeated element and shortcut the path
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
  -- Prove IsResPath, head?, getLast? for p'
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

/-- Finite integer Max-Flow Min-Cut on `Fin N`: for any target flow `T`, either there is a valid
integer flow of value `≥ T` or a cut `S` (`src ∈ S`, `sink ∉ S`) with cut capacity `< T`. -/
lemma ford_fulkerson_flow_or_cut {N : ℕ} (cap : Fin N → Fin N → ℕ)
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
  · -- Cut S = {x | reachable from src in residual graph}
    let S : Finset (Fin N) := Finset.univ.filter fun x =>
      ∃ p : List (Fin N), IsResPath cap f p ∧ p.head? = some src ∧ p.getLast? = some x
    have hsrcS : src ∈ S := mem_filter.mpr ⟨mem_univ _, [src], trivial, rfl, rfl⟩
    have hsinkS : sink ∉ S := fun hs => hreach (mem_filter.mp hs).2
    -- For every u ∈ S, v ∉ S: ¬ ResEdge cap f u v, so f u v = cap u v and f v u = 0!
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
    -- Sum netFlow f x over x ∈ S = netFlow f src = cutCap S!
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

set_option maxHeartbeats 600000 in
/-- Static-staircase Max-Flow Min-Cut theorem:
Given `m` colors, vertex demands `need : Fin 13 → ℕ`, forbidden sets `forb : Fin 13 → Finset (Fin m)`,
and static scores `sc : Fin 13 → Fin m → ℕ`, if every threshold vector `b : Fin m → ℕ` (`b c ≤ 13`)
satisfies `∑ v, (need v - |{c ∉ forb v | b c < min 13 (sc v c)}|) ≤ ∑ c, b c`, then there exists a
valid schedule `Sch` satisfying the staircase condition `∀ c b, |{v ∈ A_c | sc v c ≤ b}| ≤ b`. -/
lemma exists_static_staircase_schedule {m : ℕ} (need : Fin 13 → ℕ)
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
  -- Clean direct capacity definition via match on coordinates:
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
  · -- Flow f has value ≥ T!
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
    -- Define Sch v := {c | ∃ k, f (vNode v) (cNode c k) = 1}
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
    -- Staircase condition via prefix flow conservation on B = {cNode c k | k.1 < b}!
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
        -- ∑_{x ∈ B} ∑_{y ∉ B} f x y = ∑_{x ∈ B} ∑_{y ∉ B} f y x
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
        -- Outflow from B ≤ |B| ≤ b (ONLY edge out of B is to sink, cap 1!)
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
                    -- chain edge goes to k - 1 < k < b, so y ∈ B!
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
        -- Inflow into B ≥ |{v ∈ A_c | sc v c ≤ b}|!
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
  · -- Cut S with cutCap S < T: contradict hcut!
    exfalso
    -- Downward closure of S on each color chain c:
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
    -- Lower-bound cutCap S by splitting u ∈ S into: {src}, {vNode v ∈ S}, {cNode c k ∈ S}!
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
    -- Term 1: src → vNode v for v ∉ X
    have hT1 : ∑ v ∈ Finset.univ \ X, need v ≤ ∑ u ∈ S_src, ∑ y ∈ Finset.univ \ S, cap' u y := by
      rw [sum_singleton]
      have hsub : (Finset.univ \ X).image vNode ⊆ Finset.univ \ S := fun y hy => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact mem_sdiff.mpr ⟨mem_univ _, fun hs => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, hs⟩)⟩
      calc ∑ v ∈ Finset.univ \ X, need v
          = ∑ y ∈ (Finset.univ \ X).image vNode, cap' src y := by
            rw [sum_image (fun a _ b _ h => hvNode_inj h)]; exact sum_congr rfl fun v _ => (hcap_src_v v).symm
        _ ≤ ∑ y ∈ Finset.univ \ S, cap' src y := sum_le_sum_of_subset hsub
    -- Term 2: vNode v → cNode c k for v ∈ X, c ∉ forb v, b c < min 13 (sc v c)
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
    -- Term 3: cNode c k → sink for cNode c k ∈ S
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
    -- Combine with hcut b hb_le13!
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

/-- Integer-scaled fractional flow rounding (denominator `D > 0`):
any `X : Fin 13 → Fin m → ℕ` satisfying `X v c ≤ D`, `c ∈ forb v → X v c = 0`,
`D * need v ≤ ∑ c, X v c`, and `∑_{min 13 (sc v c) ≤ b} X v c ≤ D * b` rounds to an exact
integer staircase schedule `Sch : Fin 13 → Finset (Fin m)`. -/
lemma exists_static_staircase_of_int_frac {m : ℕ} (need : Fin 13 → ℕ)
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

end E19NoK7

section

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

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
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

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
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  (∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hexD hleD hc6
  by_cases hInd : ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
  · exact h2 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hexD hleD hc6 hInd
  · exact h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4 hexD hleD hc6 hInd

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1

end
