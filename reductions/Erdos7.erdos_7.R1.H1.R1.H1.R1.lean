import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite

namespace OMA.R_Erdos7_erdos_7_R1_H1_R1_H1_R1

private def pool (M : ℕ) := M.divisors.erase 1

/-- Each block can use any divisor common to all offsets from its anchor. -/
private def choices {M : ℕ} (b : Finset (Fin M)) (c : Fin M) : Finset ℕ :=
  (pool M).filter fun d => ∀ x ∈ b, (d : ℤ) ∣ (x.val : ℤ) - c.val

/-- Group points into blocks with enough distinct common divisors in each
subfamily. The ungrouped points can each consume one unused divisor, so
their allowance is larger than the final hole budget. -/
def H1 : Prop := ∃ (M n : ℕ) (b : Fin n → Finset (Fin M)) (c : Fin n → Fin M),
  Odd M ∧ ¬ 3 ∣ M ∧
  (∀ s : Finset (Fin n), s.card ≤ (s.biUnion fun i => choices (b i) (c i)).card) ∧
  (Finset.univ \ Finset.univ.biUnion b).card + n < 2 * (pool M).card

/-- Finite Hall marriage for lists of available divisors. -/
def H2 : Prop := ∀ (n : ℕ) (t : Fin n → Finset ℕ),
  (∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card) →
  ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ t i

theorem hall : H2 := by
  intro n t
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp

private def missed {M : ℕ} (D : Finset ℕ) (r : ℕ → ℤ) : Finset (Fin M) :=
  Finset.univ.filter fun x => ∀ d ∈ D, ¬ (d : ℤ) ∣ (x.val : ℤ) - r d

private theorem patch {M : ℕ} (D T : Finset ℕ) (r : ℕ → ℤ)
    (hd : Disjoint D T) (h : (missed (M := M) D r).card < (pool M).card + T.card)
    (hs : D ∪ T ⊆ pool M) :
    ∃ q : ℕ → ℤ, (missed (M := M) (pool M) q).card < (pool M).card := by
  induction T using Finset.induction_on generalizing D r with
  | empty =>
    refine ⟨r, lt_of_le_of_lt (Finset.card_le_card ?_) (by simpa using h : (missed (M := M) D r).card < (pool M).card)⟩
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d he =>
      (Finset.mem_filter.mp hx).2 d (hs (Finset.mem_union_left _ he))⟩
  | @insert d T hn ih =>
    have hd' := Finset.disjoint_insert_right.mp hd
    by_cases he : (missed (M := M) D r).Nonempty
    · obtain ⟨x,hx⟩ := he
      let q := Function.update r d (x.val : ℤ)
      have sub : missed (M := M) (insert d D) q ⊆ (missed D r).erase x := by
        intro y hy
        have hy' := (Finset.mem_filter.mp hy).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rintro rfl
          exact hy' d (by simp) (by simp [q])
        · intro e he
          have ne : e ≠ d := by rintro rfl; exact hd'.1 he
          simpa [q, ne] using hy' e (Finset.mem_insert_of_mem he)
      apply ih (insert d D) q (Finset.disjoint_insert_left.mpr ⟨hn,hd'.2⟩)
      · have hc := Finset.card_le_card sub
        rw [Finset.card_erase_of_mem hx] at hc
        rw [Finset.card_insert_of_notMem hn] at h
        have hxpos := Finset.card_pos.mpr (show (missed (M := M) D r).Nonempty from ⟨x,hx⟩)
        omega
      · simpa using hs
    · apply ih D r hd'.2
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
        have hm := hs (Finset.mem_union_right D (Finset.mem_insert_self d T))
        exact Nat.add_pos_left (Finset.card_pos.mpr ⟨d,hm⟩) _
      · exact Finset.Subset.trans (Finset.union_subset_union_right (Finset.subset_insert d T)) hs

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R1_H1_R1.H1 := by
  classical
  rintro ⟨M,n,b,c,ho,ht,hallCond,hb⟩ hh
  obtain ⟨f,hf,hmem⟩ := hh n _ hallCond
  let D := Finset.univ.image f
  let r (d : ℕ) : ℤ := if h : ∃ i, f i = d then (c h.choose).val else 0
  have hr (i : Fin n) : r (f i) = (c i).val := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    simp [r, h, hf h.choose_spec]
  have sub : missed (M := M) D r ⊆ Finset.univ \ Finset.univ.biUnion b := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    apply (Finset.mem_filter.mp hx).2 (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
    rw [hr]
    exact (Finset.mem_filter.mp (hmem i)).2 x hi
  have ds : D ⊆ pool M := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.mem_filter.mp (hmem i)).1
  have dc : D.card = n := by simp [D, Finset.card_image_of_injective _ hf]
  have bound : (missed (M := M) D r).card < (pool M).card + (pool M \ D).card := by
    rw [Finset.card_sdiff_of_subset ds]
    have := Finset.card_le_card sub
    omega
  obtain ⟨q,hq⟩ := patch D (pool M \ D) r (Finset.disjoint_left.mpr fun _ he hm => (Finset.mem_sdiff.mp hm).2 he) bound
    (Finset.union_subset ds Finset.sdiff_subset)
  have pos (d : pool M) : (0 : ℤ) < d.val := by
    exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp d.property).2).1 ho.pos
  let a (d : pool M) : Fin d.val := ⟨(q d.val % (d.val : ℤ)).toNat, by
    have := Int.emod_lt_of_pos (q d.val) (pos d)
    have := pos d
    omega⟩
  refine ⟨M,a,ho,ht,lt_of_le_of_lt (Finset.card_le_card ?_) hq⟩
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro d hd h
  apply (Finset.mem_filter.mp hx).2 d hd
  change (d : ℤ) ∣ (x.val : ℤ) - (if h : d ∈ pool M then ((a ⟨d,h⟩).val : ℤ) else 0)
  rw [dif_pos hd]
  have hp : (0 : ℤ) < d := pos ⟨d,hd⟩
  change (d : ℤ) ∣ (x.val : ℤ) - ((q d % (d : ℤ)).toNat : ℤ)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), Int.emod_def, show (x.val : ℤ) - (q d - (d : ℤ) * (q d / d)) = (x.val : ℤ) - q d + (d : ℤ) * (q d / d) by ring]
  exact dvd_add h (dvd_mul_right _ _)

end OMA.R_Erdos7_erdos_7_R1_H1_R1_H1_R1
