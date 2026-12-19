import OMAStatements.S_oeis_a319120
import Mathlib

/-!
The two counts are transferred to the coefficient of the same bivariate series.
One transfer uses adjacent defects of 321-avoiding permutations. The other uses
marked gaps in postorders of decreasing Cartesian trees.
-/

namespace A319120

open OMA.S_oeis_a319120

noncomputable section

def Is321Free {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p k < p j ∧ p j < p i

def MarkedDeficiency (n k : ℕ) :=
  {q : Equiv.Perm (Fin n) × Finset (Fin n) //
    Is321Free q.1 ∧ q.2.card = k ∧
    (∀ i ∈ q.2, ∃ j : Fin n, j.val = i.val + 1 ∧ q.1 i < i ∧ q.1 j < j) ∧
    (∀ i ∈ q.2, ∀ j ∈ q.2, j.val ≠ i.val + 1)}

def Above {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) :=
  ∃ i, i < j ∧ p j < p i

def Below {n : ℕ} (p : Equiv.Perm (Fin n)) (j : Fin n) :=
  ∃ i, j < i ∧ p i < p j

private def marks {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => Above p i ∧ Below p i

@[simp] private theorem mem_marks {n : ℕ} {p : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ marks p ↔ Above p i ∧ Below p i := by
  classical
  simp [marks]

private theorem marks_card {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (marks p).card = middleCount p := by
  classical
  unfold middleCount
  apply congrArg Finset.card
  ext i
  simp [Above, Below]

theorem middle_has_adjacent_smaller {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids32x1 p)
    {j i l : Fin n} (hij : i < j) (hjl : j < l) (hl : p l < p j) (hi : p j < p i) :
    l.val = j.val + 1 := by
  have hleft : j.val < l.val := hjl
  by_contra h
  let k : Fin n := ⟨j.val + 1, by have := l.isLt; omega⟩
  apply hp
  exact ⟨i, j, k, l, hij, by change j.val < j.val + 1; omega,
    by change j.val + 1 < l.val; omega, hl, hi⟩

private theorem marked_next {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids32x1 p)
    {j : Fin n} (hj : j ∈ marks p) :
    ∃ l : Fin n, l.val = j.val + 1 ∧ p l < p j ∧ ¬ Below p l := by
  obtain ⟨⟨i, hij, hi⟩, ⟨l, hjl, hl⟩⟩ := mem_marks.mp hj
  have heq := middle_has_adjacent_smaller hp hij hjl hl hi
  refine ⟨l, heq, hl, ?_⟩
  rintro ⟨a, hla, ha⟩
  have hja : j < a := hjl.trans hla
  have hval := middle_has_adjacent_smaller hp hij hja (ha.trans hl) hi
  exact (ne_of_lt hla) (Fin.ext (heq.trans hval.symm))

private theorem marks_separate {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids32x1 p) :
    ∀ i ∈ marks p, ∀ j ∈ marks p, j.val ≠ i.val + 1 := by
  intro i hi j hj he
  obtain ⟨l, hl, _, hn⟩ := marked_next hp hi
  have hlj : l = j := Fin.ext (hl.trans he.symm)
  exact hn (by simpa only [hlj] using (mem_marks.mp hj).2)

theorem not_below_of_above {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Is321Free p) {i : Fin n} (hi : Above p i) : ¬ Below p i := by
  rintro ⟨b, hb, hb'⟩
  obtain ⟨a, ha, ha'⟩ := hi
  exact hp ⟨a, i, b, ha, hb, hb', ha'⟩

theorem above_iff_deficiency {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Is321Free p) (i : Fin n) : Above p i ↔ p i < i := by
  classical
  have image_card (S : Finset (Fin n)) :
      (S.image p).card = S.card := Finset.card_image_of_injective _ p.injective
  constructor
  · rintro ⟨a, hai, ha⟩
    have hn := not_below_of_above hp (show Above p i from ⟨a, hai, ha⟩)
    have hsub : Finset.Iio (p i) ⊂ (Finset.Iio i).image p := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro v hv
        have hv' := Finset.mem_Iio.mp hv
        have hpv : p (p.symm v) = v := p.apply_symm_apply v
        refine Finset.mem_image.mpr ⟨p.symm v, Finset.mem_Iio.mpr ?_, hpv⟩
        rcases lt_trichotomy (p.symm v) i with h | h | h
        · exact h
        · rw [h] at hpv
          exact (ne_of_lt hv' hpv.symm).elim
        · exact (hn ⟨_, h, hpv.symm ▸ hv'⟩).elim
      · intro h
        have hm : p a ∈ (Finset.Iio i).image p :=
          Finset.mem_image.mpr ⟨a, Finset.mem_Iio.mpr hai, rfl⟩
        rw [← h] at hm
        exact (not_lt_of_ge ha.le) (Finset.mem_Iio.mp hm)
    have hc := Finset.card_lt_card hsub
    rw [image_card, Fin.card_Iio, Fin.card_Iio] at hc
    exact hc
  · intro hi
    by_contra hn
    have hsub : (Finset.Iio i).image p ⊆ Finset.Iio (p i) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hji := Finset.mem_Iio.mp hj
      have hne : p j ≠ p i := fun h => (ne_of_lt hji) (p.injective h)
      exact Finset.mem_Iio.mpr (lt_of_le_of_ne (le_of_not_gt fun h => hn ⟨j, hji, h⟩) hne)
    have hc := Finset.card_le_card hsub
    rw [image_card, Fin.card_Iio, Fin.card_Iio] at hc
    exact (not_le_of_gt hi) hc

theorem below_iff_excedance {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Is321Free p) (i : Fin n) : Below p i ↔ i < p i := by
  let q := (Fin.revPerm.trans p).trans Fin.revPerm
  have hq (j : Fin n) : q j = (p j.rev).rev := rfl
  have hfree : Is321Free q := by
    rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
    exact hp ⟨c.rev, b.rev, a.rev, by simpa only [Fin.rev_lt_rev] using hbc,
      by simpa only [Fin.rev_lt_rev] using hab,
      by simpa only [hq, Fin.rev_lt_rev] using hba,
      by simpa only [hq, Fin.rev_lt_rev] using hcb⟩
  have hdual : Below p i ↔ Above q i.rev := by
    constructor
    · rintro ⟨j, hj, hv⟩
      exact ⟨j.rev, by simpa only [Fin.rev_lt_rev] using hj,
        by simpa only [hq, Fin.rev_rev, Fin.rev_lt_rev] using hv⟩
    · rintro ⟨j, hj, hv⟩
      exact ⟨j.rev, Fin.lt_rev_iff.mpr hj,
        by simpa only [hq, Fin.rev_rev, Fin.rev_lt_rev] using hv⟩
  rw [hdual, above_iff_deficiency hfree]
  simp only [hq, Fin.rev_rev, Fin.rev_lt_rev]

theorem strictMonoOn_excedances {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : Is321Free p) :
    StrictMonoOn p {i | i < p i} := by
  intro i _ j hj hij
  apply lt_of_le_of_ne
  · apply le_of_not_gt
    intro hn
    exact not_below_of_above hp ⟨i, hij, hn⟩ ((below_iff_excedance hp j).mpr hj)
  · exact p.injective.ne (ne_of_lt hij)

theorem strictMonoOn_nonexcedances {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : Is321Free p) :
    StrictMonoOn p {i | ¬ i < p i} := by
  intro i hi j _ hij
  apply lt_of_le_of_ne
  · apply le_of_not_gt
    intro hn
    exact hi ((below_iff_excedance hp i).mp ⟨j, hij, hn⟩)
  · exact p.injective.ne (ne_of_lt hij)

def Separated {n : ℕ} (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1

def Paired {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :=
  (i ∈ S ∧ j.val = i.val + 1) ∨ (j ∈ S ∧ i.val = j.val + 1)

private theorem paired_symm {n : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (h : Paired S i j) : Paired S j i := h.symm

private theorem paired_unique {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    {i j k : Fin n} (hj : Paired S i j) (hk : Paired S i k) : j = k := by
  rcases hj with ⟨his, hj⟩ | ⟨hjs, hj⟩ <;> rcases hk with ⟨his', hk⟩ | ⟨hks, hk⟩
  · exact Fin.ext (hj.trans hk.symm)
  · exact (hS _ hks _ his hk).elim
  · exact (hS _ hjs _ his' hj).elim
  · exact Fin.ext (by omega)

def shift {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : Fin n := by
  classical
  exact if h : ∃ j, Paired S i j then h.choose else i

private theorem shift_eq_of_paired {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    {i j : Fin n} (h : Paired S i j) : shift S i = j := by
  classical
  unfold shift
  split
  · rename_i h'
    exact paired_unique hS h'.choose_spec h
  · rename_i h'
    exact (h' ⟨j, h⟩).elim

theorem shift_eq_or_paired {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    shift S i = i ∨ Paired S i (shift S i) := by
  classical
  unfold shift
  split
  · rename_i h
    exact Or.inr h.choose_spec
  · exact Or.inl rfl

theorem shift_eq_of_not_paired {n : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (h : ∀ j, ¬ Paired S i j) : shift S i = i := by
  rcases shift_eq_or_paired S i with r | r
  · exact r
  · exact (h _ r).elim

theorem shift_shift {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    (i : Fin n) : shift S (shift S i) = i := by
  rcases shift_eq_or_paired S i with h | h
  · exact (congrArg (shift S) h).trans h
  · exact shift_eq_of_paired hS (paired_symm h)

def transpositions {n : ℕ} (S : Finset (Fin n)) (hS : Separated S) :
    Equiv.Perm (Fin n) where
  toFun := shift S
  invFun := shift S
  left_inv := shift_shift hS
  right_inv := shift_shift hS

@[simp] theorem transpositions_apply {n : ℕ} (S : Finset (Fin n)) (hS : Separated S)
    (i : Fin n) : transpositions S hS i = shift S i := rfl

private def twist {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : Separated S) : Equiv.Perm (Fin n) :=
  (transpositions S hS).trans p

@[simp] private theorem twist_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : Separated S) (i : Fin n) : twist p S hS i = p (shift S i) := rfl

private theorem twist_twist {n : ℕ} (p : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : Separated S) : twist (twist p S hS) S hS = p := by
  ext i
  simp [shift_shift hS]

private theorem twist_congr {n : ℕ} (p : Equiv.Perm (Fin n)) {S T : Finset (Fin n)}
    (hS : Separated S) (hT : Separated T) (h : S = T) : twist p S hS = twist p T hT := by
  subst T
  rfl

theorem shift_preserves_unpaired {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    {i j : Fin n} (hij : i < j) (hn : ¬ Paired S i j) : shift S i < shift S j := by
  have hv : i.val < j.val := hij
  have higher : (shift S i).val ≤ i.val + 1 := by
    rcases shift_eq_or_paired S i with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]
      omega
    · omega
    · omega
  have lower : j.val ≤ (shift S j).val + 1 := by
    rcases shift_eq_or_paired S j with h | ⟨_, h⟩ | ⟨_, h⟩
    · rw [h]
      omega
    · omega
    · omega
  have hne : (shift S i).val ≠ (shift S j).val := by
    intro h
    have e : shift S i = shift S j := Fin.ext h
    have e' := congrArg (shift S) e
    rw [shift_shift hS, shift_shift hS] at e'
    exact (ne_of_lt hij) e'
  change (shift S i).val < (shift S j).val
  by_contra h
  have he : shift S i = j := Fin.ext (by omega)
  rcases shift_eq_or_paired S i with hh | hh
  · exact (ne_of_lt hij) (hh.symm.trans he)
  · exact hn (he ▸ hh)

private theorem paired_of_flipped_order {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    {i j : Fin n} (hij : i < j) (h : ¬ shift S i < shift S j) :
    i ∈ S ∧ j.val = i.val + 1 := by
  classical
  have hpair : Paired S i j := by
    by_contra hn
    exact h (shift_preserves_unpaired hS hij hn)
  rcases hpair with a | ⟨_, he⟩
  · exact a
  · have hv : i.val < j.val := hij
    omega

theorem shift_pair {n : ℕ} {S : Finset (Fin n)} (hS : Separated S)
    {i j : Fin n} (hi : i ∈ S) (hj : j.val = i.val + 1) :
    shift S i = j ∧ shift S j = i :=
  ⟨shift_eq_of_paired hS (Or.inl ⟨hi, hj⟩),
    shift_eq_of_paired hS (Or.inr ⟨hi, hj⟩)⟩

private theorem not_paired_of_gap {n : ℕ} {S : Finset (Fin n)} {i j k : Fin n}
    (hij : i < j) (hjk : j < k) : ¬ Paired S i k := by
  have hi : i.val < j.val := hij
  have hk : j.val < k.val := hjk
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

private theorem next_lt {n : ℕ} {i j : Fin n} (h : j.val = i.val + 1) : i < j := by
  change i.val < j.val
  omega

private theorem marked_original_order {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : avoids32x1 p) {i j : Fin n} (hi : i ∈ marks p) (hj : j.val = i.val + 1) :
    p j < p i := by
  obtain ⟨l, hl, hd, _⟩ := marked_next hp hi
  have h : l = j := Fin.ext (hl.trans hj.symm)
  simpa [h] using hd

private theorem pull_inversion {n : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : avoids32x1 p) {i j : Fin n} (hij : i < j)
    (h : twist p (marks p) (marks_separate hp) j < twist p (marks p) (marks_separate hp) i) :
    shift (marks p) i < shift (marks p) j := by
  by_contra hn
  obtain ⟨hm, he⟩ := paired_of_flipped_order (marks_separate hp) hij hn
  obtain ⟨hi, hj⟩ := shift_pair (marks_separate hp) hm he
  change p (shift (marks p) j) < p (shift (marks p) i) at h
  rw [hi, hj] at h
  exact (not_lt_of_ge (marked_original_order hp hm he).le) h

private theorem forward_321 {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids32x1 p) :
    Is321Free (twist p (marks p) (marks_separate hp)) := by
  rintro ⟨i, j, l, hij, hjl, hld, hid⟩
  have hnewij := pull_inversion hp hij hid
  have hnewjl := pull_inversion hp hjl hld
  change p (shift (marks p) l) < p (shift (marks p) j) at hld
  change p (shift (marks p) j) < p (shift (marks p) i) at hid
  have hm : shift (marks p) j ∈ marks p :=
    mem_marks.mpr ⟨⟨_, hnewij, hid⟩, _, hnewjl, hld⟩
  have he := middle_has_adjacent_smaller hp hnewij hnewjl hld hid
  have hs := (shift_pair (marks_separate hp) hm he).1
  rw [shift_shift (marks_separate hp)] at hs
  rw [← hs] at hnewjl
  have he' := (shift_pair (marks_separate hp) hm he).2
  rw [shift_shift (marks_separate hp)] at he'
  rw [← he'] at hnewjl
  exact (not_lt_of_ge hjl.le) hnewjl

private theorem forward_deficiencies {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : avoids32x1 p)
    {i : Fin n} (hi : i ∈ marks p) :
    ∃ j : Fin n, j.val = i.val + 1 ∧
      twist p (marks p) (marks_separate hp) i < i ∧
      twist p (marks p) (marks_separate hp) j < j := by
  obtain ⟨j, hj, hd, _⟩ := marked_next hp hi
  obtain ⟨a, ha, hv⟩ := (mem_marks.mp hi).1
  have hij := next_lt hj
  have hS : Separated (marks p) := marks_separate hp
  obtain ⟨hsi, hsj⟩ := shift_pair hS hi hj
  have hapos := shift_preserves_unpaired hS (ha.trans hij) (not_paired_of_gap ha hij)
  rw [hsj] at hapos
  have hvalue (l : Fin n) : twist p (marks p) hS (shift (marks p) l) = p l := by
    change p (shift (marks p) (shift (marks p) l)) = p l
    rw [shift_shift hS]
  refine ⟨j, hj, (above_iff_deficiency (forward_321 hp) i).mp ?_,
    (above_iff_deficiency (forward_321 hp) j).mp ?_⟩
  · refine ⟨_, hapos, ?_⟩
    simpa only [hvalue, twist_apply p (marks p) hS i, hsi] using hd.trans hv
  · refine ⟨_, hapos.trans hij, ?_⟩
    simpa only [hvalue, twist_apply p (marks p) hS j, hsj] using hv

private theorem backward_decreasing_pair {n : ℕ} {p : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    {i j l : Fin n} (hS : Separated S) (hp : Is321Free p)
    (hmarked : ∀ a ∈ S, ∃ b : Fin n, b.val = a.val + 1 ∧ p a < a ∧ p b < b)
    (hij : i < j) (hjl : j < l) (hld : twist p S hS l < twist p S hS j)
    (hid : twist p S hS j < twist p S hS i) : j ∈ S ∧ l.val = j.val + 1 := by
  by_contra hn
  have hlpair : ¬ Paired S j l := by
    rintro (⟨hj, he⟩ | ⟨_, he⟩)
    · exact hn ⟨hj, he⟩
    · have hv : j.val < l.val := hjl
      omega
  have hnew := shift_preserves_unpaired hS hjl hlpair
  by_cases hip : Paired S i j
  · obtain ⟨him, he⟩ : i ∈ S ∧ j.val = i.val + 1 := by
      rcases hip with hi | ⟨_, he⟩
      · exact hi
      · have hv : i.val < j.val := hij
        omega
    obtain ⟨_, _, hdef, _⟩ := hmarked i him
    have hno := not_below_of_above hp ((above_iff_deficiency hp i).mpr hdef)
    have hsj := (shift_pair hS him he).2
    rw [hsj] at hnew
    exact hno ⟨_, hnew, by simpa only [twist_apply, hsj] using hld⟩
  · exact hp ⟨_, _, _, shift_preserves_unpaired hS hij hip, hnew,
      by simpa only [twist_apply] using hld, by simpa only [twist_apply] using hid⟩

private theorem backward_avoids {n : ℕ} {p : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hp : Is321Free p) (hS : Separated S)
    (hm : ∀ i ∈ S, ∃ j : Fin n, j.val = i.val + 1 ∧ p i < i ∧ p j < j) :
    avoids32x1 (twist p S hS) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hld, hid⟩
  have he := (backward_decreasing_pair hS hp hm hij (hjk.trans hkl) hld hid).2
  have hjv : j.val < k.val := hjk
  have hkv : k.val < l.val := hkl
  omega

private theorem backward_marks {n : ℕ} {p : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hp : Is321Free p) (hS : Separated S)
    (hm : ∀ i ∈ S, ∃ j : Fin n, j.val = i.val + 1 ∧ p i < i ∧ p j < j) :
    marks (twist p S hS) = S := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨a, ha, hva⟩, ⟨b, hb, hvb⟩⟩ := mem_marks.mp hi
    exact (backward_decreasing_pair hS hp hm ha hb hvb hva).1
  · intro hi
    obtain ⟨j, hj, hdi, hdj⟩ := hm i hi
    have hij := next_lt hj
    obtain ⟨a, haj, hva⟩ := (above_iff_deficiency hp j).mpr hdj
    have hai : a < i := by
      have hn := not_below_of_above hp ((above_iff_deficiency hp i).mpr hdi)
      have hv : p i < p j :=
        lt_of_le_of_ne (le_of_not_gt fun h => hn ⟨_, hij, h⟩) (p.injective.ne (ne_of_lt hij))
      have ha : a ≠ i := fun he => (not_lt_of_ge hv.le) (he ▸ hva)
      have hja : a.val < j.val := haj
      by_contra h
      have hv' : a.val = i.val := by
        change ¬ a.val < i.val at h
        omega
      exact ha (Fin.ext hv')
    have hn := not_below_of_above hp ((above_iff_deficiency hp i).mpr hdi)
    have hv : p i < p j :=
      lt_of_le_of_ne (le_of_not_gt fun h => hn ⟨_, hij, h⟩) (p.injective.ne (ne_of_lt hij))
    obtain ⟨hsi, hsj⟩ := shift_pair hS hi hj
    have hsa := shift_preserves_unpaired hS (hai.trans hij) (not_paired_of_gap hai hij)
    rw [hsj] at hsa
    apply mem_marks.mpr
    refine ⟨⟨shift S a, hsa, ?_⟩, ⟨j, hij, ?_⟩⟩
    · simpa only [twist_apply, hsi, shift_shift hS] using hva
    · simpa only [twist_apply, hsi, hsj] using hv

private def callanEquiv (n k : ℕ) :
    {p : Equiv.Perm (Fin n) // avoids32x1 p ∧ middleCount p = k} ≃ MarkedDeficiency n k where
  toFun p :=
    ⟨(twist p.val (marks p.val) (marks_separate p.prop.1), marks p.val),
      forward_321 p.prop.1, (marks_card p.val).trans p.prop.2,
      fun _ hi => forward_deficiencies p.prop.1 hi, marks_separate p.prop.1⟩
  invFun p :=
    let hfree := p.prop.1
    let hm := p.prop.2.2.1
    let hS := p.prop.2.2.2
    ⟨twist p.val.1 p.val.2 hS, backward_avoids hfree hS hm, by
      rw [← marks_card, backward_marks hfree hS hm]
      exact p.prop.2.1⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    exact twist_twist _ _ _
  right_inv p := by
    apply Subtype.ext
    dsimp only
    have hm := backward_marks p.prop.1 p.prop.2.2.2 p.prop.2.2.1
    apply Prod.ext
    · exact (twist_congr _ _ _ hm).trans (twist_twist _ _ _)
    · exact hm

theorem callanCount_eq_markedDeficiency (n k : ℕ) :
    callanCount n k = Nat.card (MarkedDeficiency n k) := by
  classical
  rw [← Nat.card_congr (callanEquiv n k)]
  unfold callanCount
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun p => by simp)).symm

end
end A319120

namespace A319120

inductive Move
  | up
  | flat
  | highFlat
  | down
  | markFF
  | markFD
  | markDF
  | markDD
  deriving DecidableEq

def Move.isMark : Move → Bool
  | .up | .flat | .highFlat | .down => false
  | .markFF | .markFD | .markDF | .markDD => true

def Move.advance : Move → ℕ → Option ℕ
  | .up, h => some (h + 1)
  | .flat, h => some h
  | .highFlat, h | .markFF, h => if h = 0 then none else some h
  | .down, h | .markFD, h => if h = 0 then none else some (h - 1)
  | .markDF, h => if h ≤ 1 then none else some (h - 1)
  | .markDD, h => if h ≤ 1 then none else some (h - 2)

def run (h : ℕ) : List Move → Option ℕ
  | [] => some h
  | m :: w => (m.advance h).bind fun h' => run h' w

def scan (h : ℕ) (w : List Move) : Prop := run h w = some 0

@[simp] theorem scan_nil (h : ℕ) : scan h [] ↔ h = 0 := by
  simp [scan, run]

theorem scan_cons (h : ℕ) (m : Move) (w : List Move) :
    scan h (m :: w) ↔ ∃ h', m.advance h = some h' ∧ scan h' w := by
  cases he : m.advance h <;> simp [scan, run, he]

def MarkedPath (N k : ℕ) :=
  {w : List Move // w.length = N ∧ (w.filter Move.isMark).length = k ∧ scan 0 w}

theorem run_append (h : ℕ) (u v : List Move) :
    run h (u ++ v) = (run h u).bind (fun h' => run h' v) := by
  induction u generalizing h with
  | nil => rfl
  | cons m u ih =>
      cases he : m.advance h <;> simp [run, he, ih]

instance (h : ℕ) (w : List Move) : Decidable (scan h w) :=
  inferInstanceAs (Decidable (run h w = some 0))

theorem scan_append (h : ℕ) (u v : List Move) :
    scan h (u ++ v) ↔ ∃ j, run h u = some j ∧ scan j v := by
  cases e : run h u <;> simp [scan, run_append, e]

theorem MarkedPath.mark_le {N k : ℕ} (w : MarkedPath N k) : k ≤ N := by
  calc
    k = (w.val.filter Move.isMark).length := w.2.2.1.symm
    _ ≤ w.val.length := List.length_filter_le _ _
    _ = N := w.2.1

end A319120

namespace A319120

open Finset

/-- Rank selection from a finite subset of a finite linear order. -/
noncomputable def pick {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) : Fin n :=
  s.orderEmbOfFin rfl i

theorem pick_mem {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) : pick s i ∈ s :=
  s.orderEmbOfFin_mem rfl i

theorem pick_strict {n : ℕ} (s : Finset (Fin n)) : StrictMono (pick s) :=
  (s.orderEmbOfFin rfl).strictMono

theorem pick_surj {n : ℕ} {s : Finset (Fin n)} {t : Fin n} (ht : t ∈ s) :
    ∃ i : Fin s.card, pick s i = t := by
  let e := s.orderIsoOfFin rfl
  exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩

theorem card_filter_pick {n : ℕ} (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (s.filter P).card = (Finset.univ.filter fun i : Fin s.card => P (pick s i)).card := by
  symm
  refine Finset.card_bij (fun i _ => pick s i) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨pick_mem _ _, (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact (pick_strict s).injective h
  · intro v hv
    obtain ⟨hv, hp⟩ := mem_filter.mp hv
    obtain ⟨i, rfl⟩ := pick_surj hv
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

theorem pick_downward_iff {n : ℕ} (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ ⦃x y⦄, x ≤ y → P y → P x) (i : Fin s.card) :
    P (pick s i) ↔ i.val < (s.filter P).card := by
  rw [card_filter_pick]
  constructor
  · intro hi
    have hs : Iic i ⊆ Finset.univ.filter (fun j => P (pick s j)) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hP ((pick_strict s).monotone (mem_Iic.mp hj)) hi⟩
    have hc := card_le_card hs
    rw [Fin.card_Iic] at hc
    omega
  · intro hi
    by_contra h
    have hs : Finset.univ.filter (fun j => P (pick s j)) ⊆ Iio i := by
      intro j hj
      refine mem_Iio.mpr (lt_of_not_ge fun hge => ?_)
      exact h (hP ((pick_strict s).monotone hge) (mem_filter.mp hj).2)
    have hc := card_le_card hs
    rw [Fin.card_Iio] at hc
    omega

def below {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℕ := (s.filter (· < i)).card

def through {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℕ := (s.filter (· ≤ i)).card

theorem pick_lt_iff {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) (j : Fin n) :
    pick s i < j ↔ i.val < below s j :=
  pick_downward_iff s (· < j) (fun {_ _} h h' => lt_of_le_of_lt h h') i

theorem pick_le_iff {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) (j : Fin n) :
    pick s i ≤ j ↔ i.val < through s j :=
  pick_downward_iff s (· ≤ j) (fun {_ _} h h' => le_trans h h') i

theorem below_pick {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    below s (pick s i) = i.val := by
  rw [below, card_filter_pick]
  have h : (Finset.univ.filter fun j => pick s j < pick s i) = Iio i := by
    ext j
    simp [(pick_strict s).lt_iff_lt]
  rw [h, Fin.card_Iio]

theorem through_eq_below {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    through s i = below s i + if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · have h : s.filter (· ≤ i) = insert i (s.filter (· < i)) := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with hlt | rfl
        · exact .inr ⟨hj, hlt⟩
        · exact .inl rfl
      · rintro (rfl | ⟨hj, hji⟩)
        · exact ⟨hi, le_rfl⟩
        · exact ⟨hj, hji.le⟩
    simp [through, below, h, hi]
  · simp only [if_neg hi, Nat.add_zero, through, below]
    congr 1
    ext j
    simp only [mem_filter]
    exact and_congr_right fun hj => ⟨fun h => lt_of_le_of_ne h (fun he => hi (he ▸ hj)), le_of_lt⟩

theorem below_compl {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    below sᶜ i = i.val - below s i := by
  have h₁ : s.filter (· < i) = (Iio i).filter (· ∈ s) := by ext j; simp [and_comm]
  have h₂ : sᶜ.filter (· < i) = (Iio i).filter (· ∉ s) := by ext j; simp [and_comm]
  have h := Finset.card_filter_add_card_filter_not (s := Iio i) (p := (· ∈ s))
  rw [← h₁, ← h₂, Fin.card_Iio] at h
  unfold below
  omega

theorem through_compl {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    through sᶜ i = i.val + 1 - through s i := by
  have h₁ : s.filter (· ≤ i) = (Iic i).filter (· ∈ s) := by ext j; simp [and_comm]
  have h₂ : sᶜ.filter (· ≤ i) = (Iic i).filter (· ∉ s) := by ext j; simp [and_comm]
  have h := Finset.card_filter_add_card_filter_not (s := Iic i) (p := (· ∈ s))
  rw [← h₁, ← h₂, Fin.card_Iic] at h
  unfold through
  omega

theorem below_eq_through_prev {n : ℕ} (s : Finset (Fin n)) (i j : Fin n)
    (hi : i.val + 1 = j.val) : below s j = through s i := by
  unfold below through
  congr 1
  ext v
  have hv : v < j ↔ v ≤ i := by
    change v.val < j.val ↔ v.val ≤ i.val
    omega
  simp only [mem_filter, hv]

/-- Match the elements of two equal-sized finite sets in increasing order. -/
noncomputable def orderedMatching {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card) :
    s ≃o t :=
  (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h.symm)

theorem matching_below {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card) (i : s) :
    below t (orderedMatching s t h i) = below s i := by
  obtain ⟨k,hk⟩ := pick_surj i.2
  have he : s.orderIsoOfFin rfl k = i := Subtype.ext hk
  have h' : (orderedMatching s t h i : Fin n) = pick t (Fin.cast h k) := by
    unfold orderedMatching pick
    rw [← he]
    simp only [OrderIso.trans_apply, OrderIso.symm_apply_apply, Finset.coe_orderIsoOfFin_apply,
      Finset.orderEmbOfFin_apply]
    rfl
  rw [h', ← hk, below_pick, below_pick]
  rfl

theorem orderedMatching_eq_of_strictMono {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card)
    (p : Equiv.Perm (Fin n)) (hs : s.image p = t) (hm : StrictMonoOn p (s : Set (Fin n)))
    (i : s) : (orderedMatching s t h i : Fin n) = p i := by
  have hc : (s.filter (· < i.val)).image p = t.filter (· < p i) := by
    ext j
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hs ▸ mem_image_of_mem p hv.1, hm hv.1 i.2 hv.2⟩
    · rintro ⟨hj, hj'⟩
      rw [← hs] at hj
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      have hvi : v < i.val := lt_of_not_ge (fun hi => (not_lt_of_ge (hm.monotoneOn i.2 hv hi)) hj')
      exact ⟨v, ⟨hv,hvi⟩,rfl⟩
  have hc' : below t (p i) = below s i := by
    unfold below
    rw [← hc, Finset.card_image_of_injective _ p.injective]
  have hp : p i ∈ t := hs ▸ mem_image_of_mem p i.2
  obtain ⟨u,hu⟩ := pick_surj (orderedMatching s t h i).2
  obtain ⟨v,hv⟩ := pick_surj hp
  have hm' := matching_below s t h i
  rw [← hu, below_pick] at hm'
  rw [← hv, below_pick] at hc'
  have he : u = v := Fin.ext (hm'.trans hc'.symm)
  exact hu.symm.trans (he ▸ hv)

end A319120

namespace A319120

open Finset

theorem matching_lt_iff {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card)
    (i : s) (j : Fin n) :
    (orderedMatching s t h i : Fin n) < j ↔ below s i < below t j := by
  obtain ⟨idx, hi⟩ := pick_surj (orderedMatching s t h i).2
  rw [← hi, pick_lt_iff, ← below_pick t idx, hi, matching_below]

theorem matching_le_iff {n : ℕ} (s t : Finset (Fin n)) (h : s.card = t.card)
    (i : s) (j : Fin n) :
    (orderedMatching s t h i : Fin n) ≤ j ↔ below s i < through t j := by
  obtain ⟨idx, hi⟩ := pick_surj (orderedMatching s t h i).2
  rw [← hi, pick_le_iff, ← below_pick t idx, hi, matching_below]

structure ExcedanceCode (n : ℕ) where
  starts : Finset (Fin n)
  ends : Finset (Fin n)
  balance : starts.card = ends.card
  delay (i : Fin n) : through ends i ≤ below starts i

namespace ExcedanceCode

private theorem compl_balance {n : ℕ} (c : ExcedanceCode n) :
    c.startsᶜ.card = c.endsᶜ.card := by simp [Finset.card_compl, c.balance]

/-- Complete the increasing matches on the two pairs of subsets to a permutation. -/
noncomputable def toPerm {n : ℕ} (c : ExcedanceCode n) : Equiv.Perm (Fin n) where
  toFun i := if h : i ∈ c.starts then
    orderedMatching c.starts c.ends c.balance ⟨i,h⟩
  else orderedMatching c.startsᶜ c.endsᶜ (compl_balance c) ⟨i, mem_compl.mpr h⟩
  invFun j := if h : j ∈ c.ends then
    (orderedMatching c.starts c.ends c.balance).symm ⟨j,h⟩
  else (orderedMatching c.startsᶜ c.endsᶜ (compl_balance c)).symm ⟨j, mem_compl.mpr h⟩
  left_inv i := by
    by_cases h : i ∈ c.starts
    · simp only [dif_pos h]
      let x := orderedMatching c.starts c.ends c.balance ⟨i,h⟩
      have hx : x.val ∈ c.ends := x.2
      simp only [dif_pos hx, x]
      exact congrArg Subtype.val ((orderedMatching c.starts c.ends c.balance).symm_apply_apply ⟨i,h⟩)
    · simp only [dif_neg h]
      let x := orderedMatching c.startsᶜ c.endsᶜ (compl_balance c) ⟨i, mem_compl.mpr h⟩
      have hx : x.val ∉ c.ends := mem_compl.mp x.2
      simp only [dif_neg hx, x]
      exact congrArg Subtype.val ((orderedMatching c.startsᶜ c.endsᶜ (compl_balance c)).symm_apply_apply
        ⟨i,mem_compl.mpr h⟩)
  right_inv j := by
    by_cases h : j ∈ c.ends
    · simp only [dif_pos h]
      let x := (orderedMatching c.starts c.ends c.balance).symm ⟨j,h⟩
      have hx : x.val ∈ c.starts := x.2
      simp only [dif_pos hx, x]
      exact congrArg Subtype.val ((orderedMatching c.starts c.ends c.balance).apply_symm_apply ⟨j,h⟩)
    · simp only [dif_neg h]
      let x := (orderedMatching c.startsᶜ c.endsᶜ (compl_balance c)).symm ⟨j,mem_compl.mpr h⟩
      have hx : x.val ∉ c.starts := mem_compl.mp x.2
      simp only [dif_neg hx, x]
      exact congrArg Subtype.val ((orderedMatching c.startsᶜ c.endsᶜ (compl_balance c)).apply_symm_apply
        ⟨j,mem_compl.mpr h⟩)

theorem toPerm_in {n : ℕ} (c : ExcedanceCode n) {i : Fin n} (hi : i ∈ c.starts) :
    c.toPerm i = (orderedMatching c.starts c.ends c.balance ⟨i,hi⟩ : Fin n) :=
  dif_pos hi

theorem toPerm_out {n : ℕ} (c : ExcedanceCode n) {i : Fin n} (hi : i ∉ c.starts) :
    c.toPerm i = (orderedMatching c.startsᶜ c.endsᶜ (compl_balance c) ⟨i,mem_compl.mpr hi⟩ : Fin n) :=
  dif_neg hi

theorem toPerm_image {n : ℕ} (c : ExcedanceCode n) :
    c.starts.image c.toPerm = c.ends := by
  ext j
  simp only [mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [c.toPerm_in hi]
    exact (orderedMatching c.starts c.ends c.balance ⟨i,hi⟩).2
  · intro hj
    let e := orderedMatching c.starts c.ends c.balance
    let i := e.symm ⟨j,hj⟩
    refine ⟨i, i.2, ?_⟩
    rw [c.toPerm_in i.2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)

theorem toPerm_exceeds {n : ℕ} (c : ExcedanceCode n) (i : Fin n) :
    i < c.toPerm i ↔ i ∈ c.starts := by
  by_cases hi : i ∈ c.starts
  · refine ⟨fun _ => hi,fun _ => ?_⟩
    rw [c.toPerm_in hi]
    apply lt_of_not_ge
    rw [matching_le_iff]
    exact not_lt_of_ge (c.delay i)
  · have hle : c.toPerm i ≤ i := by
      rw [c.toPerm_out hi, matching_le_iff]
      change below c.startsᶜ i < through c.endsᶜ i
      rw [below_compl, through_compl]
      have hd := c.delay i
      have hs : below c.starts i ≤ i.val := by
        unfold below
        refine (card_le_card (show c.starts.filter (· < i) ⊆ Iio i from ?_)).trans ?_
        · simp [Finset.subset_iff]
        · simp [Fin.card_Iio]
      omega
    exact ⟨fun h => ((not_lt_of_ge hle) h).elim,fun h => (hi h).elim⟩

theorem toPerm_deficiency {n : ℕ} (c : ExcedanceCode n) (i : Fin n) :
    c.toPerm i < i ↔ i ∉ c.starts ∧ below c.ends i < below c.starts i := by
  by_cases hi : i ∈ c.starts
  · simp [hi, not_lt_of_gt ((c.toPerm_exceeds i).mpr hi)]
  · rw [c.toPerm_out hi, matching_lt_iff, below_compl, below_compl]
    have hs : below c.starts i ≤ i.val := by
      unfold below
      exact (card_le_card (by intro j hj; exact mem_Iio.mpr (mem_filter.mp hj).2)).trans_eq
        (Fin.card_Iio (b := i))
    have hd := c.delay i
    rw [through_eq_below] at hd
    simp only [hi, not_false_eq_true, true_and]
    omega

theorem toPerm_increasing {n : ℕ} (c : ExcedanceCode n) {i j : Fin n}
    (h : i < j) (same : i ∈ c.starts ↔ j ∈ c.starts) : c.toPerm i < c.toPerm j := by
  by_cases hi : i ∈ c.starts
  · rw [c.toPerm_in hi, c.toPerm_in (same.mp hi)]
    exact (orderedMatching _ _ c.balance).strictMono h
  · have hj : j ∉ c.starts := fun hj => hi (same.mpr hj)
    rw [c.toPerm_out hi, c.toPerm_out hj]
    exact (orderedMatching _ _ (compl_balance c)).strictMono h

theorem toPerm_avoids {n : ℕ} (c : ExcedanceCode n) :
    ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ c.toPerm k < c.toPerm j ∧ c.toPerm j < c.toPerm i := by
  rintro ⟨i,j,k,hij,hjk,hkj,hji⟩
  by_cases h₁ : i ∈ c.starts ↔ j ∈ c.starts
  · exact (not_lt_of_ge (c.toPerm_increasing hij h₁).le) hji
  by_cases h₂ : j ∈ c.starts ↔ k ∈ c.starts
  · exact (not_lt_of_ge (c.toPerm_increasing hjk h₂).le) hkj
  have h₃ : i ∈ c.starts ↔ k ∈ c.starts := by tauto
  exact (not_lt_of_ge (c.toPerm_increasing (hij.trans hjk) h₃).le) (hkj.trans hji)

def excedances {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < p i

def ofPerm {n : ℕ} (p : Equiv.Perm (Fin n)) : ExcedanceCode n where
  starts := excedances p
  ends := (excedances p).image p
  balance := (card_image_of_injective _ p.injective).symm
  delay j := by
    unfold through below
    have hs : ((excedances p).image p).filter (· ≤ j) ⊆
        ((excedances p).filter (· < j)).image p := by
      intro a ha
      obtain ⟨hab, haj⟩ := mem_filter.mp ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hab
      have hp := (mem_filter.mp hi).2
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi, hp.trans_le haj⟩)
    exact (card_le_card hs).trans_eq (card_image_of_injective _ p.injective)

@[simp] theorem ofPerm_toPerm {n : ℕ} (c : ExcedanceCode n) : ofPerm c.toPerm = c := by
  have hs : excedances c.toPerm = c.starts := by
    ext i
    simpa [excedances] using c.toPerm_exceeds i
  have ht : (excedances c.toPerm).image c.toPerm = c.ends := by rw [hs, toPerm_image]
  cases c
  simp_all [ofPerm]

private theorem increasing_excedances {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p k < p j ∧ p j < p i) :
    StrictMonoOn p (excedances p : Set (Fin n)) := by
  intro i _ j hj hij
  by_contra! hp
  have hji : p j < p i := lt_of_le_of_ne hp (fun hn => (ne_of_lt hij) (p.injective hn).symm)
  have hsub : Iio (p j) ⊆ (Iio j).image p := by
    intro a ha
    let u := p.symm a
    have hu : p u = a := p.apply_symm_apply a
    have hau : p u < p j := by rw [hu]; exact mem_Iio.mp ha
    have huv : u < j := by
      rcases lt_trichotomy u j with hlt | he | hgt
      · exact hlt
      · simp [he] at hau
      · exact (h ⟨i,j,u,hij,hgt,hau,hji⟩).elim
    exact mem_image.mpr ⟨u, mem_Iio.mpr huv, hu⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ p.injective, Fin.card_Iio, Fin.card_Iio] at hc
  exact (not_lt_of_ge (show p j ≤ j from hc)) (mem_filter.mp hj).2

private theorem increasing_compl {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p k < p j ∧ p j < p i) :
    StrictMonoOn p ((excedances p)ᶜ : Set (Fin n)) := by
  intro i hi j _ hij
  by_contra! hp
  have hji : p j < p i := lt_of_le_of_ne hp (fun hn => (ne_of_lt hij) (p.injective hn).symm)
  have hnot : p j ∉ (Iio i).image p := by
    intro he
    obtain ⟨k,hk,he⟩ := mem_image.mp he
    have hg := (mem_Iio.mp hk).trans hij
    exact (ne_of_lt hg) (p.injective he)
  have hsub : insert (p j) ((Iio i).image p) ⊆ Iio (p i) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | hm
    · exact mem_Iio.mpr hji
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
      have hki := mem_Iio.mp hk
      have hne : p i ≠ p k := fun he => (ne_of_lt hki) (p.injective he).symm
      refine mem_Iio.mpr (lt_of_not_ge (fun hle => ?_))
      exact h ⟨k,i,j,hki,hij,hji,lt_of_le_of_ne hle hne⟩
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_image_of_injective _ p.injective,
    Fin.card_Iio, Fin.card_Iio] at hc
  have hhi : ¬ i < p i := by simpa [excedances] using hi
  exact hhi (show i < p i from by omega)

theorem toPerm_ofPerm {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ p k < p j ∧ p j < p i) :
    (ofPerm p).toPerm = p := by
  apply Equiv.ext
  intro i
  let c := ofPerm p
  by_cases hi : i ∈ c.starts
  · rw [c.toPerm_in hi]
    exact orderedMatching_eq_of_strictMono c.starts c.ends c.balance p rfl
      (increasing_excedances p h) ⟨i,hi⟩
  · rw [c.toPerm_out hi]
    have he : c.startsᶜ.image p = c.endsᶜ := by
      ext j
      simp only [mem_image, mem_compl]
      change (∃ x, x ∉ c.starts ∧ p x = j) ↔ j ∉ c.starts.image p
      simp only [mem_image]
      constructor
      · rintro ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
        exact hx ((p.injective he) ▸ hy)
      · intro hj
        refine ⟨p.symm j, ?_, p.apply_symm_apply j⟩
        exact fun hz => hj ⟨_,hz,p.apply_symm_apply j⟩
    have hm : StrictMonoOn p ((c.startsᶜ : Finset (Fin n)) : Set (Fin n)) := by
      intro j hj k hk hlt
      have hj' : j ∉ excedances p := mem_compl.mp (show j ∈ c.startsᶜ from hj)
      have hk' : k ∉ excedances p := mem_compl.mp (show k ∈ c.startsᶜ from hk)
      exact increasing_compl p h hj' hk' hlt
    exact orderedMatching_eq_of_strictMono c.startsᶜ c.endsᶜ (compl_balance c) p he hm
      ⟨i,mem_compl.mpr hi⟩

end ExcedanceCode

end A319120

namespace A319120

open Finset

abbrev Flags := Bool × Bool

def amount : Bool → ℕ
  | false => 0
  | true => 1

def FlagMove : Flags → Move
  | (true, false) => .up
  | (false, false) => .flat
  | (true, true) => .highFlat
  | (false, true) => .down

theorem advance_flags (p : Flags) (h k : ℕ) :
    (FlagMove p).advance h = some k ↔ amount p.2 ≤ h ∧ k + amount p.2 = h + amount p.1 := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> cases h <;> simp [FlagMove, Move.advance, amount] <;> omega

theorem unmarked_flag (p : Flags) : (FlagMove p).isMark = false := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

theorem flag_injective : Function.Injective FlagMove := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [FlagMove]

def activeSet {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i

private theorem card_filter_succ {n : ℕ} (p : Fin (n+1) → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin (n+1))).filter p).card =
      (if p 0 then 1 else 0) + ((Finset.univ : Finset (Fin n)).filter fun i => p i.succ).card := by
  simp only [Finset.card_filter]
  exact Fin.sum_univ_succ _

theorem activeSet_card_succ {n : ℕ} (f : Fin (n+1) → Bool) :
    (activeSet f).card = amount (f 0) + (activeSet fun i : Fin n => f i.succ).card := by
  unfold activeSet
  rw [card_filter_succ]
  cases hf : f 0 <;> simp [amount]

theorem below_activeSet_zero {n : ℕ} (f : Fin (n+1) → Bool) :
    below (activeSet f) 0 = 0 := by
  simp [below]

theorem through_activeSet_zero {n : ℕ} (f : Fin (n+1) → Bool) :
    through (activeSet f) 0 = amount (f 0) := by
  rw [through_eq_below, below_activeSet_zero, zero_add]
  cases hf : f 0 <;> simp [hf, activeSet, amount]

theorem below_activeSet_succ {n : ℕ} (f : Fin (n+1) → Bool) (i : Fin n) :
    below (activeSet f) i.succ =
      amount (f 0) + below (activeSet fun j : Fin n => f j.succ) i := by
  unfold below activeSet
  rw [Finset.filter_filter, Finset.filter_filter, card_filter_succ]
  cases hf : f 0 <;> simp [amount, Fin.succ_lt_succ_iff]

theorem through_activeSet_succ {n : ℕ} (f : Fin (n+1) → Bool) (i : Fin n) :
    through (activeSet f) i.succ =
      amount (f 0) + through (activeSet fun j : Fin n => f j.succ) i := by
  unfold through activeSet
  rw [Finset.filter_filter, Finset.filter_filter, card_filter_succ]
  cases hf : f 0 <;> simp [amount, Fin.succ_le_succ_iff]

/-- The rank inequality on the two selected sets is the availability rule for the
walk which consumes the end flag before setting the start flag. -/
theorem scan_ofFn_flags {n : ℕ} (f : Fin n → Flags) (h : ℕ) :
    scan h (List.ofFn fun i => FlagMove (f i)) ↔
      (∀ i, through (activeSet fun j => (f j).2) i ≤ h + below (activeSet fun j => (f j).1) i) ∧
      h + (activeSet fun j => (f j).1).card = (activeSet fun j => (f j).2).card := by
  induction n generalizing h with
  | zero => simp [activeSet]
  | succ n ih =>
    rw [List.ofFn_succ, scan_cons]
    let a := amount (f 0).1
    let b := amount (f 0).2
    constructor
    · rintro ⟨h', he, ht⟩
      obtain ⟨hh,hhe⟩ := (advance_flags _ _ _).mp he
      obtain ⟨hl,hb⟩ := (ih (fun i => f i.succ) h').mp ht
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [through_activeSet_zero, below_activeSet_zero, add_zero]
          exact hh
        · rw [through_activeSet_succ, below_activeSet_succ]
          have hj := hl j
          omega
      · rw [activeSet_card_succ, activeSet_card_succ]
        omega
    · rintro ⟨hl,hb⟩
      have hh := hl 0
      rw [through_activeSet_zero, below_activeSet_zero, add_zero] at hh
      let h' := h + a - b
      have he : h' + b = h + a := by dsimp [h',a,b]; omega
      refine ⟨h', (advance_flags _ _ _).mpr ⟨hh,he⟩, (ih (fun i => f i.succ) h').mpr ?_⟩
      constructor
      · intro i
        have hi := hl i.succ
        rw [through_activeSet_succ, below_activeSet_succ] at hi
        dsimp only [a,b] at he
        omega
      · rw [activeSet_card_succ, activeSet_card_succ] at hb
        dsimp only [a,b] at he
        omega

def ExcedanceCode.flags {n : ℕ} (c : ExcedanceCode n) (i : Fin n) : Flags :=
  (decide (i ∈ c.starts), decide (i ∈ c.ends))

theorem activeSet_flags_start {n : ℕ} (c : ExcedanceCode n) :
    (activeSet fun i => (c.flags i).1) = c.starts := by
  ext i
  simp [activeSet, ExcedanceCode.flags]

theorem activeSet_flags_end {n : ℕ} (c : ExcedanceCode n) :
    (activeSet fun i => (c.flags i).2) = c.ends := by
  ext i
  simp [activeSet, ExcedanceCode.flags]

theorem flags_valid {n : ℕ} (c : ExcedanceCode n) :
    scan 0 (List.ofFn fun i => FlagMove (c.flags i)) := by
  rw [scan_ofFn_flags, activeSet_flags_start, activeSet_flags_end]
  simpa using And.intro c.delay c.balance

def codeOfFlags {n : ℕ} (f : Fin n → Flags) (h : scan 0 (List.ofFn fun i => FlagMove (f i))) :
    ExcedanceCode n :=
  ⟨activeSet fun i => (f i).1, activeSet fun i => (f i).2,
    by simpa using ((scan_ofFn_flags f 0).mp h).2,
    by simpa using ((scan_ofFn_flags f 0).mp h).1⟩

@[simp] theorem codeOfFlags_flags {n : ℕ} (c : ExcedanceCode n) :
    codeOfFlags c.flags (flags_valid c) = c := by
  cases c
  simp [codeOfFlags, activeSet_flags_start, activeSet_flags_end]

@[simp] theorem flags_codeOfFlags {n : ℕ} (f : Fin n → Flags) (h) :
    (codeOfFlags f h).flags = f := by
  funext i
  simp [codeOfFlags, ExcedanceCode.flags, activeSet]

end A319120

namespace A319120

abbrev Tagged := Flags × Bool

def markMove : Bool → Bool → Move
  | false, false => .markFF
  | false, true => .markFD
  | true, false => .markDF
  | true, true => .markDD

def markTags (b c : Bool) : List Tagged :=
  [((false, b), true), ((false, c), false)]

def Move.tags : Move → List Tagged
  | .up => [((true, false), false)]
  | .flat => [((false, false), false)]
  | .highFlat => [((true, true), false)]
  | .down => [((false, true), false)]
  | .markFF => markTags false false
  | .markFD => markTags false true
  | .markDF => markTags true false
  | .markDD => markTags true true

def expandTags : List Move → List Tagged
  | [] => []
  | m :: w => m.tags ++ expandTags w

def contractTags : List Tagged → List Move
  | [] => []
  | (p, false) :: w => FlagMove p :: contractTags w
  | ((false, b), true) :: ((false, c), false) :: w => markMove b c :: contractTags w
  | _ => []

@[simp] theorem contract_expandTags (w : List Move) : contractTags (expandTags w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [expandTags, Move.tags, markTags, contractTags, FlagMove, markMove, ih]

@[simp] theorem length_expandTags (w : List Move) :
    (expandTags w).length = w.length + (w.filter Move.isMark).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases a <;> simp [expandTags, Move.tags, markTags, List.filter_cons, Move.isMark, ih] <;> omega

@[simp] theorem marks_expandTags (w : List Move) :
    ((expandTags w).filter Prod.snd).length = (w.filter Move.isMark).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases a <;> simp [expandTags, Move.tags, markTags, List.filter_cons, Move.isMark, ih]

/-- A flag may consume only an open position. A marked position and its successor
are both strict deficiencies, and the successor does not start a new mark. -/
def GoodTags : ℕ → List Tagged → Prop
  | h, [] => h = 0
  | h, t :: w =>
      ∃ j, (FlagMove t.1).advance h = some j ∧
        (t.2 = true → t.1.1 = false ∧ 0 < h ∧
          ∃ u v, w = u :: v ∧ u.2 = false ∧ u.1.1 = false ∧ 0 < j) ∧
        GoodTags j w

@[simp] theorem goodTags_plain (p : Flags) (w : List Tagged) (h : ℕ) :
    GoodTags h ((p, false) :: w) ↔
      ∃ j, (FlagMove p).advance h = some j ∧ GoodTags j w := by
  simp [GoodTags]

theorem flagMove_tags (p : Flags) : (FlagMove p).tags = [(p, false)] := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

theorem markMove_tags (b c : Bool) : (markMove b c).tags = markTags b c := by
  cases b <;> cases c <;> rfl

private theorem advance_markMove (b c : Bool) (h j : ℕ) :
    (markMove b c).advance h = some j ↔
      ∃ t, (FlagMove (false,b)).advance h = some t ∧
        0 < h ∧ 0 < t ∧ (FlagMove (false,c)).advance t = some j := by
  cases b <;> cases c <;> rcases h with _ | _ | h <;>
    simp [markMove, Move.advance, FlagMove, Nat.add_assoc]

@[simp] theorem goodTags_mark (b c : Bool) (w : List Tagged) (h : ℕ) :
    GoodTags h (markTags b c ++ w) ↔
      ∃ j, (markMove b c).advance h = some j ∧ GoodTags j w := by
  change GoodTags h (((false,b),true) :: ((false,c),false) :: w) ↔ _
  simp only [GoodTags, true_implies, List.cons.injEq, Bool.false_eq_true, false_implies, true_and]
  constructor
  · rintro ⟨t, ht, ⟨hh, u, v, ⟨eu,ev⟩, _, _, htp⟩, j, hj, hrest⟩
    subst u v
    exact ⟨j, (advance_markMove _ _ _ _).mpr ⟨t,ht,hh,htp,hj⟩, hrest⟩
  · rintro ⟨j,hj,hrest⟩
    obtain ⟨t,ht,hh,htp,hj⟩ := (advance_markMove _ _ _ _).mp hj
    exact ⟨t,ht, ⟨hh,_,_,⟨rfl,rfl⟩,rfl,rfl,htp⟩, j,hj,hrest⟩

theorem goodTags_expandTags (w : List Move) (h : ℕ) :
    GoodTags h (expandTags w) ↔ scan h w := by
  induction w generalizing h with
  | nil => simp [expandTags, GoodTags]
  | cons a w ih =>
      rw [expandTags, scan_cons]
      cases a <;> simp [Move.tags, FlagMove, markMove, goodTags_plain, goodTags_mark, ih]

theorem goodTags_contract {w : List Tagged} {h : ℕ} (hw : GoodTags h w) :
    expandTags (contractTags w) = w ∧ scan h (contractTags w) := by
  match w with
  | [] => exact ⟨rfl, (scan_nil h).mpr hw⟩
  | (p,false) :: w =>
      obtain ⟨j,hj,hw⟩ := (goodTags_plain p w h).mp hw
      obtain ⟨he, hs⟩ := goodTags_contract hw
      exact ⟨by simp [contractTags, expandTags, flagMove_tags, he],
        (scan_cons _ _ _).mpr ⟨j,hj,hs⟩⟩
  | (p,true) :: w =>
      obtain ⟨j, hj, hpair, hrest⟩ := hw
      obtain ⟨hp, _, u,v,he,hu,hu',_⟩ := hpair rfl
      have hlen : v.length < ((p,true) :: w).length := by rw [he]; simp only [List.length_cons]; omega
      subst w
      obtain ⟨a,b⟩ := p
      obtain ⟨⟨c,d⟩,u⟩ := u
      change a = false at hp
      change u = false at hu
      change c = false at hu'
      subst a u c
      obtain ⟨i,hi,hv⟩ := (goodTags_mark b d v h).mp ⟨j,hj,hpair,hrest⟩
      obtain ⟨he,hs⟩ := goodTags_contract hv
      exact ⟨by simp [contractTags, expandTags, markMove_tags, markTags, he],
        (scan_cons _ _ _).mpr ⟨i,hi,hs⟩⟩
termination_by w.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | assumption
    | have hm := congrArg List.length he
      simp only [List.length_cons] at hm
      omega
    | omega

def TaggedPath (n k : ℕ) :=
  {w : List Tagged // w.length = n ∧ (w.filter Prod.snd).length = k ∧ GoodTags 0 w}

/-- Mark compression changes the length by exactly the number of marked pairs. -/
def taggedEquiv (n k : ℕ) (hk : k ≤ n) : TaggedPath n k ≃ MarkedPath (n-k) k where
  toFun w :=
    ⟨contractTags w.1, by
      have he := (goodTags_contract w.2.2.2).1
      have hmarks := marks_expandTags (contractTags w.1)
      have hlen := length_expandTags (contractTags w.1)
      rw [he,w.2.1] at hlen
      rw [he,w.2.2.1] at hmarks
      omega, by
      have he := (goodTags_contract w.2.2.2).1
      rw [← marks_expandTags,he]
      exact w.2.2.1, (goodTags_contract w.2.2.2).2⟩
  invFun w :=
    ⟨expandTags w.1, by rw [length_expandTags,w.2.1,w.2.2.1]; omega,
      (marks_expandTags _).trans w.2.2.1, (goodTags_expandTags _ _).mpr w.2.2.2⟩
  left_inv w := Subtype.ext (goodTags_contract w.2.2.2).1
  right_inv w := Subtype.ext (contract_expandTags w.1)

end A319120

namespace A319120

def startsOf {n : ℕ} (f : Fin n → Tagged) : Finset (Fin n) :=
  activeSet fun i => (f i).1.1

def endsOf {n : ℕ} (f : Fin n → Tagged) : Finset (Fin n) :=
  activeSet fun i => (f i).1.2

def StrictAt {n : ℕ} (h : ℕ) (f : Fin n → Tagged) (i : Fin n) : Prop :=
  (f i).1.1 = false ∧ below (endsOf f) i < h + below (startsOf f) i

def MarkRule {n : ℕ} (h : ℕ) (f : Fin n → Tagged) : Prop :=
  ∀ i, (f i).2 = true → StrictAt h f i ∧
    ∃ j, j.val = i.val + 1 ∧ (f j).2 = false ∧ StrictAt h f j

private theorem strictAt_first {n : ℕ} (f : Fin n → Tagged) (h : ℕ)
    (i : Fin n) (hi : i.val = 0) :
    StrictAt h f i ↔ (f i).1.1 = false ∧ 0 < h := by
  have hz (s : Finset (Fin n)) : below s i = 0 := by
    unfold below
    suffices s.filter (· < i) = ∅ by simp [this]
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_,hj⟩
    change j.val < i.val at hj
    omega
  simp [StrictAt,hz]

private theorem strictAt_succ {n : ℕ} (f : Fin (n+1) → Tagged) (h j : ℕ)
    (he : (FlagMove (f 0).1).advance h = some j) (i : Fin n) :
    StrictAt h f i.succ ↔ StrictAt j (fun k => f k.succ) i := by
  have hh := ((advance_flags _ _ _).mp he).2
  simp only [StrictAt, startsOf, endsOf, below_activeSet_succ]
  constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨ha,by omega⟩

private theorem first_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (P : α → Prop) :
    (∃ u v, List.ofFn f = u :: v ∧ P u) ↔ ∃ i : Fin n, i.val = 0 ∧ P (f i) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [List.ofFn_succ]
      constructor
      · rintro ⟨_,_,⟨⟩,hu⟩
        exact ⟨0,rfl,hu⟩
      · rintro ⟨i,hi,hp⟩
        have he : i = 0 := Fin.ext hi
        exact ⟨f 0, _, rfl, he ▸ hp⟩

private theorem markRule_succ {n : ℕ} (f : Fin (n+1) → Tagged) (h j : ℕ)
    (he : (FlagMove (f 0).1).advance h = some j) :
    MarkRule h f ↔
      ((f 0).2 = true → (f 0).1.1 = false ∧ 0 < h ∧
        ∃ i : Fin n, i.val = 0 ∧ (f i.succ).2 = false ∧
          (f i.succ).1.1 = false ∧ 0 < j) ∧
      MarkRule j (fun i => f i.succ) := by
  constructor
  · intro hr
    constructor
    · intro hf
      obtain ⟨hs,k,hn,ht,hk⟩ := hr 0 hf
      obtain ⟨hp,hh⟩ := (strictAt_first f h 0 rfl).mp hs
      refine ⟨hp,hh,?_⟩
      refine Fin.cases ?_ (fun i => ?_) k hn ht hk
      · simp
      · intro hi ht' hk'
        have hi' : i.val = 0 := by
          change i.val + 1 = 0 + 1 at hi
          omega
        obtain ⟨hq,hj⟩ := (strictAt_first (fun x => f x.succ) j i hi').mp
          ((strictAt_succ f h j he i).mp hk')
        exact ⟨i,hi',ht',hq,hj⟩
    · intro i hi
      obtain ⟨hs,k,hn,ht,hk⟩ := hr i.succ hi
      refine ⟨(strictAt_succ _ _ _ he _).mp hs,?_⟩
      refine Fin.cases ?_ (fun l => ?_) k hn ht hk
      · intro hh
        change 0 = i.val + 1 + 1 at hh
        omega
      · intro hl ht' hk'
        change l.val + 1 = i.val + 1 + 1 at hl
        exact ⟨l,by omega,ht',(strictAt_succ _ _ _ he _).mp hk'⟩
  · rintro ⟨ha,hr⟩ i
    refine Fin.cases ?_ (fun l => ?_) i
    · intro hi
      obtain ⟨hf,hh,k,hk,ht,hp,hj⟩ := ha hi
      refine ⟨(strictAt_first f h 0 rfl).mpr ⟨hf,hh⟩, k.succ, ?_, ht, ?_⟩
      · change k.val + 1 = 0 + 1
        omega
      · exact (strictAt_succ _ _ _ he _).mpr
          ((strictAt_first (fun x => f x.succ) j k hk).mpr ⟨hp,hj⟩)
    · intro hi
      obtain ⟨hs,k,hk,ht,hv⟩ := hr l hi
      refine ⟨(strictAt_succ _ _ _ he _).mpr hs,k.succ,?_,ht,
        (strictAt_succ _ _ _ he _).mpr hv⟩
      change k.val+1 = l.val+1+1
      omega

theorem goodTags_ofFn {n : ℕ} (f : Fin n → Tagged) (h : ℕ) :
    GoodTags h (List.ofFn f) ↔
      scan h (List.ofFn fun i => FlagMove (f i).1) ∧ MarkRule h f := by
  induction n generalizing h with
  | zero => simp [GoodTags, MarkRule]
  | succ n ih =>
      rw [List.ofFn_succ,List.ofFn_succ,scan_cons]
      cases he : (FlagMove (f 0).1).advance h with
      | none => simp [GoodTags, he]
      | some j =>
          simp only [GoodTags, he, Option.some.injEq, exists_eq_left']
          specialize ih (fun i => f i.succ) j
          rw [ih, markRule_succ _ _ _ he]
          constructor
          · rintro ⟨ha,hs,hr⟩
            refine ⟨hs,?_,hr⟩
            intro ht
            obtain ⟨hf,hh,hf'⟩ := ha ht
            exact ⟨hf,hh,(first_ofFn _ _).mp hf'⟩
          · rintro ⟨hs,ha,hr⟩
            refine ⟨?_,hs,hr⟩
            intro ht
            obtain ⟨hf,hh,hf'⟩ := ha ht
            exact ⟨hf,hh,(first_ofFn _ _).mpr hf'⟩

theorem length_filter_ofFn {n : ℕ} (f : Fin n → Tagged) :
    ((List.ofFn f).filter Prod.snd).length = (activeSet fun i => (f i).2).card := by
  induction n with
  | zero => simp [activeSet]
  | succ n ih =>
      rw [List.ofFn_succ,activeSet_card_succ,← ih]
      cases he : (f 0).2 <;> simp [he,amount,Nat.add_comm]

def IndexedTags (n k : ℕ) :=
  {f : Fin n → Tagged //
    (activeSet fun i => (f i).2).card = k ∧
    scan 0 (List.ofFn fun i => FlagMove (f i).1) ∧ MarkRule 0 f}

noncomputable def indexedTagsEquiv (n k : ℕ) : IndexedTags n k ≃ TaggedPath n k :=
  Equiv.ofBijective
    (fun i => ⟨List.ofFn i.val, List.length_ofFn, (length_filter_ofFn _).trans i.2.1,
      (goodTags_ofFn _ _).mpr i.2.2⟩) (by
  constructor
  · intro f g h
    apply Subtype.ext
    funext i
    have hh := congrArg Subtype.val h
    have hi : i.val < (List.ofFn f.val).length := by simp
    have hj : i.val < (List.ofFn g.val).length := by simp
    have he : (List.ofFn f.val)[i.val] = (List.ofFn g.val)[i.val] := by
      exact List.getElem_of_eq hh hi
    simpa using he
  · intro w
    let f (i : Fin n) : Tagged := w.val[i.val]'(w.2.1.symm ▸ i.isLt)
    have he : List.ofFn f = w.val := by
      apply List.ext_getElem
      · exact List.length_ofFn.trans w.2.1.symm
      · intro j hj h
        rw [List.getElem_ofFn]
    refine ⟨⟨f, ?_, ?_⟩, Subtype.ext he⟩
    · rw [← length_filter_ofFn,he]
      exact w.2.2.1
    · apply (goodTags_ofFn _ _).mp
      exact he.symm ▸ w.2.2.2)

end A319120

namespace A319120.CallanPath

open A319120

def Marked321 (n k : ℕ) :=
  {q : Equiv.Perm (Fin n) × Finset (Fin n) //
    (¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ q.1 k < q.1 j ∧ q.1 j < q.1 i) ∧ q.2.card = k ∧
    (∀ i ∈ q.2, ∃ j : Fin n, j.val = i.val + 1 ∧ q.1 i < i ∧ q.1 j < j) ∧
    (∀ i ∈ q.2, ∀ j ∈ q.2, j.val ≠ i.val + 1)}

def taggedCode {n : ℕ} (c : ExcedanceCode n) (s : Finset (Fin n)) (i : Fin n) : Tagged :=
  (c.flags i, decide (i ∈ s))

theorem taggedCode_marks {n : ℕ} (c : ExcedanceCode n) (s : Finset (Fin n)) :
    (activeSet fun i => (taggedCode c s i).2) = s := by
  ext i
  simp [activeSet,taggedCode]

theorem taggedCode_strictAt {n : ℕ} (c : ExcedanceCode n) (s : Finset (Fin n)) (i : Fin n) :
    StrictAt 0 (taggedCode c s) i ↔ c.toPerm i < i := by
  rw [c.toPerm_deficiency]
  unfold StrictAt
  change decide (i ∈ c.starts) = false ∧ below (endsOf (taggedCode c s)) i <
    0 + below (startsOf (taggedCode c s)) i ↔ _
  rw [show endsOf (taggedCode c s) = c.ends from activeSet_flags_end c,
    show startsOf (taggedCode c s) = c.starts from activeSet_flags_start c]
  simp

theorem taggedCode_markRule {n : ℕ} (c : ExcedanceCode n) (s : Finset (Fin n)) :
    MarkRule 0 (taggedCode c s) ↔
      (∀ i ∈ s, ∃ j : Fin n, j.val = i.val + 1 ∧ c.toPerm i < i ∧ c.toPerm j < j) ∧
      (∀ i ∈ s, ∀ j ∈ s, j.val ≠ i.val + 1) := by
  unfold MarkRule
  simp only [taggedCode_strictAt, taggedCode, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hd,j,hj,_,he⟩ := h i hi
      exact ⟨j,hj,hd,he⟩
    · intro i hi j hj he
      obtain ⟨_,u,hu,hs,_⟩ := h i hi
      exact hs ((Fin.ext (he.trans hu.symm) : j = u) ▸ hj)
  · rintro ⟨hd,hs⟩ i hi
    obtain ⟨j,hj,hi',hj'⟩ := hd i hi
    exact ⟨hi',j,hj,fun h => hs i hi j h hj,hj'⟩

noncomputable def toIndexed {n k : ℕ} (q : Marked321 n k) : IndexedTags n k := by
  let c := ExcedanceCode.ofPerm q.1.1
  have e : c.toPerm = q.1.1 := ExcedanceCode.toPerm_ofPerm _ q.2.1
  refine ⟨taggedCode c q.1.2, ?_, flags_valid c, ?_⟩
  · rw [taggedCode_marks]
    exact q.2.2.1
  · apply (taggedCode_markRule c q.1.2).mpr
    rw [e]
    exact q.2.2.2

noncomputable def ofIndexed {n k : ℕ} (f : IndexedTags n k) : Marked321 n k := by
  let c := codeOfFlags (fun i => (f.1 i).1) f.2.2.1
  let s := activeSet fun i => (f.1 i).2
  have he : taggedCode c s = f.1 := by
    funext i
    have hh := congrFun (flags_codeOfFlags _ f.2.2.1) i
    apply Prod.ext hh
    change decide (i ∈ s) = (f.1 i).2
    cases h : (f.1 i).2 <;> simp [s, activeSet,h]
  refine ⟨(c.toPerm,s), c.toPerm_avoids, f.2.1, ?_⟩
  exact (taggedCode_markRule c s).mp (he.symm ▸ f.2.2.2)

theorem ofIndexed_toIndexed {n k : ℕ} (q : Marked321 n k) : ofIndexed (toIndexed q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · change (codeOfFlags (ExcedanceCode.ofPerm q.1.1).flags _).toPerm = q.1.1
    rw [codeOfFlags_flags,ExcedanceCode.toPerm_ofPerm _ q.2.1]
  · exact taggedCode_marks (ExcedanceCode.ofPerm q.1.1) q.1.2

theorem toIndexed_ofIndexed {n k : ℕ} (f : IndexedTags n k) : toIndexed (ofIndexed f) = f := by
  apply Subtype.ext
  funext i
  let c := codeOfFlags (fun i => (f.1 i).1) f.2.2.1
  let s := activeSet fun i => (f.1 i).2
  change taggedCode (ExcedanceCode.ofPerm c.toPerm) s i = f.1 i
  rw [ExcedanceCode.ofPerm_toPerm]
  apply Prod.ext (congrFun (flags_codeOfFlags _ f.2.2.1) i)
  change decide (i ∈ s) = (f.1 i).2
  cases h : (f.1 i).2 <;> simp [s,activeSet,h]

noncomputable def marked321Equiv (n k : ℕ) (hk : k ≤ n) :
    Marked321 n k ≃ MarkedPath (n-k) k :=
  (⟨toIndexed, ofIndexed, ofIndexed_toIndexed, toIndexed_ofIndexed⟩ :
    Marked321 n k ≃ IndexedTags n k).trans ((indexedTagsEquiv n k).trans (taggedEquiv n k hk))

theorem marked321_card (n k : ℕ) (hk : k ≤ n) :
    Nat.card (Marked321 n k) = Nat.card (MarkedPath (n-k) k) :=
  Nat.card_congr (marked321Equiv n k hk)

end A319120.CallanPath

namespace A319120.Defant

inductive Tree (α : Type) where
  | empty
  | branch (left : Tree α) (label : α) (right : Tree α)
  deriving DecidableEq

namespace Tree

def inorder : Tree α → List α
  | .empty => []
  | .branch l a r => l.inorder ++ a :: r.inorder

def postorder : Tree α → List α
  | .empty => []
  | .branch l a r => l.postorder ++ r.postorder ++ [a]

def Decreasing : Tree ℕ → Prop
  | .empty => True
  | .branch l a r =>
    l.Decreasing ∧ r.Decreasing ∧ ∀ b ∈ l.inorder ++ r.inorder, b < a

theorem traversal_perm (t : Tree α) : t.inorder.Perm t.postorder := by
  induction t with
  | empty => rfl
  | branch l a r il ir =>
    simp only [inorder, postorder]
    refine (il.append (ir.cons a)).trans ?_
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁ := [a]) (l₂ := r.postorder)).append_left _

private theorem le_root {l r : Tree ℕ} {a b : ℕ}
    (h : (branch l a r).Decreasing) (hb : b ∈ (branch l a r).inorder) : b ≤ a := by
  have h' : b ∈ l.inorder ∨ b = a ∨ b ∈ r.inorder := by simpa [inorder] using hb
  rcases h' with hb | rfl | hb
  · exact (h.2.2 b (List.mem_append_left _ hb)).le
  · exact le_rfl
  · exact (h.2.2 b (List.mem_append_right _ hb)).le

private theorem takeWhile_root {a : ℕ} {as bs : List ℕ} (h : ∀ b ∈ as, b < a) :
    (as ++ a :: bs).takeWhile (fun b => b < a) = as := by
  simpa [List.takeWhile_cons] using (List.takeWhile_append_of_pos
    (l₂ := a :: bs) (p := fun b : ℕ => b < a) (fun b hb => decide_eq_true (h b hb)))

theorem decreasing_unique {t u : Tree ℕ} (ht : t.Decreasing) (hu : u.Decreasing)
    (he : t.inorder = u.inorder) : t = u := by
  induction t generalizing u with
  | empty => cases u <;> simp [inorder] at he ⊢
  | branch l a r il ir =>
    cases u with
    | empty => simp [inorder] at he
    | branch l' b r' =>
      have ha : a ∈ (branch l a r).inorder := by simp [inorder]
      have hb : b ∈ (branch l' b r').inorder := by simp [inorder]
      have h' : a = b := le_antisymm (le_root hu (he ▸ ha)) (le_root ht (he.symm ▸ hb))
      subst b
      change l.inorder ++ a :: r.inorder = l'.inorder ++ a :: r'.inorder at he
      have hl := congrArg (fun w : List ℕ => w.takeWhile (fun x => x < a)) he
      rw [takeWhile_root (fun x hx => ht.2.2 _ (List.mem_append_left _ hx)),
        takeWhile_root (fun x hx => hu.2.2 _ (List.mem_append_left _ hx))] at hl
      have hr : r.inorder = r'.inorder := by
        rw [hl] at he
        exact List.cons.inj ((List.append_right_inj _).mp he) |>.2
      rw [il ht.1 hu.1 hl, ir ht.2.1 hu.2.1 hr]

/-- The decreasing Cartesian tree of a list of distinct labels. -/
theorem exists_decreasing_inorder (w : List ℕ) (h : w.Nodup) :
    ∃ t : Tree ℕ, t.Decreasing ∧ t.inorder = w := by
  if hw : w = [] then
    exact ⟨empty, trivial, hw.symm⟩
  else
    have hm := List.isSome_max?_of_ne_nil hw
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨l,r,hs,_⟩ := List.eq_append_cons_of_mem (List.max?_mem ha)
    have hmax := (List.max?_eq_some_iff.mp ha).2
    subst w
    have ⟨hln, hright, hdisj⟩ := List.nodup_append'.mp h
    have ⟨hna, hrn⟩ := List.nodup_cons.mp hright
    have hl : l.length < (l ++ a :: r).length := by simp
    have hr : r.length < (l ++ a :: r).length := by simp; omega
    obtain ⟨lt,hld,hlw⟩ := exists_decreasing_inorder l hln
    obtain ⟨rt,hrd,hrw⟩ := exists_decreasing_inorder r hrn
    refine ⟨branch lt a rt, ⟨hld, hrd, ?_⟩, by simp [inorder, hlw, hrw]⟩
    intro b hb
    rw [hlw, hrw, List.mem_append] at hb
    rcases hb with hb | hb
    · exact lt_of_le_of_ne (hmax b (List.mem_append_left _ hb))
        (fun he => hdisj hb (he ▸ List.mem_cons_self))
    · exact lt_of_le_of_ne (hmax b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))
        (fun he => hna (he ▸ hb))
termination_by w.length
decreasing_by all_goals (rw [hs]; assumption)

end Tree

abbrev Stack := List ℕ × List ℕ

def stackStep (p : Stack) (x : ℕ) : Stack :=
  (p.1 ++ p.2.takeWhile (· < x), x :: p.2.dropWhile (· < x))

def stackSort (l : List ℕ) : List ℕ :=
  let p := l.foldl stackStep ([], [])
  p.1 ++ p.2

private def protect (pre pad : List ℕ) (p : Stack) : Stack := (pre ++ p.1, p.2 ++ pad)

private theorem protect_while (test : ℕ → Bool) (s pad : List ℕ)
    (h : ∀ y ∈ pad, test y = false) :
    (s ++ pad).takeWhile test = s.takeWhile test ∧
    (s ++ pad).dropWhile test = s.dropWhile test ++ pad := by
  induction s with
  | nil =>
    cases pad with
    | nil => simp
    | cons a pad =>
      have ha := h a (by simp)
      simp [ha]
  | cons a s ih =>
    cases ha : test a <;> simp [ha, ih.1, ih.2]

private theorem fold_protect (l pre pad : List ℕ) (p : Stack)
    (h : ∀ x ∈ l, ∀ y ∈ pad, x ≤ y) :
    l.foldl stackStep (protect pre pad p) = protect pre pad (l.foldl stackStep p) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    have he : stackStep (protect pre pad p) x = protect pre pad (stackStep p x) := by
      have hw := protect_while (fun y => y < x) p.2 pad
        (fun y hy => decide_eq_false_iff_not.mpr (not_lt_of_ge (h x (by simp) y hy)))
      simp [stackStep, protect, hw.1, hw.2, List.append_assoc]
    simp only [List.foldl_cons, he]
    apply ih
    exact fun z hz => h z (by simp [hz])

private theorem fold_stack_mem (l : List ℕ) (p : Stack) {y : ℕ}
    (hy : y ∈ (l.foldl stackStep p).2) : y ∈ l ∨ y ∈ p.2 := by
  induction l generalizing p with
  | nil => exact .inr hy
  | cons x l ih =>
    rcases ih (p := stackStep p x) hy with hl | hs
    · exact .inl (List.mem_cons_of_mem _ hl)
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact .inl List.mem_cons_self
      · exact .inr ((List.dropWhile_sublist _).subset hs')

theorem stackSort_inorder (t : Tree ℕ) (ht : t.Decreasing) :
    stackSort t.inorder = t.postorder := by
  induction t with
  | empty => rfl
  | branch l a r il ir =>
    rw [Tree.inorder, Tree.postorder, stackSort, List.foldl_append, List.foldl_cons]
    let p : Stack := l.inorder.foldl stackStep ([], [])
    have hp : ∀ y ∈ p.2, y < a := by
      intro y hy
      rcases fold_stack_mem l.inorder ([], []) hy with hy | hy
      · exact ht.2.2 _ (List.mem_append_left _ hy)
      · simp at hy
    have hs : stackStep p a = protect (p.1 ++ p.2) [a] ([], []) := by
      have hpred (y) (hy : y ∈ p.2) : decide (y < a) = true := decide_eq_true (hp y hy)
      simp [stackStep, protect, List.takeWhile_eq_self_iff.mpr hpred,
        List.dropWhile_eq_nil_iff.mpr hpred]
    have hr (x : ℕ) (hx : x ∈ r.inorder) (y : ℕ) (hy : y ∈ [a]) : x ≤ y := by
      simp only [List.mem_singleton] at hy
      subst y
      exact (ht.2.2 _ (List.mem_append_right _ hx)).le
    change (r.inorder.foldl stackStep (stackStep p a)).1 ++
      (r.inorder.foldl stackStep (stackStep p a)).2 = l.postorder ++ r.postorder ++ [a]
    rw [hs, fold_protect _ _ _ _ hr]
    change (p.1 ++ p.2) ++ (r.inorder.foldl stackStep ([], [])).1 ++
      ((r.inorder.foldl stackStep ([], [])).2 ++ [a]) = _
    have hl' : p.1 ++ p.2 = l.postorder := il ht.1
    have hr' : ((r.inorder.foldl stackStep ([], [])).1 ++
      (r.inorder.foldl stackStep ([], [])).2) = r.postorder := ir ht.2.1
    rw [hl', ← hr']
    simp only [List.append_assoc]

end A319120.Defant

namespace A319120.Defant.Tree

def size : Tree α → ℕ
  | .empty => 0
  | .branch l _ r => l.size + r.size + 1

@[simp] theorem length_postorder (t : Tree α) : t.postorder.length = t.size := by
  induction t with
  | empty => rfl
  | branch l a r il ir => simp [Tree.postorder, size, il, ir, Nat.add_assoc]

@[simp] theorem length_inorder (t : Tree α) : t.inorder.length = t.size :=
  t.traversal_perm.length_eq.trans t.length_postorder

def mapLabel (f : α → β) : Tree α → Tree β
  | .empty => .empty
  | .branch l a r => .branch (l.mapLabel f) (f a) (r.mapLabel f)

@[simp] theorem size_mapLabel (t : Tree α) (f : α → β) : (t.mapLabel f).size = t.size := by
  induction t with
  | empty => rfl
  | branch l a r il ir => simp [mapLabel,size,il,ir]

@[simp] theorem postorder_mapLabel (t : Tree α) (f : α → β) :
    (t.mapLabel f).postorder = t.postorder.map f := by
  induction t with
  | empty => rfl
  | branch l a r il ir => simp [mapLabel,Tree.postorder,il,ir]

/-- Label each node by applying f to its postorder position. -/
def labelBy (f : ℕ → ℕ) (off : ℕ) : Tree α → Tree ℕ
  | .empty => .empty
  | .branch l _ r =>
      .branch (l.labelBy f off) (f (off + l.size + r.size)) (r.labelBy f (off+l.size))

@[simp] theorem size_labelBy (t : Tree α) (off : ℕ) (f : ℕ → ℕ) :
    (t.labelBy f off).size = t.size := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir => simp [labelBy,size,il,ir]

theorem postorder_labelBy (t : Tree α) (off : ℕ) (f : ℕ → ℕ) :
    (t.labelBy f off).postorder = (List.range' off t.size).map f := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir =>
      simp only [labelBy, Tree.postorder, il, ir, size]
      rw [← List.map_append, List.range'_append_1]
      rw [List.range'_1_concat, List.map_append]
      simp only [List.map_singleton,Nat.add_assoc]

theorem mem_postorder_labelBy (t : Tree α) (off : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a ∈ (t.labelBy f off).postorder ↔ ∃ i, off ≤ i ∧ i < off+t.size ∧ f i = a := by
  rw [postorder_labelBy, List.mem_map]
  simp only [List.mem_range'_1, and_assoc]

@[simp] theorem mapLabel_labelBy (t : Tree α) (off : ℕ) (f : ℕ → ℕ) (g : α → β) :
    (t.mapLabel g).labelBy f off = t.labelBy f off := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir => simp [mapLabel,labelBy,il,ir]

theorem labelBy_eq_of_postorder (t : Tree ℕ) (off : ℕ) (f : ℕ → ℕ)
    (he : (t.labelBy f off).postorder = t.postorder) : t.labelBy f off = t := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir =>
      simp only [labelBy, Tree.postorder] at he ⊢
      have hl : (l.labelBy f off).postorder = l.postorder := by
        have e := congrArg (List.take l.size) he
        rw [List.append_assoc,List.append_assoc] at e
        simpa [List.take_append_of_le_length, List.take_of_length_le] using e
      have hr : (r.labelBy f (off+l.size)).postorder = r.postorder := by
        rw [hl, List.append_assoc, List.append_assoc] at he
        have e := (List.append_right_inj _).mp he
        have h := congrArg (List.take r.size) e
        simpa [List.take_append_of_le_length, List.take_of_length_le] using h
      have ha : f (off+l.size+r.size) = a := by
        rw [hl,hr] at he
        have e := (List.append_right_inj _).mp he
        simpa using e
      rw [il _ hl, ir _ hr, ha]

/-- Positions starting the gap between nonempty left and right subtrees. -/
def Cross : Tree α → ℕ → Prop
  | .empty, _ => False
  | .branch l _ r, i => l.Cross i ∨ (∃ j, r.Cross j ∧ i = l.size+j) ∨
      (0 < l.size ∧ 0 < r.size ∧ i+1 = l.size)

theorem cross_before_root (t : Tree α) {i : ℕ} (h : t.Cross i) : i+2 < t.size := by
  induction t generalizing i with
  | empty => exact h.elim
  | branch l a r il ir =>
      rcases h with hl | ⟨j,hj,he⟩ | ⟨hl,hr,he⟩
      · have := il hl
        simp only [size]; omega
      · have := ir hj
        simp only [size]; omega
      · simp only [size]; omega

private theorem lower_labels {l r : Tree α} (f : ℕ→ℕ) (off : ℕ) :
    (∀ b ∈ (l.labelBy f off).inorder ++ (r.labelBy f (off+l.size)).inorder,
      b < f (off+l.size+r.size)) ↔
    ∀ i, off ≤ i → i < off+l.size+r.size → f i < f (off+l.size+r.size) := by
  have rearrange (b : ℕ) :
      b ∈ (l.labelBy f off).inorder ++ (r.labelBy f (off+l.size)).inorder ↔
        ∃ i, off ≤ i ∧ i < off+l.size+r.size ∧ f i = b := by
    simp only [List.mem_append, (l.labelBy f off).traversal_perm.mem_iff,
      (r.labelBy f (off+l.size)).traversal_perm.mem_iff, mem_postorder_labelBy]
    constructor
    · rintro (⟨i,hi,hj,rfl⟩ | ⟨i,hi,hj,rfl⟩) <;> exact ⟨i,by omega,by omega,rfl⟩
    · rintro ⟨i,hi,hj,rfl⟩
      by_cases hk : i < off+l.size
      · exact Or.inl ⟨i,hi,hk,rfl⟩
      · exact Or.inr ⟨i,by omega,hj,rfl⟩
  constructor
  · intro h i hi hj
    exact h (f i) ((rearrange _).mpr ⟨i,hi,hj,rfl⟩)
  · intro h b hb
    obtain ⟨i,hi,hj,rfl⟩ := (rearrange b).mp hb
    exact h _ hi hj

/-- A label order with disjoint adjacent inversions is a decreasing tree
exactly when every selected inversion occurs at a subtree boundary. -/
theorem decreasing_labelBy_iff (t : Tree α) (f : ℕ → ℕ) (m : ℕ → Prop) (off : ℕ)
    (hf : ∀ i j, off ≤ i → i < j → j < off+t.size →
      (f i < f j ↔ ¬ (m i ∧ j = i+1))) :
    (t.labelBy f off).Decreasing ↔ ∀ i, i+1 < t.size → m (off+i) → t.Cross i := by
  induction t generalizing off with
  | empty => simp [labelBy, Tree.Decreasing, size]
  | branch l a r il ir =>
      have hl : ∀ i j, off ≤ i → i < j → j < off+l.size →
          (f i < f j ↔ ¬ (m i ∧ j = i+1)) := by
        intro i j h₁ h₂ h₃
        exact hf i j h₁ h₂ (by simp only [size]; omega)
      have hr : ∀ i j, off+l.size ≤ i → i < j → j < off+l.size+r.size →
          (f i < f j ↔ ¬ (m i ∧ j = i+1)) := by
        intro i j h₁ h₂ h₃
        exact hf i j (by omega) h₂ (by simp only [size]; omega)
      simp only [labelBy, Tree.Decreasing, il off hl, ir (off+l.size) hr, lower_labels, size]
      constructor
      · rintro ⟨hL,hR,hroot⟩ i hi hm
        by_cases hfirst : i+1 < l.size
        · exact Or.inl (hL i hfirst hm)
        by_cases hlast : i+1 = l.size+r.size
        · have hh : f (off+i) < f (off+l.size+r.size) := hroot _ (by omega) (by omega)
          exact False.elim ((hf _ _ (by omega) (by omega) (by simp only [size]; omega)).mp hh
            ⟨hm,by omega⟩)
        by_cases hmid : i < l.size
        · exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
        · have hi' : i - l.size + 1 < r.size := by omega
          have ho : off+l.size+(i-l.size) = off+i := by omega
          exact Or.inr (Or.inl ⟨i-l.size,hR _ hi' (ho.symm ▸ hm),by omega⟩)
      · intro h
        constructor
        · intro i hi hm
          rcases h i (by omega) hm with he | ⟨j,he,heq⟩ | ⟨_,_,heq⟩
          · exact he
          · omega
          · omega
        constructor
        · intro i hi hm
          have he : off+(l.size+i) = off+l.size+i := by omega
          rcases h (l.size+i) (by omega) (he.symm ▸ hm) with he' | ⟨j,hj,heq⟩ | ⟨_,_,heq⟩
          · have := l.cross_before_root he'
            omega
          · have : j = i := by omega
            simpa [this] using hj
          · omega
        · intro k hk hkr
          apply (hf _ _ hk hkr (by simp only [size]; omega)).mpr
          rintro ⟨hm,he⟩
          have hk' : off+(k-off) = k := by omega
          exact (show ¬ (branch l a r).Cross (k-off) from fun hn => by
            have hb := (branch l a r).cross_before_root hn
            simp only [size] at hb
            omega) (h _ (by omega) (hk'.symm ▸ hm))

end A319120.Defant.Tree

namespace A319120.Defant.Tree

/-- In postorder, each selected position marks the start of an adjacent swap. -/
def Selected : Tree Bool → ℕ → Prop
  | .empty, _ => False
  | .branch l b r, i =>
      l.Selected i ∨ (∃ j, r.Selected j ∧ i = l.size+j) ∨ (b = true ∧ i+1 = l.size)

def Valid : Tree Bool → Prop
  | .empty => True
  | .branch l b r =>
      l.Valid ∧ r.Valid ∧ (b = true → 0 < l.size ∧ 0 < r.size ∧ ¬ r.Selected 0)

def markCount : Tree Bool → ℕ
  | .empty => 0
  | .branch l b r => l.markCount + r.markCount + if b then 1 else 0

theorem marked_cross (t : Tree Bool) (h : t.Valid) {i : ℕ} (hi : t.Selected i) : t.Cross i := by
  induction t generalizing i with
  | empty => exact hi.elim
  | branch l b r il ir =>
      rcases hi with hl | ⟨j,hj,he⟩ | ⟨hb,he⟩
      · exact Or.inl (il h.1 hl)
      · exact Or.inr (Or.inl ⟨j,ir h.2.1 hj,he⟩)
      · exact Or.inr (Or.inr ⟨(h.2.2 hb).1,(h.2.2 hb).2.1,he⟩)

theorem selected_before_root (t : Tree Bool) (h : t.Valid) {i : ℕ} (hi : t.Selected i) :
    i+2 < t.size :=
  t.cross_before_root (t.marked_cross h hi)

theorem selected_separated (t : Tree Bool) (h : t.Valid) (i : ℕ)
    (hi : t.Selected i) (hj : t.Selected (i+1)) : False := by
  induction t generalizing i with
  | empty => exact hi.elim
  | branch l b r il ir =>
      rcases hi with hi | ⟨s,hs,he⟩ | ⟨hb,he⟩
      · have hh := l.selected_before_root h.1 hi
        rcases hj with hj | ⟨j,hj,he'⟩ | ⟨_,he'⟩
        · exact il h.1 _ hi hj
        · omega
        · omega
      · rcases hj with hj | ⟨j,hj,he'⟩ | ⟨_,he'⟩
        · have hh := l.selected_before_root h.1 hj
          omega
        · have hh : j = s+1 := by omega
          subst j
          exact ir h.2.1 _ hs hj
        · omega
      · rcases hj with hj | ⟨j,hj,he'⟩ | ⟨_,he'⟩
        · have hh := l.selected_before_root h.1 hj
          omega
        · have hh : j = 0 := by omega
          subst j
          exact (h.2.2 hb).2.2 hj
        · omega

noncomputable def selections (t : Tree Bool) : Finset (Fin t.size) := by
  classical
  exact (Finset.univ : Finset (Fin t.size)).filter fun i => t.Selected i.val

@[simp] theorem mem_selections (t : Tree Bool) (i : Fin t.size) :
    i ∈ t.selections ↔ t.Selected i.val := by
  classical
  simp [selections]

theorem size_pos_iff_ne_empty {t : Tree α} : 0 < t.size ↔ t ≠ .empty := by
  cases t <;> simp [size]

theorem twice_markCount_lt_size (t : Tree Bool) (h : t.Valid) (ht : 0 < t.size) :
    2*t.markCount < t.size := by
  induction t with
  | empty => simp [size] at ht
  | branch l b r il ir =>
      have h₁ : l.size = 0 ∨ 2*l.markCount < l.size := by
        by_cases he : 0 < l.size
        · exact Or.inr (il h.1 he)
        · exact Or.inl (by omega)
      have h₂ : r.size = 0 ∨ 2*r.markCount < r.size := by
        by_cases he : 0 < r.size
        · exact Or.inr (ir h.2.1 he)
        · exact Or.inl (by omega)
      cases b with
      | true =>
          obtain ⟨hl,hr,_⟩ := h.2.2 rfl
          have hL := il h.1 hl
          have hR := ir h.2.1 hr
          simp only [size,markCount, if_true]
          omega
      | false =>
          have le_of_bound (s : Tree Bool) (p : s.size = 0 ∨ 2*s.markCount < s.size) :
              2*s.markCount ≤ s.size := by
            rcases p with hs | hs
            · cases s <;> simp [markCount,size] at hs ⊢
            · omega
          have hL := le_of_bound l h₁
          have hR := le_of_bound r h₂
          simp only [size,markCount, Bool.false_eq_true, if_false]
          omega

def effective (t : Tree Bool) : ℕ := t.size - t.markCount

theorem effective_pos (t : Tree Bool) (h : t.Valid) (ht : 0 < t.size) :
    0 < t.effective := by
  have := twice_markCount_lt_size t h ht
  unfold effective
  omega

theorem markCount_le_size (t : Tree Bool) (h : t.Valid) : t.markCount ≤ t.size := by
  cases t with
  | empty => rfl
  | branch l b r =>
      have := (branch l b r).twice_markCount_lt_size h (by simp [size])
      omega

@[simp] theorem effective_branch_false (l r : Tree Bool) (hl : l.Valid) (hr : r.Valid) :
    (branch l false r).effective = l.effective + r.effective + 1 := by
  have h₁ := l.markCount_le_size hl
  have h₂ := r.markCount_le_size hr
  simp only [effective,size,markCount, Bool.false_eq_true,if_false]
  omega

@[simp] theorem effective_branch_true (l r : Tree Bool) (hl : l.Valid) (hr : r.Valid) :
    (branch l true r).effective = l.effective + r.effective := by
  have h₁ := l.markCount_le_size hl
  have h₂ := r.markCount_le_size hr
  simp only [effective,size,markCount, if_true]
  omega

def Free (t : Tree Bool) : Prop := ¬ t.Selected 0

def singleton : Tree Bool := .branch .empty false .empty

theorem free_branch (l r : Tree Bool) (b : Bool) (h : (branch l b r).Valid) :
    (branch l b r).Free ↔
      if l.size = 0 then r.Free else l.Free ∧ (b = true → l.size ≠ 1) := by
  unfold Free
  change ¬ (l.Selected 0 ∨ (∃ j, r.Selected j ∧ 0 = l.size+j) ∨
    (b = true ∧ 1 = l.size)) ↔ _
  by_cases hl : l.size=0
  · have hempty : l = .empty := by
      cases l <;> simp [size] at hl ⊢
    subst l
    simp [Selected,size]
  · have hpos : 0 < l.size := by omega
    simp only [if_neg hl,not_or]
    constructor
    · rintro ⟨ha,_,hc⟩
      exact ⟨ha,fun hb hh => hc ⟨hb,hh.symm⟩⟩
    · rintro ⟨ha,hh⟩
      exact ⟨ha,fun ⟨j,_,he⟩ => by omega,fun ⟨hb,he⟩ => hh hb he.symm⟩

end A319120.Defant.Tree

namespace A319120.Defant.Tree

def selectedList : Tree Bool → List ℕ
  | .empty => []
  | .branch l b r => l.selectedList ++ r.selectedList.map (l.size+·) ++
      (if b then [l.size-1] else [])

theorem mem_selectedList {t : Tree Bool} (ht : t.Valid) (i : ℕ) :
    i ∈ t.selectedList ↔ t.Selected i := by
  induction t generalizing i with
  | empty => simp [selectedList, Selected]
  | branch l b r il ir =>
      simp only [selectedList,Selected,List.append_assoc,List.mem_append,List.mem_map,il ht.1, ir ht.2.1]
      cases b with
      | false => simp [eq_comm]
      | true =>
          have hl := (ht.2.2 rfl).1
          simp only [if_true, List.mem_singleton, true_and]
          constructor
          · rintro (h | ⟨a,ha,he⟩ | hi)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨a,ha,he.symm⟩)
            · exact Or.inr (Or.inr (by omega))
          · rintro (h | ⟨a,ha,he⟩ | hi)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨a,ha,he.symm⟩)
            · exact Or.inr (Or.inr (by omega))

theorem length_selectedList (t : Tree Bool) : t.selectedList.length = t.markCount := by
  induction t with
  | empty => rfl
  | branch l b r il ir => cases b <;> simp [selectedList,markCount,il,ir,Nat.add_assoc]

theorem selectedList_nodup {t : Tree Bool} (ht : t.Valid) : t.selectedList.Nodup := by
  induction t with
  | empty => simp [selectedList]
  | branch l b r il ir =>
      have hl := il ht.1
      have hr := ir ht.2.1
      have hn : (r.selectedList.map (l.size+·)).Nodup :=
        hr.map fun _ _ h => Nat.add_left_cancel h
      have hd : List.Disjoint l.selectedList (r.selectedList.map (l.size+·)) := by
        intro i hi hj
        have hh := l.selected_before_root ht.1 ((mem_selectedList ht.1 i).mp hi)
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj
        omega
      have hLR := List.nodup_append'.mpr ⟨hl,hn,hd⟩
      rw [selectedList]
      cases b with
      | false => simpa using hLR
      | true =>
          have hpos := (ht.2.2 rfl).1
          apply List.nodup_append'.mpr
          refine ⟨hLR,by simp,?_⟩
          intro i hi hj
          simp only [if_true,List.mem_singleton] at hj
          subst i
          rcases List.mem_append.mp hi with hi | hi
          · have hh := l.selected_before_root ht.1 ((mem_selectedList ht.1 _).mp hi)
            omega
          · obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
            omega

theorem card_selected {t : Tree Bool} (ht : t.Valid) :
    t.selectedList.toFinset.card = t.markCount := by
  rw [List.toFinset_card_of_nodup (selectedList_nodup ht),length_selectedList]

noncomputable def markBy (m : ℕ → Prop) (off : ℕ) : Tree α → Tree Bool
  | .empty => .empty
  | .branch l _ r => .branch (l.markBy m off)
      (by classical exact decide (0<l.size ∧ 0<r.size ∧ m (off+(l.size-1))))
      (r.markBy m (off+l.size))

@[simp] theorem size_markBy (t : Tree α) (m : ℕ → Prop) (off : ℕ) :
    (t.markBy m off).size = t.size := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir => simp [markBy,size,il,ir]

@[simp] theorem markBy_mapLabel (t : Tree α) (m : ℕ → Prop) (off : ℕ) (f : α → β) :
    (t.mapLabel f).markBy m off = t.markBy m off := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir => simp [mapLabel,markBy,il,ir]

@[simp] theorem shape_markBy (t : Tree α) (m : ℕ → Prop) (off : ℕ) :
    (t.markBy m off).mapLabel (fun _ => ()) = t.mapLabel (fun _ => ()) := by
  induction t generalizing off with
  | empty => rfl
  | branch l a r il ir => simp [markBy,mapLabel,il,ir]

theorem selected_markBy (t : Tree α) (m : ℕ → Prop) (off i : ℕ) :
    (t.markBy m off).Selected i ↔ t.Cross i ∧ m (off+i) := by
  induction t generalizing off i with
  | empty => simp [markBy,Selected,Cross]
  | branch l a r il ir =>
      classical
      simp only [markBy,Selected,Cross,size_markBy,il,ir,decide_eq_true_eq]
      constructor
      · rintro (⟨hl,hm⟩ | ⟨j,⟨hr,hm⟩,rfl⟩ | ⟨⟨hl,hr,hm⟩,hi⟩)
        · exact ⟨Or.inl hl,hm⟩
        · exact ⟨Or.inr (Or.inl ⟨j,hr,rfl⟩),by simpa [Nat.add_assoc] using hm⟩
        · exact ⟨Or.inr (Or.inr ⟨hl,hr,hi⟩),
            (show off+(l.size-1)=off+i by omega) ▸ hm⟩
      · rintro ⟨(hl | ⟨j,hr,rfl⟩ | ⟨hl,hr,hi⟩),hm⟩
        · exact Or.inl ⟨hl,hm⟩
        · exact Or.inr (Or.inl ⟨j,⟨hr,by simpa [Nat.add_assoc] using hm⟩,rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨hl,hr,(show off+i=off+(l.size-1) by omega) ▸ hm⟩,hi⟩)

theorem valid_markBy (t : Tree α) (m : ℕ → Prop) (off : ℕ)
    (hm : ∀ i, m i → ¬ m (i+1)) : (t.markBy m off).Valid := by
  induction t generalizing off with
  | empty => trivial
  | branch l a r il ir =>
      classical
      change (l.markBy m off).Valid ∧ (r.markBy m (off+l.size)).Valid ∧ _
      refine ⟨il off,ir (off+l.size),?_⟩
      intro hb
      have he : 0<l.size ∧ 0<r.size ∧ m (off+(l.size-1)) := of_decide_eq_true hb
      rw [size_markBy,size_markBy]
      refine ⟨he.1,he.2.1,?_⟩
      intro hx
      have hf := ((selected_markBy r m (off+l.size) 0).mp hx).2
      exact hm _ he.2.2 (show m (off+(l.size-1)+1) from
        (show off+l.size+0=off+(l.size-1)+1 by omega) ▸ hf)

private theorem selected_left_iff {l r : Tree Bool} {b : Bool} {i : ℕ}
    (hi : i+2 < l.size) :
    (branch l b r).Selected i ↔ l.Selected i := by
  constructor
  · rintro (h | ⟨_,_,h⟩ | ⟨_,h⟩)
    · exact h
    · omega
    · omega
  · exact Or.inl

private theorem selected_right_iff {l r : Tree Bool} {b : Bool}
    (hl : l.Valid) (i : ℕ) :
    (branch l b r).Selected (l.size+i) ↔ r.Selected i := by
  constructor
  · rintro (h | ⟨j,h,e⟩ | ⟨_,h⟩)
    · have he := l.selected_before_root hl h
      omega
    · have : j=i := by omega
      simpa [this] using h
    · omega
  · exact fun h => Or.inr (Or.inl ⟨i,h,rfl⟩)

private theorem selected_boundary_iff {l r : Tree Bool} {b : Bool}
    (hl : l.Valid) (hp : 0<l.size) :
    (branch l b r).Selected (l.size-1) ↔ b=true := by
  constructor
  · rintro (h | ⟨_,_,h⟩ | ⟨h,_⟩)
    · have he := l.selected_before_root hl h
      omega
    · omega
    · exact h
  · exact fun h => Or.inr (Or.inr ⟨h,by omega⟩)

/-- The chosen cut positions and the unlabelled shape recover every mark. -/
theorem markBy_recover (t : Tree Bool) (m : ℕ → Prop) (off : ℕ) (ht : t.Valid)
    (h : ∀ i, t.Cross i → (t.Selected i ↔ m (off+i))) :
    (t.mapLabel (fun _ => ())).markBy m off = t := by
  induction t generalizing off with
  | empty => rfl
  | branch l b r il ir =>
      classical
      have hl : ∀ i, l.Cross i → (l.Selected i ↔ m (off+i)) := by
        intro i hi
        rw [← selected_left_iff (l.cross_before_root hi)]
        exact h i (Or.inl hi)
      have hr : ∀ i, r.Cross i → (r.Selected i ↔ m (off+l.size+i)) := by
        intro i hi
        rw [← selected_right_iff ht.1 i, Nat.add_assoc off]
        exact h (l.size+i) (Or.inr (Or.inl ⟨i,hi,rfl⟩))
      simp only [mapLabel,markBy,size_mapLabel,il off ht.1 hl,ir (off+l.size) ht.2.1 hr]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨hL,hR,hm⟩
        have hcr : (branch l b r).Cross (l.size-1) := Or.inr (Or.inr ⟨hL,hR,by omega⟩)
        exact (selected_boundary_iff ht.1 hL).mp ((h _ hcr).mpr hm)
      · intro hb
        obtain ⟨hL,hR,_⟩ := ht.2.2 hb
        have hcr : (branch l b r).Cross (l.size-1) := Or.inr (Or.inr ⟨hL,hR,by omega⟩)
        exact ⟨hL,hR,(h _ hcr).mp ((selected_boundary_iff ht.1 hL).mpr hb)⟩

end A319120.Defant.Tree

namespace A319120.Defant

open OMA.S_oeis_a319120

/-- Every inversion of a short-pattern-avoiding word joins adjacent positions. -/
def AdjacentInversions {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i.val + 1 < j.val → p i < p j

noncomputable def descend {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ j : Fin n, j.val = i.val + 1 ∧ p j < p i

@[simp] theorem mem_descend {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ descend p ↔ ∃ j : Fin n, j.val = i.val + 1 ∧ p j < p i := by
  classical
  simp [descend]

theorem getD_word {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    (word p).getD i 0 = (p ⟨i,hi⟩).val := by
  have hn : i < (word p).length := by simpa [word] using hi
  have ht : i < (List.ofFn fun a : Fin n => (p a).val).length := by
    simpa only [List.length_ofFn] using hi
  exact (List.getD_eq_getElem (word p) 0 hn).trans (List.getElem_ofFn ht)

theorem shortAvoid_iff {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (¬ has231 (word p) ∧ ¬ has312 (word p) ∧ ¬ has321 (word p)) ↔
    AdjacentInversions p := by
  constructor
  · rintro ⟨h₂,h₁,h₀⟩ i k hik
    by_contra! h
    have hk : k.val < n := k.isLt
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hij : i.val < j.val := by change i.val < i.val+1; omega
    have hjk : j.val < k.val := hik
    have hp : p k < p i := lt_of_le_of_ne h (p.injective.ne (ne_of_gt (show i < k from hij.trans hjk)))
    have hi : (word p).getD i.val 0 = (p i).val := getD_word p i.val i.isLt
    have hj : (word p).getD j.val 0 = (p j).val := getD_word p j.val j.isLt
    have hl : (word p).getD k.val 0 = (p k).val := getD_word p k.val k.isLt
    have hlen : k.val < (word p).length := by simp [word]
    rcases lt_trichotomy (p j) (p k) with hjs | he | hsj
    · exact h₁ ⟨i.val,j.val,k.val,hij,hjk,hlen,by rw [hj,hl]; exact hjs,
        by rw [hi,hl]; exact hp⟩
    · exact (ne_of_lt (show j < k from hjk)) (p.injective he)
    · rcases lt_trichotomy (p j) (p i) with hji | he | hij'
      · exact h₀ ⟨i.val,j.val,k.val,hij,hjk,hlen, by rw [hj,hl]; exact hsj,
          by rw [hi,hj]; exact hji⟩
      · exact (ne_of_lt (show i < j from hij)) (p.injective he).symm
      · exact h₂ ⟨i.val,j.val,k.val,hij,hjk,hlen,by rw [hi,hl]; exact hp,
          by rw [hi,hj]; exact hij'⟩
  · intro h
    have hinv : ∀ i j k : ℕ, i < j → j < k → k < (word p).length →
        (word p).getD i 0 < (word p).getD k 0 := by
      intro i j k hij hjk hk
      have hn : k < n := by simpa [word] using hk
      have hi : i < n := by omega
      rw [getD_word p i hi, getD_word p k hn]
      exact h ⟨i,hi⟩ ⟨k,hn⟩ (by change i + 1 < k; omega)
    exact ⟨fun ⟨i,j,k,hi,hj,hk,ha,_⟩ => (not_lt_of_ge (hinv i j k hi hj hk).le) ha,
      fun ⟨i,j,k,hi,hj,hk,_,ha⟩ => (not_lt_of_ge (hinv i j k hi hj hk).le) ha,
      fun ⟨i,j,k,hi,hj,hk,ha,hb⟩ => (not_lt_of_ge (hinv i j k hi hj hk).le) (ha.trans hb)⟩

theorem descents_separated {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : AdjacentInversions p) :
    Separated (descend p) := by
  intro i hi j hj he
  rw [mem_descend] at hi hj
  obtain ⟨j',hj',hp'⟩ := hi
  have hje : j' = j := Fin.ext (hj'.trans he.symm)
  subst j'
  obtain ⟨k,hk,hq⟩ := hj
  exact (not_lt_of_ge (hp i k (by omega)).le) (hq.trans hp')

/-- Sorting the adjacent inverted pairs fixes every position. -/
theorem eq_transpositions {n : ℕ} {p : Equiv.Perm (Fin n)} (hp : AdjacentInversions p) :
    p = transpositions (descend p) (descents_separated hp) := by
  let s := descend p
  have hs : Separated s := descents_separated hp
  have hm : StrictMono (fun i => p (shift s i)) := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      let i := a.castSucc
      let j := a.succ
      have hv : j.val = i.val+1 := rfl
      change p (shift s i) < p (shift s j)
      by_cases hi : i ∈ s
      · obtain ⟨e₁,e₂⟩ := shift_pair hs hi hv
        rw [e₁,e₂]
        obtain ⟨k,hk,he⟩ := (mem_descend p i).mp hi
        have hjk : k = j := Fin.ext (hk.trans hv.symm)
        exact hjk ▸ he
      · have h₁ : (shift s i).val ≤ i.val := by
          rcases shift_eq_or_paired s i with he | ⟨hh,_⟩ | ⟨_,he⟩
          · simp [he]
          · exact (hi hh).elim
          · omega
        have h₂ : j.val ≤ (shift s j).val := by
          rcases shift_eq_or_paired s j with he | ⟨_,he⟩ | ⟨hh,he⟩
          · simp [he]
          · omega
          · have he' : shift s j = i := Fin.ext (by omega)
            exact (hi (he' ▸ hh)).elim
        by_cases hf : (shift s i).val+1 < (shift s j).val
        · exact hp _ _ hf
        · have ei : shift s i = i := Fin.ext (by omega)
          have ej : shift s j = j := Fin.ext (by omega)
          rw [ei,ej]
          apply lt_of_le_of_ne
          · exact le_of_not_gt (fun hr => hi ((mem_descend p i).mpr ⟨j,hv,hr⟩))
          · exact p.injective.ne (ne_of_lt (show i < j from by change i.val < j.val; omega))
  have he := hm.eq_id
  apply Equiv.ext
  intro i
  have hi := congrFun he (shift s i)
  change p (shift s (shift s i)) = shift s i at hi
  rw [shift_shift hs] at hi
  exact hi

theorem shift_inversion_iff {n : ℕ} {s : Finset (Fin n)} (hs : Separated s)
    {i j : Fin n} (hij : i < j) :
    shift s j < shift s i ↔ i ∈ s ∧ j.val = i.val+1 := by
  constructor
  · intro hp
    have hpair : Paired s i j := by
      by_contra hh
      exact (not_lt_of_ge (shift_preserves_unpaired hs hij hh).le) hp
    rcases hpair with h | ⟨_,h⟩
    · exact h
    · have hv : i.val < j.val := hij
      omega
  · rintro ⟨hi,he⟩
    obtain ⟨e₁,e₂⟩ := shift_pair hs hi he
    simpa [e₁,e₂] using hij

theorem transpositions_adjacent {n : ℕ} {s : Finset (Fin n)} (hs : Separated s) :
    AdjacentInversions (transpositions s hs) := by
  intro i j h
  apply shift_preserves_unpaired hs (show i.val < j.val by omega)
  rintro (⟨_,he⟩ | ⟨_,he⟩) <;> omega

theorem descend_transpositions {n : ℕ} {s : Finset (Fin n)} (hs : Separated s)
    (he : ∀ i ∈ s, i.val + 1 < n) : descend (transpositions s hs) = s := by
  ext i
  rw [mem_descend]
  constructor
  · rintro ⟨j,hj,hp⟩
    exact ((shift_inversion_iff hs (show i.val < j.val from by omega)).mp hp).1
  · intro hi
    let j : Fin n := ⟨i.val+1,he i hi⟩
    have hj : j.val = i.val+1 := rfl
    exact ⟨j,hj,(shift_inversion_iff hs (show i.val < j.val from by omega)).mpr ⟨hi,hj⟩⟩

end A319120.Defant

namespace A319120.Defant

open OMA.S_oeis_a319120

theorem word_injective (n : ℕ) : Function.Injective (@word n) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← getD_word p i.val i.isLt, ← getD_word q i.val i.isLt, h]

theorem nodup_word {n : ℕ} (p : Equiv.Perm (Fin n)) : (word p).Nodup :=
  List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.injective)

theorem word_bound {n : ℕ} (p : Equiv.Perm (Fin n)) :
    ∀ i ∈ word p, i < n := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact (p j).isLt

private def fromWordFn {n : ℕ} (w : List ℕ)
    (hw : w.length = n) (hb : ∀ i ∈ w, i < n) (i : Fin n) : Fin n :=
  let h : i.val < w.length := hw.symm ▸ i.isLt
  ⟨w[i.val], hb _ (List.getElem_mem h)⟩

noncomputable def fromWord {n : ℕ} (w : List ℕ) (hw : w.length = n)
    (hd : w.Nodup) (hb : ∀ i ∈ w, i < n) : Equiv.Perm (Fin n) := by
  let f := fromWordFn w hw hb
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.ext (hd.getElem_inj_iff.mp (congrArg Fin.val he))
  exact Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩

@[simp] theorem word_fromWord {n : ℕ} (w : List ℕ) (hw : w.length=n)
    (hd : w.Nodup) (hb : ∀ i ∈ w, i<n) : word (fromWord w hw hd hb) = w := by
  apply List.ext_getElem
  · simp [word,hw]
  · intro i hi hi'
    simp only [word,List.getElem_ofFn]
    rfl

theorem des_word {n : ℕ} (p : Equiv.Perm (Fin n)) :
    des (word p) = (descend p).card := by
  have h : (descend p).image Fin.val =
      (Finset.range ((word p).length - 1)).filter fun i =>
        (word p).getD (i + 1) 0 < (word p).getD i 0 := by
    ext i
    simp only [Finset.mem_image,mem_descend,Finset.mem_filter,Finset.mem_range,word,List.length_ofFn]
    constructor
    · rintro ⟨j,⟨k,hk,hp⟩,rfl⟩
      have he : j.val+1<n := hk ▸ k.isLt
      refine ⟨by omega,?_⟩
      change (word p).getD (j.val+1) 0 < (word p).getD j.val 0
      rw [← hk,getD_word p k.val k.isLt,getD_word p j.val j.isLt]
      exact hp
    · rintro ⟨hi,hp⟩
      have hi' : i<n := by omega
      have hi'' : i+1<n := by omega
      change (word p).getD (i+1) 0 < (word p).getD i 0 at hp
      rw [getD_word p (i+1) hi'',getD_word p i hi'] at hp
      exact ⟨⟨i,hi'⟩,⟨⟨i+1,hi''⟩,rfl,hp⟩,rfl⟩
  unfold des
  rw [← h,Finset.card_image_of_injective _ Fin.val_injective]

def ShortPostorder (t : Tree ℕ) :=
  ¬ has231 t.postorder ∧ ¬ has312 t.postorder ∧ ¬ has321 t.postorder

def LabelledClass (n k : ℕ) :=
  {t : Tree ℕ // t.Decreasing ∧ t.size = n ∧ t.postorder.Nodup ∧
    (∀ i ∈ t.postorder, i < t.size) ∧ ShortPostorder t ∧ des t.postorder = k}

def DefantPerm (n k : ℕ) :=
  {p : Equiv.Perm (Fin n) //
    ¬ has231 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    ¬ has312 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    ¬ has321 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    des (OMA.S_oeis_a319120.stackSort (word p)) = k}

theorem defantCount_eq_natCard (n k : ℕ) : defantCount n k = Nat.card (DefantPerm n k) := by
  classical
  let s := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun p =>
    ¬ has231 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    ¬ has312 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    ¬ has321 (OMA.S_oeis_a319120.stackSort (word p)) ∧
    des (OMA.S_oeis_a319120.stackSort (word p)) = k
  let e : DefantPerm n k ≃ ↥s := {
    toFun := fun p => ⟨p.1, by simpa [s] using p.2⟩
    invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
    left_inv := fun p => Subtype.ext rfl
    right_inv := fun p => Subtype.ext rfl }
  change s.card = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

noncomputable def labelledToPerm {n k : ℕ} (t : LabelledClass n k) : DefantPerm n k := by
  let v := t.val
  have hs : v.size = n := t.2.2.1
  have hlen : v.inorder.length = n := v.length_inorder.trans hs
  have hd : v.inorder.Nodup := v.traversal_perm.nodup_iff.mpr t.2.2.2.1
  have hb : ∀ i ∈ v.inorder, i<n := by
    intro i hi
    rw [← hs]
    exact t.2.2.2.2.1 i (v.traversal_perm.mem_iff.mp hi)
  let p := fromWord v.inorder hlen hd hb
  refine ⟨p,?_⟩
  change (¬ has231 (stackSort (word p))) ∧
    (¬ has312 (stackSort (word p))) ∧ (¬ has321 (stackSort (word p))) ∧ des (stackSort (word p)) = k
  rw [show word p = v.inorder from word_fromWord _ _ _ _, stackSort_inorder _ t.2.1]
  exact ⟨t.2.2.2.2.2.1.1,t.2.2.2.2.2.1.2.1,t.2.2.2.2.2.1.2.2,t.2.2.2.2.2.2⟩

theorem word_labelledToPerm {n k : ℕ} (t : LabelledClass n k) :
    word (labelledToPerm t).val = t.val.inorder := by
  simp [labelledToPerm]

theorem labelledToPerm_injective (n k : ℕ) : Function.Injective (@labelledToPerm n k) := by
  intro t u he
  apply Subtype.ext
  apply Tree.decreasing_unique t.2.1 u.2.1
  have hh := congrArg (fun p : DefantPerm n k => word p.val) he
  simpa only [word_labelledToPerm] using hh

theorem labelledToPerm_surjective (n k : ℕ) : Function.Surjective (@labelledToPerm n k) := by
  intro p
  obtain ⟨t,ht,hw⟩ := Tree.exists_decreasing_inorder (word p.val) (nodup_word p.val)
  have hsize : t.size = n := by rw [← t.length_inorder,hw]; simp [word]
  have hn : t.postorder.Nodup := t.traversal_perm.nodup_iff.mp (hw.symm ▸ nodup_word p.val)
  have hb : ∀ a ∈ t.postorder, a < t.size := by
    intro a ha
    rw [hsize]
    exact word_bound p.val a (hw ▸ t.traversal_perm.mem_iff.mpr ha)
  have hs : stackSort (word p.val) = t.postorder := by
    rw [← hw,stackSort_inorder _ ht]
  have hp := p.2
  change (¬ has231 (stackSort (word p.val))) ∧
    (¬ has312 (stackSort (word p.val))) ∧ (¬ has321 (stackSort (word p.val))) ∧
    des (stackSort (word p.val)) = k at hp
  rw [hs] at hp
  let q : LabelledClass n k := ⟨t,ht,hsize,hn,hb,⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.2⟩
  refine ⟨q, Subtype.ext (word_injective n ?_)⟩
  exact (word_labelledToPerm q).trans hw

noncomputable def labelledEquiv (n k : ℕ) : LabelledClass n k ≃ DefantPerm n k :=
  Equiv.ofBijective labelledToPerm ⟨labelledToPerm_injective n k,labelledToPerm_surjective n k⟩

end A319120.Defant

namespace A319120.Defant

open OMA.S_oeis_a319120

/-- Use natural-number positions to relabel a tree with a finite permutation. -/
def labelAt {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if hi : i<n then (p ⟨i,hi⟩).val else 0

def atMark {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i<n, (⟨i,h⟩ : Fin n) ∈ s

theorem atMark_fin {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    atMark s i.val ↔ i ∈ s :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨i.isLt,h⟩⟩

theorem atMark_separated {n : ℕ} {s : Finset (Fin n)} (hs : Separated s) :
    ∀ i, atMark s i → ¬ atMark s (i+1) := by
  rintro i ⟨hi,hm⟩ ⟨hj,hn⟩
  exact hs ⟨i,hi⟩ hm ⟨i+1,hj⟩ hn rfl

theorem labelAt_shift_lt {n : ℕ} {s : Finset (Fin n)} (hs : Separated s)
    (i j : ℕ) (hij : i<j) (hj : j<n) :
    labelAt (transpositions s hs) i < labelAt (transpositions s hs) j ↔
      ¬ (atMark s i ∧ j=i+1) := by
  have hi : i<n := hij.trans hj
  rw [labelAt,dif_pos hi,labelAt,dif_pos hj]
  change shift s (⟨i,hi⟩ : Fin n) < shift s ⟨j,hj⟩ ↔ _
  have he : shift s (⟨i,hi⟩ : Fin n) ≠ shift s ⟨j,hj⟩ := by
    apply (transpositions s hs).injective.ne
    exact fun e => (ne_of_lt hij) (congrArg Fin.val e)
  rw [show shift s (⟨i,hi⟩ : Fin n) < shift s ⟨j,hj⟩ ↔
      ¬ shift s (⟨j,hj⟩ : Fin n) < shift s ⟨i,hi⟩ from
    ⟨fun h => not_lt_of_ge h.le, fun h => lt_of_le_of_ne (le_of_not_gt h) he⟩]
  rw [shift_inversion_iff hs (show (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ from hij),
    ← atMark_fin s (⟨i,hi⟩ : Fin n)]

theorem postorder_labelBy_word {n : ℕ} (t : Tree α) (ht : t.size=n)
    (p : Equiv.Perm (Fin n)) : (t.labelBy (labelAt p) 0).postorder = word p := by
  rw [Tree.postorder_labelBy,ht]
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj
    have hn : i < n := by simpa [word] using hj
    simp [word,labelAt,hn]

theorem markList_image {n : ℕ} (t : Tree Bool) (h : t.Valid) (s : Finset (Fin n))
    (hm : ∀ i, t.Selected i ↔ atMark s i) :
    t.selectedList.toFinset = s.image Fin.val := by
  ext i
  simp only [List.mem_toFinset,Tree.mem_selectedList h,hm,Finset.mem_image]
  constructor
  · rintro ⟨hi,hm⟩
    exact ⟨⟨i,hi⟩,hm,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.isLt,hj⟩

def MarkedClass (n k : ℕ) :=
  {t : Tree Bool // t.Valid ∧ t.size=n ∧ t.markCount=k}

noncomputable def postPerm {n k : ℕ} (t : LabelledClass n k) : Equiv.Perm (Fin t.val.size) :=
  fromWord t.val.postorder t.val.length_postorder t.2.2.2.1 t.2.2.2.2.1

@[simp] theorem word_postPerm {n k : ℕ} (t : LabelledClass n k) :
    word (postPerm t) = t.val.postorder :=
  word_fromWord _ _ _ _

theorem postPerm_adjacent {n k : ℕ} (t : LabelledClass n k) :
    AdjacentInversions (postPerm t) := by
  apply (shortAvoid_iff _).mp
  rw [word_postPerm]
  exact t.2.2.2.2.2.1

theorem select_cross_labelled {n k : ℕ} (t : LabelledClass n k) :
    ∀ i, atMark (descend (postPerm t)) i → t.val.Cross i := by
  let p := postPerm t
  let h : AdjacentInversions p := postPerm_adjacent t
  let s := descend p
  have he : t.val.labelBy (labelAt p) 0 = t.val :=
    t.val.labelBy_eq_of_postorder 0 _ ((postorder_labelBy_word t.val rfl p).trans (word_postPerm t))
  intro i hm
  have hb : i+1<t.val.size := by
    obtain ⟨hi,hm'⟩ := hm
    obtain ⟨j,hj,_⟩ := (mem_descend p ⟨i,hi⟩).mp hm'
    exact hj ▸ j.isLt
  apply (Tree.decreasing_labelBy_iff t.val (labelAt p) (atMark s) 0 ?_).mp
    (he.symm ▸ t.2.1) i hb
  · simpa using hm
  · intro a b _ hab hb
    have hswap : p = transpositions s (descents_separated h) := eq_transpositions h
    exact (congrArg (fun q => labelAt q a < labelAt q b ↔ ¬ (atMark s a ∧ b=a+1))
      hswap).mpr (labelAt_shift_lt (descents_separated h) _ _ hab (by simpa using hb))

noncomputable def labelledToMarked {n k : ℕ} (t : LabelledClass n k) : MarkedClass n k := by
  let p := postPerm t
  let s := descend p
  let w := t.val.markBy (atMark s) 0
  have ht : w.Valid := Tree.valid_markBy _ _ _ (atMark_separated (descents_separated (postPerm_adjacent t)))
  have hm (i : ℕ) : w.Selected i ↔ atMark s i := by
    rw [Tree.selected_markBy]
    simp only [zero_add]
    exact ⟨And.right, fun h => ⟨select_cross_labelled t i h,h⟩⟩
  have hcard : w.markCount = s.card := by
    rw [← Tree.card_selected ht, markList_image w ht s hm,Finset.card_image_of_injective _ Fin.val_injective]
  exact ⟨w,ht,(Tree.size_markBy _ _ _).trans t.2.2.1,
    hcard.trans ((des_word p).symm.trans (congrArg des (word_postPerm t) |>.trans t.2.2.2.2.2.2))⟩

theorem selections_separated (t : Tree Bool) (h : t.Valid) : Separated t.selections := by
  intro i hi j hj hval
  rw [Tree.mem_selections] at hi hj
  exact t.selected_separated h i.val hi (hval ▸ hj)

noncomputable def markedPerm (t : Tree Bool) (ht : t.Valid) : Equiv.Perm (Fin t.size) :=
  transpositions t.selections (selections_separated t ht)

theorem descend_markedPerm (t : Tree Bool) (ht : t.Valid) :
    descend (markedPerm t ht) = t.selections := by
  apply descend_transpositions
  intro i hi
  have hb := t.selected_before_root ht ((Tree.mem_selections t i).mp hi)
  omega

theorem atMark_selections (t : Tree Bool) (ht : t.Valid) (i : ℕ) :
    atMark t.selections i ↔ t.Selected i := by
  constructor
  · rintro ⟨hi,h⟩
    exact (Tree.mem_selections t ⟨i,hi⟩).mp h
  · intro h
    have hh := t.selected_before_root ht h
    exact ⟨by omega,(Tree.mem_selections t ⟨i,by omega⟩).mpr h⟩

theorem card_selections (t : Tree Bool) (ht : t.Valid) : t.selections.card = t.markCount := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    ← markList_image t ht t.selections (fun i => (atMark_selections t ht i).symm)]
  exact Tree.card_selected ht

noncomputable def markedToLabelled {n k : ℕ} (t : MarkedClass n k) : LabelledClass n k := by
  let w := t.val
  let p := markedPerm w t.2.1
  let v := w.labelBy (labelAt p) 0
  have hp : v.postorder = word p := postorder_labelBy_word w rfl p
  have hd : v.Decreasing := by
    apply (Tree.decreasing_labelBy_iff w (labelAt p) (atMark w.selections) 0 ?_).mpr
    · intro i hi hm
      exact w.marked_cross t.2.1 ((atMark_selections _ t.2.1 _).mp (by simpa using hm))
    · intro i j _ hij hj
      exact labelAt_shift_lt (selections_separated _ t.2.1) i j hij (by simpa using hj)
  refine ⟨v,hd,(Tree.size_labelBy _ _ _).trans t.2.2.1,hp.symm ▸ nodup_word p,?_,?_,?_⟩
  · intro i hi
    rw [Tree.size_labelBy]
    exact word_bound p i (hp ▸ hi)
  · rw [ShortPostorder,hp]
    exact (shortAvoid_iff p).mpr (transpositions_adjacent (selections_separated _ t.2.1))
  · rw [hp,des_word,descend_markedPerm,card_selections _ t.2.1]
    exact t.2.2.2

private theorem markBy_labelBy (t : Tree α) (f : ℕ → ℕ) (m : ℕ → Prop) (off pos : ℕ) :
    (t.labelBy f pos).markBy m off = t.markBy m off := by
  induction t generalizing off pos with
  | empty => rfl
  | branch l b r il ir => simp [Tree.labelBy,Tree.markBy,il,ir]

private theorem labelBy_markBy (t : Tree α) (f : ℕ → ℕ) (m : ℕ → Prop) (off pos : ℕ) :
    (t.markBy m pos).labelBy f off = t.labelBy f off := by
  induction t generalizing off pos with
  | empty => rfl
  | branch l b r il ir => simp [Tree.labelBy,Tree.markBy,il,ir]

private theorem atMark_descend_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) :
    atMark (descend p) i ↔ i+1<n ∧ (word p).getD (i+1) 0 < (word p).getD i 0 := by
  constructor
  · rintro ⟨hi,hm⟩
    obtain ⟨j,hj,hp⟩ := (mem_descend p ⟨i,hi⟩).mp hm
    refine ⟨hj ▸ j.isLt,?_⟩
    rw [← hj,getD_word p j.val j.isLt,getD_word p i hi]
    exact hp
  · rintro ⟨hn,hp⟩
    have hi : i<n := by omega
    rw [getD_word p (i+1) hn,getD_word p i hi] at hp
    exact ⟨hi,(mem_descend p _).mpr ⟨⟨i+1,hn⟩,rfl,hp⟩⟩

private theorem labelAt_transpositions_congr {n m : ℕ} (h : n=m)
    (s : Finset (Fin n)) (t : Finset (Fin m)) (hs : Separated s) (ht : Separated t)
    (he : ∀ i, atMark s i ↔ atMark t i) :
    labelAt (transpositions s hs) = labelAt (transpositions t ht) := by
  subst m
  have e : s=t := Finset.ext fun i => (atMark_fin s i).symm.trans ((he i).trans (atMark_fin t i))
  subst t
  rfl

theorem markedToLabelled_labelledToMarked {n k : ℕ} (t : LabelledClass n k) :
    markedToLabelled (labelledToMarked t) = t := by
  apply Subtype.ext
  let p := postPerm t
  let s := descend p
  let h : AdjacentInversions p := postPerm_adjacent t
  let w := t.val.markBy (atMark s) 0
  let hw : w.Valid := (labelledToMarked t).2.1
  change w.labelBy (labelAt (markedPerm w hw)) 0 = t.val
  have he : labelAt (markedPerm w hw) = labelAt p := by
    have hswap : p = transpositions s (descents_separated h) := eq_transpositions h
    calc
      _ = labelAt (transpositions s (descents_separated h)) := by
        apply labelAt_transpositions_congr (Tree.size_markBy _ _ _)
        intro i
        rw [atMark_selections w hw,Tree.selected_markBy,zero_add]
        exact ⟨And.right,fun h => ⟨select_cross_labelled t i h,h⟩⟩
      _ = _ := congrArg labelAt hswap.symm
  rw [he,labelBy_markBy]
  exact t.val.labelBy_eq_of_postorder 0 _ ((postorder_labelBy_word t.val rfl p).trans (word_postPerm t))

theorem labelledToMarked_markedToLabelled {n k : ℕ} (t : MarkedClass n k) :
    labelledToMarked (markedToLabelled t) = t := by
  apply Subtype.ext
  let w := t.val
  let p := markedPerm w t.2.1
  let u := markedToLabelled t
  change (w.labelBy (labelAt p) 0).markBy (atMark (descend (postPerm u))) 0 = w
  rw [markBy_labelBy]
  have hu : word (postPerm u) = word p :=
    (word_postPerm u).trans (postorder_labelBy_word w rfl p)
  have hsize : u.val.size = w.size := Tree.size_labelBy _ _ _
  have hmark : ∀ i, atMark (descend (postPerm u)) i ↔ w.Selected i := by
    intro i
    rw [atMark_descend_iff, hu, hsize, ← atMark_descend_iff p,
      descend_markedPerm, atMark_selections _ t.2.1]
  have hh := Tree.markBy_recover w (atMark (descend (postPerm u))) 0 t.2.1
    (fun i _ => by simpa using (hmark i).symm)
  simpa only [Tree.markBy_mapLabel] using hh

noncomputable def markedLabelledEquiv (n k : ℕ) : LabelledClass n k ≃ MarkedClass n k :=
  ⟨labelledToMarked,markedToLabelled,markedToLabelled_labelledToMarked,labelledToMarked_markedToLabelled⟩

theorem defantCount_eq_markedCard (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    defantCount n k = Nat.card {t : Tree Bool // t.Valid ∧ 0<t.size ∧ t.effective=n-k ∧ t.markCount=k} := by
  let e : MarkedClass n k ≃ {t : Tree Bool // t.Valid ∧ 0<t.size ∧ t.effective=n-k ∧ t.markCount=k} := {
    toFun := fun t => ⟨t.val, t.2.1, t.2.2.1.symm ▸ hn, by
      rw [Tree.effective,t.2.2.1,t.2.2.2], t.2.2.2⟩
    invFun := fun t => ⟨t.val, t.2.1, by
      have hh := t.val.markCount_le_size t.2.1
      have he := t.2.2.2.1
      have hm := t.2.2.2.2
      unfold Tree.effective at he
      omega, t.2.2.2.2⟩
    left_inv := fun t => Subtype.ext rfl
    right_inv := fun t => Subtype.ext rfl }
  rw [defantCount_eq_natCard]
  exact (Nat.card_congr (labelledEquiv n k).symm).trans
    ((Nat.card_congr (markedLabelledEquiv n k)).trans (Nat.card_congr e))

end A319120.Defant

namespace A319120Coeff

open PowerSeries
open scoped PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- Only the first n + 1 summands of the outer series can affect the nth
coefficient after a substitution with zero constant term. -/
private lemma coeff_subst_mul_trunc (f w m : R⟦X⟧) (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * m) =
      ∑ i ∈ Finset.range (n + 1), coeff i f * coeff n (w ^ i * m) := by
  have hsubst := HasSubst.of_constantCoeff_zero' hw
  let tail := mk fun i => coeff (i + (n + 1)) f
  have hsplit : f.subst w =
      w ^ (n + 1) * tail.subst w + ((f.trunc (n + 1) : R⟦X⟧).subst w) := by
    calc
      f.subst w = (X ^ (n + 1) * tail + (f.trunc (n + 1) : R⟦X⟧)).subst w :=
        congrArg (fun g : R⟦X⟧ => g.subst w) (eq_X_pow_mul_shift_add_trunc (n + 1) f)
      _ = _ := by rw [subst_add hsubst, subst_mul hsubst, subst_pow hsubst, subst_X hsubst]
  have htail : coeff n (w ^ (n + 1) * tail.subst w * m) = 0 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.2 hw
    simp only [hq, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (Nat.not_succ_le_self n)]
  rw [hsplit, add_mul, map_add, htail, zero_add, subst_coe hsubst, Polynomial.aeval_def,
    eval₂_trunc_eq_sum_range, Finset.sum_mul, map_sum]
  simp only [PowerSeries.algebraMap_eq, mul_assoc, coeff_C_mul]

private lemma inverse_subst_eq (A w v : R⟦X⟧) (hAs : HasSubst A) (hws : HasSubst w)
    (hwa : w.subst A = X) (hvw : v.subst w = X) : A.subst w = X := by
  have hAinv : A = v := by
    have hc := subst_comp_subst_apply hws hAs v
    rw [hvw, hwa, subst_X hAs, X_subst] at hc
    exact hc
  simpa only [hAinv] using hvw

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The diagonal Jacobian calculation for a substitution w with w * u = X. -/
private lemma jacobian_coeff (w u : R⟦X⟧) (hwu : w * u = X) (hw : constantCoeff w = 0)
    {i n : ℕ} (hin : i ≤ n) :
    coeff n (w ^ i * (u ^ (n + 1) * derivative R w)) = if i = n then 1 else 0 := by
  have hD : u * derivative R w = 1 - w * derivative R u := by
    have h := (derivative R).leibniz w u
    rw [hwu, derivative_X] at h
    simpa [smul_eq_mul, eq_sub_iff_add_eq, add_comm] using h.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hin
  have hf :
      w ^ i * (u ^ (j + i + 1) * derivative R w) =
        X ^ i * (u ^ j * (1 - w * derivative R u)) := by
    calc
      _ = (w * u) ^ i * (u ^ j * (u * derivative R w)) := by
        rw [mul_pow, pow_succ, pow_add]
        ring
      _ = _ := by rw [hwu, hD]
  rw [hf, coeff_X_pow_mul]
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff, hw]
  | succ j =>
    have hprod : u ^ (j + 1) * (1 - w * derivative R u) =
        u ^ (j + 1) - (u ^ j * derivative R u) * X := by
      rw [← hwu, pow_succ]
      ring
    rw [hprod, map_sub, coeff_succ_mul_X]
    have hderive := congrArg (coeff j) (derivative_pow u (j + 1))
    have hcast : (((j + 1 : ℕ) : R⟦X⟧)) = C ((j + 1 : ℕ) : R) :=
      (map_natCast C _).symm
    have hcoeff : coeff (j + 1) (u ^ (j + 1)) = coeff j (u ^ j * derivative R u) := by
      have hj : (j : R) + 1 ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero j)
      apply mul_right_cancel₀ hj
      simpa only [coeff_derivative, Nat.add_sub_cancel, hcast, mul_assoc,
        coeff_C_mul, Nat.cast_add, Nat.cast_one, mul_comm ((j : R) + 1)] using hderive
    rw [hcoeff, sub_self, if_neg (by omega : i ≠ j + 1 + i)]

/-- The weighted change of variables for coefficient extraction, in a form
that avoids Laurent series and applies over any characteristic-zero domain. -/
private lemma coeff_change_variable (f w u : R⟦X⟧) (hwu : w * u = X)
    (hw : constantCoeff w = 0) (n : ℕ) :
    coeff n (f.subst w * (u ^ (n + 1) * derivative R w)) = coeff n f := by
  rw [coeff_subst_mul_trunc f w _ hw n]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), coeff i f * (if i = n then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [jacobian_coeff w u hwu hw (Finset.mem_range_succ_iff.1 hi)]
    _ = _ := by simp [Finset.sum_ite_eq', mul_ite]

/-- Lagrange inversion with a unit series Φ and A = X Φ(A). -/
theorem lagrange_coeff (A φ : R⟦X⟧) (hA : A = X * φ.subst A)
    (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    coeff (n + 1) A * (n + 1) = coeff n (φ ^ (n + 1)) := by
  have hA0 : constantCoeff A = 0 := by
    calc
      constantCoeff A = constantCoeff (X * φ.subst A) := congrArg constantCoeff hA
      _ = 0 := by simp
  have hAs := HasSubst.of_constantCoeff_zero' hA0
  obtain ⟨U, hU⟩ := isUnit_iff_constantCoeff.2 hφ
  let w : R⟦X⟧ := X * (↑(U⁻¹) : R⟦X⟧)
  have hwφ : w * φ = X := by rw [← hU]; simp [w, mul_assoc]
  have hw0 : constantCoeff w = 0 := by simp [w]
  have hws := HasSubst.of_constantCoeff_zero' hw0
  have hw1 : IsUnit (coeff 1 w) := by
    change IsUnit (coeff (0 + 1) (X * (↑(U⁻¹) : R⟦X⟧)))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff]
    exact (U⁻¹).isUnit.map constantCoeff
  have hwa : w.subst A = X := by
    have hφA : φ.subst A ≠ 0 := by
      rw [← coe_substAlgHom hAs]
      exact ((isUnit_iff_constantCoeff.2 hφ).map (substAlgHom hAs)).ne_zero
    apply mul_right_cancel₀ hφA
    rw [← subst_mul hAs, hwφ, subst_X hAs, ← hA]
  have hAw : A.subst w = X :=
    inverse_subst_eq A w (w.substInvOfIsUnit hw1) hAs hws hwa
      (subst_substInvOfIsUnit_left w hw0 hw1)
  have hchain : (derivative R A).subst w * derivative R w = 1 := by
    rw [← derivative_subst hws, hAw, derivative_X]
  have h := coeff_change_variable (derivative R A) w φ hwφ hw0 n
  rw [coeff_derivative] at h
  rw [← h]
  congr 1
  calc
    (derivative R A).subst w * (φ ^ (n + 1) * derivative R w) =
        φ ^ (n + 1) * ((derivative R A).subst w * derivative R w) := mul_left_comm _ _ _
    _ = _ := by rw [hchain, mul_one]

end Domain

section Weighted

private abbrev Marker := Polynomial ℚ

private abbrev Series := PowerSeries Marker

private noncomputable def weight : Series :=
  (1 + X) ^ 2 * (1 + C Polynomial.X * X)

private lemma coeff_binomial (n i : ℕ) :
    coeff i ((1 + X : Series) ^ n) = (n.choose i : Marker) := by
  have hp : (1 + X : Series) ^ n =
      (((1 : Polynomial Marker) + Polynomial.X) ^ n).toPowerSeries := by simp
  rw [hp, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma coeff_marker_weight (N m k : ℕ) (hk : k ≤ m) :
    Polynomial.coeff (coeff m (weight ^ N)) k =
      (N.choose k : ℚ) * ((2 * N).choose (m - k) : ℚ) := by
  have hrescale : (1 + C Polynomial.X * X : Series) ^ N =
      rescale (Polynomial.X : Marker) ((1 + X) ^ N) := by
    simp only [map_pow, map_add, map_one, rescale_X]
  unfold weight
  rw [mul_pow, ← pow_mul, hrescale, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => coeff ij.1 (rescale (Polynomial.X : Marker) ((1 + X) ^ N)) *
        coeff ij.2 ((1 + X) ^ (2 * N))) m]
  change Polynomial.lcoeff ℚ k (∑ i ∈ Finset.range (m + 1),
    coeff i (rescale (Polynomial.X : Marker) ((1 + X) ^ N)) *
      coeff (m - i) ((1 + X) ^ (2 * N))) = _
  rw [map_sum]
  calc
    _ = ∑ i ∈ Finset.range (m + 1), (if k = i then 1 else 0) *
        (N.choose i : ℚ) * ((2 * N).choose (m - i) : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [coeff_rescale, coeff_binomial, coeff_binomial]
      change Polynomial.coeff
        (Polynomial.X ^ i * (N.choose i : Marker) *
          ((2 * N).choose (m - i) : Marker)) k = _
      rw [← map_natCast Polynomial.C (N.choose i),
        ← map_natCast Polynomial.C ((2 * N).choose (m - i)),
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    _ = _ := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i hi hik
        simp [Ne.symm hik]
      · intro hk'
        exact (hk' (Finset.mem_range_succ_iff.2 hk)).elim

/-- The bivariate coefficient for a plane-tree series with two unmarked
child slots and one marked child slot at each node. -/
theorem weightedTreeCoeff
    (A : PowerSeries (Polynomial ℚ))
    (hA : A = PowerSeries.X * (1 + A) ^ 2 *
      (1 + PowerSeries.C Polynomial.X * A))
    (N k : ℕ) (hN : 0 < N) (hk : k ≤ N - 1) :
    Polynomial.coeff (PowerSeries.coeff N A) k =
      (N.choose k : ℚ) * ((2 * N).choose (N - 1 - k) : ℚ) / (N : ℚ) := by
  have hA0 : constantCoeff A = 0 := by
    calc
      constantCoeff A = constantCoeff
          (X * (1 + A) ^ 2 * (1 + C Polynomial.X * A)) := congrArg constantCoeff hA
      _ = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hA0
  have hsubst : weight.subst A =
      (1 + A) ^ 2 * (1 + C Polynomial.X * A) := by
    unfold weight
    rw [← coe_substAlgHom hs]
    simp only [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hs, subst_C]
    rfl
  have heq : A = X * weight.subst A := by
    rw [hsubst, ← mul_assoc]
    exact hA
  have hunit : IsUnit (constantCoeff weight) := by simp [weight]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  have h := lagrange_coeff A weight heq hunit m
  have h' := congrArg (fun g : Marker => Polynomial.coeff g k) h
  have hcast : ((m : Marker) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hcast, Polynomial.coeff_mul_C, coeff_marker_weight (m + 1) m k (by simpa using hk)] at h'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  apply (eq_div_iff (by positivity : (m : ℚ) + 1 ≠ 0)).2
  exact h'

end Weighted

end A319120Coeff

namespace A319120Coeff

/-- Change from the number of tree vertices to the total number of positions. -/
theorem weightedTreeClosedForm (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ (n - 1) / 2) :
    ((n - k).choose k : ℚ) * ((2 * (n - k)).choose (n - k - 1 - k) : ℚ) /
        ((n - k : ℕ) : ℚ) =
      ((n - k - 1).choose k : ℚ) * ((2 * n - 2 * k).choose n : ℚ) / ((n : ℚ) + 1) := by
  let a := n - k
  let b := a - 1 - k
  have ha : 0 < a := by dsimp [a]; omega
  have hab : b + 1 = a - k := by dsimp [a, b]; omega
  have han : a + k = n := by dsimp [a]; omega
  have hsum : 2 * a = n + (b + 1) := by omega
  have hdiff : 2 * a - b = n + 1 := by omega
  have hbin₁ : ((a - 1).choose k : ℚ) * (a : ℚ) =
      (a.choose k : ℚ) * ((b + 1 : ℕ) : ℚ) := by
    have hn₁ : a - 1 + 1 = a := by omega
    have hb := Nat.choose_mul_succ_eq (a - 1) k
    rw [hn₁, ← hab] at hb
    exact_mod_cast hb
  have hbin₂ : ((2 * a).choose b : ℚ) * ((n : ℚ) + 1) =
      ((2 * a).choose n : ℚ) * ((b + 1 : ℕ) : ℚ) := by
    have hb := Nat.choose_mul (n := 2 * a) (k := b + 1) (s := b) (by omega)
    have hsymm : (2 * a).choose n = (2 * a).choose (b + 1) := Nat.choose_symm_of_eq_add hsum
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Nat.choose_one_right, hdiff, ← hsymm]
      at hb
    exact_mod_cast hb.symm
  have h2 : 2 * n - 2 * k = 2 * a := by dsimp [a]; omega
  rw [h2]
  change (a.choose k : ℚ) * ((2 * a).choose b : ℚ) / (a : ℚ) =
    ((a - 1).choose k : ℚ) * ((2 * a).choose n : ℚ) / ((n : ℚ) + 1)
  apply (div_eq_div_iff (by exact_mod_cast Nat.ne_of_gt ha) (by positivity)).2
  calc
    _ = (a.choose k : ℚ) * (((2 * a).choose b : ℚ) * ((n : ℚ) + 1)) := by ring
    _ = (((a.choose k : ℚ) * ((b + 1 : ℕ) : ℚ)) * ((2 * a).choose n : ℚ)) := by
      rw [hbin₂]
      ring
    _ = _ := by rw [← hbin₁]; ring

end A319120Coeff

namespace A319120.Defant

open A319120.Defant.Tree PowerSeries

private abbrev Coeff := Polynomial ℚ
private abbrev S := PowerSeries Coeff

private abbrev Grade (P : Tree Bool → Prop) (n : ℕ) :=
  {t : Tree Bool // (t.Valid ∧ t.effective = n) ∧ P t}

/-- A finite superset of the trees of size at most n. -/
private def boundedTrees : ℕ → Finset (Tree Bool)
  | 0 => {Tree.empty}
  | n + 1 => insert Tree.empty
    (((boundedTrees n).product (Finset.univ.product (boundedTrees n))).image
      (fun p => Tree.branch p.1 p.2.1 p.2.2))

private theorem mem_boundedTrees {n : ℕ} {t : Tree Bool} (ht : t.size ≤ n) :
    t ∈ boundedTrees n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | empty => simp [boundedTrees]
    | branch l b r => simp [Tree.size] at ht
  | succ n ih =>
    cases t with
    | empty => simp [boundedTrees]
    | branch l b r =>
      have hl : l.size ≤ n := by simp only [Tree.size] at ht; omega
      have hr : r.size ≤ n := by simp only [Tree.size] at ht; omega
      exact Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(l,b,r), Finset.mem_product.2
          ⟨ih hl, Finset.mem_product.2 ⟨Finset.mem_univ b, ih hr⟩⟩, rfl⟩)

private theorem effective_size_bound (t : Tree Bool) (ht : t.Valid) :
    t.size ≤ 2 * t.effective := by
  cases t with
  | empty => simp [Tree.effective, Tree.size]
  | branch l b r =>
    have hp : 0 < (Tree.branch l b r).size := by simp [Tree.size]
    have hc := (Tree.branch l b r).twice_markCount_lt_size ht hp
    unfold Tree.effective
    omega

private instance gradeFinite (P : Tree Bool → Prop) (n : ℕ) : Finite (Grade P n) :=
  Finite.of_injective (fun a : Grade P n =>
    ⟨a.1, mem_boundedTrees (by
      simpa only [a.2.1.2] using effective_size_bound a.1 a.2.1.1)⟩ :
      Grade P n → ↥(boundedTrees (2 * n)))
    (fun _ _ h => Subtype.ext
      (congrArg (fun t : ↥(boundedTrees (2 * n)) => (t : Tree Bool)) h))

private noncomputable instance gradeFintype (P : Tree Bool → Prop) (n : ℕ) :
    Fintype (Grade P n) := Fintype.ofFinite _

private noncomputable def treeSeries (P : Tree Bool → Prop) : S :=
  PowerSeries.mk (fun n => ∑ a : Grade P n, (Polynomial.X : Coeff) ^ a.1.markCount)

@[simp] private theorem coeff_treeSeries (P : Tree Bool → Prop) (n : ℕ) :
    PowerSeries.coeff n (treeSeries P) =
      ∑ a : Grade P n, (Polynomial.X : Coeff) ^ a.1.markCount :=
  PowerSeries.coeff_mk _ _

private theorem series_congr (P Q : Tree Bool → Prop) (h : ∀ t, t.Valid → (P t ↔ Q t)) :
    treeSeries P = treeSeries Q := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_treeSeries]
  let e : Grade P n ≃ Grade Q n := Equiv.subtypeEquivRight fun t =>
    ⟨fun ht => ⟨ht.1, (h t ht.1.1).1 ht.2⟩, fun ht => ⟨ht.1, (h t ht.1.1).2 ht.2⟩⟩
  exact e.sum_comp (fun a : Grade Q n => (Polynomial.X : Coeff) ^ a.1.markCount)

private theorem series_or (P Q : Tree Bool → Prop)
    (h : ∀ t, t.Valid → ¬ (P t ∧ Q t)) :
    treeSeries (fun t => P t ∨ Q t) = treeSeries P + treeSeries Q := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [map_add, coeff_treeSeries]
  let e : Grade P n ⊕ Grade Q n ≃ Grade (fun t => P t ∨ Q t) n :=
    Equiv.ofBijective (fun a => match a with
      | .inl p => ⟨p.1,p.2.1,Or.inl p.2.2⟩
      | .inr q => ⟨q.1,q.2.1,Or.inr q.2.2⟩) (by
    constructor
    · rintro (p|q) (p'|q') hh
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Grade (fun t => P t ∨ Q t) n => t.1) hh))
      · have he : p.1 = q'.1 := congrArg Subtype.val hh
        exact (h p.1 p.2.1.1 ⟨p.2.2, he.symm ▸ q'.2.2⟩).elim
      · have he : q.1 = p'.1 := congrArg Subtype.val hh
        exact (h q.1 q.2.1.1 ⟨he.symm ▸ p'.2.2, q.2.2⟩).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : Grade (fun t => P t ∨ Q t) n => t.1) hh))
    · intro a
      rcases a.2.2 with hp | hq
      · exact ⟨Sum.inl ⟨a.1,a.2.1,hp⟩, Subtype.ext rfl⟩
      · exact ⟨Sum.inr ⟨a.1,a.2.1,hq⟩, Subtype.ext rfl⟩)
  rw [← e.sum_comp (fun a => (Polynomial.X : Coeff) ^ a.1.markCount), Fintype.sum_sum_type]; rfl

private theorem series_point (a : Tree Bool) (ha : a.Valid) :
    treeSeries (· = a) = PowerSeries.monomial a.effective ((Polynomial.X : Coeff) ^ a.markCount) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [coeff_treeSeries, PowerSeries.coeff_monomial]
  by_cases hn : n = a.effective
  · subst n
    let a₀ : Grade (· = a) a.effective := ⟨a,⟨ha,rfl⟩,rfl⟩
    rw [if_pos rfl]
    change (∑ x : Grade (· = a) a.effective, (Polynomial.X : Coeff) ^ x.1.markCount) =
      Polynomial.X ^ a₀.1.markCount
    refine Finset.sum_eq_single a₀ (fun x _ hx => ?_) (by simp)
    exact (hx (Subtype.ext x.2.2)).elim
  · have : IsEmpty (Grade (· = a) n) := ⟨fun x =>
      hn (x.2.1.2.symm.trans (congrArg Tree.effective x.2.2))⟩
    simp [hn]

private def branchClass (P Q : Tree Bool → Prop) (b : Bool) : Tree Bool → Prop
  | .empty => False
  | .branch l c r => c = b ∧ P l ∧ Q r

private abbrev PairGrade (P Q : Tree Bool → Prop) (n : ℕ) :=
  Σ ij : ↥(Finset.HasAntidiagonal.antidiagonal n), Grade P ij.1.1 × Grade Q ij.1.2

private theorem branch_effective (l r : Tree Bool) (b : Bool) (hl : l.Valid) (hr : r.Valid) :
    (Tree.branch l b r).effective = l.effective + r.effective + (if b then 0 else 1) := by
  cases b
  · exact effective_branch_false l r hl hr
  · simpa using effective_branch_true l r hl hr

private def assemble (P Q : Tree Bool → Prop) (b : Bool) (n : ℕ)
    (hv : ∀ l r, l.Valid → r.Valid → P l → Q r → (Tree.branch l b r).Valid)
    (a : PairGrade P Q n) : Grade (branchClass P Q b) (n + if b then 0 else 1) :=
  ⟨Tree.branch a.2.1.1 b a.2.2.1,
    ⟨hv _ _ a.2.1.2.1.1 a.2.2.2.1.1 a.2.1.2.2 a.2.2.2.2, by
      rw [branch_effective _ _ _ a.2.1.2.1.1 a.2.2.2.1.1, a.2.1.2.1.2, a.2.2.2.1.2,
        Finset.HasAntidiagonal.mem_antidiagonal.1 a.1.2]⟩,
    ⟨rfl, a.2.1.2.2, a.2.2.2.2⟩⟩

private noncomputable def branchEquiv (P Q : Tree Bool → Prop) (b : Bool) (n : ℕ)
    (hv : ∀ l r, l.Valid → r.Valid → P l → Q r → (Tree.branch l b r).Valid) :
    PairGrade P Q n ≃ Grade (branchClass P Q b) (n + if b then 0 else 1) :=
  Equiv.ofBijective (assemble P Q b n hv) (by
    constructor
    · rintro ⟨i,l,r⟩ ⟨j,l',r'⟩ he
      have hval : Tree.branch l.1 b r.1 = Tree.branch l'.1 b r'.1 := congrArg Subtype.val he
      have hpair : l.1 = l'.1 ∧ r.1 = r'.1 := by simpa using hval
      have hi : i = j := Subtype.ext (Prod.ext
        (l.2.1.2.symm.trans ((congrArg Tree.effective hpair.1).trans l'.2.1.2))
        (r.2.1.2.symm.trans ((congrArg Tree.effective hpair.2).trans r'.2.1.2)))
      subst j
      exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext hpair.1) (Subtype.ext hpair.2))
    · rintro ⟨t,⟨ht,hn⟩,hp⟩
      cases t with
      | empty => exact hp.elim
      | branch l c r =>
        obtain ⟨rfl,hl,hr⟩ := hp
        have ht' : l.Valid ∧ r.Valid := ⟨ht.1,ht.2.1⟩
        have hi : l.effective + r.effective = n := by
          rw [branch_effective _ _ _ ht'.1 ht'.2] at hn
          omega
        let ij : ↥(Finset.HasAntidiagonal.antidiagonal n) :=
          ⟨(l.effective,r.effective),Finset.HasAntidiagonal.mem_antidiagonal.2 hi⟩
        exact ⟨⟨ij,⟨l,⟨ht'.1,rfl⟩,hl⟩,⟨r,⟨ht'.2,rfl⟩,hr⟩⟩, Subtype.ext rfl⟩)

private theorem coeff_pair (P Q : Tree Bool → Prop) (n : ℕ) :
    (∑ a : PairGrade P Q n,
        (Polynomial.X : Coeff) ^ a.2.1.1.markCount * Polynomial.X ^ a.2.2.1.markCount) =
      PowerSeries.coeff n (treeSeries P * treeSeries Q) := by
  rw [PowerSeries.coeff_mul, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, ← coeff_treeSeries]
  exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun p : ℕ × ℕ =>
    PowerSeries.coeff p.1 (treeSeries P) * PowerSeries.coeff p.2 (treeSeries Q))

private theorem coeff_branch (P Q : Tree Bool → Prop) (b : Bool) (n : ℕ)
    (hv : ∀ l r, l.Valid → r.Valid → P l → Q r → (Tree.branch l b r).Valid) :
    PowerSeries.coeff (n + if b then 0 else 1) (treeSeries (branchClass P Q b)) =
      (if b then (Polynomial.X : Coeff) else 1) *
        PowerSeries.coeff n (treeSeries P * treeSeries Q) := by
  classical
  let e := branchEquiv P Q b n hv
  rw [coeff_treeSeries, ← e.sum_comp (fun a => (Polynomial.X : Coeff) ^ a.1.markCount),
    ← coeff_pair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change (Polynomial.X : Coeff) ^ (Tree.branch a.2.1.1 b a.2.2.1).markCount = _
  cases b <;> simp [Tree.markCount, pow_add, pow_succ, mul_comm]

private theorem series_branch_false (P Q : Tree Bool → Prop) :
    treeSeries (branchClass P Q false) = X * (treeSeries P * treeSeries Q) := by
  have hv : ∀ l r : Tree Bool, l.Valid → r.Valid → P l → Q r →
      (Tree.branch l false r).Valid := by
    intro l r hl hr _ _
    exact ⟨hl,hr,by simp⟩
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have : IsEmpty (Grade (branchClass P Q false) 0) := ⟨by
      rintro ⟨t,⟨ht,hn⟩,hp⟩
      cases t with
      | empty => exact hp
      | branch l c r =>
        obtain ⟨rfl,_,_⟩ := hp
        rw [effective_branch_false _ _ ht.1 ht.2.1] at hn
        omega⟩
    rw [coeff_treeSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simpa using coeff_branch P Q false n hv

private theorem series_branch_true (P Q : Tree Bool → Prop)
    (hv : ∀ l r, l.Valid → r.Valid → P l → Q r → (Tree.branch l true r).Valid) :
    treeSeries (branchClass P Q true) =
      C (Polynomial.X : Coeff) * (treeSeries P * treeSeries Q) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_C_mul]
  simpa using coeff_branch P Q true n hv

private def emptyOnly (t : Tree Bool) : Prop := t = Tree.empty
private def singletonOnly (t : Tree Bool) : Prop := t = Tree.singleton
private def nonemptyClass (t : Tree Bool) : Prop := 0 < t.size
private def firstFreeClass (t : Tree Bool) : Prop := 0 < t.size ∧ t.Free
private def largeFreeClass (t : Tree Bool) : Prop := 1 < t.size ∧ t.Free

/-- Generating series of nonempty valid marked trees by effective size and number of marks. -/
noncomputable def markedTreeSeries : PowerSeries (Polynomial ℚ) := treeSeries nonemptyClass

/-- Generating series of nonempty valid marked trees whose first position is free. -/
noncomputable def firstFreeTreeSeries : PowerSeries (Polynomial ℚ) := treeSeries firstFreeClass

private theorem series_empty : treeSeries emptyOnly = 1 := by
  unfold emptyOnly
  rw [series_point .empty (by trivial)]
  simp [Tree.effective, Tree.size, Tree.markCount, PowerSeries.monomial_zero_eq_C_apply]

private theorem singleton_valid : Tree.singleton.Valid := by
  simp [Tree.singleton,Tree.Valid]

private theorem singleton_free : Tree.singleton.Free := by
  simp [Tree.singleton,Tree.Free,Tree.Selected]

private theorem series_singleton : treeSeries singletonOnly = X := by
  unfold singletonOnly
  rw [series_point _ singleton_valid, PowerSeries.X_eq]
  norm_num [Tree.singleton, Tree.effective, Tree.size, Tree.markCount]

private theorem size_one_eq_singleton (t : Tree Bool) (h : t.Valid) (hs : t.size = 1) :
    t = Tree.singleton := by
  cases t with
  | empty => simp [Tree.size] at hs
  | branch l b r =>
    simp only [Tree.size] at hs
    have hl : l = .empty := by
      by_contra hne
      have := Tree.size_pos_iff_ne_empty.2 hne
      omega
    have hr : r = .empty := by
      by_contra hne
      have := Tree.size_pos_iff_ne_empty.2 hne
      omega
    subst l
    subst r
    cases b
    · rfl
    · have := (h.2.2 rfl).1
      simp [Tree.size] at this

private theorem allTreesSeries : treeSeries (fun _ => True) = 1 + markedTreeSeries := by
  have heq : treeSeries (fun _ => True) = treeSeries (fun t => emptyOnly t ∨ nonemptyClass t) := by
    apply series_congr
    intro t _
    cases t <;> simp [emptyOnly,nonemptyClass,Tree.size]
  rw [heq, series_or emptyOnly nonemptyClass, series_empty, markedTreeSeries]
  intro t _ ht
  rcases ht with ⟨he,hpos⟩
  unfold emptyOnly at he
  simp [he,nonemptyClass,Tree.size] at hpos

private theorem allFreeSeries : treeSeries Tree.Free = 1 + firstFreeTreeSeries := by
  have heq : treeSeries Tree.Free = treeSeries (fun t => emptyOnly t ∨ firstFreeClass t) := by
    apply series_congr
    intro t _
    cases t with
    | empty => simp [Tree.Free,Tree.Selected,emptyOnly]
    | branch l b r => simp [emptyOnly,firstFreeClass,Tree.size]
  rw [heq, series_or emptyOnly firstFreeClass, series_empty, firstFreeTreeSeries]
  intro t _ ht
  rcases ht with ⟨he,hpos⟩
  unfold emptyOnly at he
  simp [he,firstFreeClass,Tree.size] at hpos

private theorem largeFreeSeries : treeSeries largeFreeClass = firstFreeTreeSeries - X := by
  have heq : firstFreeTreeSeries = treeSeries (fun t => singletonOnly t ∨ largeFreeClass t) := by
    unfold firstFreeTreeSeries
    apply series_congr
    intro t ht
    constructor
    · intro h
      by_cases hs : t.size = 1
      · exact Or.inl (size_one_eq_singleton t ht hs)
      · exact Or.inr ⟨by have := h.1; omega,h.2⟩
    · rintro (he|h)
      · unfold singletonOnly at he
        subst t
        exact ⟨by simp [Tree.singleton,Tree.size],singleton_free⟩
      · exact ⟨by have := h.1; omega,h.2⟩
  have hh : ∀ t, t.Valid → ¬ (singletonOnly t ∧ largeFreeClass t) := by
    intro t _ ht
    rcases ht with ⟨he,hpos⟩
    unfold singletonOnly at he
    simp [he,largeFreeClass,Tree.singleton,Tree.size] at hpos
  rw [heq, series_or _ _ hh, series_singleton]
  ring

private theorem valid_marked_nonempty (l r : Tree Bool) (hl : l.Valid) (hr : r.Valid)
    (hL : nonemptyClass l) (hR : firstFreeClass r) : (Tree.branch l true r).Valid :=
  ⟨hl,hr,fun _ => ⟨hL,hR.1,hR.2⟩⟩

private theorem valid_marked_free (l r : Tree Bool) (hl : l.Valid) (hr : r.Valid)
    (hL : largeFreeClass l) (hR : firstFreeClass r) : (Tree.branch l true r).Valid :=
  valid_marked_nonempty l r hl hr (by have := hL.1; unfold nonemptyClass; omega) hR

/-- A valid tree either has an unmarked root, or a marked root with nonempty
children and a free first position in the right child. -/
theorem markedTreeSeries_rec :
    markedTreeSeries = X * (1 + markedTreeSeries)^2 +
      C Polynomial.X * markedTreeSeries * firstFreeTreeSeries := by
  let U := branchClass (fun _ => True) (fun _ => True) false
  let M := branchClass nonemptyClass firstFreeClass true
  have hdecomp : markedTreeSeries = treeSeries (fun t => U t ∨ M t) := by
    unfold markedTreeSeries
    apply series_congr
    intro t ht
    cases t with
    | empty => simp [Tree.size, nonemptyClass, U, M, branchClass]
    | branch l b r =>
      cases b
      · simp [Tree.size, nonemptyClass, U, M, branchClass]
      · obtain ⟨hl,hr,hf⟩ := ht.2.2 rfl
        simp [Tree.size, nonemptyClass, U, M, branchClass, firstFreeClass, Tree.Free, hl,hr,hf]
  have hdisj : ∀ t, t.Valid → ¬ (U t ∧ M t) := by
    intro t _
    cases t with
    | empty => simp [U,M,branchClass]
    | branch l b r => cases b <;> simp [U,M,branchClass]
  have hU : treeSeries U = X * (1 + markedTreeSeries)^2 := by
    dsimp [U]
    rw [series_branch_false, allTreesSeries, pow_two]
  have hM : treeSeries M = C Polynomial.X * markedTreeSeries * firstFreeTreeSeries := by
    dsimp [M]
    rw [series_branch_true _ _ valid_marked_nonempty, ← mul_assoc]; rfl
  calc
    _ = treeSeries (fun t => U t ∨ M t) := hdecomp
    _ = treeSeries U + treeSeries M := series_or _ _ hdisj
    _ = _ := by rw [hU, hM]

/-- A first-free tree splits according to whether its root is unmarked and
its left child is empty, unmarked with nonempty left child, or marked. -/
theorem firstFreeTreeSeries_rec :
    firstFreeTreeSeries = X + X * firstFreeTreeSeries * (2 + markedTreeSeries) +
      C Polynomial.X * (firstFreeTreeSeries - X) * firstFreeTreeSeries := by
  let L := branchClass emptyOnly Tree.Free false
  let R := branchClass firstFreeClass (fun _ => True) false
  let M := branchClass largeFreeClass firstFreeClass true
  have hdecomp : firstFreeTreeSeries = treeSeries (fun t => (L t ∨ R t) ∨ M t) := by
    unfold firstFreeTreeSeries
    apply series_congr
    intro t ht
    cases t with
    | empty => simp [firstFreeClass,Tree.size,L,R,M,branchClass]
    | branch l b r =>
      cases b
      · have hfree := free_branch l r false ht
        by_cases hl : l = .empty
        · subst l
          simp [firstFreeClass,Tree.size,L,R,M,branchClass,emptyOnly,hfree]
        · have hpos := size_pos_iff_ne_empty.2 hl
          simp [firstFreeClass,Tree.size,L,R,M,branchClass,emptyOnly,hl,hpos,hpos.ne',hfree]
      · obtain ⟨hl,hr,hfr⟩ := ht.2.2 rfl
        have hfree : (Tree.branch l true r).Free ↔ l.Free ∧ l.size ≠ 1 := by
          simpa [hl.ne'] using free_branch l r true ht
        have hlarge : (l.Free ∧ l.size ≠ 1) ↔ largeFreeClass l := by
          constructor
          · rintro ⟨hf,hn⟩
            exact ⟨by omega,hf⟩
          · rintro ⟨hn,hf⟩
            exact ⟨hf,by omega⟩
        have htfree := hfree.trans hlarge
        have hrfree : firstFreeClass r := ⟨hr,hfr⟩
        constructor
        · intro h
          exact Or.inr ⟨rfl,htfree.1 h.2,hrfree⟩
        · rintro ((hL|hR)|hM)
          · cases hL.1
          · cases hR.1
          · exact ⟨by simp [Tree.size],htfree.2 hM.2.1⟩
  have hLR : ∀ t, t.Valid → ¬ (L t ∧ R t) := by
    intro t _
    cases t with
    | empty => simp [L,R,branchClass]
    | branch l b r =>
      rintro ⟨hL,hR⟩
      have he : l = .empty := hL.2.1
      have hp : 0 < l.size := hR.2.1.1
      simp [he,Tree.size] at hp
  have hdisj : ∀ t, t.Valid → ¬ ((L t ∨ R t) ∧ M t) := by
    intro t _
    cases t with
    | empty => simp [L,R,M,branchClass]
    | branch l b r => cases b <;> simp [L,R,M,branchClass]
  have hL : treeSeries L = X * (1 + firstFreeTreeSeries) := by
    dsimp [L]
    rw [series_branch_false, series_empty, allFreeSeries, one_mul]
  have hR : treeSeries R = X * (firstFreeTreeSeries * (1 + markedTreeSeries)) := by
    dsimp [R]
    rw [series_branch_false, allTreesSeries]; rfl
  have hM : treeSeries M = C Polynomial.X * (firstFreeTreeSeries - X) * firstFreeTreeSeries := by
    dsimp [M]
    rw [series_branch_true _ _ valid_marked_free, largeFreeSeries, ← mul_assoc]; rfl
  calc
    _ = treeSeries (fun t => (L t ∨ R t) ∨ M t) := hdecomp
    _ = treeSeries L + treeSeries R + treeSeries M := by rw [series_or _ _ hdisj, series_or _ _ hLR]
    _ = _ := by
      rw [hL, hR, hM]
      ring

theorem constantCoeff_firstFreeTreeSeries : constantCoeff firstFreeTreeSeries = 0 := by
  have : IsEmpty (Grade firstFreeClass 0) := ⟨fun a =>
    (a.1.effective_pos a.2.1.1 a.2.2.1).ne' a.2.1.2⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, firstFreeTreeSeries, coeff_treeSeries]
  simp

/-- The two coefficients record precisely the effective size and the mark count. -/
theorem coeff_markedTrees (N k : ℕ) :
    (PowerSeries.coeff N markedTreeSeries).coeff k =
      (Nat.card {t : Tree Bool // t.Valid ∧ 0 < t.size ∧ t.effective = N ∧ t.markCount = k} : ℚ) := by
  classical
  let W := Grade nonemptyClass N
  let e : {t : W // k = t.1.markCount} ≃
      {t : Tree Bool // t.Valid ∧ 0 < t.size ∧ t.effective = N ∧ t.markCount = k} :=
    { toFun := fun t => ⟨t.1.1,t.1.2.1.1,t.1.2.2,t.1.2.1.2,t.2.symm⟩
      invFun := fun t => ⟨⟨t.1,⟨t.2.1,t.2.2.2.1⟩,t.2.2.1⟩,t.2.2.2.2.symm⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  rw [markedTreeSeries, coeff_treeSeries, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (∑ t : W, if k = t.1.markCount then (1 : ℚ) else 0) =
    ((Finset.univ.filter fun t : W => k = t.1.markCount).card : ℚ)
  rw [← Finset.sum_filter]
  simp

end A319120.Defant

namespace A319120.Defant

open PowerSeries

/-- Marked-root and first-position-free decompositions give the same cubic
as the compressed deficiency paths. -/
theorem markedTree_cubic {A B : PowerSeries (Polynomial ℚ)}
    (h₁ : A = X * (1+A)^2 + C Polynomial.X * A * B)
    (h₂ : B = X + X * B * (2+A) + C Polynomial.X * (B-X) * B)
    (hB : constantCoeff B = 0) :
    A = X * (1+A)^2 * (1 + C Polynomial.X * A) := by
  let Z : PowerSeries (Polynomial ℚ) := C Polynomial.X
  let Q := X * (2+A) + Z*B
  let D := A-B
  change A = X * (1+A)^2 + Z*A*B at h₁
  change B = X + X*B*(2+A) + Z*(B-X)*B at h₂
  have hd : D = D*Q + Z*X*B := by
    dsimp only [D,Q]
    calc
      A-B = (X*(1+A)^2 + Z*A*B) - (X+X*B*(2+A)+Z*(B-X)*B) :=
        congrArg₂ (· - ·) h₁ h₂
      _ = (A-B)*(X*(2+A)+Z*B)+Z*X*B := by ring
  have hz : Z*A*B = (Z*A*B)*Q + Z*X*B := by
    calc
      Z*A*B = Z*(X*(1+A)^2+Z*A*B)*B := congrArg (fun y => Z*y*B) h₁
      _ = (Z*A*B)*Q + Z*X*B := by dsimp only [Q]; ring
  have hh : (D-Z*A*B)*(1-Q)=0 := by
    calc
      _ = D - Z*A*B - (D*Q - (Z*A*B)*Q) := by ring
      _ = 0 := by
        have he : D - Z*A*B = D*Q - (Z*A*B)*Q := by
          calc
            _ = (D*Q+Z*X*B) - ((Z*A*B)*Q+Z*X*B) := congrArg₂ (· - ·) hd hz
            _ = _ := by ring
        rw [he,sub_self]
  have hq : IsUnit (1-Q) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [Q,hB]
  have he : D-Z*A*B=0 := by
    obtain ⟨u,hu⟩ := hq
    rw [← hu] at hh
    calc
      D-Z*A*B = (D-Z*A*B) * ((u : PowerSeries (Polynomial ℚ)) * ↑u⁻¹) := by simp
      _ = _ := by rw [← mul_assoc,hh,zero_mul]
  have hD : A-B = Z*A*B := sub_eq_zero.mp he
  have hU : B = X*(1+A)^2 := by
    apply sub_eq_zero.mp
    calc
      B - X*(1+A)^2 = (A - X*(1+A)^2) - (A-B) := by ring
      _ = 0 := by
        have he : A-X*(1+A)^2 = Z*A*B := by
          calc
            _ = (X*(1+A)^2+Z*A*B)-X*(1+A)^2 := congrArg (· - X*(1+A)^2) h₁
            _ = _ := by ring
        rw [he,hD,sub_self]
  show A = X*(1+A)^2*(1+Z*A)
  calc
    A = X*(1+A)^2+Z*A*B := h₁
    _ = _ := by rw [hU]; ring

end A319120.Defant

namespace A319120

private def Move.precede : Move → ℕ → Option ℕ
  | .up, h => if h = 0 then none else some (h - 1)
  | .flat, h => some h
  | .highFlat, h | .markFF, h => if h = 0 then none else some h
  | .down, h | .markFD, h => some (h + 1)
  | .markDF, h => if h = 0 then none else some (h + 1)
  | .markDD, h => some (h + 2)

private theorem advance_eq (m : Move) (h j : ℕ) :
    m.advance h = some j ↔ m.precede j = some h := by
  cases m <;> simp only [Move.advance, Move.precede] <;>
    (try split_ifs) <;> simp_all <;> omega

private def allMoves : Finset Move :=
  {.up, .flat, .highFlat, .down, .markFF, .markFD, .markDF, .markDD}

private theorem mem_allMoves (m : Move) : m ∈ allMoves := by
  cases m <;> decide

private def snocEmbedding : List Move × Move ↪ List Move where
  toFun p := p.1 ++ [p.2]
  inj' := by
    rintro ⟨u, a⟩ ⟨v, b⟩ h
    have hr : a :: u.reverse = b :: v.reverse := by
      simpa [List.reverse_append] using congrArg List.reverse h
    obtain ⟨hab, huv⟩ := List.cons.inj hr
    have huv' : u = v := by simpa using congrArg List.reverse huv
    exact Prod.ext huv' hab

private def words : ℕ → Finset (List Move)
  | 0 => {[]}
  | n + 1 => (words n ×ˢ allMoves).map snocEmbedding

private theorem mem_words (n : ℕ) (w : List Move) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
      constructor
      · intro hw
        obtain ⟨⟨u, m⟩, hmem, rfl⟩ := Finset.mem_map.mp hw
        have hu := (Finset.mem_product.mp hmem).1
        change (u ++ [m]).length = n + 1
        simp [(ih u).mp hu]
      · intro hw
        rcases List.eq_nil_or_concat' w with rfl | ⟨u, m, rfl⟩
        · simp at hw
        · refine Finset.mem_map.mpr ⟨⟨u, m⟩, Finset.mem_product.mpr ⟨?_, mem_allMoves m⟩, rfl⟩
          exact (ih u).mpr (by simpa using hw)

private def markCount (w : List Move) : ℕ := (w.filter Move.isMark).length

private abbrev R := Polynomial ℚ

private noncomputable def monomial (h : ℕ) (w : List Move) : R :=
  if run 0 w = some h then Polynomial.X ^ markCount w else 0

private noncomputable def stepWeight (m : Move) : R := if m.isMark then Polynomial.X else 1

private lemma weight_snoc (h : ℕ) (w : List Move) (m : Move) :
    monomial h (w ++ [m]) =
      match m.precede h with
      | none => 0
      | some j => stepWeight m * monomial j w := by
  have hlen : markCount (w ++ [m]) = markCount w + (if m.isMark then 1 else 0) := by
    cases hm : m.isMark <;> simp [markCount, List.filter_append, hm]
  have hpow : (Polynomial.X : R) ^ markCount (w ++ [m]) =
      stepWeight m * (Polynomial.X : R) ^ markCount w := by
    rw [hlen, pow_add]
    cases hm : m.isMark <;> simp [stepWeight, hm, mul_comm]
  have hrun : run 0 (w ++ [m]) = (run 0 w).bind m.advance := by
    rw [run_append]
    cases he : run 0 w with
    | none => rfl
    | some j =>
        simp only [Option.bind_some, run]
        cases m.advance j <;> rfl
  cases hr : run 0 w with
  | none =>
      cases hp : m.precede h <;> simp [monomial, hrun, hr]
  | some j =>
      cases hp : m.precede h with
      | none =>
          have hne : m.advance j ≠ some h := by
            intro he
            simpa [hp] using (advance_eq m j h).mp he
          simp [monomial, hrun, hr, hne]
      | some q =>
          by_cases hq : j = q
          · subst q
            have he := (advance_eq m j h).mpr hp
            simp [monomial, hrun, hr, he, hpow]
          · have hne : m.advance j ≠ some h := by
              intro he
              exact hq ((Option.some.inj (hp.symm.trans ((advance_eq m j h).mp he))).symm)
            simp [monomial, hrun, hr, hne, hq]

private noncomputable def count (n h : ℕ) : R := ∑ w ∈ words n, monomial h w

private theorem count_zero (h : ℕ) : count 0 h = if h = 0 then 1 else 0 := by
  simp [count, words, monomial, run, markCount, eq_comm]

private theorem count_succ (n h : ℕ) :
    count (n + 1) h =
      ∑ m ∈ allMoves, match m.precede h with
        | none => 0
        | some j => stepWeight m * count n j := by
  unfold count
  rw [words, Finset.sum_map, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  change (∑ w ∈ words n, monomial h (w ++ [m])) = _
  simp only [weight_snoc]
  cases m.precede h <;> simp [Finset.mul_sum]

private theorem count_succ_ground (n : ℕ) :
    count (n+1) 0 = count n 0 + (1 + Polynomial.X) * count n 1 +
      Polynomial.X * count n 2 := by
  rw [count_succ]
  simp [allMoves, Finset.sum_insert, Move.precede, stepWeight, Move.isMark]
  ring

private theorem count_succ_positive (n h : ℕ) :
    count (n+1) (h+1) =
      count n h + (2 + Polynomial.X) * count n (h+1) +
      (1 + 2 * Polynomial.X) * count n (h+2) + Polynomial.X * count n (h+3) := by
  rw [count_succ]
  simp [allMoves, Finset.sum_insert, Move.precede, stepWeight, Move.isMark]
  ring

private def slice (N k : ℕ) : Finset (List Move) :=
  (words N).filter fun w => markCount w = k ∧ run 0 w = some 0

private theorem card_path (N k : ℕ) : Nat.card (MarkedPath N k) = (slice N k).card := by
  trans Nat.card ↥(slice N k)
  · apply Nat.card_congr
    refine
      { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨(mem_words N w.1).mpr w.2.1, w.2.2⟩⟩
        invFun := fun w => ⟨w.1, ?_⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    obtain ⟨hword, hmark, hrun⟩ := Finset.mem_filter.mp w.2
    exact ⟨(mem_words N w.1).mp hword, hmark, hrun⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem count_coeff (N k : ℕ) :
    (count N 0).coeff k = (Nat.card (MarkedPath N k) : ℚ) := by
  rw [card_path, count, Polynomial.finsetSum_coeff, slice, Finset.card_filter]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hrun : run 0 w = some 0
  · by_cases hmark : markCount w = k
    · simp [monomial, Polynomial.coeff_X_pow, hrun, hmark]
    · simp [monomial, Polynomial.coeff_X_pow, hrun, hmark, Ne.symm hmark]
  · simp [monomial, hrun]

open PowerSeries

set_option maxHeartbeats 600000 in
private theorem count_eq (A : PowerSeries R)
    (hA : A = X * (1 + A)^2 * (1 + C Polynomial.X * A)) :
    ∀ n h : ℕ, count n h = coeff n ((1 + A) * A^h) := by
  let H (h : ℕ) := (1 + A) * A^h
  have hAc : A.constantCoeff = 0 := by
    simpa using congrArg PowerSeries.constantCoeff hA
  have hH0 : H 0 = 1 + X * (H 0 + C (1 + Polynomial.X) * H 1 +
      C Polynomial.X * H 2) := by
    calc
      H 0 = 1 + A := by simp only [H, pow_zero, mul_one]
      _ = 1 + X * ((1 + A)^2 * (1 + C Polynomial.X * A)) := by
        simpa only [mul_assoc] using congrArg (fun B : PowerSeries R => 1 + B) hA
      _ = _ := by
        simp only [H, pow_zero, mul_one, pow_one, map_add, map_one]
        ring
  have hHpos (h : ℕ) :
      H (h+1) = X * (H h + C (2 + Polynomial.X) * H (h+1) +
        C (1 + 2 * Polynomial.X) * H (h+2) + C Polynomial.X * H (h+3)) := by
    calc
      H (h+1) = H h * A := by simp [H, pow_succ, mul_assoc]
      _ = H h * (X * (1 + A)^2 * (1 + C Polynomial.X * A)) := congrArg (H h * ·) hA
      _ = _ := by simp [H, pow_succ, map_add, map_mul, map_ofNat]; ring
  change ∀ n h : ℕ, count n h = coeff n (H h)
  intro n
  induction n with
  | zero =>
      intro h
      cases h <;> simp [count_zero, H, coeff_zero_eq_constantCoeff_apply, hAc]
  | succ n ih =>
      intro h
      cases h with
      | zero =>
          rw [count_succ_ground, hH0, LinearMap.map_add, coeff_succ_X_mul]
          simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, LinearMap.map_add, coeff_C_mul]
          rw [← ih 0, ← ih 1, ← ih 2]
      | succ h =>
          rw [count_succ_positive, hHpos, coeff_succ_X_mul]
          simp only [LinearMap.map_add, coeff_C_mul]
          rw [← ih h, ← ih (h+1), ← ih (h+2), ← ih (h+3)]

theorem markedPath_coeff (A : PowerSeries (Polynomial ℚ))
    (hA : A = X * (1 + A)^2 * (1 + C Polynomial.X * A))
    (N k : ℕ) (hN : 0 < N) :
    (coeff N A).coeff k = (Nat.card (MarkedPath N k) : ℚ) := by
  rw [← count_coeff, count_eq A hA]
  simp [coeff_one, hN.ne']

end A319120

namespace A319120

open PowerSeries
open OMA.S_oeis_a319120

theorem both_from_coefficients
    (A : PowerSeries (Polynomial ℚ))
    (hA : A = X*(1+A)^2*(1+C Polynomial.X*A))
    (treeCoeff : ∀ N k : ℕ, (coeff N A).coeff k =
      (Nat.card {t : Defant.Tree Bool // t.Valid ∧ 0<t.size ∧ t.effective=N ∧ t.markCount=k} : ℚ))
    (pathCoeff : ∀ N k : ℕ, 0<N → (coeff N A).coeff k = (Nat.card (MarkedPath N k) : ℚ))
    (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ (n-1)/2) :
    (defantCount n k : ℚ) = T n k ∧ (callanCount n k : ℚ) = T n k := by
  have hkn : k ≤ n := by omega
  have hN : 0 < n-k := by omega
  have hbound : k ≤ n-k-1 := by omega
  have hcf : (coeff (n-k) A).coeff k = T n k := by
    rw [A319120Coeff.weightedTreeCoeff A hA (n-k) k hN hbound]
    exact A319120Coeff.weightedTreeClosedForm n k hn hk
  constructor
  · rw [Defant.defantCount_eq_markedCard n k hn hkn, ← treeCoeff, hcf]
  · have hp : Nat.card (MarkedDeficiency n k) = Nat.card (MarkedPath (n-k) k) :=
      CallanPath.marked321_card n k hkn
    rw [callanCount_eq_markedDeficiency, hp, ← pathCoeff (n-k) k hN, hcf]

end A319120

theorem OMA.solution : type_of% @OMA.S_oeis_a319120.main := by
  have hA := A319120.Defant.markedTree_cubic A319120.Defant.markedTreeSeries_rec
    A319120.Defant.firstFreeTreeSeries_rec A319120.Defant.constantCoeff_firstFreeTreeSeries
  exact A319120.both_from_coefficients A319120.Defant.markedTreeSeries hA
    A319120.Defant.coeff_markedTrees (A319120.markedPath_coeff A319120.Defant.markedTreeSeries hA)
