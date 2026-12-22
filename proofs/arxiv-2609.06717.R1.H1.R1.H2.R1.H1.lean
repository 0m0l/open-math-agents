import OMAReductions.R_arxiv_2609_06717_R1_H1_R1_H2_R1

/-!
# The first two residual diagonals for 1324-avoidance

We prove the comparison at defects one and two in Meng (arXiv:2609.06717v2).
Both proofs use the two half-counts from the solution of the sibling step.
The preliminary counting lemmas through `card_filter_rev_pair` are adapted
from proofs/arxiv-2609.06717.R1.H1.R1.H1.lean, which cannot be imported
as a reduction. We sharpen the crossed-gap argument in `caseB` to exclude
inverted endpoints at both defects.

At defect one, exactly one of the northwestern and southeastern regions is nonempty.
In the northwestern orientation the inversion set consists of two rectangles
with dimensions p by a and r by s. Their sets of incident positions meet at
one point. This is the inversion description of an increasing inflation of
24153. The other orientation gives its inverse, an inflation of 31524.

For the image, shorten each of the four sides by one. Place the two resulting
skew sums at opposite ends with three fixed points between them. Insert the
new maximum in second position. This restores all missing inversions, and the
extreme positions and values recover all four dimensions. Invert this image
for the opposite orientation. The two ranges are disjoint, and the reduction
already proves that the almost decomposable map misses both.

At defect two, the slack in the two half-counts and the product of the
corner sizes add up to one. We encode each side by a few integers and
show the code determines every inversion. Counting codes gives a linear
upper bound. For the lower bound we construct two independent hooks,
insert the maximum in position one or two, and include the inverses of
these permutations. This argument works at short lengths as well.
-/

namespace OMA.Meng

open OMA.S_arxiv_2609_06717 OMA.R_arxiv_2609_06717_R1_H1_R1

/-! ### Counting tools -/

/-- Distinct position gaps get distinct crossing inversions. Take a crossing inversion of
least length for each gap. -/
theorem gap_injection {n : ℕ} (w : Equiv.Perm (Fin n)) (lo hi : ℕ) (G : Finset ℕ)
    (hG : ∀ m ∈ G, ∃ i j : Fin n, lo ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ hi ∧ w j < w i) :
    G.card ≤ (Finset.univ.filter fun ij : Fin n × Fin n =>
      lo ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).card := by
  classical
  have hmin : ∀ m ∈ G, ∃ ij : Fin n × Fin n,
      (lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1) ∧
      ∀ ij' : Fin n × Fin n,
        (lo ≤ ij'.1.val ∧ ij'.1.val < m ∧ m ≤ ij'.2.val ∧ ij'.2.val ≤ hi ∧ w ij'.2 < w ij'.1) →
        ij.2.val - ij.1.val ≤ ij'.2.val - ij'.1.val := by
    intro m hm
    obtain ⟨i, j, h⟩ := hG m hm
    have hne : (Finset.univ.filter fun ij : Fin n × Fin n =>
        lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).Nonempty :=
      ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    obtain ⟨ij, hij, hle⟩ := Finset.exists_min_image _
      (fun ij : Fin n × Fin n => ij.2.val - ij.1.val) hne
    exact ⟨ij, (Finset.mem_filter.1 hij).2,
      fun ij' h' => hle ij' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩
  rcases G.eq_empty_or_nonempty with hG0 | ⟨m0, hm0⟩
  · rw [hG0]
    simp
  obtain ⟨i0, j0, _⟩ := hG m0 hm0
  have hnonempty : Nonempty (Fin n × Fin n) := ⟨(i0, j0)⟩
  choose! f hf using hmin
  have hlt : ∀ m ∈ G, ∀ m' ∈ G, m < m' → f m ≠ f m' := by
    intro m hm m' hm' hmm heq
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hmin1⟩ := hf m hm
    obtain ⟨⟨h1', h2', h3', h4', h5'⟩, hmin2⟩ := hf m' hm'
    rw [← heq] at h1' h2' h3' h4' h5' hmin2
    have hjn := (f m).2.isLt
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x.val = m := ⟨⟨m, by omega⟩, rfl⟩
    by_cases hxi : w x < w (f m).1
    · have h6 := hmin1 ((f m).1, x) ⟨h1, h2, (show m ≤ x.val by omega),
        (show x.val ≤ hi by omega), hxi⟩
      simp only at h6
      omega
    · have hne : w (f m).1 ≠ w x := by
        intro h
        have h7 := congrArg Fin.val (w.injective h)
        omega
      have hgt : w (f m).1 < w x := lt_of_le_of_ne (not_lt.1 hxi) hne
      have h6 := hmin2 (x, (f m).2) ⟨(show lo ≤ x.val by omega), (show x.val < m' by omega),
        h3', h4', lt_trans h5 hgt⟩
      simp only at h6
      omega
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro m hm
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := hf m (Finset.mem_coe.1 hm)
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h1, Fin.lt_def.2 (by omega), h4, h5⟩)
  · intro m hm m' hm' heq
    rcases Nat.lt_trichotomy m m' with h | h | h
    · exact absurd heq (hlt m (Finset.mem_coe.1 hm) m' (Finset.mem_coe.1 hm') h)
    · exact h
    · exact absurd heq.symm (hlt m' (Finset.mem_coe.1 hm') m (Finset.mem_coe.1 hm) h)

/-- The number of positions whose value lies in a given set of values. -/
theorem card_preimage {n : ℕ} (w : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    (Finset.univ.filter fun j : Fin n => w j ∈ V).card = V.card := by
  classical
  have h1 : (Finset.univ.filter fun j : Fin n => w j ∈ V) = V.image w.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨w j, h, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
  rw [h1, Finset.card_image_of_injective _ w.symm.injective]

/-! ### The case where the first value is larger than the last value

No pattern condition is needed here. We strengthen the bound from the
sibling step by counting an additional entry at the first uncrossed
gap. Compare Linusson and Verkama, Lemma 2.18. -/

theorem caseB {n : ℕ} (w : Equiv.Perm (Fin n)) (F L : Fin n) (hF : F.val = 0)
    (hL : L.val + 1 = n) (hab : w L < w F) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
      (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
      w i < w j)) :
    2 * n ≤ inversions w + 4 := by
  classical
  by_cases hn : n ≤ 2
  · omega
  -- every uncrossed middle gap forces the later middle entries above the last value
  have hu1 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ j : Fin n, m ≤ j.val → j.val + 1 < n → w L < w j := by
    intro m hm2 hmn hnc j hj hjn
    have h1 : ∃ i j : Fin n, 0 < i.val ∧ i.val < m ∧ m ≤ j.val ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd1
      refine ⟨m, by omega, by omega, fun i j hi him hj => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, hi, him, hj, hlt⟩
    obtain ⟨i0, j1, hi0, hi0m, hj1, hnlt⟩ := h1
    have hne : w j1 ≠ w i0 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j1 < w i0 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hj1L : j1 = L := by
      by_contra hne'
      apply hnc
      have h2 : j1.val ≠ L.val := fun h => hne' (Fin.ext h)
      have h3 := j1.isLt
      exact ⟨i0, j1, by omega, hi0m, hj1, by omega, hlt⟩
    rw [hj1L] at hlt
    have h2 : ¬ (w j < w i0) := fun h => hnc ⟨i0, j, by omega, hi0m, hj, by omega, h⟩
    have hne2 : w i0 ≠ w j := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans hlt (lt_of_le_of_ne (not_lt.1 h2) hne2)
  -- and the earlier middle entries below the first value
  have hu2 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ i : Fin n, 0 < i.val → i.val < m → w i < w F := by
    intro m hm2 hmn hnc i hi him
    have h1 : ∃ i j : Fin n, i.val < m ∧ m ≤ j.val ∧ j.val + 1 < n ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd3
      refine ⟨m, by omega, by omega, fun i j him hj hjn => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, him, hj, hjn, hlt⟩
    obtain ⟨i1, j0, hi1m, hj0, hj0n, hnlt⟩ := h1
    have hne : w j0 ≠ w i1 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j0 < w i1 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hi1F : i1 = F := by
      by_contra hne'
      apply hnc
      have h2 : i1.val ≠ F.val := fun h => hne' (Fin.ext h)
      exact ⟨i1, j0, by omega, hi1m, hj0, by omega, hlt⟩
    rw [hi1F] at hlt
    have h2 : ¬ (w j0 < w i) := fun h => hnc ⟨i, j0, by omega, him, hj0, by omega, h⟩
    have hne2 : w i ≠ w j0 := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans (lt_of_le_of_ne (not_lt.1 h2) hne2) hlt
  -- crossed and uncrossed middle gaps
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  have hGU : G.card + U.card = n - 3 := by
    rw [hG, hU, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hmid := gap_injection w 1 (n - 2) G (fun m hm => by
    rw [hG] at hm
    exact (Finset.mem_filter.1 hm).2)
  have hUmem : ∀ m ∈ U, 2 ≤ m ∧ m ≤ n - 2 ∧
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i := by
    intro m hm
    rw [hU, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  -- middle entries below the first value, and above the last value
  obtain ⟨AF, hAF⟩ : ∃ AF : Finset (Fin n), AF = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w x < w F) := ⟨_, rfl⟩
  obtain ⟨AL, hAL⟩ : ∃ AL : Finset (Fin n), AL = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w L < w x) := ⟨_, rfl⟩
  have hmemF : ∀ x : Fin n, x ∈ AF ↔ 0 < x.val ∧ x.val + 1 < n ∧ w x < w F := by
    intro x
    rw [hAF, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hmemL : ∀ x : Fin n, x ∈ AL ↔ 0 < x.val ∧ x.val + 1 < n ∧ w L < w x := by
    intro x
    rw [hAL, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hunion : n - 2 ≤ (AF ∪ AL).card := by
    have hsub : Finset.Ioo F L ⊆ AF ∪ AL := by
      intro x hx
      rw [Finset.mem_Ioo, Fin.lt_def, Fin.lt_def] at hx
      rw [Finset.mem_union, hmemF, hmemL]
      by_cases h : w x < w F
      · exact Or.inl ⟨by omega, by omega, h⟩
      · have hne : w F ≠ w x := by
          intro h'
          have h2 := congrArg Fin.val (w.injective h')
          omega
        exact Or.inr ⟨by omega, by omega, lt_trans hab (lt_of_le_of_ne (not_lt.1 h) hne)⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioo] at hcard
    omega
  have hinter : U.card ≤ (AF ∩ AL).card := by
    by_cases hne : U.Nonempty
    · -- In addition to positions at the gaps, there is an entry before the
      -- first uncrossed gap lying strictly between the last and first values.
      obtain ⟨hl, hh, hg⟩ := hUmem _ (Finset.min'_mem U hne)
      obtain ⟨i, hi, him, hLi⟩ : ∃ i : Fin n, 0 < i.val ∧ i.val < U.min' hne ∧ w L < w i := by
        by_contra ht
        apply nd1
        refine ⟨U.min' hne, hl, by omega, ?_⟩
        intro i j hi him hj
        have hneij : i ≠ j := by omega
        apply lt_of_le_of_ne _ (w.injective.ne hneij)
        by_contra! hji
        by_cases e : j = L
        · subst j
          exact ht ⟨i, hi, him, hji⟩
        · exact hg ⟨i, j, hi, him, hj, by omega, hji⟩
      have hiF := hu2 _ hl hh hg i hi him
      have hmem : i ∈ AF ∩ AL := by
        rw [Finset.mem_inter, hmemF, hmemL]
        exact ⟨⟨hi, by omega, hiF⟩, hi, by omega, hLi⟩
      have hle : (U.erase (U.max' hne)).card ≤ ((AF ∩ AL).erase i).card := by
        refine Finset.card_le_card_of_injOn
          (fun m => if h : m < n then (⟨m, h⟩ : Fin n) else F) ?_ ?_
        · intro m hm
          have hm' := Finset.mem_coe.1 hm
          have hlt := Finset.lt_max'_of_mem_erase_max' U hne hm'
          obtain ⟨a1, a2, a3⟩ := hUmem m (Finset.mem_of_mem_erase hm')
          obtain ⟨b1, b2, b3⟩ := hUmem _ (Finset.max'_mem U hne)
          have hmn : m < n := by omega
          simp only [dif_pos hmn]
          have hmin := Finset.min'_le U m (Finset.mem_of_mem_erase hm')
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_inter, hmemF, hmemL]
          refine ⟨by rw [Ne, Fin.ext_iff]; simp only []; omega, ?_⟩
          refine ⟨⟨by simp only []; omega, by simp only []; omega, ?_⟩,
            ⟨by simp only []; omega, by simp only []; omega, ?_⟩⟩
          · exact hu2 _ b1 b2 b3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
          · exact hu1 m a1 a2 a3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
        · intro m hm m' hm' heq
          have a := hUmem m (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm))
          have a' := hUmem m' (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm'))
          have hmn : m < n := by omega
          have hmn' : m' < n := by omega
          simp only [dif_pos hmn, dif_pos hmn'] at heq
          exact congrArg Fin.val heq
      rw [Finset.card_erase_of_mem (Finset.max'_mem U hne), Finset.card_erase_of_mem hmem] at hle
      have := Finset.card_pos.2 (show (AF ∩ AL).Nonempty from ⟨i, hmem⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  have hsum := Finset.card_union_add_card_inter AF AL
  -- the inversions found
  have hcount : (Finset.univ.filter fun ij : Fin n × Fin n =>
      1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1).card +
      AF.card + AL.card + 1 ≤ inversions w := by
    unfold inversions
    have hd1 : Disjoint (Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1)
        (AF.image fun x => (F, x)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_filter] at h1
      rw [Finset.mem_image] at h2
      obtain ⟨x, _, rfl⟩ := h2
      have h3 := h1.2.1
      simp only at h3
      omega
    have hd2 : Disjoint ((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) (AL.image fun x => (x, L)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      rw [hmemL] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at h1
      rcases h1 with h1 | ⟨y, _, hy⟩
      · have h3 := h1.2.2.2.1
        simp only at h3
        omega
      · have h3 := congrArg Fin.val (congrArg Prod.fst hy)
        simp only at h3
        omega
    have hd3 : Disjoint (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L)))
        ({(F, L)} : Finset (Fin n × Fin n)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_singleton] at h2
      subst h2
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_image] at h1
      rcases h1 with (h1 | ⟨y, hy, hy'⟩) | ⟨y, hy, hy'⟩
      · have h3 := h1.2.1
        simp only at h3
        omega
      · rw [hmemF] at hy
        have h3 := congrArg Fin.val (congrArg Prod.snd hy')
        simp only at h3
        omega
      · rw [hmemL] at hy
        have h3 := congrArg Fin.val (congrArg Prod.fst hy')
        simp only at h3
        omega
    have hsub : (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L))) ∪
        ({(F, L)} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 := by
      intro ij h1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, Finset.mem_image, Finset.mem_singleton] at h1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases h1 with ((h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | rfl
      · exact ⟨h1.2.2.1, h1.2.2.2.2⟩
      · rw [hmemF] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · rw [hmemL] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · exact ⟨Fin.lt_def.2 (by simp only []; omega), hab⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      Finset.card_singleton] at hcard
    exact hcard
  omega

/-! ### Structure of an avoider whose first value is below its last value and whose minimum is
left of its maximum

`F`, `L` are the first and the last position, `Mn`, `Mx` the positions of the minimum and of the
maximum. -/

/-- An entry between the minimum and the maximum whose value is below the first value lies below
the second entry. Otherwise the permutation without its first entry is decomposable. -/
theorem second_above {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx x : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hab : w F < w L) (hpx : Mn < x) (hxq : x < Mx) (hxa : w x < w F) :
    2 ≤ Mn.val ∧ ∀ F' : Fin n, F'.val = 1 → w x < w F' := by
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  -- everything to the right of `x` is above `x`
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd (lt_trans hlt hxa) (not_lt.2 hab.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, lt_trans hxa hab⟩
  by_contra hcon
  apply nd1
  have hMn0 : 0 < Mn.val := by
    by_contra h0
    have h2 : Mn = F := Fin.ext (by omega)
    rw [← h2, Fin.lt_def, hMn] at hxa
    omega
  refine ⟨x.val, by omega, x.isLt, fun i j hi hix hj => ?_⟩
  have hleft : w i < w x := by
    apply hwlt i x (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hav ⟨Mn, i, x, Mx, Fin.lt_def.2 hip, Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax i (hne _ _ (by omega))⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        have h2 : 2 ≤ Mn.val := by omega
        have h3 : ∃ F' : Fin n, F'.val = 1 ∧ ¬ (w x < w F') := by
          by_contra h4
          apply hcon
          refine ⟨h2, fun F' hF' => ?_⟩
          by_contra h5
          exact h4 ⟨F', hF', h5⟩
        obtain ⟨F', hF', hF'x⟩ := h3
        have h4 : w F' < w x := hwlt F' x (hne _ _ (by omega)) hF'x
        by_cases hiF' : i = F'
        · rw [hiF'] at hlt
          exact absurd h4 (not_lt.2 hlt.le)
        · have h5 : i.val ≠ F'.val := fun h => hiF' (Fin.ext h)
          exact hav ⟨F', i, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
            h4, hlt, hmax i (hne _ _ (by omega))⟩
  by_cases hjx : j = x
  · rw [hjx]
    exact hleft
  · have h1 : j.val ≠ x.val := fun h => hjx (Fin.ext h)
    exact lt_trans hleft (hright j (by omega))

/-- An entry between the minimum and the maximum has a value below the first value or above the
last value. Otherwise the permutation has a cut at this entry. -/
theorem between_not_mid {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (F L Mn Mx x : Fin n)
      (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpx : Mn < x) (hxq : x < Mx) : w x < w F ∨ w L < w x := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  have hFx : w F < w x := hwlt F x (hne _ _ (by omega)) (fun h => hcon (Or.inl h))
  have hxL : w x < w L := hwlt x L (hne _ _ (by omega)) (fun h => hcon (Or.inr h))
  have hleft : ∀ u : Fin n, u.val < x.val → w u < w x := by
    intro u hu
    apply hwlt u x (hne _ _ (by omega))
    intro hlt
    by_cases hup : Mn.val < u.val
    · exact hav ⟨Mn, u, x, Mx, Fin.lt_def.2 hup, Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax u (hne _ _ (by omega))⟩
    · by_cases hu' : u = Mn
      · rw [hu'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases huF : u = F
        · rw [huF] at hlt
          exact absurd hFx (not_lt.2 hlt.le)
        · have h1 : u.val ≠ F.val := fun h => huF (Fin.ext h)
          exact hav ⟨F, u, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
            hFx, hlt, hmax u (hne _ _ (by omega))⟩
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd hxL (not_lt.2 hlt.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, hxL⟩
  have hbelow : ∀ u ∈ Finset.Iio x, ∀ y, y ∉ Finset.Iio x → w u < w y := by
    intro u hu y hy
    rw [Finset.mem_Iio, Fin.lt_def] at hu hy
    by_cases hyx : y = x
    · rw [hyx]
      exact hleft u hu
    · have h1 : y.val ≠ x.val := fun h => hyx (Fin.ext h)
      exact lt_trans (hleft u hu) (hright y (by omega))
  have hsm := block_small w _ hbelow
  have hlg := block_large w _ hsm
  rw [Fin.card_Iio] at hsm hlg
  apply hind
  refine ⟨x.val, by omega, x.isLt, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · exact hsm i (by rw [Finset.mem_Iio, Fin.lt_def]; exact hi)
  · by_contra h
    have h1 := hlg i (by rw [Finset.mem_Iio, Fin.lt_def]; exact h)
    omega

/-- An inversion that the counting below needs in one special configuration. Otherwise the
permutation without its first entry is decomposable. -/
theorem extra_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpq : Mn < Mx) (hp : 0 < Mn.val) :
    (∃ u : Fin n, 0 < u.val ∧ u < Mn ∧ w L < w u) ∨
    (∃ i j : Fin n, 0 < i.val ∧ i < Mn ∧ Mx < j ∧ w j < w F ∧ w j < w i) := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  -- the first position after the minimum whose value is at least the last value
  have hex : ∃ m : ℕ, ∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨L.val, L, rfl, by omega, le_refl _⟩
  obtain ⟨m, ⟨xm, hxm, hpxm, hLxm⟩, hmmin⟩ : ∃ m : ℕ,
      (∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x) ∧
      ∀ k : ℕ, k < m → ¬ ∃ x : Fin n, x.val = k ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  -- every entry before position `m`, except the first, is below the last value
  have hlow : ∀ i : Fin n, 0 < i.val → i.val < m → w i < w L := by
    intro i hi him
    have hxmn := xm.isLt
    apply hwlt i L (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hmmin i.val him ⟨i, rfl, hip, hlt.le⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos L (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        exact hcon (Or.inl ⟨i, hi, Fin.lt_def.2 (by omega), hlt⟩)
  apply nd1
  refine ⟨m, by omega, by rw [← hxm]; exact xm.isLt, fun i j hi him hj => ?_⟩
  have hiL := hlow i hi him
  by_cases hjL : j = L
  · rw [hjL]
    exact hiL
  have hjL' : j.val ≠ L.val := fun h => hjL (Fin.ext h)
  have hjn := j.isLt
  by_cases hLj : w L < w j
  · exact lt_trans hiL hLj
  have hjlt : w j < w L := hwlt j L hjL hLj
  -- `j` is to the right of the maximum
  have hjq : Mx.val < j.val := by
    by_contra h
    by_cases hjq' : j = Mx
    · rw [hjq'] at hjlt
      exact absurd (hmax L (Ne.symm (hjq' ▸ hjL))) (not_lt.2 hjlt.le)
    · have h1 : j.val ≠ Mx.val := fun h' => hjq' (Fin.ext h')
      by_cases hjm : j = xm
      · rw [hjm] at hjlt
        exact absurd hjlt (not_lt.2 hLxm)
      · have h2 : j.val ≠ xm.val := fun h' => hjm (Fin.ext h')
        exact hav ⟨Mn, xm, j, Mx, Fin.lt_def.2 hpxm, Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hpos j (hne _ _ (by omega)),
          lt_of_lt_of_le hjlt hLxm, hmax xm (hne _ _ (by omega))⟩
  apply hwlt i j (hne _ _ (by omega))
  intro hlt
  by_cases hip : Mn.val < i.val
  · exact hav ⟨Mn, i, j, L, Fin.lt_def.2 hip, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
      hpos j (hne _ _ (by omega)), hlt, hiL⟩
  · by_cases hip' : i = Mn
    · rw [hip'] at hlt
      exact absurd (hpos j (hne _ _ (by omega))) (not_lt.2 hlt.le)
    · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
      by_cases hjF : w j < w F
      · exact hcon (Or.inr ⟨i, j, hi, Fin.lt_def.2 (by omega), Fin.lt_def.2 hjq, hjF, hlt⟩)
      · have hFj : w F < w j := hwlt F j (hne _ _ (by omega)) hjF
        exact hav ⟨F, i, j, L, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hFj, hlt, hiL⟩

/-! ### Half of the count

The inversions whose left entry is left of the minimum and whose right entry is below the first
value. Four disjoint families: the first entry with every smaller entry; the entries before the
minimum with the minimum; the second entry with the low entries between minimum and maximum; the
entries left of the minimum with value between first and last value, each with the entry of
value `1`. -/

theorem half_count {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
      (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
      i < j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n) (hab : w F < w L) (hpq : Mn < Mx) :
    (w F).val + (Mn.val - 1) +
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card +
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card ≤
    (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
      ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2)).card := by
  classical
  have hn : 2 ≤ n := by
    have h1 := Mx.isLt
    rw [Fin.lt_def] at hpq
    omega
  obtain ⟨F', hF'⟩ : ∃ F' : Fin n, F'.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Fin n, (w N').val = 1 :=
    ⟨w.symm ⟨1, by omega⟩, by rw [Equiv.apply_symm_apply]⟩
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hwne : ∀ i j : Fin n, i ≠ j → (w i).val ≠ (w j).val :=
    fun i j h h' => h (w.injective (Fin.ext h'))
  have hsF : w.symm F = Mn := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [hMn, hF])
  have hsL : w.symm L = Mx := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by omega)
  -- the low entries between minimum and maximum
  have hBL : ∀ x : Fin n, Mn < x → x < Mx → w x < w F → 2 ≤ Mn.val ∧ w x < w F' := by
    intro x h1 h2 h3
    have h4 := second_above w hav nd1 F L Mn Mx x hF hL hMn hMx hab h1 h2 h3
    exact ⟨h4.1, h4.2 F' hF'⟩
  -- the middle-valued entries left of the minimum: the same statement for the inverse
  have hAM : ∀ y : Fin n, y < Mn → w F < w y → w y < w L → 2 ≤ (w F).val ∧ y < N' := by
    intro y h1 h2 h3
    have h4 := second_above w.symm ((avoids_symm w).2 hav) (fun h => nd2 ((d2_iff w).2 h))
      F L (w F) (w L) (w y) hF hL (by rw [Equiv.symm_apply_apply]; exact hF)
      (by rw [Equiv.symm_apply_apply]; exact hL) (by rw [hsF, hsL]; exact hpq) h2 h3
      (by rw [Equiv.symm_apply_apply, hsF]; exact h1)
    have h5 := h4.2 (w N') hN'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h5
    exact ⟨h4.1, h5⟩
  -- the special configuration and its extra inversion
  obtain ⟨coll, hcoll⟩ : ∃ coll : Prop, coll ↔
      ((F' < Mn ∧ w F < w F' ∧ w F' < w L) ∧ (Mn < N' ∧ N' < Mx)) := ⟨_, Iff.rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n × Fin n, coll →
      (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
        ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
        (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
    by_cases hc : coll
    · obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := hcoll.1 hc
      have ha2 := (hAM F' c1 c2 c3).1
      have hp0 : 0 < Mn.val := by
        rw [Fin.lt_def] at c1
        omega
      have key : ∀ u : Fin n, 0 < u.val → u < Mn → w L < w u →
          ∃ e : Fin n × Fin n, coll →
          (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
            ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
            (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
        intro u hu0 hup hLu
        refine ⟨(u, N'), fun _ => ⟨lt_trans hup c4, ?_, hu0, hup, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Fin.lt_def] at hLu hab ⊢
          simp only []
          omega
        · rw [Fin.lt_def]
          simp only []
          omega
        · exact fun h => absurd h.2 (not_lt.2 c5.le)
        · apply hne
          rw [Fin.lt_def] at c4
          simp only []
          omega
        · intro h
          simp only [] at h
          rw [h] at hLu
          exact absurd hLu (not_lt.2 c3.le)
        · intro _ h
          exact absurd hLu (not_lt.2 h.2.le)
      rcases extra_inversion w hav nd1 F L Mn Mx hF hL hMn hMx hpq hp0 with
        ⟨u, hu0, hup, hLu⟩ | ⟨i, j, hi0, hip, hqj, hjF, hji⟩
      · exact key u hu0 hup hLu
      · by_cases hLi : w L < w i
        · exact key i hi0 hip hLi
        · refine ⟨(i, j), fun _ => ⟨lt_trans hip (lt_trans hpq hqj), hji, hi0, hip, hjF,
            fun h => hLi h.1, ?_, ?_, ?_⟩⟩
          · apply hne
            rw [Fin.lt_def] at hpq hqj
            simp only []
            omega
          · intro _ h
            exact absurd h.2 (not_lt.2 hqj.le)
          · intro h
            simp only [] at h
            rw [h] at hqj
            exact absurd hqj (not_lt.2 c5.le)
    · exact ⟨(F, F), fun h => absurd h hc⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n × Fin n,
      ∀ y : Fin n, (¬ (y = F' ∧ coll) → g y = (y, N')) ∧ ((y = F' ∧ coll) → g y = e) :=
    ⟨fun y => if y = F' ∧ coll then e else (y, N'),
      fun y => ⟨fun h => if_neg h, fun h => if_pos h⟩⟩
  -- the four families
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun j : Fin n => w j ∈ Finset.Iio (w F)).image (fun j => (F, j)) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.Ioo F Mn).image (fun i => (i, Mn)) := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).image
        (fun x => (F', x)) := ⟨_, rfl⟩
  obtain ⟨S7, hS7⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).image g := ⟨_, rfl⟩
  have m1 : ∀ ij : Fin n × Fin n, ij ∈ S1 ↔ ∃ j : Fin n, w j < w F ∧ (F, j) = ij := by
    intro ij
    rw [hS1, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have m2 : ∀ ij : Fin n × Fin n, ij ∈ S2 ↔ ∃ i : Fin n, (F < i ∧ i < Mn) ∧ (i, Mn) = ij := by
    intro ij
    rw [hS2, Finset.mem_image]
    simp only [Finset.mem_Ioo]
  have m5 : ∀ ij : Fin n × Fin n, ij ∈ S5 ↔
      ∃ x : Fin n, (Mn < x ∧ x < Mx ∧ w x < w F) ∧ (F', x) = ij := by
    intro ij
    rw [hS5, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have m7 : ∀ ij : Fin n × Fin n, ij ∈ S7 ↔
      ∃ y : Fin n, (y < Mn ∧ w F < w y ∧ w y < w L) ∧ g y = ij := by
    intro ij
    rw [hS7, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- the image of a middle-valued entry
  have hgy : ∀ y : Fin n, y < Mn → w F < w y → w y < w L →
      (g y = (y, N') ∧ ¬ (y = F' ∧ coll)) ∨ (g y = e ∧ y = F' ∧ coll) := by
    intro y _ _ _
    by_cases h : y = F' ∧ coll
    · exact Or.inr ⟨(hg y).2 h, h⟩
    · exact Or.inl ⟨(hg y).1 h, h⟩
  have hd1 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m1] at h1
    rw [m2] at h2
    obtain ⟨j, _, rfl⟩ := h1
    obtain ⟨i, hi, hi'⟩ := h2
    have h3 := congrArg Prod.fst hi'
    simp only [] at h3
    rw [h3] at hi
    exact absurd hi.1 (lt_irrefl _)
  have hd2 : Disjoint (S1 ∪ S2) S5 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m5] at h2
    obtain ⟨x, hx, rfl⟩ := h2
    rw [Finset.mem_union, m1, m2] at h1
    rcases h1 with ⟨j, _, hj⟩ | ⟨i, _, hi⟩
    · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
      simp only [] at h3
      omega
    · have h3 := congrArg Prod.snd hi
      simp only [] at h3
      rw [← h3] at hx
      exact absurd hx.1 (lt_irrefl _)
  have hd3 : Disjoint ((S1 ∪ S2) ∪ S5) S7 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m7] at h2
    obtain ⟨y, ⟨y1, y2, y3⟩, rfl⟩ := h2
    rw [Finset.mem_union, Finset.mem_union, m1, m2, m5] at h1
    rcases hgy y y1 y2 y3 with ⟨hgn, hnc⟩ | ⟨hge, hyF', hc⟩
    · rw [hgn] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Prod.fst hj
        simp only [] at h3
        rw [← h3] at y2
        exact absurd y2 (lt_irrefl _)
      · have h3 := congrArg (fun v => (w v).val) (congrArg Prod.snd hi)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply hnc
        refine ⟨h3.symm, hcoll.2 ⟨?_, ?_⟩⟩
        · rw [h3]
          exact ⟨y1, y2, y3⟩
        · rw [← h4]
          exact ⟨hx.1, hx.2.1⟩
    · obtain ⟨_, _, e3, _, _, _, e7, e8, _⟩ := he hc
      rw [hge] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.snd hi
        simp only [] at h3
        exact e7 h3.symm
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply e8 h3.symm
        rw [← h4]
        exact ⟨hx.1, hx.2.1⟩
  have hginj : Set.InjOn g
      ↑(Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L) := by
    intro y hy y' hy' heq
    have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hy1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
    rcases hgy y hy1.1 hy1.2.1 hy1.2.2 with ⟨hgn, _⟩ | ⟨hge, hyF', hc⟩
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨hge', _, hc'⟩
      · rw [hgn, hgn'] at heq
        exact congrArg Prod.fst heq
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc'
        rw [hgn, hge'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1.2.1, hy1.2.2⟩) (e9 h4.symm)
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨_, hyF'', _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc
        rw [hge, hgn'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1'.2.1, hy1'.2.2⟩) (e9 h4)
      · rw [hyF', hyF'']
  have hsub : ((S1 ∪ S2) ∪ S5) ∪ S7 ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
        ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2) := by
    intro ij h1
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, m1, m2, m5, m7] at h1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h1 with ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
    · have h3 : j ≠ F := fun h => by
        rw [h] at hj
        exact absurd hj (lt_irrefl _)
      have h4 : (w F).val ≠ 0 := by
        rw [Fin.lt_def] at hj
        omega
      have h5 : Mn ≠ F := fun h => by
        rw [← h] at h4
        exact h4 hMn
      have h6 : j.val ≠ F.val := fun h => h3 (Fin.ext h)
      have h7 : Mn.val ≠ F.val := fun h => h5 (Fin.ext h)
      exact ⟨Fin.lt_def.2 (by simp only []; omega), hj, Fin.lt_def.2 (by simp only []; omega),
        hj, fun h => absurd h.1 (not_lt.2 hab.le)⟩
    · have h3 := hwne i Mn (ne_of_lt hi.2)
      have h4 := hwne F Mn (ne_of_lt (lt_trans hi.1 hi.2))
      exact ⟨hi.2, Fin.lt_def.2 (by simp only []; omega), hi.2,
        Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.2 (not_lt.2 hpq.le)⟩
    · obtain ⟨h3, h4⟩ := hBL x hx.1 hx.2.1 hx.2.2
      have h5 := hx.1
      rw [Fin.lt_def] at h5
      exact ⟨Fin.lt_def.2 (by simp only []; omega), h4, Fin.lt_def.2 (by simp only []; omega),
        hx.2.2, fun h => absurd h.2 (not_lt.2 hx.2.1.le)⟩
    · rcases hgy y hy.1 hy.2.1 hy.2.2 with ⟨hgn, _⟩ | ⟨hge, _, hc⟩
      · obtain ⟨h3, h4⟩ := hAM y hy.1 hy.2.1 hy.2.2
        have h5 := hy.2.1
        rw [Fin.lt_def] at h5
        rw [hgn]
        exact ⟨h4, Fin.lt_def.2 (by simp only []; omega), hy.1,
          Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.1 (not_lt.2 hy.2.2.le)⟩
      · obtain ⟨e1, e2, _, e4, e5, e6, _, _, _⟩ := he hc
        rw [hge]
        exact ⟨e1, e2, e4, e5, e6⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1] at hcard
  have c1 : S1.card = (w F).val := by
    rw [hS1, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), card_preimage,
      Fin.card_Iio]
  have c2 : S2.card = Mn.val - 1 := by
    rw [hS2, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Fin.card_Ioo]
    omega
  have c5 : S5.card =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card := by
    rw [hS5, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
  have c7 : S7.card =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card := by
    rw [hS7, Finset.card_image_of_injOn hginj]
  omega

/-! ### The other half, by reverse-complement -/

theorem card_filter_rev {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x.rev) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ => x.rev) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (h x).1 hx.2⟩
  · intro a _ b _ hab
    exact Fin.rev_injective hab
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h b.rev).2 ?_⟩
    rw [Fin.rev_rev]
    exact hb.2

theorem card_filter_rev_pair {n : ℕ} (P Q : Fin n × Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ ij, P ij ↔ Q (ij.2.rev, ij.1.rev)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨Finset.mem_univ _, (h ij).1 hij.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Fin.rev_injective hab.2) (Fin.rev_injective hab.1)
  · rintro ⟨a, b⟩ hb
    rw [Finset.mem_filter] at hb
    refine ⟨(b.rev, a.rev), ?_, by simp only [Fin.rev_rev]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h (b.rev, a.rev)).2 ?_⟩
    simp only [Fin.rev_rev]
    exact hb.2

/-! ### Orienting the permutation

The parameter δ denotes the slack above 2n - 6, one less than the defect
in Meng's convention. Thus δ = 0 or δ = 1. In either case the first and
last values are ordered, and by inversion so are the minimum and maximum
positions. We call these four positions F, L, p and q.
-/

structure Hard (δ : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop where
  av : Avoids1324 w
  indec : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)
  first : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)
  low : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
    i < j)
  last : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
    w i < w j)
  high : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val +
    1 < n → i < j)
  small : δ ≤ 1
  eqn : inversions w + 6 = 2 * n + δ

structure Box (δ : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) (F L p q : Fin n) : Prop
    extends Hard δ w where
  zero : F.val = 0
  top : L.val + 1 = n
  bottom : (w p).val = 0
  peak : (w q).val + 1 = n
  ab : w F < w L
  pq : p < q

section Orientation

variable {n δ : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem Hard.inv (h : Hard δ w) : Hard δ w.symm := by
  refine ⟨(avoids_symm w).2 h.av, fun hh => h.indec ((indec_symm w).1 hh),
    fun hh => h.low ((d2_iff w).2 hh), ?_, fun hh => h.high ((d4_iff w).2 hh), ?_, h.small, ?_⟩
  · rw [d2_iff, Equiv.symm_symm]
    exact h.first
  · rw [d4_iff, Equiv.symm_symm]
    exact h.last
  · rw [inversions_symm]
    exact h.eqn

theorem Hard.rev (h : Hard δ w) : Hard δ ((Fin.revPerm.trans w).trans Fin.revPerm) := by
  refine ⟨(avoids_rc w).2 h.av, fun hh => h.indec ((indec_rc w).1 hh),
    fun hh => h.last ((d3_iff w).2 hh), ?_, ?_, ?_, h.small, ?_⟩
  · rw [d2_iff, rc_symm]
    exact fun hh => h.high ((d4_iff w).2 ((d3_iff w.symm).2 hh))
  · rw [d3_iff, rc_rc]
    exact h.first
  · rw [d4_iff, rc_symm, d3_iff, rc_rc]
    exact fun hh => h.low ((d2_iff w).2 hh)
  · rw [inversions_rc]
    exact h.eqn

theorem Hard.ordered (h : Hard δ w) (hF : F.val = 0) (hL : L.val + 1 = n) :
    w F < w L := by
  have he := h.eqn
  have := h.small
  rcases lt_trichotomy (w F) (w L) with hl | heq | hg
  · exact hl
  · have := w.injective heq
    omega
  · have := caseB w F L hF hL hg h.first h.last
    omega

theorem Hard.frame (h : Hard δ w) (hF : F.val = 0) (hL : L.val + 1 = n) :
    Box δ w F L (w.symm F) (w.symm L) :=
  ⟨h, hF, hL, by rw [Equiv.apply_symm_apply, hF],
    by rw [Equiv.apply_symm_apply, hL], h.ordered hF hL, h.inv.ordered hF hL⟩

namespace Box

theorem inv (h : Box δ w F L p q) : Box δ w.symm F L (w F) (w L) :=
  h.toHard.inv.frame h.zero h.top

theorem minpos (h : Box δ w F L p q) : w.symm F = p := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (h.zero.trans h.bottom.symm)

theorem maxpos (h : Box δ w F L p q) : w.symm L = q := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by have := h.top; have := h.peak; omega)

theorem flip (h : Box δ w F L p q) :
    Box δ ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev (w F).rev := by
  have hF := h.zero
  have hL := h.top
  have ef : F.rev = L := Fin.ext (by rw [Fin.val_rev]; omega)
  have el : L.rev = F := Fin.ext (by rw [Fin.val_rev]; omega)
  have hh := h.toHard.inv.rev.frame hF hL
  rw [rc_symm, Equiv.symm_symm, rc_apply, rc_apply, ef, el] at hh
  exact hh

theorem ppos (h : Box δ w F L p q) : 0 < p.val := by
  have hF := h.zero
  have hmin := h.bottom
  have hn := h.eqn
  have := h.small
  by_contra hp
  apply h.indec
  refine ⟨1, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · have e : i = p := by omega
    rw [e, hmin]; omega
  · have e : i = p := w.injective (by omega)
    omega

theorem apos (h : Box δ w F L p q) : 0 < (w F).val :=
  h.inv.ppos

theorem north_or_inverse (h : Box δ w F L p q) :
    (∃ i, i < p ∧ w L < w i) ∨ (∃ i, i < w F ∧ w.symm L < w.symm i) := by
  rcases extra_inversion w h.av h.first F L p q h.zero h.top h.bottom h.peak h.pq h.ppos
    with ⟨i, -, hip, hi⟩ | ⟨i, j, -, -, hqj, hj, -⟩
  · exact Or.inl ⟨i, hip, hi⟩
  · exact Or.inr ⟨w j, hj, by rw [h.maxpos, Equiv.symm_apply_apply]; exact hqj⟩

/-- Deleting the minimum leaves a connected permutation. Applied to the inverse,
the crossing lemma finds an inversion from a northwestern point to a positive
value below the first value. -/
theorem witness (h : Box δ w F L p q) (dry : ∀ j, q < j → ¬ w j < w F) :
    ∃ i j, i < p ∧ w L < w i ∧ i < j ∧ j ≠ p ∧ w j < w F := by
  have b := h.inv
  rcases extra_inversion w.symm b.av b.first F L (w F) (w L)
      b.zero b.top b.bottom b.peak b.pq b.ppos with
    ⟨u, -, hu, hv⟩ | ⟨x, y, hx, hxF, hLy, hyp, hyx⟩
  · rw [h.maxpos] at hv
    exact (dry _ hv (by rw [Equiv.apply_symm_apply]; exact hu)).elim
  · rw [h.minpos] at hyp
    refine ⟨w.symm y, w.symm x, hyp, by rw [Equiv.apply_symm_apply]; exact hLy,
      hyx, ?_, by rw [Equiv.apply_symm_apply]; exact hxF⟩
    intro he
    rw [Equiv.symm_apply_eq] at he
    rw [he, h.bottom] at hx
    omega

theorem revF (h : Box δ w F L p q) : F.rev = L :=
  Fin.ext (by rw [Fin.val_rev]; have := h.zero; have := h.top; omega)

theorem revL (h : Box δ w F L p q) : L.rev = F :=
  Fin.ext (by rw [Fin.val_rev]; have := h.zero; have := h.top; omega)

theorem rev (h : Box δ w F L p q) : Box δ ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev :=
    by
  have hh := h.toHard.rev.frame h.zero h.top
  rw [rc_symm, rc_apply, rc_apply, h.revF, h.revL, h.minpos, h.maxpos] at hh
  exact hh

theorem qlt (h : Box δ w F L p q) : q < L := by
  have := h.rev.ppos
  rw [Fin.val_rev] at this
  have := h.top
  omega

theorem blt (h : Box δ w F L p q) : w L < w q := by
  have h' := h.inv.qlt
  have := h.top
  have := h.peak
  omega

theorem middle (h : Box δ w F L p q) (x : Fin n) (hx : p < x) (hx' : x < q) :
    w x < w F ∨ w L < w x :=
  between_not_mid w h.av h.indec F L p q x h.zero h.top h.bottom h.peak hx hx'

end Box

end Orientation

/-! ### The budget for the two sides

Positions strictly between the minimum and maximum have either low or high
values. Values strictly between the endpoints occur before the minimum or
after the maximum. We call the two left-hand classes south and west. For
counting we remove the row of the first entry and the column of the minimum.
The pairs from northwest to southeast are counted separately.
-/

section Regions
variable {n : ℕ}

def N (w : Equiv.Perm (Fin n)) (L p : Fin n) :=
  Finset.univ.filter fun i => i < p ∧ w L < w i

def E (w : Equiv.Perm (Fin n)) (F q : Fin n) :=
  Finset.univ.filter fun j => q < j ∧ w j < w F

def S (w : Equiv.Perm (Fin n)) (F p q : Fin n) :=
  Finset.univ.filter fun j => p < j ∧ j < q ∧ w j < w F

def M (w : Equiv.Perm (Fin n)) (F L p : Fin n) :=
  Finset.univ.filter fun i => i < p ∧ w F < w i ∧ w i < w L

def Side (w : Equiv.Perm (Fin n)) (F L p q : Fin n) :=
  Finset.univ.filter fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ w z.2 < w z.1 ∧ z.1 < p ∧ w z.2 < w F ∧ ¬ (w L < w z.1 ∧ q < z.2)

def Inner (w : Equiv.Perm (Fin n)) (F L p q : Fin n) :=
  (Side w F L p q).filter fun z => z.1 ≠ F ∧ z.2 ≠ p

def loss (w : Equiv.Perm (Fin n)) (F L p q : Fin n) :=
  (Inner w F L p q).card - ((S w F p q).card + (M w F L p).card)

def weight (w : Equiv.Perm (Fin n)) (F L p q : Fin n) :=
  (w F).val + (p.val - 1) + (S w F p q).card + (M w F L p).card

variable {δ : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem memN (i : Fin n) : i ∈ N w L p ↔ i < p ∧ w L < w i := by simp [N]
theorem memE (i : Fin n) : i ∈ E w F q ↔ q < i ∧ w i < w F := by simp [E]
theorem memS (i : Fin n) : i ∈ S w F p q ↔ p < i ∧ i < q ∧ w i < w F := by simp [S]
theorem memM (i : Fin n) : i ∈ M w F L p ↔ i < p ∧ w F < w i ∧ w i < w L := by simp [M]

theorem memSide (i j : Fin n) : (i,j) ∈ Side w F L p q ↔
    i < j ∧ w j < w i ∧ i < p ∧ w j < w F ∧ ¬ (w L < w i ∧ q < j) := by
  simp only [Side, Finset.mem_filter, Finset.mem_univ, true_and]

theorem memInner (i j : Fin n) : (i,j) ∈ Inner w F L p q ↔
    (i < j ∧ w j < w i ∧ i < p ∧ w j < w F ∧ ¬ (w L < w i ∧ q < j)) ∧ i ≠ F ∧ j ≠ p := by
  rw [Inner, Finset.mem_filter, memSide]

namespace Box

theorem sidesize (b : Box δ w F L p q) :
    (Side w F L p q).card = (w F).val + (p.val - 1) + (Inner w F L p q).card := by
  classical
  let A := ({F} : Finset (Fin n)) ×ˢ (Finset.univ.filter fun y => w y ∈ Finset.Iio (w F))
  let B := Finset.Ioo F p ×ˢ ({p} : Finset (Fin n))
  have hF := b.zero
  have hp := b.ppos
  have h0 := b.bottom
  have ha := b.apos
  have hab := b.ab
  have hpq := b.pq
  have ma : ∀ i j, (i,j) ∈ A ↔ i = F ∧ w j < w F := by
    intro i j
    simp only [A, Finset.mem_product, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_Iio]
  have mb : ∀ i j, (i,j) ∈ B ↔ (F < i ∧ i < p) ∧ j = p := by
    intro i j
    simp only [B, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ioo]
  have d₁ : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h₁ h₂
    rw [ma] at h₁
    rw [mb] at h₂
    omega
  have d₂ : Disjoint (A ∪ B) (Inner w F L p q) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h₁ h₂
    rw [Finset.mem_union, ma, mb] at h₁
    rw [memInner] at h₂
    omega
  have eq : Side w F L p q = A ∪ B ∪ Inner w F L p q := by
    ext ⟨i,j⟩
    rw [Finset.mem_union, Finset.mem_union, ma, mb, memInner, memSide]
    constructor
    · intro h
      omega
    · rintro ((⟨rfl, hj⟩ | ⟨⟨hi, hip⟩, rfl⟩) | ⟨h, -⟩)
      · have : j ≠ i := fun e => (ne_of_lt hj) (congrArg w e)
        omega
      · have := w.injective.ne (ne_of_lt hip)
        omega
      · exact h
  rw [eq, Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁]
  dsimp only [A, B]
  rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
    one_mul, mul_one, card_preimage, Fin.card_Iio, Fin.card_Ioo, hF]
  omega

theorem sidebudget (b : Box δ w F L p q) :
    (Side w F L p q).card = weight w F L p q + loss w F L p q ∧
    (Inner w F L p q).card = (S w F p q).card + (M w F L p).card + loss w F L p q := by
  have low : weight w F L p q ≤ (Side w F L p q).card :=
    half_count w b.av b.first b.low F L p q b.zero b.top b.bottom b.peak b.ab b.pq
  have h := b.sidesize
  unfold weight at low ⊢
  unfold loss
  omega

theorem small_before_peak (b : Box δ w F L p q) {i j : Fin n}
    (hij : i < j) (hji : w j < w i) (hj : j ≤ q) : i < p ∧ w j < w F := by
  have hf := b.zero
  have h0 := b.bottom
  have hm := b.peak
  have hmax : w i < w q := by
    have := w.injective.ne (show i ≠ q by omega)
    omega
  have hjq : j < q := by
    refine lt_of_le_of_ne hj ?_
    intro e
    rw [e] at hji
    omega
  have no := avoids_iff.1 b.av
  constructor
  · by_contra! hip
    have he : i ≠ p := by intro e; rw [e] at hji; omega
    have := w.injective.ne (show j ≠ p by omega)
    exact no ⟨p, i, j, q, by omega, hij, hjq, by omega, hji, hmax⟩
  · by_contra! hFj
    have he : i ≠ F := by intro e; rw [e] at hji; omega
    have := w.injective.ne (show j ≠ F by omega)
    exact no ⟨F, i, j, q, by omega, hij, hjq, by omega, hji, hmax⟩

theorem cover (b : Box δ w F L p q) (i j : Fin n) :
    (i < j ∧ w j < w i) ↔
      (i,j) ∈ Side w F L p q ∨
        (j.rev,i.rev) ∈ Side ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev ∨
      (i ∈ N w L p ∧ j ∈ E w F q) := by
  simp only [memSide, memN, memE, rc_apply, b.revF, b.revL, Fin.rev_rev, Fin.rev_lt_rev]
  have hp := b.pq
  have ha := b.ab
  constructor
  · rintro ⟨hij, hji⟩
    by_cases hj : j ≤ q
    · have := b.small_before_peak hij hji hj
      omega
    by_cases hi : w L < w i
    · omega
    have e := b.inv.small_before_peak (i := w j) (j := w i) hji
      (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hij) (le_of_not_gt hi)
    rw [Equiv.symm_apply_apply, b.minpos] at e
    omega
  · omega

theorem invloss (b : Box δ w F L p q) :
    loss w.symm F L (w F) (w L) = loss w F L p q := by
  have hS : (S w.symm F (w F) (w L)).card = (M w F L p).card := by
    symm
    apply Finset.card_bijective w w.bijective
    intro i
    rw [memM, memS, Equiv.symm_apply_apply, b.minpos]
    tauto
  have hM : (M w.symm F L (w F)).card = (S w F p q).card := by
    symm
    apply Finset.card_bijective w w.bijective
    intro i
    rw [memS, memM, Equiv.symm_apply_apply, b.minpos, b.maxpos]
    tauto
  have hSide : (Side w.symm F L (w F) (w L)).card = (Side w F L p q).card := by
    symm
    refine Finset.card_bijective (fun z : Fin n × Fin n => (w z.2, w z.1)) ?_ ?_
    · exact ⟨fun i j e => Prod.ext (w.injective (congrArg Prod.snd e))
        (w.injective (congrArg Prod.fst e)), fun ⟨x,y⟩ => ⟨(w.symm y, w.symm x), by simp⟩⟩
    · rintro ⟨i,j⟩
      simp only [memSide, Equiv.symm_apply_apply, b.minpos, b.maxpos]
      tauto
  have x := b.sidebudget.1
  have y := b.inv.sidebudget.1
  unfold weight at x y
  rw [b.minpos, hS, hM, hSide] at y
  have := b.ppos
  have := b.apos
  omega

theorem pairbudget (b : Box δ w F L p q) :
    weight w F L p q + weight ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev + 6 = 2 * n :=
      by
  classical
  let A := Finset.univ.filter fun x => p < x ∧ x < q ∧ w L < w x
  let B := Finset.univ.filter fun x => q < x ∧ w F < w x ∧ w x < w L
  have hA : (S ((Fin.revPerm.trans w).trans Fin.revPerm) F q.rev p.rev).card = A.card := by
    apply card_filter_rev
    intro x
    rw [rc_apply, rc_apply, b.revF, Fin.rev_lt_rev, Fin.rev_lt_iff, Fin.lt_rev_iff]
    tauto
  have hB : (M ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev).card = B.card := by
    apply card_filter_rev
    intro x
    rw [rc_apply, rc_apply, rc_apply, b.revF, b.revL, Fin.rev_lt_rev, Fin.rev_lt_rev, Fin.lt_rev_iff]
    tauto
  have ab := b.ab
  have pq := b.pq
  have sumA : (S w F p q).card + A.card = q.val - p.val - 1 := by
    have eq : S w F p q ∪ A = Finset.Ioo p q := by
      ext x
      simp only [Finset.mem_union, memS, A, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Ioo]
      exact ⟨fun e => by tauto, fun ⟨a,c⟩ => by rcases b.middle x a c with e | e <;> tauto⟩
    have hd : Disjoint (S w F p q) A := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [memS, A, Finset.mem_filter] at hx hx'
      omega
    rw [← Finset.card_union_of_disjoint hd, eq, Fin.card_Ioo]
  have sumB : (M w F L p).card + B.card = (w L).val - (w F).val - 1 := by
    have eq : M w F L p ∪ B = Finset.univ.filter fun x => w x ∈ Finset.Ioo (w F) (w L) := by
      ext x
      simp only [Finset.mem_union, memM, B, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Ioo]
      constructor
      · tauto
      · rintro ⟨hx, hx'⟩
        have e := b.inv.middle (w x) hx hx'
        rw [Equiv.symm_apply_apply, b.minpos, b.maxpos] at e
        tauto
    have hd : Disjoint (M w F L p) B := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [memM, B, Finset.mem_filter] at hx hx'
      omega
    rw [← Finset.card_union_of_disjoint hd, eq, card_preimage, Fin.card_Ioo]
  unfold weight
  rw [hA, hB, rc_apply, b.revF, Fin.val_rev, Fin.val_rev]
  have := b.ppos
  have := b.qlt
  have := b.top
  omega

theorem budget (b : Box δ w F L p q) :
    loss w F L p q + loss ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev +
      (N w L p).card * (E w F q).card = δ := by
  classical
  let A := Side w F L p q
  let B := Finset.univ.filter fun z : Fin n × Fin n =>
    (z.2.rev,z.1.rev) ∈ Side ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev
  let C := N w L p ×ˢ E w F q
  have hB : B.card = (Side ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev).card := by
    refine Finset.card_bijective (fun z : Fin n × Fin n => (z.2.rev,z.1.rev)) ?_ ?_
    · exact ⟨fun i j e => Prod.ext (Fin.rev_injective (congrArg Prod.snd e))
        (Fin.rev_injective (congrArg Prod.fst e)), fun ⟨x,y⟩ => ⟨(y.rev,x.rev), by simp⟩⟩
    · intro z
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have hC : C.card = (N w L p).card * (E w F q).card := Finset.card_product _ _
  have union : (Finset.univ.filter fun z : Fin n × Fin n =>
      z.1 < z.2 ∧ w z.2 < w z.1) = A ∪ B ∪ C := by
    ext ⟨i,j⟩
    simp only [A, B, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, b.cover, or_assoc]
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h₁ h₂
    simp only [A, B, Finset.mem_filter, memSide, rc_apply, b.revF, b.revL, Fin.rev_rev,
      Fin.rev_lt_rev] at h₁ h₂
    tauto
  have ac : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ h₁ h₂
    simp only [A, B, C, Finset.mem_product, Finset.mem_union, Finset.mem_filter, memSide,
      memN, memE, rc_apply, b.revF, b.revL, Fin.rev_rev, Fin.rev_lt_rev] at h₁ h₂
    tauto
  have ht := b.eqn
  unfold inversions at ht
  rw [union, Finset.card_union_of_disjoint ac, Finset.card_union_of_disjoint ab, hB, hC,
    b.rev.sidebudget.1] at ht
  unfold A at ht
  rw [b.sidebudget.1] at ht
  have := b.pairbudget
  omega

end Box
end Regions

/-! ### Rigidity of a tight side with no southeastern point

The witness gives a row i and a column j. The row accounts for every low
entry strictly between p and q. The column accounts for the values between
the endpoint values that occur before p. These two families exhaust the
interior. In particular (i,j) itself has to belong to the row family,
which forces p < j and gives uniqueness of i.
-/

section North
variable {n δ : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem Box.before (b : Box δ w F L p q) {i x : Fin n} (hi : i ∈ N w L p)
    (hx : x ∈ M w F L p) : x < i := by
  rw [memN] at hi
  rw [memM] at hx
  have pq := b.pq
  rcases lt_trichotomy i x with h | h | h
  · have := b.small_before_peak h (hx.2.2.trans hi.2) (by omega)
    omega
  · subst i; omega
  · exact h

theorem Box.rows (b : Box δ w F L p q) (hd : ∀ j, q < j → ¬ w j < w F)
    (ht : loss w F L p q = 0) {i j : Fin n} (hi : i < p) (hwi : w L < w i)
    (hij : i < j) (hjp : j ≠ p) (hwj : w j < w F) :
    ∀ x y, x < y → w y < w x → x < p → w y < w F → x ≠ F → y ≠ p →
      (x = i ∧ p < y ∧ y < q) ∨ (w F < w x ∧ w x < w L ∧ y = j) := by
  classical
  have ha := b.ab
  have hq := b.pq
  have hiF : i ≠ F := fun e => (ne_of_gt (ha.trans hwi)) (congrArg w e)
  have ni : i ∈ N w L p := (memN _).2 ⟨hi,hwi⟩
  let A := ({i} : Finset (Fin n)) ×ˢ S w F p q
  let B := M w F L p ×ˢ ({j} : Finset (Fin n))
  have ma : ∀ x y, (x,y) ∈ A ↔ x = i ∧ y ∈ S w F p q := by
    intro x y
    simp only [A, Finset.mem_product, Finset.mem_singleton]
  have mb : ∀ x y, (x,y) ∈ B ↔ x ∈ M w F L p ∧ y = j := by
    intro x y
    simp only [B, Finset.mem_product, Finset.mem_singleton]
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ h1 h2
    have := b.before ni ((mb _ _).1 h2).1
    have := ((ma _ _).1 h1).1
    omega
  have sub : A ∪ B ⊆ Inner w F L p q := by
    rintro ⟨x,y⟩ h
    rw [Finset.mem_union, ma, mb] at h
    rw [memInner]
    rcases h with ⟨rfl, hy⟩ | ⟨hx, rfl⟩
    · rw [memS] at hy
      omega
    · have hxi := b.before ni hx
      rw [memM] at hx
      have hxF : x ≠ F := fun e => (ne_of_gt hx.2.1) (congrArg w e)
      omega
  have sat : A ∪ B = Inner w F L p q := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [b.sidebudget.2, ht, Finset.card_union_of_disjoint dis]
    dsimp only [A, B]
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
      one_mul, mul_one, add_zero]
  intro x y hxy hyx hx hy hxF hyp
  have hin : (x,y) ∈ Inner w F L p q :=
    (memInner _ _).2 ⟨⟨hxy, hyx, hx, hy, fun e => hd y e.2 hy⟩, hxF, hyp⟩
  rw [← sat, Finset.mem_union, ma, mb, memM, memS] at hin
  omega

theorem Box.tight_unique (b : Box δ w F L p q) (dry : (E w F q).card = 0)
    (ht : loss w F L p q = 0) : (N w L p).card = 1 := by
  have hd : ∀ j, q < j → ¬ w j < w F := by
    intro j h1 h2
    have hh := Finset.card_pos.2 (show (E w F q).Nonempty from ⟨j, (memE j).2 ⟨h1,h2⟩⟩)
    omega
  obtain ⟨i,j,hi,hwi,hij,hjp,hwj⟩ := b.witness hd
  have hr := b.rows hd ht hi hwi hij hjp hwj
  have ha := b.ab
  have hiF : i ≠ F := fun e => (ne_of_gt (ha.trans hwi)) (congrArg w e)
  have he := hr i j hij (hwj.trans (ha.trans hwi)) hi hwj hiF hjp
  apply Finset.card_eq_one.2
  refine ⟨i, ?_⟩
  ext x
  rw [Finset.mem_singleton, memN]
  refine ⟨?_, fun e => e.symm ▸ ⟨hi,hwi⟩⟩
  intro hx
  have hxF : x ≠ F := fun e => (ne_of_gt (ha.trans hx.2)) (congrArg w e)
  have := hr x j (by omega) (hwj.trans (ha.trans hx.2)) hx.1 hwj hxF hjp
  omega

end North

/-! ### Defect one

There is no slack. In particular the product of the two corner sizes
vanishes, so the two sides already contain all the inversions.
-/

namespace Box
variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem exclusive (h : Box 0 w F L p q) (i j : Fin n) (hij : i < j) (hji : w j < w i) :
    (i < p ∧ w j < w F ∧ ¬ (w L < w i ∧ q < j)) ∨
    (q < j ∧ w L < w i ∧ ¬ (w j < w F ∧ i < p)) := by
  have hc := (h.cover i j).1 ⟨hij,hji⟩
  simp only [memSide, rc_apply, h.revF, h.revL, Fin.rev_rev, Fin.rev_lt_rev] at hc
  rcases hc with h₁ | h₂ | ⟨hi,hj⟩
  · exact Or.inl h₁.2.2
  · exact Or.inr h₂.2.2
  · have hp := Nat.mul_pos (Finset.card_pos.2 ⟨i,hi⟩) (Finset.card_pos.2 ⟨j,hj⟩)
    have := h.budget
    omega

theorem no_south (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i)
    (j : Fin n) (hj : q < j) : ¬ w j < w F := by
  obtain ⟨i, hip, hLi⟩ := north
  intro hjF
  rcases h.exclusive i j (hip.trans (h.pq.trans hj)) (hjF.trans (h.ab.trans hLi))
    with ⟨-, -, e⟩ | ⟨-, -, e⟩
  · exact e ⟨hLi, hj⟩
  · exact e ⟨hjF, hip⟩

/-- All entries before the minimum are at least the first value, and exactly
the last of them exceeds the last value. -/
theorem corner (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i) :
    2 ≤ p.val ∧ 2 ≤ (w F).val ∧
    (∀ x, x < p → w F ≤ w x) ∧
    (∀ x, x < p → (w L < w x ↔ x.val + 1 = p.val)) := by
  obtain ⟨i, j, hi, hwi, hij, hjp, hwj⟩ := h.witness (h.no_south north)
  have hr := h.rows (h.no_south north) (by have := h.budget; omega) hi hwi hij hjp hwj
  have ha := h.ab
  have hF := h.zero
  have hp := h.pq
  have h0 := h.bottom
  have hiF : i ≠ F := fun e => (ne_of_gt (ha.trans hwi)) (congrArg w e)
  have hpair := hr i j hij (hwj.trans (ha.trans hwi)) hi hwj hiF hjp
  have hpj : p < j := by omega
  have hjq : j < q := by omega
  have hpos := w.injective.ne hjp
  have hs := second_above w h.av h.first F L p q j h.zero h.top h.bottom h.peak ha hpj hjq hwj
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hbp : b < p := by omega
  have hbj := hs.2 b hb
  have hbF : b ≠ F := by omega
  have hbig : w F < w b := by
    rcases hr b j (hbp.trans hpj) hbj hbp hwj hbF hjp with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact ha.trans hwi
    · exact e
  have pre : ∀ x, x < p → w F ≤ w x := by
    intro x hx
    by_contra! hsmall
    have hxF : x ≠ F := fun e => (ne_of_lt hsmall) (congrArg w e)
    have hxb : x ≠ b := fun e => (ne_of_lt (hsmall.trans hbig)) (congrArg w e)
    have := hr b x (by omega) (hsmall.trans hbig) hbp hsmall hbF (by omega)
    omega
  have unique : ∀ x, x < p → w L < w x → x = i := by
    intro x hx hxe
    have hxF : x ≠ F := fun e => (ne_of_gt (ha.trans hxe)) (congrArg w e)
    have := hr x j (hx.trans hpj) (hwj.trans (ha.trans hxe)) hx hwj hxF hjp
    omega
  have endrow : i.val + 1 = p.val := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x.val = i.val + 1 := ⟨⟨_, by omega⟩, rfl⟩
    have hxp : x < p := by omega
    have hxL : ¬ w L < w x := fun e => (show x ≠ i by omega) (unique x hxp e)
    have hix : i < x := by omega
    have hc := h.exclusive i x hix (lt_of_le_of_lt (le_of_not_gt hxL) hwi)
    have := pre x hxp
    omega
  refine ⟨by omega, by omega, pre, ?_⟩
  intro x hx
  constructor
  · intro h'
    rw [unique x hx h', endrow]
  · intro h'
    have he : x = i := by omega
    rwa [he]

end Box

/-! ### Two rectangles

The inverse followed by the reverse-complement preserves the northwestern
orientation. It gives the corresponding restrictions at the other end.
-/

namespace Box

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem right (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i) :
    2 ≤ n - 1 - (w L).val ∧ 2 ≤ n - 1 - q.val ∧ ∀ x, q < x → w x ≤ w L := by
  obtain ⟨i, hi, hwi⟩ := north
  have ef : F.rev = L := Fin.ext (by rw [Fin.val_rev]; have := h.zero; have := h.top; omega)
  have el : L.rev = F := Fin.ext (by rw [Fin.val_rev]; have := h.zero; have := h.top; omega)
  have hc := h.flip.corner ⟨(w i).rev, Fin.rev_lt_rev.2 hwi, by
    rw [rc_apply, rc_apply, el, h.minpos, Fin.rev_rev, Equiv.symm_apply_apply]
    exact Fin.rev_lt_rev.2 hi⟩
  obtain ⟨hr, hs, hpost, -⟩ := hc
  rw [rc_apply, ef, h.maxpos, Fin.val_rev] at hs
  rw [Fin.val_rev] at hr
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  by_contra! hbig
  have ht := hpost (w x).rev (Fin.rev_lt_rev.2 hbig)
  rw [rc_apply, rc_apply, ef, h.maxpos, Fin.rev_rev, Equiv.symm_apply_apply] at ht
  exact (not_le_of_gt (Fin.rev_lt_rev.2 hx)) ht

theorem central (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i)
    (x : Fin n) (hx : p ≤ x) (hx' : x ≤ q) : w x < w F ∨ w L < w x := by
  rcases eq_or_lt_of_le hx with e | e
  · subst x
    exact Or.inl (by have := h.bottom; have := h.apos; omega)
  rcases eq_or_lt_of_le hx' with e' | e'
  · subst x
    exact Or.inr (by have := h.peak; have := (h.right north).1; omega)
  exact between_not_mid w h.av h.indec F L p q x h.zero h.top h.bottom h.peak e e'

theorem low_positions (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i)
    (x : Fin n) : w x < w F ↔ p ≤ x ∧ x.val < p.val + (w F).val := by
  classical
  have hpre := (h.corner north).2.2.1
  have loc : ∀ y, w y < w F → p ≤ y ∧ y ≤ q :=
    fun y hy => ⟨le_of_not_gt fun h' => (not_le_of_gt hy) (hpre y h'),
      le_of_not_gt fun h' => h.no_south north y h' hy⟩
  have inc : ∀ u v, p ≤ u → u ≤ v → v ≤ q → w u ≤ w v := by
    intro u v hu huv hv
    by_contra! e
    have hne : u ≠ v := fun f => (ne_of_gt e) (congrArg w f)
    have := h.exclusive u v (lt_of_le_of_ne huv hne) e
    omega
  let S := Finset.univ.filter fun y => w y ∈ Finset.Iio (w F)
  have mem : ∀ y, y ∈ S ↔ w y < w F := by simp [S]
  have size : S.card = (w F).val := by unfold S; rw [card_preimage, Fin.card_Iio]
  constructor
  · intro hx
    obtain ⟨hxp, hxq⟩ := loc x hx
    have hs : Finset.Icc p x ⊆ S := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.1 hy
      exact (mem y).2 (lt_of_le_of_lt (inc y x hy₁ hy₂ hxq) hx)
    have hc := Finset.card_le_card hs
    rw [size, Fin.card_Icc] at hc
    exact ⟨hxp, by omega⟩
  · rintro ⟨hxp, hx⟩
    by_contra! he
    have hs : S ⊆ Finset.Ico p x := by
      intro y hy
      have hy' := (mem y).1 hy
      obtain ⟨hyp, hyq⟩ := loc y hy'
      refine Finset.mem_Ico.2 ⟨hyp, ?_⟩
      by_contra! hxy
      exact (not_le_of_gt hy') (he.trans (inc x y hxp hxy hyq))
    have hc := Finset.card_le_card hs
    rw [size, Fin.card_Ico] at hc
    omega

theorem high_positions (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i)
    (x : Fin n) :
    w L < w x ↔ x.val + 1 = p.val ∨ (p.val + (w F).val ≤ x.val ∧ x ≤ q) := by
  have ha := h.ab
  by_cases hx : x < p
  · rw [(h.corner north).2.2.2 x hx]
    omega
  by_cases hxq : q < x
  · have := (h.right north).2.2 x hxq
    omega
  have := h.central north x (le_of_not_gt hx) (le_of_not_gt hxq)
  have := h.low_positions north x
  omega

/-- Each position is incident to exactly one of the two rectangles, except
for the single northwestern point, which is incident to both. -/
theorem perimeter (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i) :
    p.val + (w F).val + (n - 1 - (w L).val) + (n - 1 - q.val) = n + 1 := by
  classical
  obtain ⟨i, hi, hwi⟩ := north
  have hn : ∃ i, i < p ∧ w L < w i := ⟨i, hi, hwi⟩
  let S := Finset.univ.filter fun y => w y ∈ Finset.Iio (w F)
  let T := Finset.univ.filter fun y => w y ∈ Finset.Ioi (w L)
  have sm : ∀ y, y ∈ S ↔ w y < w F := by simp [S]
  have tm : ∀ y, y ∈ T ↔ w L < w y := by simp [T]
  have ha := h.ab
  have dis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hs ht
    rw [sm] at hs
    rw [tm] at ht
    omega
  have hei := ((h.corner hn).2.2.2 i hi).1 hwi
  have un : S ∪ T = insert i (Finset.Icc p q) := by
    ext x
    rw [Finset.mem_union, sm, tm, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro (hh | hh)
      · exact Or.inr ⟨((h.low_positions hn x).1 hh).1,
          le_of_not_gt fun e => h.no_south hn x e hh⟩
      · rw [h.high_positions hn] at hh
        omega
    · rintro (rfl | ⟨hl, hr⟩)
      · exact Or.inr hwi
      · exact h.central hn _ hl hr
  have count := congrArg Finset.card un
  rw [Finset.card_union_of_disjoint dis,
    Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Fin.card_Icc] at count
  dsimp only [S, T] at count
  rw [card_preimage, card_preimage, Fin.card_Iio, Fin.card_Ioi] at count
  have := q.isLt
  have := h.pq
  omega

theorem rectangles (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i)
    (i j : Fin n) :
    (i < j ∧ w j < w i) ↔ (i < p ∧ w j < w F) ∨ (w L < w i ∧ q < j) := by
  constructor
  · rintro ⟨hij, hji⟩
    rcases h.exclusive i j hij hji with ⟨e, f, -⟩ | ⟨e, f, -⟩
    · exact Or.inl ⟨e, f⟩
    · exact Or.inr ⟨f, e⟩
  · rintro (⟨hip, hjF⟩ | ⟨hLi, hqj⟩)
    · exact ⟨lt_of_lt_of_le hip ((h.low_positions north j).1 hjF).1,
        lt_of_lt_of_le hjF ((h.corner north).2.2.1 i hip)⟩
    · have hpost := (h.right north).2.2
      have hiq : i ≤ q := le_of_not_gt fun e => (not_le_of_gt hLi) (hpost i e)
      exact ⟨lt_of_le_of_lt hiq hqj, lt_of_le_of_lt (hpost j hqj) hLi⟩

theorem area (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i) :
    inversions w = p.val * (w F).val + (n - 1 - (w L).val) * (n - 1 - q.val) := by
  classical
  let S := Finset.Iio p ×ˢ (Finset.univ.filter fun y => w y ∈ Finset.Iio (w F))
  let T := (Finset.univ.filter fun x => w x ∈ Finset.Ioi (w L)) ×ˢ Finset.Ioi q
  have dis : Disjoint S T := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hs ht
    simp only [S, T, Finset.mem_product, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_filter,
      Finset.mem_univ, true_and] at hs ht
    exact h.no_south north j ht.2 hs.2
  have he : (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1) = S ∪ T := by
    ext ⟨i, j⟩
    simp only [S, T, Finset.mem_product, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union]
    exact h.rectangles north i j
  unfold inversions
  rw [he, Finset.card_union_of_disjoint dis]
  dsimp only [S, T]
  rw [Finset.card_product, Finset.card_product, card_preimage, card_preimage,
    Fin.card_Iio, Fin.card_Iio, Fin.card_Ioi, Fin.card_Ioi]

end Box

/-- The order on the positions determines the permutation of the finite chain. -/
theorem ext_by_inversions {n : ℕ} {w v : Equiv.Perm (Fin n)}
    (he : ∀ i j, (i < j ∧ w j < w i) ↔ (i < j ∧ v j < v i)) : w = v := by
  classical
  apply Equiv.ext
  intro i
  have hh : (Finset.univ.filter fun j => w j ∈ Finset.Iio (w i)) =
      (Finset.univ.filter fun j => v j ∈ Finset.Iio (v i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    rcases lt_trichotomy i j with hij | hij | hij
    · have := he i j
      omega
    · subst j; simp
    · have := he j i
      have := w.injective.ne (ne_of_lt hij)
      have := v.injective.ne (ne_of_lt hij)
      omega
  have hc := congrArg Finset.card hh
  rw [card_preimage, card_preimage, Fin.card_Iio, Fin.card_Iio] at hc
  exact Fin.ext hc

theorem Box.unique {n : ℕ} {w v : Equiv.Perm (Fin n)} {F L p q p' q' : Fin n}
    (h : Box 0 w F L p q) (h' : Box 0 v F L p' q')
    (nw : ∃ i, i < p ∧ w L < w i) (nv : ∃ i, i < p' ∧ v L < v i)
    (ep : p.val = p'.val) (ea : (w F).val = (v F).val) (eq : q.val = q'.val) :
    w = v := by
  apply ext_by_inversions
  intro i j
  rw [h.rectangles nw, h'.rectangles nv, h.low_positions nw, h'.low_positions nv,
    h.high_positions nw, h'.high_positions nv]
  omega

/-! ### Encoding a pair of rectangles

In zero-based notation, the value n goes at position 1. Removing that position
leaves two skew sums of increasing blocks of sizes (x,y) and (z,t), separated
by three fixed points. We verify the formula directly on the finite chain.
-/

structure Sizes (n x y z t : ℕ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  tpos : 0 < t
  total : n = x + y + z + t + 3

def value (n x y z t i : ℕ) : ℕ :=
  if i = 0 then y
  else if i = 1 then n
  else if i ≤ x then i - 1 + y
  else if i ≤ x + y then i - 1 - x
  else if i ≤ x + y + 3 then i - 1
  else if i ≤ n - t then i - 1 + t
  else i - 1 - z

def Edge (n x y t i j : ℕ) : Prop :=
  (i = 1 ∧ 1 < j) ∨
  (i ≤ x ∧ i ≠ 1 ∧ x < j ∧ j ≤ x + y) ∨
  (x + y + 3 < i ∧ i ≤ n - t ∧ n - t < j)

namespace Sizes

variable {n x y z t : ℕ}

theorem bounded (d : Sizes n x y z t) {i : ℕ} (hi : i < n + 1) :
    value n x y z t i < n + 1 := by
  obtain ⟨hx, hy, hz, ht, hn⟩ := d
  unfold value
  split_ifs <;> omega

set_option maxHeartbeats 1600000 in
theorem compare (d : Sizes n x y z t) {i j : ℕ} (hij : i < j) (hj : j < n + 1) :
    value n x y z t i ≠ value n x y z t j ∧
    (value n x y z t j < value n x y z t i ↔ Edge n x y t i j) := by
  obtain ⟨hx, hy, hz, ht, hn⟩ := d
  unfold value Edge
  split_ifs <;> omega

theorem realize (d : Sizes n x y z t) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, (σ i).val = value n x y z t i.val := by
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    ⟨value n x y z t i.val, d.bounded i.isLt⟩
  have inj : Function.Injective f := by
    intro i j e
    have e' : value n x y z t i.val = value n x y z t j.val := congrArg Fin.val e
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact ((d.compare h j.isLt).1 e').elim
    · exact Fin.ext h
    · exact ((d.compare h i.isLt).1 e'.symm).elim
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, rfl⟩),
    fun _ => rfl⟩

theorem edges (d : Sizes n x y z t) {σ : Equiv.Perm (Fin (n + 1))}
    (hv : ∀ i, (σ i).val = value n x y z t i.val) (i j : Fin (n + 1)) :
    (i < j ∧ σ j < σ i) ↔ Edge n x y t i.val j.val := by
  by_cases hij : i < j
  · rw [and_iff_right hij, Fin.lt_def, hv, hv]
    exact (d.compare hij j.isLt).2
  · unfold Edge
    omega

/-- A middle descent in the left block is also a descent from every earlier
position. In the right block it is also a descent to every later position. -/
theorem avoids (d : Sizes n x y z t) {σ : Equiv.Perm (Fin (n + 1))}
    (hv : ∀ i, (σ i).val = value n x y z t i.val) : Avoids1324 σ := by
  rw [avoids_iff]
  rintro ⟨a, b, c, e, hab, hbc, hce, hac, hcb, hbe⟩
  have middle := (d.edges hv b c).1 ⟨hbc, hcb⟩
  have left : ¬ Edge n x y t a.val c.val :=
    fun h => (not_lt_of_ge hac.le) ((d.edges hv a c).2 h).2
  have right : ¬ Edge n x y t b.val e.val :=
    fun h => (not_lt_of_ge hbe.le) ((d.edges hv b e).2 h).2
  unfold Edge at middle left right
  omega

theorem count (d : Sizes n x y z t) {σ : Equiv.Perm (Fin (n + 1))}
    (hv : ∀ i, (σ i).val = value n x y z t i.val) :
    inversions σ = n - 1 + x * y + z * t := by
  classical
  have hn := d.total
  have hx := d.xpos
  have hy := d.ypos
  have hz := d.zpos
  have ht := d.tpos
  obtain ⟨J, hJ⟩ : ∃ J : Fin (n + 1), J.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Fin (n + 1), X.val = x := ⟨⟨x, by omega⟩, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (n + 1), Y.val = x + y := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin (n + 1), Z.val = x + y + 3 := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin (n + 1), T.val = n - t := ⟨⟨_, by omega⟩, rfl⟩
  let A := ({J} : Finset (Fin (n + 1))) ×ˢ Finset.Ioi J
  let B := (Finset.Iic X).erase J ×ˢ Finset.Ioc X Y
  let C := Finset.Ioc Z T ×ˢ Finset.Ioi T
  have ma : ∀ i j, (i, j) ∈ A ↔ i = J ∧ J < j := by
    intro i j
    simp only [A, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ioi]
  have mb : ∀ i j, (i, j) ∈ B ↔ (i ≠ J ∧ i ≤ X) ∧ X < j ∧ j ≤ Y := by
    intro i j
    simp only [B, Finset.mem_product, Finset.mem_erase, Finset.mem_Iic, Finset.mem_Ioc]
  have mc : ∀ i j, (i, j) ∈ C ↔ (Z < i ∧ i ≤ T) ∧ T < j := by
    intro i j
    simp only [C, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioi]
  have d₁ : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ ha hb
    exact (mb i j |>.mp hb).1.1 ((ma i j).mp ha).1
  have d₂ : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ hab hc
    rw [Finset.mem_union, ma, mb] at hab
    rw [mc] at hc
    omega
  have eq : (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
      ij.1 < ij.2 ∧ σ ij.2 < σ ij.1) = A ∪ B ∪ C := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, d.edges hv, Edge,
      Finset.mem_union, ma, mb, mc]
    omega
  have ca : A.card = n - 1 := by
    unfold A
    rw [Finset.card_product, Finset.card_singleton, one_mul, Fin.card_Ioi]
    omega
  have cb : B.card = x * y := by
    unfold B
    rw [Finset.card_product, Finset.card_erase_of_mem (by rw [Finset.mem_Iic]; omega),
      Fin.card_Iic, Fin.card_Ioc]
    congr 1
    omega
  have cc : C.card = z * t := by
    unfold C
    rw [Finset.card_product, Fin.card_Ioc, Fin.card_Ioi]
    congr 1 <;> omega
  unfold inversions
  rw [eq, Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁, ca, cb, cc]

end Sizes

/-! ### Reading the four parameters off the image -/

structure Trace {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (p a q : ℕ) : Prop where
  bound : q + 2 ≤ n
  second : ∀ i, i.val = 1 → (σ i).val = n
  last : ∀ i, i.val = n → 1 < (σ i).val
  first : ∀ i, i.val = 0 → (σ i).val + 1 = a
  zero : ∀ i, i.val = p → (σ i).val = 0
  next : ∀ i, i.val = q + 2 → (σ i).val + 1 = n

/-- Indecomposables for which none of the four extremal deletions
exposes a cut. This set is the source in both comparisons. -/
def residuals (n k : ℕ) : Set (Equiv.Perm (Fin n)) :=
  ({w : Equiv.Perm (Fin n) |
      (Avoids1324 w ∧ inversions w = k ∧
        ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧
            ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
         (∃ m : ℕ, 1 < m ∧ m < n ∧
            ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨
         (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
            ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨
         (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
            ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j))})

def Reserved {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : ℕ) : Prop :=
  (Avoids1324 σ ∧ inversions σ = k ∧ ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1),
    i.val < t ↔ (σ i).val < t) ∧ (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧ (∃ i : Fin (n + 1),
    (i.val ≤ 1 ∧ (σ i).val = n) ∨ (i.val = n ∧ (σ i).val ≤ 1))

theorem Reserved.inv {n k : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (h : Reserved σ k) : Reserved σ.symm k := by
  obtain ⟨⟨hav, hk, hc⟩, j, hj⟩ := h
  refine ⟨⟨(avoids_symm σ).2 hav, (inversions_symm σ).trans hk,
    fun h' => hc ((two_cut_symm σ).1 h')⟩, σ j, ?_⟩
  rw [Equiv.symm_apply_apply]
  rcases hj with ⟨e, f⟩ | ⟨e, f⟩
  · exact Or.inr ⟨f, e⟩
  · exact Or.inl ⟨f, e⟩

theorem Trace.reserved {n p a q : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (h : Trace σ p a q) (hav : Avoids1324 σ) : Reserved σ (inversions σ) := by
  have := h.bound
  obtain ⟨J, hJ⟩ : ∃ J : Fin (n + 1), J.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hv := h.second J hJ
  refine ⟨⟨hav, rfl, ?_⟩, J, Or.inl ⟨by omega, hv⟩⟩
  rintro ⟨u, v, hu, huv, hvn, -, cut⟩
  have := (cut J).1 (by omega)
  omega

theorem Trace.incompatible {n p a q p' a' q' : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (h : Trace σ p a q) (h' : Trace σ.symm p' a' q') : False := by
  have := h.bound
  obtain ⟨J, hJ⟩ : ∃ J : Fin (n + 1), J.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hh := h.last _ (h'.second J hJ)
  rw [Equiv.apply_symm_apply] at hh
  omega

theorem Trace.read {n : ℕ} {p q p' q' : Fin n} {a a' : ℕ}
    {σ : Equiv.Perm (Fin (n + 1))}
    (h : Trace σ p.val a q.val) (h' : Trace σ p'.val a' q'.val) :
    p.val = p'.val ∧ a = a' ∧ q.val = q'.val := by
  have ep : σ p.castSucc = σ p'.castSucc :=
    Fin.ext ((h.zero _ rfl).trans (h'.zero _ rfl).symm)
  have ep' : p.val = p'.val := congrArg (fun i : Fin (n + 1) => i.val) (σ.injective ep)
  have ea := h.first 0 rfl
  have ea' := h'.first 0 rfl
  have hq := h.bound
  have hq' := h'.bound
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), i.val = q.val + 2 := ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = q'.val + 2 := ⟨⟨_, by omega⟩, rfl⟩
  have e := h.next i hi
  have e' := h'.next j hj
  have eij : i = j := σ.injective (by omega)
  omega

/-- Subtracting one from each side removes precisely n-1 inversions. -/
theorem shorter {n p a r s : ℕ} (hp : 2 ≤ p) (ha : 2 ≤ a) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (ht : p + a + r + s = n + 1) :
    n - 1 + (p - 1) * (a - 1) + (r - 1) * (s - 1) = p * a + r * s := by
  have hp' : p = p - 1 + 1 := by omega
  have ha' : a = a - 1 + 1 := by omega
  have hr' : r = r - 1 + 1 := by omega
  have hs' : s = s - 1 + 1 := by omega
  have hn : n - 1 = (p - 1) + (a - 1) + (r - 1) + (s - 1) + 2 := by omega
  rw [hn]
  conv_rhs => rw [hp', ha', hr', hs']
  ring

theorem Box.encode {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}
    (h : Box 0 w F L p q) (north : ∃ i, i < p ∧ w L < w i) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Reserved σ (inversions w) ∧
      Trace σ p.val (w F).val q.val := by
  obtain ⟨hp, ha, -⟩ := h.corner north
  obtain ⟨hr, hs, -⟩ := h.right north
  have ht := h.perimeter north
  have hd : Sizes n (p.val - 1) ((w F).val - 1)
      (n - 1 - (w L).val - 1) (n - 1 - q.val - 1) :=
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨σ, hv⟩ := hd.realize
  have he : inversions σ = inversions w := by
    rw [hd.count hv, h.area north]
    exact shorter hp ha hr hs ht
  have tr : Trace σ p.val (w F).val q.val := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro i hi
      rw [hv]
      unfold value
      split_ifs <;> omega
  exact ⟨σ, he ▸ tr.reserved (hd.avoids hv), tr⟩

/-- Relation specifying an image, with the original endpoints existentially bound. -/
def Direct {n : ℕ} (w : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∃ F L p q, Box 0 w F L p q ∧ (∃ i, i < p ∧ w L < w i) ∧ Trace σ p.val (w F).val q.val

theorem Direct.unique {n : ℕ} {w v : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))}
    (h : Direct w σ) (h' : Direct v σ) : w = v := by
  obtain ⟨F, L, p, q, b, nw, t⟩ := h
  obtain ⟨F', L', p', q', b', nv, t'⟩ := h'
  have ef : F' = F := Fin.ext (b'.zero.trans b.zero.symm)
  have el : L' = L := Fin.ext (Nat.add_right_cancel (b'.top.trans b.top.symm))
  subst F'
  subst L'
  obtain ⟨ep, ea, eq⟩ := t.read t'
  exact b.unique b' nw nv ep ea eq

theorem Direct.disjoint {n : ℕ} {w v : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))}
    (h : Direct w σ) (h' : Direct v σ.symm) : False := by
  obtain ⟨_, _, _, _, -, -, t⟩ := h
  obtain ⟨_, _, _, _, -, -, t'⟩ := h'
  exact t.incompatible t'

theorem Hard.image {n : ℕ} {w : Equiv.Perm (Fin n)} (h : Hard 0 w) (hn : 1 ≤ n) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Reserved σ (inversions w) ∧
      (Direct w σ ∨ Direct w.symm σ.symm) := by
  obtain ⟨F, hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin n, L.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp only []; omega⟩
  have b := h.frame hF hL
  rcases b.north_or_inverse with nw | nv
  · obtain ⟨σ, hs, ht⟩ := b.encode nw
    exact ⟨σ, hs, Or.inl ⟨_, _, _, _, b, nw, ht⟩⟩
  · obtain ⟨σ, hs, ht⟩ := b.inv.encode nv
    rw [inversions_symm] at hs
    exact ⟨σ.symm, hs.inv, Or.inr ⟨_, _, _, _, b.inv, nv, ht⟩⟩

theorem injection {n k : ℕ} (hn : 1 ≤ n) (hk : k + 6 = 2 * n) :
    (residuals n k).ncard ≤ ({w : Equiv.Perm (Fin (n + 1)) | Reserved w k}).ncard := by
  classical
  have key : ∀ w ∈ (residuals n k), ∃ σ : Equiv.Perm (Fin (n + 1)), Reserved σ k ∧
      (Direct w σ ∨ Direct w.symm σ.symm) := by
    rintro w ⟨⟨hav, heq, hind⟩, nd⟩
    have hr : Hard 0 w := ⟨hav, hind, fun e => nd (Or.inl e),
      fun e => nd (Or.inr (Or.inl e)), fun e => nd (Or.inr (Or.inr (Or.inl e))),
      fun e => nd (Or.inr (Or.inr (Or.inr e))), by decide, by omega⟩
    rw [← heq]
    exact hr.image hn
  choose! f hf using key
  refine Set.ncard_le_ncard_of_injOn f (fun w hw => (hf w hw).1) ?_ (Set.toFinite _)
  intro w hw v hv e
  have d := (hf w hw).2
  have d' := (hf v hv).2
  rw [← e] at d'
  rcases d with d | d <;> rcases d' with d' | d'
  · exact d.unique d'
  · exact (d.disjoint d').elim
  · exact (d'.disjoint d).elim
  · have := d.unique d'
    rw [← Equiv.symm_symm w, this, Equiv.symm_symm]

/-! ### Defect two

We first orient a nonempty corner to the northwest. If there is no
southeastern point, the slack on one of the two sides vanishes. We
can thus use the tight-side argument to deduce that there is exactly
one northwestern point. When both corners are nonempty the product
term in the budget forces both to be singletons.
-/

section North
variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q : Fin n}

theorem Box.dry_fold (b : Box 1 w F L p q) (dry : (E w F q).card = 0) :
    (E ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F (w F).rev).card = 0 := by
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro x hx
  rw [memE, rc_apply, rc_apply, b.revF, b.maxpos, Fin.rev_lt_rev, Fin.rev_lt_iff] at hx
  have mem : w.symm x.rev ∈ E w F q := by
    rw [memE, Equiv.apply_symm_apply]
    exact ⟨hx.2, hx.1⟩
  have := Finset.card_pos.2 (show (E w F q).Nonempty from ⟨_, mem⟩)
  omega

theorem Box.flipN (b : Box 1 w F L p q) :
    (N ((Fin.revPerm.trans w.symm).trans Fin.revPerm) L (w L).rev).card = (N w L p).card := by
  symm
  apply Finset.card_bijective (fun i => (w i).rev) (Fin.revPerm.bijective.comp w.bijective)
  intro x
  rw [memN, memN, rc_apply, rc_apply, b.revL, b.minpos, Fin.rev_rev,
    Equiv.symm_apply_apply, Fin.rev_lt_rev, Fin.rev_lt_rev]
  exact and_comm

theorem Box.lossflip (b : Box 1 w F L p q) :
    loss ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev (w F).rev =
      loss ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev := by
  have hh := b.rev.invloss
  rw [rc_symm, rc_apply, rc_apply, b.revF, b.revL] at hh
  exact hh

theorem Box.rcN (b : Box 1 w F L p q) :
    (N ((Fin.revPerm.trans w).trans Fin.revPerm) L q.rev).card = (E w F q).card := by
  apply card_filter_rev
  intro x
  rw [rc_apply, rc_apply, b.revL, Fin.rev_lt_rev, Fin.lt_rev_iff]

theorem Box.rcE (b : Box 1 w F L p q) :
    (E ((Fin.revPerm.trans w).trans Fin.revPerm) F p.rev).card = (N w L p).card := by
  apply card_filter_rev
  intro x
  rw [rc_apply, rc_apply, b.revF, Fin.rev_lt_rev, Fin.rev_lt_iff]

theorem Box.uniqueN (b : Box 1 w F L p q) (dry : (E w F q).card = 0) :
    (N w L p).card = 1 := by
  have h := b.budget
  rw [dry, mul_zero, add_zero, ← b.lossflip] at h
  by_cases ht : loss w F L p q = 0
  · exact b.tight_unique dry ht
  · rw [← b.flipN]
    exact b.flip.tight_unique (b.dry_fold dry) (by omega)

theorem Box.invE (b : Box 1 w F L p q) : (E w.symm F (w L)).card = (N w L p).card := by
  symm
  apply Finset.card_bijective w w.bijective
  intro x
  rw [memN, memE, Equiv.symm_apply_apply, b.minpos]
  exact and_comm

end North

/-! ### The left side with one northwestern point

Write m for the number of western entries, s for the number of southern
entries, g for the gap from the northwestern point i to the minimum, and u
for the low entries strictly before i. All positions from the second through
i invert all g+s entries. The western entries also invert every southeastern
point. This lower bound accounts for the whole interior at defect two.
-/

structure Slice {n : ℕ} (w : Equiv.Perm (Fin n)) (F L p q i : Fin n) : Prop
    extends Box 1 w F L p q where
  single : N w L p = {i}

section SliceFacts
variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q i : Fin n}

def T (w : Equiv.Perm (Fin n)) (F p q i : Fin n) :=
  Finset.Ioo i p ∪ S w F p q

def Forced (w : Equiv.Perm (Fin n)) (F L p q i : Fin n) :=
  (Finset.Ioc F i ×ˢ T w F p q i) ∪ (M w F L p ×ˢ E w F q)

theorem memT (x : Fin n) : x ∈ T w F p q i ↔ (i < x ∧ x < p) ∨ x ∈ S w F p q := by
  rw [T, Finset.mem_union, Finset.mem_Ioo]

theorem memForced (x y : Fin n) : (x,y) ∈ Forced w F L p q i ↔
    ((F < x ∧ x ≤ i) ∧ y ∈ T w F p q i) ∨ (x ∈ M w F L p ∧ y ∈ E w F q) := by
  simp only [Forced, Finset.mem_union, Finset.mem_product, Finset.mem_Ioc]

namespace Slice

theorem nw (h : Slice w F L p q i) : i ∈ N w L p := by simp [h.single]
theorem ip (h : Slice w F L p q i) : i < p := ((memN i).1 h.nw).1
theorem big (h : Slice w F L p q i) : w L < w i := ((memN i).1 h.nw).2
theorem fi (h : Slice w F L p q i) : F < i := by
  have he : F ≠ i := fun e => (ne_of_lt (h.ab.trans h.big)) (congrArg w e)
  have := h.zero
  omega

theorem west (h : Slice w F L p q i) {x : Fin n} (hx : x ∈ M w F L p) :
    F < x ∧ x < i := by
  have hxi := h.before h.nw hx
  rw [memM] at hx
  have he : F ≠ x := fun e => (ne_of_lt hx.2.1) (congrArg w e)
  have := h.zero
  omega

theorem pre (h : Slice w F L p q i) {x : Fin n} (hx : F < x) (hxp : x < p) :
    w x < w F ↔ x ≠ i ∧ x ∉ M w F L p := by
  have he : x ∈ N w L p ↔ x = i := by rw [h.single, Finset.mem_singleton]
  rw [memN] at he
  rw [memM]
  have hne := w.injective.ne (ne_of_lt hx)
  have hne' := w.injective.ne (ne_of_lt (hxp.trans (h.pq.trans h.qlt)))
  have ha := h.ab
  omega

theorem gap (h : Slice w F L p q i) {y : Fin n} (hiy : i < y) (hyp : y < p) :
    w y < w F :=
  (h.pre (h.fi.trans hiy) hyp).2 ⟨ne_of_gt hiy,
    fun hy => (lt_asymm hiy (h.west hy).2)⟩

theorem below (h : Slice w F L p q i) {y : Fin n} (hy : y ∈ T w F p q i) :
    i < y ∧ y < q ∧ w y < w F ∧ y ≠ p := by
  rw [memT, memS] at hy
  rcases hy with ⟨a,b⟩ | ⟨a,b,c⟩
  · exact ⟨a, b.trans h.pq, h.gap a b, ne_of_lt b⟩
  · exact ⟨h.ip.trans a, b, c, ne_of_gt a⟩

theorem force (h : Slice w F L p q i) : Forced w F L p q i ⊆ Inner w F L p q := by
  rintro ⟨x,y⟩ hh
  rw [memForced] at hh
  rw [memInner]
  rcases hh with ⟨⟨hx,hxi⟩,hy⟩ | ⟨hx,hy⟩
  · obtain ⟨hiy, hyq, hyF, hyp⟩ := h.below hy
    have hyi := hyF.trans (h.ab.trans h.big)
    have hxy := lt_of_le_of_lt hxi hiy
    have hwi := w.injective.ne (ne_of_lt hxy)
    have hyx : w y < w x := by
      by_contra! hle
      have hxi' : x < i := lt_of_le_of_ne hxi (by intro e; rw [e] at hle; omega)
      have := h.peak
      have := w.injective.ne (ne_of_lt (hiy.trans hyq))
      exact (avoids_iff.1 h.av) ⟨x,i,y,q,hxi',hiy,hyq,by omega,hyi,by omega⟩
    exact ⟨⟨hxy,hyx,lt_of_le_of_lt hxi h.ip,hyF,fun e => lt_asymm hyq e.2⟩,ne_of_gt hx,hyp⟩
  · have := (h.west hx).1
    rw [memM] at hx
    rw [memE] at hy
    have := h.pq
    omega

theorem forced_size (h : Slice w F L p q i) :
    (Forced w F L p q i).card =
      i.val * ((S w F p q).card + (p.val - i.val - 1)) + (M w F L p).card * (E w F q).card := by
  have dis : Disjoint (Finset.Ioc F i ×ˢ T w F p q i) (M w F L p ×ˢ E w F q) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ ha hb
    have h₁ := (h.below (Finset.mem_product.1 ha).2).2.1
    have h₂ := ((memE y).1 (Finset.mem_product.1 hb).2).1
    exact lt_asymm h₁ h₂
  have d : Disjoint (Finset.Ioo i p) (S w F p q) := by
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    rw [Finset.mem_Ioo] at h₁
    rw [memS] at h₂
    omega
  rw [Forced, Finset.card_union_of_disjoint dis, Finset.card_product, Finset.card_product,
    Fin.card_Ioc, h.zero, Nat.sub_zero, T, Finset.card_union_of_disjoint d, Fin.card_Ioo,
    add_comm (p.val - i.val - 1)]

theorem m_le (h : Slice w F L p q i) : (M w F L p).card + 1 ≤ i.val := by
  have sub : M w F L p ⊆ Finset.Ioo F i :=
    fun _ e => Finset.mem_Ioo.2 (h.west e)
  have hh := Finset.card_le_card sub
  rw [Fin.card_Ioo, h.zero] at hh
  have := h.fi
  omega

theorem nonzero (h : Slice w F L p q i) (he : (E w F q).card = 0) :
    1 ≤ (S w F p q).card + (p.val - i.val - 1) := by
  have dry : ∀ j, q < j → ¬ w j < w F := by
    intro j h1 h2
    have := Finset.card_pos.2 (show (E w F q).Nonempty from ⟨j, (memE j).2 ⟨h1,h2⟩⟩)
    omega
  obtain ⟨v,j,hv,hwv,hvj,hjp,hwj⟩ := h.witness dry
  have ni : v ∈ N w L p := (memN _).2 ⟨hv,hwv⟩
  rw [h.single, Finset.mem_singleton] at ni
  subst v
  by_cases hj : j < p
  · omega
  have hn : j ≠ q := by
    intro e
    rw [e] at hwj
    exact lt_asymm hwj (h.ab.trans h.blt)
  have hq : j ≤ q := le_of_not_gt fun e => dry j e hwj
  have := Finset.card_pos.2 (show (S w F p q).Nonempty from
    ⟨j, (memS j).2 ⟨by omega, by omega, hwj⟩⟩)
  omega

theorem first_size (h : Slice w F L p q i) :
    (w F).val + (M w F L p).card + 1 = p.val + (S w F p q).card + (E w F q).card := by
  classical
  let A := Finset.Ioo F p \ insert i (M w F L p)
  let B := insert p (S w F p q)
  have sub : insert i (M w F L p) ⊆ Finset.Ioo F p := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Finset.mem_Ioo.2 ⟨h.fi,h.ip⟩
    · exact Finset.mem_Ioo.2 ⟨(h.west hx).1,(h.west hx).2.trans h.ip⟩
  have ca : A.card = p.val - 1 - ((M w F L p).card + 1) := by
    have hni : i ∉ M w F L p := fun e => lt_irrefl _ (h.west e).2
    rw [show A = Finset.Ioo F p \ insert i (M w F L p) from rfl, Finset.card_sdiff_of_subset sub,
      Finset.card_insert_of_notMem hni, Fin.card_Ioo, h.zero, Nat.sub_zero]
  have cb : B.card = (S w F p q).card + 1 := by
    unfold B
    rw [Finset.card_insert_of_notMem (by rw [memS]; omega)]
  have ma : ∀ x, x ∈ A ↔ F < x ∧ x < p ∧ w x < w F := by
    intro x
    rw [show A = Finset.Ioo F p \ insert i (M w F L p) from rfl, Finset.mem_sdiff,
      Finset.mem_Ioo, Finset.mem_insert]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,b,(h.pre a b).2 (by tauto)⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,b⟩, by have := (h.pre a b).1 c; tauto⟩
  have mb : ∀ x, x ∈ B ↔ x = p ∨ (p < x ∧ x < q ∧ w x < w F) := by
    intro x
    unfold B
    rw [Finset.mem_insert, memS]
  have hp := h.pq
  have d₁ : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x a b
    rw [ma] at a
    rw [mb] at b
    omega
  have d₂ : Disjoint (A ∪ B) (E w F q) := by
    rw [Finset.disjoint_left]
    intro x a b
    rw [Finset.mem_union,ma,mb] at a
    rw [memE] at b
    omega
  have union : A ∪ B ∪ E w F q = (Finset.univ.filter fun x => w x ∈ Finset.Iio (w F)) := by
    ext x
    rw [Finset.mem_union, Finset.mem_union, ma, mb, memE, Finset.mem_filter, Finset.mem_Iio]
    simp only [Finset.mem_univ, true_and]
    have := h.zero
    have := h.ppos
    have := h.bottom
    have := h.apos
    have := h.ab
    have := h.blt
    by_cases ex : x = F
    · subst x; omega
    by_cases ep : x = p
    · subst x; omega
    by_cases eq : x = q
    · subst x; omega
    omega
  have hc := congrArg Finset.card union
  rw [Finset.card_union_of_disjoint d₂, Finset.card_union_of_disjoint d₁, ca, cb,
    card_preimage, Fin.card_Iio] at hc
  have := h.m_le
  have := h.ip
  omega

theorem basic (h : Slice w F L p q i) (he : (E w F q).card = 0)
    (hg : p.val - i.val - 1 = 0) (hu : i.val = (M w F L p).card + 1) :
    Inner w F L p q ⊆ Forced w F L p q i := by
  have eq : M w F L p = Finset.Ioo F i := by
    apply Finset.eq_of_subset_of_card_le (fun _ hx => Finset.mem_Ioo.2 (h.west hx))
    rw [Fin.card_Ioo, h.zero]
    omega
  rintro ⟨x,y⟩ hh
  rw [memInner] at hh
  rw [memForced, memT, memS]
  obtain ⟨⟨hxy, hyx, hx, hy, -⟩, hxF, hyp⟩ := hh
  have hf := h.zero
  have hi := h.ip
  have hq := h.pq
  have heq : y ≠ q := by
    intro e
    rw [e] at hy
    exact lt_asymm hy (h.ab.trans h.blt)
  have hyq : y ≤ q := by
    by_contra! e
    have := Finset.card_pos.2 (show (E w F q).Nonempty from ⟨y,(memE y).2 ⟨e, hy⟩⟩)
    omega
  by_cases hy' : y < p
  · have hh' := (h.pre (show F < y by omega) hy').1 hy
    rw [eq, Finset.mem_Ioo] at hh'
    omega
  · omega

end Slice
end SliceFacts

/-! ### Equality in the interior count

Here v is the southeastern count and e is the slack on this side.
There are (m + 1 + u)(s + g) + mv forced pairs and s + m + e pairs in all.
The budget gives e + v ≤ 1. In the case v = g = u = 0, the absence of
any additional pairs follows from `Slice.basic`. The inequality in the
remaining cases forces equality, and leaves just the profiles below.
-/

def Profile (m s u g v e : ℕ) : Prop :=
  (v = 0 ∧ e = 0 ∧ g = 0 ∧ u = 0 ∧ 1 ≤ s ∧ (m = 0 ∨ s = 1)) ∨
  (v = 0 ∧ e = 1 ∧
    ((g = 0 ∧ u = 0 ∧ m = 1 ∧ s = 2) ∨
     (g = 1 ∧ u = 0 ∧ (m = 0 ∨ s = 0)) ∨
     (g = 0 ∧ u = 1 ∧ s = 1))) ∨
  (v = 1 ∧ e = 0 ∧ g = 0 ∧ (s = 0 ∨ (m = 0 ∧ u = 0)))

theorem profile_arith {m s u g v e : ℕ} (hcap : e + v ≤ 1) (hs : v = 0 → 1 ≤ s + g)
    (hlo : (m + 1 + u) * (s + g) + m * v ≤ s + m + e)
    (hplain : v = 0 → g = 0 → u = 0 → s + m + e ≤ (m + 1 + u) * (s + g) + m * v) :
    Profile m s u g v e ∧ (s + m + e ≤ (m + 1 + u) * (s + g) + m * v) := by
  unfold Profile
  by_cases hv : v = 0
  · have hs' := hs hv
    by_cases h : g = 0 ∧ u = 0
    · obtain ⟨hg, hu⟩ := h
      have hh := hplain hv hg hu
      refine ⟨?_, hh⟩
      have eq : m * (s - 1) = e := by
        have h1 : s - 1 + 1 = s := by omega
        subst u g v
        nlinarith [congrArg (fun x => m * x) h1]
      rcases (show e = 0 ∨ e = 1 by omega) with he | he
      · rw [he, Nat.mul_eq_zero] at eq
        omega
      · rw [he] at eq
        have hm : 0 < m := by by_contra! h'; rw [show m = 0 by omega, zero_mul] at eq; omega
        have ht : 0 < s - 1 := by by_contra! h'; rw [show s - 1 = 0 by omega, mul_zero] at eq; omega
        have ha := Nat.mul_le_mul_left m (show 1 ≤ s - 1 from ht)
        have hb := Nat.mul_le_mul_right (s - 1) (show 1 ≤ m from hm)
        rw [mul_one] at ha
        rw [one_mul] at hb
        omega
    · have hp : (m + u) * 1 ≤ (m + u) * (s + g) := Nat.mul_le_mul_left _ hs'
      have h' : s + m + (g + u) ≤ (m + 1 + u) * (s + g) + m * v := by
        nlinarith
      have he : e = 1 := by omega
      refine ⟨?_, by omega⟩
      rcases (show (g = 1 ∧ u = 0) ∨ (g = 0 ∧ u = 1) by omega) with
        ⟨hg,hu⟩ | ⟨hg,hu⟩
      · have : m * s = 0 := by subst g u v e; nlinarith
        rw [Nat.mul_eq_zero] at this
        omega
      · have : s = 1 := by
          subst g u v e
          have hm := Nat.mul_le_mul_left m hs'
          nlinarith
        omega
  · have hv' : v = 1 := by omega
    have he : e = 0 := by omega
    subst v e
    have hg : g = 0 := by nlinarith
    have hms : (m + u) * s = 0 := by subst g; nlinarith
    rw [Nat.mul_eq_zero] at hms
    exact ⟨by omega, by nlinarith⟩

namespace Slice
variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q i : Fin n}

theorem exact_count (h : Slice w F L p q i) :
    Profile (M w F L p).card (S w F p q).card (i.val - 1 - (M w F L p).card)
      (p.val - i.val - 1) (E w F q).card (loss w F L p q) ∧
    Inner w F L p q = Forced w F L p q i := by
  have hc := h.budget
  rw [h.single, Finset.card_singleton, one_mul] at hc
  have hi := h.m_le
  have eq : (M w F L p).card + 1 + (i.val - 1 - (M w F L p).card) = i.val := by omega
  have hl := Finset.card_le_card h.force
  rw [h.forced_size, h.sidebudget.2] at hl
  have a := profile_arith (m := (M w F L p).card) (s := (S w F p q).card)
    (u := i.val - 1 - (M w F L p).card) (g := p.val - i.val - 1)
    (v := (E w F q).card) (e := loss w F L p q) (by omega) h.nonzero
    (by rw [eq]; exact hl) (by
      intro v g u
      rw [eq, ← h.forced_size, ← h.sidebudget.2]
      exact Finset.card_le_card (h.basic v g (by omega)))
  refine ⟨a.1, (Finset.eq_of_subset_of_card_le h.force ?_).symm⟩
  rw [h.forced_size, h.sidebudget.2]
  have hh := a.2
  rw [eq] at hh
  exact hh

theorem west_right (h : Slice w F L p q i) {x y : Fin n}
    (hx : x ∈ M w F L p) (hxy : x < y) (hy : y < i) : y ∈ M w F L p := by
  by_contra he
  have hyF := (h.pre ((h.west hx).1.trans hxy) (hy.trans h.ip)).2 ⟨ne_of_lt hy, he⟩
  have hyx := hyF.trans ((memM _).1 hx).2.1
  have hp := h.ip
  have hq := h.pq
  have hw := (h.west hx).1
  have hh : (x,y) ∈ Inner w F L p q := (memInner x y).2 (by omega)
  rw [h.exact_count.2, memForced, memT, memS, memE] at hh
  omega

theorem west_iff (h : Slice w F L p q i) (x : Fin n) :
    x ∈ M w F L p ↔ i.val ≤ x.val + (M w F L p).card ∧ x < i := by
  constructor
  · intro hx
    have hs : Finset.Ico x i ⊆ M w F L p := by
      intro y hy
      obtain ⟨a,b⟩ := Finset.mem_Ico.1 hy
      rcases eq_or_lt_of_le a with rfl | e
      · exact hx
      · exact h.west_right hx e b
    have := Finset.card_le_card hs
    rw [Fin.card_Ico] at this
    exact ⟨by omega, (h.west hx).2⟩
  · rintro ⟨hh,hx⟩
    by_contra he
    have hs : M w F L p ⊆ Finset.Ioo x i := by
      intro y hy
      refine Finset.mem_Ioo.2 ⟨?_, (h.west hy).2⟩
      rcases lt_trichotomy y x with h' | rfl | h'
      · exact (he (h.west_right hy h' hx)).elim
      · exact (he hy).elim
      · exact h'
    have := Finset.card_le_card hs
    rw [Fin.card_Ioo] at this
    omega

theorem south_iff (h : Slice w F L p q i) (x : Fin n) :
    x ∈ S w F p q ↔ p < x ∧ x.val ≤ p.val + (S w F p q).card := by
  have aux : ∀ y z, y ∈ S w F p q → p < z → z < y → z ∈ S w F p q := by
    intro y z hy hz hzy
    rw [memS] at hy ⊢
    refine ⟨hz, hzy.trans hy.2.1, ?_⟩
    by_contra! hle
    have := h.small_before_peak hzy (lt_of_lt_of_le hy.2.2 hle) hy.2.1.le
    omega
  constructor
  · intro hx
    have hs : Finset.Ioc p x ⊆ S w F p q := by
      intro y hy
      obtain ⟨a,b⟩ := Finset.mem_Ioc.1 hy
      rcases eq_or_lt_of_le b with rfl | e
      · exact hx
      · exact aux x y hx a e
    have := Finset.card_le_card hs
    rw [Fin.card_Ioc] at this
    exact ⟨((memS _).1 hx).1, by omega⟩
  · rintro ⟨hx,hh⟩
    by_contra he
    have hs : S w F p q ⊆ Finset.Ioo p x := by
      intro y hy
      refine Finset.mem_Ioo.2 ⟨((memS _).1 hy).1, ?_⟩
      rcases lt_trichotomy x y with h' | rfl | h'
      · exact (he (aux y x hy hx h')).elim
      · exact (he hy).elim
      · exact h'
    have := Finset.card_le_card hs
    rw [Fin.card_Ioo] at this
    omega

theorem low_iff (h : Slice w F L p q i) (x : Fin n) :
    w x < w F ↔ (F < x ∧ x < p ∧ x ≠ i ∧ x ∉ M w F L p) ∨ x = p ∨
      x ∈ S w F p q ∨ x ∈ E w F q := by
  rw [memS, memE]
  have := h.zero
  have := h.bottom
  have := h.apos
  have := h.ab
  have := h.blt
  have := h.ppos
  have := h.pq
  by_cases ex : x = F
  · subst x; omega
  by_cases ex' : x = p
  · subst x; omega
  by_cases ex'' : x = q
  · subst x; omega
  by_cases hx : x < p
  · rw [h.pre (show F < x by omega) hx]
    have hfx : F < x := by omega
    have hpx : ¬ p < x := by omega
    have hqx : ¬ q < x := by omega
    simp [hfx, hx, ex', hpx, hqx]
  · omega

/-- A low entry before the northwestern point lies below every
southeastern entry. Otherwise it would give an extra interior inversion. -/
theorem low_before
    (h : Slice w F L p q i) (hu : 0 < i.val - 1 - (M w F L p).card)
    {y : Fin n} (hy : y ∈ E w F q) : ∃ x, x.val = 1 ∧ x < i ∧ w x < w y := by
  have hF := h.zero
  have hi := h.ip
  have hp := h.pq
  obtain ⟨x,hx⟩ : ∃ x : Fin n, x.val = 1 := ⟨⟨1,by omega⟩,rfl⟩
  have hlow : x ∉ M w F L p := by rw [h.west_iff]; omega
  have hxw := (h.pre (show F < x by omega) (show x < p by omega)).2 ⟨by omega,hlow⟩
  have hy' := (memE y).1 hy
  have hne := w.injective.ne (show x ≠ y by omega)
  have ha := h.ab
  refine ⟨x, hx, by omega, ?_⟩
  by_contra! hge
  have hh : (x,y) ∈ Inner w F L p q := (memInner x y).2 (by omega)
  rw [h.exact_count.2, memForced, memT, memS] at hh
  rcases hh with hh | hh
  · omega
  · exact hlow hh.1

/-- In the presence of a southeastern point, a western point rules out every
low position before i. Otherwise those three points and the last position
form the forbidden pattern. -/
theorem west_or_low (h : Slice w F L p q i) (he : (E w F q).card = 1) :
    (M w F L p).card = 0 ∨ i.val = (M w F L p).card + 1 := by
  have hm := h.m_le
  by_contra! hn
  obtain ⟨x,hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
  obtain ⟨y,hy⟩ := Finset.card_pos.1 (show 0 < (E w F q).card by omega)
  have hF := h.zero
  have hi := h.ip
  have hp := h.pq
  have hl := h.top
  have hw := h.west hx
  obtain ⟨u,hu,-,huy⟩ := h.low_before (by omega) hy
  rw [memE] at hy
  rw [memM] at hx
  have ha := h.ab
  have hux : u ≠ x := fun e => (ne_of_lt (huy.trans (hy.2.trans hx.2.1))) (congrArg w e)
  have hyL : y ≠ L := by intro e; rw [e] at hy; omega
  exact (avoids_iff.1 h.av) ⟨u,x,y,L,by omega,by omega,by omega,huy,by omega,hx.2.2⟩

end Slice

/-! ### Each pair of profiles specifies at most one permutation -/

structure Tile where
  m : ℕ
  s : ℕ
  u : ℕ
  g : ℕ

def Tile.len (d : Tile) := d.m + d.s + d.u + d.g

def tile {n : ℕ} (w : Equiv.Perm (Fin n)) (F L p q i : Fin n) : Tile :=
  ⟨(M w F L p).card, (S w F p q).card, i.val - 1 - (M w F L p).card, p.val - i.val - 1⟩

section Reading
variable {n : ℕ} {w v : Equiv.Perm (Fin n)} {F L p q i p' q' i' : Fin n}

theorem Box.flipweight (b : Box 1 w F L p q) :
    weight ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev (w F).rev =
      weight ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev := by
  have inv : ∀ {w : Equiv.Perm (Fin n)} {p q : Fin n}, Box 1 w F L p q →
      weight w.symm F L (w F) (w L) = weight w F L p q := by
    intro w p q h
    have hS : (S w.symm F (w F) (w L)).card = (M w F L p).card := by
      symm
      apply Finset.card_bijective w w.bijective
      intro i
      rw [memM, memS, Equiv.symm_apply_apply, h.minpos]
      tauto
    have hM : (M w.symm F L (w F)).card = (S w F p q).card := by
      symm
      apply Finset.card_bijective w w.bijective
      intro i
      rw [memS, memM, Equiv.symm_apply_apply, h.minpos, h.maxpos]
      tauto
    unfold weight
    rw [hS, hM, h.minpos]
    have := h.ppos
    have := h.apos
    omega
  have hh := inv b.rev
  rw [rc_symm, rc_apply, rc_apply, b.revF, b.revL] at hh
  exact hh

theorem Box.split_side (b : Box 1 w F L p q) (x y : Fin n) :
    (x,y) ∈ Side w F L p q ↔
    (x = F ∧ w y < w F) ∨ (F < x ∧ x < p ∧ y = p) ∨ (x,y) ∈ Inner w F L p q := by
  rw [memSide, memInner]
  have := b.zero
  have := b.bottom
  have := b.ab
  have := b.pq
  have := b.apos
  have := b.ppos
  constructor
  · intro h; omega
  · rintro (⟨rfl, e⟩ | ⟨-, e, rfl⟩ | ⟨h, -⟩)
    · have hne : y ≠ x := fun f => (ne_of_lt e) (congrArg w f)
      omega
    · have := w.injective.ne (ne_of_lt e)
      omega
    · exact h

theorem Slice.info (h : Slice w F L p q i) :
    let d := tile w F L p q i
    i.val = d.m + d.u + 1 ∧ p.val = d.m + d.u + d.g + 2 ∧
    (w F).val = d.s + d.u + d.g + (E w F q).card + 1 ∧
    weight w F L p q = 2 * d.len + 2 + (E w F q).card := by
  have := h.first_size
  have := h.m_le
  have := h.ip
  dsimp only [tile, weight, Tile.len]
  omega

theorem Slice.same (a : Slice w F L p q i) (b : Slice v F L p' q' i')
    (hd : tile w F L p q i = tile v F L p' q' i') :
    p = p' ∧ i = i' ∧ M w F L p = M v F L p' ∧ S w F p q = S v F p' q' := by
  have ai := a.info
  rw [hd] at ai
  have bi := b.info
  have hi : i = i' := Fin.ext (ai.1.trans bi.1.symm)
  have hp : p = p' := Fin.ext (ai.2.1.trans bi.2.1.symm)
  have hm : (M w F L p).card = (M v F L p').card := congrArg Tile.m hd
  have hs : (S w F p q).card = (S v F p' q').card := congrArg Tile.s hd
  refine ⟨hp, hi, ?_, ?_⟩
  · ext x
    rw [a.west_iff, b.west_iff, hm, hi]
  · ext x
    rw [a.south_iff, b.south_iff, hs, hp]

theorem Slice.read_side (a : Slice w F L p q i) (b : Slice v F L p' q' i')
    (hd : tile w F L p q i = tile v F L p' q' i') (he : E w F q = E v F q') :
    Side w F L p q = Side v F L p' q' := by
  obtain ⟨hp,hi,hm,hs⟩ := a.same b hd
  ext ⟨x,y⟩
  rw [a.split_side, b.split_side, a.low_iff, b.low_iff, a.exact_count.2, b.exact_count.2]
  unfold Forced T
  rw [hm, hs, he, hi, hp]

theorem Slice.above_last (a : Slice w F L p q i) (post : ∀ x, q < x → w x ≤ w L)
    (x : Fin n) :
    w L < w x ↔ x = i ∨ (p < x ∧ x ≤ q ∧ x ∉ S w F p q) := by
  have en : x < p ∧ w L < w x ↔ x = i := by
    rw [← memN, a.single, Finset.mem_singleton]
  have := a.big
  have := a.ip
  have := a.pq
  have := a.ab
  rw [memS]
  rcases lt_trichotomy x p with h | rfl | h
  · omega
  · have := a.bottom
    omega
  · rcases lt_trichotomy x q with e | e | e
    · have := a.middle x h e
      omega
    · subst x
      have := a.blt
      omega
    · have := post x e
      omega

theorem Box.clean_right (b : Box 1 w F L p q) (dry : (E w F q).card = 0)
    (ht : loss ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev (w F).rev = 0) : ∀ x,
      q < x → w x ≤ w L := by
  have hc := b.dry_fold dry
  obtain ⟨j,hj⟩ := Finset.card_eq_one.1 (b.flip.uniqueN hc)
  have a : Slice ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev (w F).rev j := ⟨b.flip,hj⟩
  have ha := a.exact_count.1
  unfold Profile at ha
  have hf := a.ip
  have hm := a.m_le
  have hfull : M ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev = Finset.Ioo F j := by
    apply Finset.eq_of_subset_of_card_le (fun _ hx => Finset.mem_Ioo.2 (a.west hx))
    rw [Fin.card_Ioo, b.zero]
    omega
  intro x hx
  by_contra! hbig
  have hl : ((Fin.revPerm.trans w.symm).trans Fin.revPerm) (w x).rev <
      ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F := by
    rw [rc_apply, rc_apply, b.revF, b.maxpos, Fin.rev_rev, Equiv.symm_apply_apply]
    exact Fin.rev_lt_rev.2 hx
  have hp' := Fin.rev_lt_rev.2 hbig
  have hne : (w x).rev ≠ F :=
      fun e => (ne_of_lt hl) (congrArg ((Fin.revPerm.trans w.symm).trans Fin.revPerm) e)
  have := b.zero
  have hh := (a.pre (show F < (w x).rev by omega) hp').1 hl
  rw [hfull, Finset.mem_Ioo] at hh
  omega

theorem Box.whole (b : Box 1 w F L p q) (dry : (E w F q).card = 0)
    (post : ∀ x, q < x → w x ≤ w L) (x y : Fin n) :
    (x < y ∧ w y < w x) ↔ (x,y) ∈ Side w F L p q ∨ (w L < w x ∧ q < y) := by
  have ee : y ∉ E w F q := by rw [Finset.card_eq_zero.1 dry]; simp
  constructor
  · intro hh
    rcases (b.cover x y).1 hh with h | h | h
    · exact Or.inl h
    · simp only [memSide, rc_apply, b.revF, b.revL, Fin.rev_rev, Fin.rev_lt_rev] at h
      exact Or.inr ⟨h.2.2.2.1,h.2.2.1⟩
    · exact (ee h.2).elim
  · rintro (hh | ⟨hh,hq⟩)
    · rw [memSide] at hh
      exact ⟨hh.1,hh.2.1⟩
    · have hx : x ≤ q := le_of_not_gt fun e => not_le_of_gt hh (post x e)
      exact ⟨lt_of_le_of_lt hx hq, lt_of_le_of_lt (post y hq) hh⟩

end Reading

/-! ### Orienting the unit of slack

If only one corner is occupied, inversion puts it in the northwest. Transpose
in the other diagonal if needed to put the unit of slack on the left. If
both corners are occupied they are singletons and both sides are tight.
-/

section Pairs
variable {n : ℕ}

def Solo (w : Equiv.Perm (Fin n)) (d e : Tile) : Prop :=
  ∃ F L p q i j, Slice w F L p q i ∧ Slice ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev
    (w F).rev j ∧
    (E w F q).card = 0 ∧ loss w F L p q = 1 ∧
    tile w F L p q i = d ∧ tile ((Fin.revPerm.trans w.symm).trans Fin.revPerm) F L (w L).rev
      (w F).rev j = e

def Twin (w : Equiv.Perm (Fin n)) (d e : Tile) : Prop :=
  ∃ F L p q i j, Slice w F L p q i ∧ Slice ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev j ∧
    tile w F L p q i = d ∧ tile ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev j = e

variable {w v : Equiv.Perm (Fin n)} {F L p q : Fin n} {d e : Tile}

theorem Box.both_zero (b : Box 1 w F L p q) (ne : (N w L p).card ≠ 0)
    (ee : (E w F q).card ≠ 0) : (N w L p).card = 1 ∧ (E w F q).card = 1 := by
  have ha := b.budget
  have h₁ := Nat.mul_le_mul_left (N w L p).card (show 1 ≤ (E w F q).card by omega)
  have h₂ := Nat.mul_le_mul_right (E w F q).card (show 1 ≤ (N w L p).card by omega)
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  omega

theorem Box.only_left (b : Box 1 w F L p q) (dry : (E w F q).card = 0)
    (ht : loss w F L p q = 1) : ∃ d e, Solo w d e := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.1 (b.uniqueN dry)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.1 (b.flip.uniqueN (b.dry_fold dry))
  exact ⟨_,_,F,L,p,q,i,j,⟨b,hi⟩,⟨b.flip,hj⟩,dry,ht,rfl,rfl⟩

theorem Box.orient (b : Box 1 w F L p q) (dry : (E w F q).card = 0) :
    (∃ d e, Solo w d e) ∨ ∃ d e, Solo ((Fin.revPerm.trans w.symm).trans Fin.revPerm) d e := by
  have hh := b.budget
  rw [dry, mul_zero, ← b.lossflip] at hh
  by_cases ht : loss w F L p q = 1
  · exact Or.inl (b.only_left dry ht)
  · exact Or.inr (b.flip.only_left (b.dry_fold dry) (by omega))

theorem Hard.orient (h : Hard 1 w) :
    (∃ d e, Twin w d e) ∨ (∃ d e, Solo w d e) ∨
      (∃ d e, Solo ((Fin.revPerm.trans w.symm).trans Fin.revPerm) d e) ∨
    (∃ d e, Solo w.symm d e) ∨ (∃ d e, Solo ((Fin.revPerm.trans w).trans Fin.revPerm) d e) := by
  have := h.eqn
  obtain ⟨F,hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0,by omega⟩,rfl⟩
  obtain ⟨L,hL⟩ : ∃ L : Fin n, L.val + 1 = n := ⟨⟨n - 1,by omega⟩,by simp only []; omega⟩
  have b := h.frame hF hL
  by_cases he : (E w F (w.symm L)).card = 0
  · rcases b.orient he with hh | hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl hh))
  by_cases hn : (N w L (w.symm F)).card = 0
  · have hh := b.inv.orient (b.invE.trans hn)
    rw [Equiv.symm_symm] at hh
    exact Or.inr (Or.inr (Or.inr hh))
  obtain ⟨h₁,h₂⟩ := b.both_zero hn he
  obtain ⟨i,hi⟩ := Finset.card_eq_one.1 h₁
  obtain ⟨j,hj⟩ := Finset.card_eq_one.1 (b.rcN.trans h₂)
  exact Or.inl ⟨_,_,F,L,_,_,i,j,⟨b,hi⟩,⟨b.rev,hj⟩,rfl,rfl⟩

theorem Solo.unique (a : Solo w d e) (b : Solo v d e) : w = v := by
  obtain ⟨F,L,p,q,i,j,a,a',ha,la,rfl,rfl⟩ := a
  obtain ⟨F',L',p',q',i',j',b,b',hb,lb,hd,he⟩ := b
  have ef : F' = F := Fin.ext (b.zero.trans a.zero.symm)
  have el : L' = L := Fin.ext (Nat.add_right_cancel (b.top.trans a.top.symm))
  subst F'
  subst L'
  have hs := a.same b hd.symm
  have hp := hs.1
  have hi := hs.2.1
  have hS := hs.2.2.2
  have hl := a.read_side b hd.symm ((Finset.card_eq_zero.1 ha).trans (Finset.card_eq_zero.1 hb).symm)
  have hq : q = q' := by
    have ax := a'.info.2.2.1
    have bx := b'.info.2.2.1
    rw [he, rc_apply, b.revF, b.maxpos, b.dry_fold hb] at bx
    rw [rc_apply, a.revF, a.maxpos, a.dry_fold ha] at ax
    exact Fin.rev_injective (Fin.ext (ax.trans bx.symm))
  have az := a.budget
  have bz := b.budget
  rw [← a.lossflip, ha, la, mul_zero] at az
  rw [← b.lossflip, hb, lb, mul_zero] at bz
  have ap := a.clean_right ha (by omega)
  have bp := b.clean_right hb (by omega)
  apply ext_by_inversions
  intro x y
  rw [a.whole ha ap, b.whole hb bp, a.above_last ap, b.above_last bp, hl, hS, hi, hp, hq]

theorem Box.dual_corner (b : Box 1 w F L p q) (x : Fin n) :
    x ∈ E w F q ↔ x.rev ∈ N ((Fin.revPerm.trans w).trans Fin.revPerm) L q.rev := by
  rw [memE, memN, rc_apply, rc_apply, b.revL, Fin.rev_rev, Fin.rev_lt_rev, Fin.rev_lt_rev]

theorem Twin.unique (a : Twin w d e) (b : Twin v d e) : w = v := by
  obtain ⟨F,L,p,q,i,j,a,a',rfl,rfl⟩ := a
  obtain ⟨F',L',p',q',i',j',b,b',hd,he⟩ := b
  have ef : F' = F := Fin.ext (b.zero.trans a.zero.symm)
  have el : L' = L := Fin.ext (Nat.add_right_cancel (b.top.trans a.top.symm))
  subst F'
  subst L'
  have hi := (a.same b hd.symm).2.1
  have hj := (a'.same b' he.symm).2.1
  have hn : N w L p = N v L p' := by rw [a.single,b.single,hi]
  have het : E w F q = E v F q' := by
    ext x
    rw [a.dual_corner,b.dual_corner,a'.single,b'.single,hj]
  have het' : E ((Fin.revPerm.trans w).trans Fin.revPerm) F p.rev =
      E ((Fin.revPerm.trans v).trans Fin.revPerm) F p'.rev := by
    ext x
    rw [a'.dual_corner,b'.dual_corner,rc_rc,rc_rc,Fin.rev_rev,Fin.rev_rev,hn]
  have hl := a.read_side b hd.symm het
  have hr := a'.read_side b' he.symm het'
  apply ext_by_inversions
  intro x y
  rw [a.cover, b.cover, hl, hr, hn, het]

end Pairs

/-- Two positive u parameters would give the forbidden pattern with the
northwestern and southeastern points as its middle descent. Thus at most
eight of the nine pairs of positive-width profiles occur. -/
theorem Slice.no_double {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q i j : Fin n}
    (h : Slice w F L p q i) (h' : Slice ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev p.rev j)
    (hu : 0 < i.val - 1 - (M w F L p).card)
    (hv : 0 < j.val - 1 - (M ((Fin.revPerm.trans w).trans Fin.revPerm) F L q.rev).card) : False := by
  have he : j.rev ∈ E w F q := by rw [h.dual_corner, Fin.rev_rev]; exact h'.nw
  have he' : i.rev ∈ E ((Fin.revPerm.trans w).trans Fin.revPerm) F p.rev := by
    rw [h'.dual_corner, rc_rc, Fin.rev_rev, Fin.rev_rev]
    exact h.nw
  obtain ⟨x,-,hx,hxw⟩ := h.low_before hu he
  obtain ⟨y,-,hy,hyw⟩ := h'.low_before hv he'
  rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_lt_rev] at hyw
  have hy' : j.rev < y.rev := Fin.rev_lt_rev.2 hy
  rw [memE] at he
  exact (avoids_iff.1 h.av) ⟨x,i,j.rev,y.rev,hx,h.ip.trans (h.pq.trans he.1),hy',
    hxw,he.2.trans (h.ab.trans h.big),hyw⟩

/-! ### A linear upper bound from the profiles

A side is called dry when the opposite corner is empty.
At fixed width each tight dry side has at most two choices. The exceptional
side has three choices and a fourth at width two. When both corners are
occupied there are at most three choices on each side. The explicit ranks
below also handle the short lengths, where some widths are absent.
The combined bound is zero below length six. At lengths six through nine
it is 1, 10, 34 and 70, respectively. From length ten onward it is
32n - 214. We only prove the upper bound, which suffices for comparison.
-/

def clean (l j : ℕ) : Tile :=
  if j = 0 then ⟨0,l + 1,0,0⟩ else ⟨l,1,0,0⟩

def extra (l j : ℕ) : Tile :=
  if j = 0 then ⟨0,l,0,1⟩ else if j = 1 then ⟨l,0,0,1⟩
  else if j = 2 then ⟨l - 1,1,1,0⟩ else ⟨1,2,0,0⟩

def shared (l j : ℕ) : Tile :=
  if j = 0 then ⟨0,l,0,0⟩ else if j = 1 then ⟨l,0,0,0⟩ else ⟨0,0,l,0⟩

section Rank
variable {n : ℕ} {w : Equiv.Perm (Fin n)} {F L p q i : Fin n}

theorem Slice.clean_code (h : Slice w F L p q i)
    (hv : (E w F q).card = 0) (he : loss w F L p q = 0) :
    ∃ l j, weight w F L p q = 2 * l + 4 ∧ j ≤ 1 ∧ (l = 0 → j = 0) ∧
      tile w F L p q i = clean l j := by
  have hc := h.exact_count.1
  unfold Profile at hc
  have hi := h.info.2.2.2
  unfold Tile.len at hi
  dsimp only [tile] at hi
  let m := (M w F L p).card
  let s := (S w F p q).card
  by_cases hm : (M w F L p).card = 0
  · refine ⟨s - 1,0,?_,by omega,by omega,?_⟩
    · unfold s; omega
    · simp only [tile, clean, if_pos, Tile.mk.injEq, s]; omega
  · refine ⟨m,1,?_,by omega,?_,?_⟩
    · unfold m; omega
    · unfold m; omega
    · simp [tile, clean, m, -Finset.card_eq_zero]; omega

theorem Slice.extra_code (h : Slice w F L p q i)
    (hv : (E w F q).card = 0) (he : loss w F L p q = 1) :
    ∃ l j, weight w F L p q = 2 * l + 4 ∧ j ≤ 3 ∧ (j = 3 → l = 2) ∧
      (l = 0 → j = 0) ∧ tile w F L p q i = extra l j := by
  have hc := h.exact_count.1
  unfold Profile at hc
  have hi := h.info.2.2.2
  unfold Tile.len at hi
  dsimp only [tile] at hi
  by_cases hg : p.val - i.val - 1 = 1
  · by_cases hm : (M w F L p).card = 0
    · refine ⟨(S w F p q).card,0,by omega,by omega,by omega,by omega,?_⟩
      simp [tile, extra, -Finset.card_eq_zero]; omega
    · refine ⟨(M w F L p).card,1,by omega,by omega,by omega,by omega,?_⟩
      simp [tile, extra, -Finset.card_eq_zero]; omega
  · by_cases hu : i.val - 1 - (M w F L p).card = 1
    · refine ⟨(M w F L p).card + 1,2,by omega,by omega,by omega,by omega,?_⟩
      simp [tile, extra, -Finset.card_eq_zero]; omega
    · refine ⟨2,3,by omega,by omega,by omega,by omega,?_⟩
      simp [tile, extra, -Finset.card_eq_zero]; omega

theorem Slice.shared_code (h : Slice w F L p q i)
    (hv : (E w F q).card = 1) :
    ∃ l j, weight w F L p q = 2 * l + 3 ∧ j ≤ 2 ∧ (l = 0 → j = 0) ∧
      tile w F L p q i = shared l j := by
  have hc := h.exact_count.1
  unfold Profile at hc
  have hi := h.info.2.2.2
  unfold Tile.len at hi
  dsimp only [tile] at hi
  have hw := h.west_or_low hv
  by_cases hm : (M w F L p).card = 0
  · by_cases hu : i.val - 1 - (M w F L p).card = 0
    · refine ⟨(S w F p q).card,0,by omega,by omega,by omega,?_⟩
      simp [tile, shared, -Finset.card_eq_zero]; omega
    · refine ⟨i.val - 1 - (M w F L p).card,2,by omega,by omega,by omega,?_⟩
      simp [tile, shared, -Finset.card_eq_zero]; omega
  · refine ⟨(M w F L p).card,1,by omega,by omega,by omega,?_⟩
    simp [tile, shared, -Finset.card_eq_zero]; omega

def soloCap (n : ℕ) :=
  if n < 7 then 0 else if n = 8 then 5 else if n = 9 then 12 else 6 * (n - 7) + 1
def twinCap (n : ℕ) := if n < 6 then 0 else if n = 6 then 1 else 8 * (n - 7) + 6

def soloRank (l r a b : ℕ) :=
  if l = 0 then b
  else if l + r < 3 then (if r = 0 then a + 2 else 6 + 2 * a + b)
  else if a = 3 then b + 2 else if r = 0 then a + 4
  else (l - 1) * 6 + 7 + 2 * a + b

def twinRank (l r a b : ℕ) :=
  if l = 0 then b else if r = 0 then a + 3 else (l - 1) * 8 + 6 + 3 * a + b

def SoloIndex (n l r a b : ℕ) : Prop :=
  n = l + r + 7 ∧ a ≤ 3 ∧ (a = 3 → l = 2) ∧ (l = 0 → a = 0) ∧ b ≤ 1 ∧ (r = 0 → b = 0)

def TwinIndex (n l r a b : ℕ) : Prop :=
  n = l + r + 6 ∧ a ≤ 2 ∧ (l = 0 → a = 0) ∧ b ≤ 2 ∧ (r = 0 → b = 0) ∧ (a ≠ 2 ∨ b ≠ 2)

theorem SoloIndex.lt {l r a b : ℕ} (h : SoloIndex n l r a b) :
    soloRank l r a b < soloCap n := by
  unfold SoloIndex at h
  unfold soloRank soloCap
  split_ifs <;> omega

theorem TwinIndex.lt {l r a b : ℕ} (h : TwinIndex n l r a b) :
    twinRank l r a b < twinCap n := by
  unfold TwinIndex at h
  unfold twinRank twinCap
  split_ifs <;> omega

theorem SoloIndex.unique {l r a b l' r' a' b' : ℕ}
    (h : SoloIndex n l r a b) (h' : SoloIndex n l' r' a' b')
    (hh : soloRank l r a b = soloRank l' r' a' b') :
    l = l' ∧ r = r' ∧ a = a' ∧ b = b' := by
  unfold SoloIndex at h h'
  unfold soloRank at hh
  split_ifs at hh <;> omega

theorem TwinIndex.unique {l r a b l' r' a' b' : ℕ}
    (h : TwinIndex n l r a b) (h' : TwinIndex n l' r' a' b')
    (hh : twinRank l r a b = twinRank l' r' a' b') :
    l = l' ∧ r = r' ∧ a = a' ∧ b = b' := by
  unfold TwinIndex at h h'
  have ha : 3 * a + b < 8 := by omega
  have hb : 3 * a' + b' < 8 := by omega
  unfold twinRank at hh
  have he : l = l' := by
    rcases lt_trichotomy l l' with e | e | e
    · split_ifs at hh <;> omega
    · exact e
    · split_ifs at hh <;> omega
  subst l'
  split_ifs at hh <;> omega

theorem Solo.index {d e : Tile} (h : Solo w d e) :
    ∃ l r a b, SoloIndex n l r a b ∧ Solo w (extra l a) (clean r b) := by
  obtain ⟨F,L,p,q,i,j,h₁,h₂,he,hl,rfl,rfl⟩ := h
  have hp := h₁.pairbudget
  have hb := h₁.budget
  rw [← h₁.flipweight] at hp
  rw [← h₁.lossflip, he, mul_zero] at hb
  obtain ⟨l,a,ha,ha',ha'',h0,hd⟩ := h₁.extra_code he hl
  obtain ⟨r,b,hb₁,hb₂,hb₃,hf⟩ := h₂.clean_code (h₁.dry_fold he) (by omega)
  exact ⟨l,r,a,b,⟨by omega,ha',ha'',h0,hb₂,hb₃⟩,F,L,p,q,i,j,h₁,h₂,he,hl,hd,hf⟩

theorem Twin.index {d e : Tile} (h : Twin w d e) :
    ∃ l r a b, TwinIndex n l r a b ∧ Twin w (shared l a) (shared r b) := by
  obtain ⟨F,L,p,q,i,j,h₁,h₂,rfl,rfl⟩ := h
  have hp := h₁.pairbudget
  have he : (E w F q).card = 1 := by rw [← h₁.rcN,h₂.single,Finset.card_singleton]
  have he' : (E ((Fin.revPerm.trans w).trans Fin.revPerm) F p.rev).card = 1 := by
      rw [h₁.rcE,h₁.single,Finset.card_singleton]
  obtain ⟨l,a,ha,ha',ha'',hd⟩ := h₁.shared_code he
  obtain ⟨r,b,hb,hb',hb'',hf⟩ := h₂.shared_code he'
  have valid : a ≠ 2 ∨ b ≠ 2 := by
    by_contra! hbad
    obtain ⟨rfl,rfl⟩ := hbad
    have hu := congrArg Tile.u hd
    have hv := congrArg Tile.u hf
    simp [tile, shared] at hu hv
    exact h₁.no_double h₂ (by omega) (by omega)
  exact ⟨l,r,a,b,⟨by omega,ha',ha'',hb',hb'',valid⟩,F,L,p,q,i,j,h₁,h₂,hd,hf⟩

end Rank

/-! ### Counting all orientations -/

theorem rank_bound {α : Type} [Finite α] (s : Set α) (m : ℕ) (R : α → ℕ → Prop)
    (chooseRank : ∀ x ∈ s, ∃ i, i < m ∧ R x i)
    (uniq : ∀ x y i, R x i → R y i → x = y) : s.ncard ≤ m := by
  classical
  choose! f hf using chooseRank
  have ha : s.ncard ≤ (↑(Finset.range m) : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Finset.finite_toSet _)
    · intro a ha
      exact Finset.mem_range.2 (hf a ha).1
    · intro x hx y hy e
      exact uniq x y (f x) (hf x hx).2 (by rw [e]; exact (hf y hy).2)
  simpa using ha

theorem solo_bound {n : ℕ} (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (inj : Function.Injective f) :
    ({w : Equiv.Perm (Fin n) | ∃ d e, Solo (f w) d e}).ncard ≤ soloCap n := by
  refine rank_bound _ _ (fun w z => ∃ l r a b, SoloIndex n l r a b ∧
    Solo (f w) (extra l a) (clean r b) ∧ soloRank l r a b = z) ?_ ?_
  · rintro w ⟨_,_,h⟩
    obtain ⟨l,r,a,b,hc,hs⟩ := h.index
    exact ⟨_,hc.lt,l,r,a,b,hc,hs,rfl⟩
  · rintro w v z ⟨l,r,a,b,hc,hs,hz⟩ ⟨l',r',a',b',hc',hs',hz'⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc.unique hc' (hz.trans hz'.symm)
    exact inj (hs.unique hs')

theorem twin_bound (n : ℕ) :
    ({w : Equiv.Perm (Fin n) | ∃ d e, Twin w d e}).ncard ≤ twinCap n := by
  refine rank_bound _ _ (fun w z => ∃ l r a b, TwinIndex n l r a b ∧
    Twin w (shared l a) (shared r b) ∧ twinRank l r a b = z) ?_ ?_
  · rintro w ⟨_,_,h⟩
    obtain ⟨l,r,a,b,hc,hs⟩ := h.index
    exact ⟨_,hc.lt,l,r,a,b,hc,hs,rfl⟩
  · rintro w v z ⟨l,r,a,b,hc,hs,hz⟩ ⟨l',r',a',b',hc',hs',hz'⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hc.unique hc' (hz.trans hz'.symm)
    exact hs.unique hs'

theorem union_bound {α : Type} {s t : Set α} {a b : ℕ}
    (hs : s.ncard ≤ a) (ht : t.ncard ≤ b) : (s ∪ t).ncard ≤ a + b :=
  (Set.ncard_union_le _ _).trans (Nat.add_le_add hs ht)

theorem upper {n k : ℕ} (hk : k + 5 = 2 * n) :
    (residuals n k).ncard ≤ twinCap n + 4 * soloCap n := by
  have invinj : Function.Injective (fun w : Equiv.Perm (Fin n) => w.symm) := by
    intro w v e
    change w.symm = v.symm at e
    rw [← Equiv.symm_symm w, e, Equiv.symm_symm]
  have rcinj : Function.Injective (fun w : Equiv.Perm (Fin n) =>
      ((Fin.revPerm.trans w).trans Fin.revPerm)) := by
    intro w v e
    change ((Fin.revPerm.trans w).trans Fin.revPerm) = ((Fin.revPerm.trans v).trans Fin.revPerm) at e
    rw [← rc_rc w, e, rc_rc]
  have h := union_bound (twin_bound n) (union_bound (solo_bound (n := n) id Function.injective_id)
    (union_bound (solo_bound _ (rcinj.comp invinj))
      (union_bound (solo_bound _ invinj) (solo_bound _ rcinj))))
  refine le_trans ?_ (h.trans (by omega))
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro w ⟨⟨hav,he,hi⟩,nd⟩
  have hard : Hard 1 w := ⟨hav,hi,fun e => nd (Or.inl e),
    fun e => nd (Or.inr (Or.inl e)), fun e => nd (Or.inr (Or.inr (Or.inl e))),
    fun e => nd (Or.inr (Or.inr (Or.inr e))), by decide, by omega⟩
  exact hard.orient

/-! ### A supply of targets for the second diagonal

A hook is an increasing list with two exceptional entries. Its first value
is a and its minimum is at position d. Its weight is a + (d - 1). We use
up to three distinct hooks of each weight, including the empty hook.
-/

def choices (l : ℕ) := if l < 2 then 1 else if l = 2 then 2 else 3

def arm (l u : ℕ) := if l = 0 then 0 else u + 1

structure Fit (l a d : ℕ) : Prop where
  ah : a ≤ l
  dh : d ≤ l
  pos : a = 0 ↔ d = 0
  wt : a + (d - 1) = l

theorem fit {l u : ℕ} (h : u < choices l) :
    Fit l (arm l u) (l - u) ∧ arm l u - 1 = u := by
  unfold choices at h
  unfold arm
  split_ifs at * <;> constructor
  all_goals first | (constructor <;> omega) | omega

def hook (a d i : ℕ) :=
  if i = 0 then a
  else if i = d then 0
  else if i < d then (if i < a then i else i + 1)
  else if i - 1 < a then i - 1 else i

namespace Fit

variable {l a d : ℕ}

theorem bounded (f : Fit l a d) {i h : ℕ} (lh : l ≤ h) (ih : i ≤ h) :
    hook a d i ≤ h := by
  obtain ⟨_, _, _, _⟩ := f
  unfold hook
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem inj (f : Fit l a d) : Function.Injective (hook a d) := by
  intro i j e
  obtain ⟨_, _, _, _⟩ := f
  unfold hook at e
  split_ifs at e <;> omega

theorem mono (f : Fit l a d) {i j : ℕ} (hij : i < j) (hi : 0 < i) (hj : j ≠ d) :
    hook a d i < hook a d j := by
  obtain ⟨_, _, _, _⟩ := f
  unfold hook
  split_ifs <;> omega

theorem min (f : Fit l a d) : hook a d d = 0 := by
  have := f.pos
  unfold hook
  split_ifs <;> omega

end Fit

structure Wing {n : ℕ} (τ : Equiv.Perm (Fin n)) (h a d : ℕ) : Prop where
  small : h < n
  leg : d ≤ h
  first : ∀ i, i.val = 0 → (τ i).val = a
  zero : ∀ i, i.val = d → (τ i).val = 0
  block : ∀ i, i.val ≤ h ↔ (τ i).val ≤ h
  inc : ∀ i j, i < j → j.val ≤ h → 0 < i.val → j.val ≠ d → τ i < τ j

theorem Fit.wing {n l a d h : ℕ} {τ : Equiv.Perm (Fin n)} (f : Fit l a d)
    (lh : l ≤ h) (hn : h < n)
    (form : ∀ i, i.val ≤ h → (τ i).val = hook a d i.val)
    (block : ∀ i, i.val ≤ h ↔ (τ i).val ≤ h) : Wing τ h a d := by
  have hd := f.dh
  refine ⟨hn, by omega, ?_, ?_, block, ?_⟩
  · intro i hi
    rw [form i (by omega), hi]
    simp [hook]
  · intro i hi
    rw [form i (by omega), hi, f.min]
  · intro i j ij jh hi hj
    rw [Fin.lt_def, form i (by omega), form j jh]
    exact f.mono ij hi hj

namespace Wing

variable {n h a d : ℕ} {τ : Equiv.Perm (Fin n)}

theorem obstruct (u : Wing τ h a d) (i j : Fin n) (hij : i < j)
    (hj : j.val ≤ h) (hji : τ j < τ i) : i.val = 0 ∨ (τ j).val = 0 := by
  by_cases hi : i.val = 0
  · exact Or.inl hi
  by_cases e : j.val = d
  · exact Or.inr (u.zero j e)
  exact (not_lt_of_ge (u.inc i j hij hj (by omega) e).le hji).elim

theorem count (u : Wing τ h a d) :
    (Finset.univ.filter fun ij : Fin n × Fin n =>
      (ij.1 < ij.2 ∧ τ ij.2 < τ ij.1) ∧ ij.2.val ≤ h).card = a + (d - 1) := by
  have hn := u.small
  have dh := u.leg
  obtain ⟨F, hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n, D.val = d := ⟨⟨d, by omega⟩, rfl⟩
  have hf := u.first F hF
  have hd := u.zero D hD
  have hl := (u.block F).1 (by omega)
  let A := ({F} : Finset (Fin n)) ×ˢ (Finset.univ.filter fun j => τ j ∈ Finset.Iio (τ F))
  let B := Finset.Ioo F D ×ˢ ({D} : Finset (Fin n))
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.2 ?_
    rintro ⟨i, j⟩ ha hb
    simp only [A, B, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ioo] at ha hb
    omega
  have eq : (Finset.univ.filter fun ij : Fin n × Fin n =>
      (ij.1 < ij.2 ∧ τ ij.2 < τ ij.1) ∧ ij.2.val ≤ h) = A ∪ B := by
    ext ⟨i, j⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Iio, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hij, hji⟩, hj⟩
      by_cases hi : i = F
      · exact Or.inl ⟨hi, hi ▸ hji⟩
      have hjd : j.val = d := by
        by_contra he
        exact (not_lt_of_ge (u.inc i j hij hj (by omega) he).le hji)
      exact Or.inr ⟨⟨by omega, by omega⟩, Fin.ext (by omega)⟩
    · rintro (⟨he, e⟩ | ⟨⟨fi, ij⟩, rfl⟩)
      · subst i
        have : F ≠ j := by intro e'; subst j; exact lt_irrefl _ e
        exact ⟨⟨by omega, e⟩, (u.block j).2 (by omega)⟩
      · have := τ.injective.ne (ne_of_lt ij)
        exact ⟨⟨ij, by omega⟩, by omega⟩
  rw [eq, Finset.card_union_of_disjoint dis]
  unfold A B
  rw [Finset.card_product, Finset.card_product, card_preimage, Fin.card_Iio, Fin.card_Ioo,
    Finset.card_singleton, Finset.card_singleton, one_mul, mul_one, hf, hD, hF, Nat.sub_zero]

theorem read {h' a' d' : ℕ} (u : Wing τ h a d) (v : Wing τ h' a' d') :
    a = a' ∧ d = d' := by
  have := u.small
  have := v.small
  have := u.leg
  have := v.leg
  obtain ⟨F, hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n, D.val = d := ⟨⟨d, by omega⟩, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : Fin n, D'.val = d' := ⟨⟨d', by omega⟩, rfl⟩
  have e : D = D' := τ.injective (Fin.ext ((u.zero _ hD).trans (v.zero _ hD').symm))
  exact ⟨(u.first _ hF).symm.trans (v.first _ hF), by omega⟩

end Wing

/-- Place a hook at the left and a reverse complement of a hook at the right. -/
theorem join_hooks {n l r a b d e : ℕ} (hn : l + r + 2 ≤ n)
    (u : Fit l a d) (v : Fit r b e) :
    ∃ τ : Equiv.Perm (Fin n), Wing τ l a d ∧
      Wing ((Fin.revPerm.trans τ).trans Fin.revPerm) (n - 2 - l) b e := by
  let val := fun i : Fin n =>
    if i.val ≤ l then hook a d i.val else n - 1 - hook b e i.rev.val
  have sm : ∀ i, i.val ≤ l → val i ≤ l := by
    intro i hi
    simp only [val, if_pos hi]
    exact u.bounded le_rfl hi
  have lg : ∀ i : Fin n, ¬i.val ≤ l → hook b e i.rev.val ≤ n - 2 - l := by
    intro i hi
    apply v.bounded (by omega)
    rw [Fin.val_rev]
    omega
  have iff : ∀ i, i.val ≤ l ↔ val i ≤ l := by
    intro i
    refine ⟨sm i, ?_⟩
    intro hi
    by_contra ht
    have := lg i ht
    simp only [val, if_neg ht] at hi
    omega
  let f : Fin n → Fin n := fun i => ⟨val i, by
    by_cases hi : i.val ≤ l
    · have := sm i hi
      omega
    · simp only [val, if_neg hi]
      omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have h : val i = val j := congrArg Fin.val he
    have eq : i.val ≤ l ↔ j.val ≤ l := by rw [iff i, iff j, h]
    by_cases hi : i.val ≤ l
    · simp only [val, if_pos hi, if_pos (eq.1 hi)] at h
      exact Fin.ext (u.inj h)
    · have hj := mt eq.2 hi
      have := lg i hi
      have := lg j hj
      simp only [val, if_neg hi, if_neg hj] at h
      have e' := v.inj (show hook b e i.rev.val = hook b e j.rev.val by omega)
      rw [Fin.val_rev, Fin.val_rev] at e'
      omega
  let τ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, rfl⟩)
  have he : ∀ i, (τ i).val = val i := fun _ => rfl
  refine ⟨τ, u.wing le_rfl (by omega) ?_ iff, v.wing (by omega) (by omega) ?_ ?_⟩
  · intro i hi
    rw [he]
    exact if_pos hi
  · intro i hi
    have hl : ¬ i.rev.val ≤ l := by rw [Fin.val_rev]; omega
    have hb := lg _ hl
    rw [Fin.rev_rev] at hb
    rw [rc_apply, Fin.val_rev, he]
    simp only [val, if_neg hl, Fin.rev_rev]
    omega
  · intro i
    have h := iff i.rev
    rw [Fin.val_rev] at h
    rw [rc_apply, Fin.val_rev, he]
    omega

theorem two_wings {n l a b d e : ℕ} {τ : Equiv.Perm (Fin n)}
    (u : Wing τ l a d) (v : Wing ((Fin.revPerm.trans τ).trans Fin.revPerm) (n - 2 - l) b e)
      (hl : l + 2 ≤ n) :
    Avoids1324 τ ∧ inversions τ = (a + (d - 1)) + (b + (e - 1)) := by
  have cross : ∀ i j, l < j.val → τ j < τ i → l < i.val := by
    intro i j hj hji
    have := u.block i
    have := u.block j
    omega
  constructor
  · rw [avoids_iff]
    rintro ⟨i, j, k, t, ij, jk, kt, ik, kj, jt⟩
    by_cases hk : k.val ≤ l
    · have := u.obstruct j k jk hk kj
      omega
    · have hj := cross j k (by omega) kj
      have hh := v.obstruct k.rev j.rev (Fin.rev_lt_rev.2 jk)
        (by rw [Fin.val_rev]; omega) (by
          rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev, Fin.rev_lt_rev]
          exact kj)
      rw [rc_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev] at hh
      omega
  · unfold inversions
    rw [← Finset.card_filter_add_card_filter_not (fun z : Fin n × Fin n => z.2.val ≤ l),
      Finset.filter_filter, Finset.filter_filter, u.count, ← v.count]
    congr 1
    apply card_filter_rev_pair
    rintro ⟨i,j⟩
    simp only [rc_apply, Fin.rev_rev, Fin.rev_lt_rev, Fin.val_rev]
    have := cross i j
    omega

/-! ### Counting pairs of hooks -/

def slots (m : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Finset.range (m + 1)).sigma fun l =>
    Finset.range (choices l) ×ˢ Finset.range (choices (m - l))

def G (m : ℕ) := ∑ l ∈ Finset.range (m + 1), choices l * choices (m - l)

theorem slots_card (m : ℕ) : (slots m).card = G m := by
  simp only [slots, Finset.card_sigma, Finset.card_product, Finset.card_range, G]

/-- The two wings can be read independently, even without knowing the split. -/
def Mark {n : ℕ} (m : ℕ) (z : Σ _ : ℕ, ℕ × ℕ) (τ : Equiv.Perm (Fin n)) : Prop :=
  Wing τ z.1 (arm z.1 z.2.1) (z.1 - z.2.1) ∧
  Wing ((Fin.revPerm.trans τ).trans Fin.revPerm) (n - 2 - z.1) (arm (m - z.1) z.2.2) (m - z.1 - z.2.2)

theorem Mark.unique {n m : ℕ} {τ : Equiv.Perm (Fin n)} {z z' : Σ _ : ℕ, ℕ × ℕ}
    (hz : z ∈ slots m) (hz' : z' ∈ slots m) (h : Mark m z τ) (h' : Mark m z' τ) :
    z = z' := by
  rcases z with ⟨l,u,v⟩
  rcases z' with ⟨l',u',v'⟩
  simp only [slots, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hz hz'
  obtain ⟨w,t⟩ := h
  obtain ⟨w',t'⟩ := h'
  obtain ⟨e₁, e₂⟩ := w.read w'
  have e₃ := (t.read t').1
  obtain ⟨f,hu⟩ := fit hz.2.1
  obtain ⟨f',hu'⟩ := fit hz'.2.1
  have hv := (fit hz.2.2).2
  have hv' := (fit hz'.2.2).2
  have el : l = l' := by rw [← f.wt, ← f'.wt]; simp only [] at e₁ e₂; rw [e₁,e₂]
  subst l'
  simp only [] at e₁ e₃
  have eu : u = u' := by omega
  have ev : v = v' := by omega
  rw [eu, ev]

theorem realize_slot {n m : ℕ} (hn : m + 2 ≤ n) (z : Σ _ : ℕ, ℕ × ℕ)
    (hz : z ∈ slots m) : ∃ τ : Equiv.Perm (Fin n),
    (Avoids1324 τ ∧ inversions τ = m) ∧ Mark m z τ := by
  rcases z with ⟨l,u,v⟩
  simp only [slots, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hz
  have f := (fit hz.2.1).1
  have g := (fit hz.2.2).1
  obtain ⟨τ, w, t⟩ := join_hooks (n := n) (by omega) f g
  obtain ⟨hav, hi⟩ := two_wings w t (by omega)
  rw [f.wt, g.wt] at hi
  exact ⟨τ, ⟨hav, by omega⟩, w, t⟩

theorem hook_bound {n m : ℕ} (hn : m + 2 ≤ n) : G m ≤ avoidanceCount n m := by
  classical
  rw [OMA.R_arxiv_2609_06717_R1_H1_R1_H2_R1.count_as_set]
  choose! f hf using realize_slot hn
  have h : (↑(slots m) : Set (Σ _ : ℕ, ℕ × ℕ)).ncard ≤
      ({τ : Equiv.Perm (Fin n) | Avoids1324 τ ∧ inversions τ = m}).ncard := by
    refine Set.ncard_le_ncard_of_injOn f (fun z hz => (hf z hz).1) ?_ (Set.toFinite _)
    intro z hz z' hz' e
    refine Mark.unique hz hz' (hf z hz).2 ?_
    rw [e]
    exact (hf z' hz').2
  simpa only [Set.ncard_coe_finset, slots_card] using h

/-- At each weight m, G m counts pairs of hooks with total weight m.
The two end ranges contribute twelve each. Every interior split gives
three choices at each end. -/
theorem G_large (t : ℕ) : G (t + 5) = 9 * t + 24 := by
  have high : ∀ i : ℕ, 3 ≤ i → choices i = 3 := by
    intro i hi
    unfold choices
    split_ifs <;> omega
  have middle :
      ∑ i ∈ Finset.range t, choices (i + 1 + 1 + 1) * choices (t + 5 - (i + 1 + 1 + 1))
        = t * 9 := by
    calc
      _ = ∑ _i ∈ Finset.range t, 9 := by
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.1 hi
        rw [high _ (by omega), high _ (by omega)]
      _ = t * 9 := by simp
  unfold G
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ', middle]
  rw [high (t + 5) (by omega), high (t + 4) (by omega), high (t + 3) (by omega),
    show t + 5 - (t + 5) = 0 by omega, show t + 5 - (t + 4) = 1 by omega,
    show t + 5 - (t + 3) = 2 by omega, high (t + 5 - 0) (by omega),
    high (t + 5 - (0 + 1)) (by omega), high (t + 5 - (0 + 1 + 1)) (by omega)]
  norm_num [choices]
  omega

/-- The profile count yields the upper bound in Meng's defect-two formula. -/
theorem caps_large {n : ℕ} (hn : 10 ≤ n) :
    twinCap n + 4 * soloCap n = 32 * (n - 10) + 106 := by
  unfold twinCap soloCap
  split_ifs <;> omega

/-- At lengths ten and above our lower bound is 36(n - 10) + 114,
whereas the profile upper bound is 32(n - 10) + 106. The four short
cases use only the arithmetic of the ranks and hook counts. -/
theorem sufficient {n : ℕ} (hn : 6 ≤ n) :
    twinCap n + 4 * soloCap n ≤ 2 * (G (n - 5) + G (n - 4)) := by
  by_cases h : n < 10
  · interval_cases n <;> decide
  rw [caps_large (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 10 := ⟨n - 10, by omega⟩
  rw [show t + 10 - 5 = t + 5 by omega, show t + 10 - 4 = t + 1 + 5 by omega, G_large, G_large]
  omega

/-- On this diagonal the four elementary classes do not overlap.
Each of the two lower inversion counts admits our pairs of hooks. -/
theorem lower {n k : ℕ} (hn : 6 ≤ n) (hk : k + 5 = 2 * n) :
    twinCap n + 4 * soloCap n ≤ ({w : Equiv.Perm (Fin (n + 1)) | Reserved w k}).ncard := by
  have h := (OMA.R_arxiv_2609_06717_R1_H1_R1_H2_R1.complement_bounds
    (n := n) (k := k) (by omega) (by omega)).1
  rw [show k - n = n - 5 by omega, show k - (n - 1) = n - 4 by omega] at h
  simp only [if_neg (show ¬ n - 1 ≤ n - 5 by omega),
    if_neg (show ¬ n - 2 ≤ n - 5 by omega), if_neg (show ¬ n - 1 ≤ n - 4 by omega),
    if_neg (show ¬ n - 2 ≤ n - 4 by omega), Nat.add_zero] at h
  exact (sufficient hn).trans ((Nat.mul_le_mul_left 2 (Nat.add_le_add
    (hook_bound (by omega)) (hook_bound (by omega)))).trans h)

theorem comparison {n k : ℕ} (hk : k + 5 = 2 * n) :
    (residuals n k).ncard ≤ ({w : Equiv.Perm (Fin (n + 1)) | Reserved w k}).ncard := by
  refine (upper hk).trans ?_
  by_cases hn : 6 ≤ n
  · exact lower hn hk
  · unfold twinCap soloCap
    split_ifs <;> omega

end OMA.Meng

theorem OMA.solution : OMA.R_arxiv_2609_06717_R1_H1_R1_H2_R1.H1 := by
  intro n k hn hk
  rcases hk with h | h
  · exact OMA.Meng.injection hn h
  · exact OMA.Meng.comparison h
