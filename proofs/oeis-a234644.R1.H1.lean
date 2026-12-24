import OMAReductions.R_oeis_a234644_R1

/-
Proof of oeis-a234644.R1.H1: for every prime p > 7, q(p) - 1 is odd.
We prove q(n) is even whenever n >= 1 is not a generalized pentagonal number k(3k ± 1)/2,
using Franklin's 1881 involution on strict partitions:
  - Move A (m <= d): S |-> insert (M + 1) ((S.erase m).erase (M + 1 - m))
  - Move B (d < m):  S |-> insert d (insert (M - d) (S.erase M))
where m = min S, M = max S, and d is the length of the top consecutive run descending from M.
Move A decreases card by 1 and Move B increases card by 1, so the involution is fixed-point-free.
No prime p > 7 is generalized pentagonal, so q(p) is even and q(p) >= 1, hence q(p) - 1 is odd.
-/

namespace OMA.FranklinPentagonal

open Finset

private def IsPentagonal (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (2 * n = k * (3 * k - 1) ∨ 2 * n = k * (3 * k + 1))

private lemma not_pentagonal_of_prime_gt_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ¬ IsPentagonal p := by
  rintro ⟨k, hk1, h1 | h2⟩
  · by_cases hk2 : k ≤ 2
    · interval_cases k <;> omega
    · have hk3 : 3 ≤ k := by omega
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj2 : 2 ≤ j := by omega
        have hp_eq : p = j * (6 * j - 1) := by
          have : 2 * p = 2 * (j * (6 * j - 1)) := by
            calc
              2 * p = (j + j) * (3 * (j + j) - 1) := h1
              _ = 2 * (j * (6 * j - 1)) := by ring_nf
          omega
        have h6 : 2 ≤ 6 * j - 1 := by omega
        rcases hp.eq_one_or_self_of_dvd j ⟨6 * j - 1, hp_eq⟩ with h | h <;> nlinarith
      · have hj1 : 1 ≤ j := by omega
        have hp_eq : p = (2 * j + 1) * (3 * j + 1) := by
          have : 2 * p = 2 * ((2 * j + 1) * (3 * j + 1)) := by
            calc
              2 * p = (2 * j + 1) * (3 * (2 * j + 1) - 1) := h1
              _ = (2 * j + 1) * (6 * j + 2) := by
                congr 1; omega
              _ = 2 * ((2 * j + 1) * (3 * j + 1)) := by ring
          omega
        rcases hp.eq_one_or_self_of_dvd (2 * j + 1) ⟨3 * j + 1, hp_eq⟩ with h | h <;>
          nlinarith
  · by_cases hk2 : k ≤ 2
    · interval_cases k <;> omega
    · have hk3 : 3 ≤ k := by omega
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have hj2 : 2 ≤ j := by omega
        have hp_eq : p = j * (6 * j + 1) := by
          have : 2 * p = 2 * (j * (6 * j + 1)) := by
            calc
              2 * p = (j + j) * (3 * (j + j) + 1) := h2
              _ = 2 * (j * (6 * j + 1)) := by ring
          omega
        rcases hp.eq_one_or_self_of_dvd j ⟨6 * j + 1, hp_eq⟩ with h | h <;> nlinarith
      · have hj1 : 1 ≤ j := by omega
        have hp_eq : p = (2 * j + 1) * (3 * j + 2) := by
          have : 2 * p = 2 * ((2 * j + 1) * (3 * j + 2)) := by
            calc
              2 * p = (2 * j + 1) * (3 * (2 * j + 1) + 1) := h2
              _ = 2 * ((2 * j + 1) * (3 * j + 2)) := by ring
          omega
        rcases hp.eq_one_or_self_of_dvd (2 * j + 1) ⟨3 * j + 2, hp_eq⟩ with h | h <;>
          nlinarith

private def DSet (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter (fun S => S.sum id = n)

private lemma mem_DSet_iff {n : ℕ} {S : Finset ℕ} :
    S ∈ DSet n ↔ (∀ x ∈ S, 1 ≤ x) ∧ S.sum id = n := by
  simp only [DSet, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hsub, hsum⟩
    exact ⟨fun x hx => (mem_Icc.mp (hsub hx)).1, hsum⟩
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, hsum⟩
    intro x hx
    refine mem_Icc.mpr ⟨hpos x hx, ?_⟩
    have hle : x ≤ S.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
    omega

private lemma card_distincts_eq_card_DSet (n : ℕ) :
    (Nat.Partition.distincts n).card = (DSet n).card := by
  refine Finset.card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and] at hp
    rw [mem_DSet_iff]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hmem : x ∈ p.parts := Multiset.mem_toFinset.mp hx
      exact p.parts_pos hmem
    · change (p.parts.toFinset.val.map id).sum = n
      rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp, p.parts_sum]
  · intro p1 hp1 p2 hp2 heq
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and] at hp1 hp2
    ext
    have hval := congrArg Finset.val heq
    simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp1,
      Multiset.dedup_eq_self.mpr hp2] at hval
    rw [hval]
  · intro S hS
    rw [mem_DSet_iff] at hS
    let p : Nat.Partition n :=
      { parts := S.val
        parts_pos := fun ha => by have := hS.1 _ ha; omega
        parts_sum := by
          have h := hS.2
          rw [Finset.sum_eq_multiset_sum, Multiset.map_id] at h
          exact h }
    refine ⟨p, ?_, ?_⟩
    · simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and]
      exact S.nodup
    · apply Finset.ext
      intro x
      exact Multiset.mem_toFinset

private def stairFrom (S : Finset ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, fuel + 1 => if x ∈ S then 1 + stairFrom S (x - 1) fuel else 0

private lemma stairFrom_spec (S : Finset ℕ) (h0 : 0 ∉ S) :
    ∀ fuel x : ℕ, x ≤ fuel →
      (∀ i < stairFrom S x fuel, x - i ∈ S) ∧
      x - stairFrom S x fuel ∉ S ∧
      stairFrom S x fuel ≤ x := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [stairFrom, h0]
  | succ fuel ih =>
    intro x hx
    unfold stairFrom
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      have hx_pos : 1 ≤ x := by
        by_contra hlt
        have hx0 : x = 0 := by omega
        exact h0 (hx0 ▸ hxS)
      obtain ⟨hmem, hnot, hle⟩ := ih (x - 1) (by omega)
      refine ⟨?_, ?_, by omega⟩
      · intro i hi
        cases i with
        | zero => simpa using hxS
        | succ i =>
          have := hmem i (by omega)
          rwa [show x - 1 - i = x - (i + 1) by omega] at this
      · rwa [show x - (1 + stairFrom S (x - 1) fuel) = x - 1 - stairFrom S (x - 1) fuel by omega]
    · rw [if_neg hxS]
      exact ⟨fun i hi => by omega, by simpa using hxS, Nat.zero_le x⟩

private lemma stairFrom_eq_of_run (S : Finset ℕ) (h0 : 0 ∉ S) {x d : ℕ}
    (hmem : ∀ i < d, x - i ∈ S) (hnot : x - d ∉ S) :
    stairFrom S x x = d := by
  obtain ⟨hmem', hnot', _⟩ := stairFrom_spec S h0 x x le_rfl
  set d' := stairFrom S x x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot' (hmem d' hlt)
  · exact hnot (hmem' d hgt)

private lemma sum_Icc_twice (a d : ℕ) :
    2 * ∑ x ∈ Finset.Icc a (a + d - 1), x = d * (2 * a + d - 1) := by
  induction d with
  | zero =>
    cases a with
    | zero => simp
    | succ a => simp
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hsub : Finset.Icc a (a + (d + 1) - 1) = insert (a + d) (Finset.Icc a (a + d - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : a + d ∉ Finset.Icc a (a + d - 1) := by simp only [mem_Icc]; omega
      rw [hsub, Finset.sum_insert hnot]
      have hmul : 2 * (a + d + ∑ x ∈ Finset.Icc a (a + d - 1), x) =
          2 * (a + d) + 2 * ∑ x ∈ Finset.Icc a (a + d - 1), x := by ring
      rw [hmul, ih]
      have h1 : 1 ≤ 2 * a + d := by omega
      zify [h1, show 1 ≤ 2 * a + (d + 1) by omega]
      ring

private def franklin (S : Finset ℕ) : Finset ℕ :=
  if hne : S.Nonempty then
    let m := S.min' hne
    let M := S.max' hne
    let d := stairFrom S M M
    if m ≤ d then
      insert (M + 1) ((S.erase m).erase (M + 1 - m))
    else
      insert d (insert (M - d) (S.erase M))
  else S

private lemma franklin_involution {n : ℕ} (hn : 1 ≤ n) (hnp : ¬ IsPentagonal n)
    {S : Finset ℕ} (hS : S ∈ DSet n) :
    franklin S ∈ DSet n ∧
    franklin (franklin S) = S ∧
    (franklin S).card ≠ S.card := by
  rw [mem_DSet_iff] at hS
  rcases hS with ⟨hpos, hsum⟩
  have h0 : 0 ∉ S := fun h => by have := hpos 0 h; omega
  have hne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [he, Finset.sum_empty] at hsum
    omega
  set m := S.min' hne
  set M := S.max' hne
  set d := stairFrom S M M
  have hmS : m ∈ S := Finset.min'_mem S hne
  have hMS : M ∈ S := Finset.max'_mem S hne
  have hm_pos : 1 ≤ m := hpos m hmS
  have hM_pos : 1 ≤ M := hpos M hMS
  have hmM : m ≤ M := Finset.min'_le S M hMS
  have hm_le : ∀ x ∈ S, m ≤ x := fun x hx => Finset.min'_le S x hx
  have hle_M : ∀ x ∈ S, x ≤ M := fun x hx => Finset.le_max' S x hx
  obtain ⟨hd_mem, hd_not, hd_leM⟩ := stairFrom_spec S h0 M M le_rfl
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    change M - d ∉ S at hd_not
    rw [hd_zero, Nat.sub_zero] at hd_not
    exact hd_not hMS
  have hrun_sub : Finset.Icc (M + 1 - d) M ⊆ S := by
    intro x hx
    rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
    have hi : M - x < d := by omega
    have := hd_mem (M - x) hi
    rwa [show M - (M - x) = x by omega] at this
  have hm_le_run : m ≤ M + 1 - d := hm_le (M + 1 - d) (hrun_sub (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hnot_eq_run : m = M + 1 - d → m ≠ d ∧ m ≠ d + 1 := by
    intro hm_eq
    have hSeq : S = Finset.Icc m (m + d - 1) := by
      apply Finset.Subset.antisymm
      · intro x hx
        exact mem_Icc.mpr ⟨hm_le x hx, by have := hle_M x hx; omega⟩
      · intro x hx
        apply hrun_sub
        rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have h2n : 2 * n = d * (2 * m + d - 1) := by
      rw [← hsum, hSeq]
      simpa using sum_Icc_twice m d
    constructor
    · intro hmd
      apply hnp
      refine ⟨d, hd_pos, Or.inl ?_⟩
      rw [h2n, hmd]
      congr 1; omega
    · intro hmd1
      apply hnp
      refine ⟨d, hd_pos, Or.inr ?_⟩
      rw [h2n, hmd1]
      congr 1; omega
  have hfrank_def : franklin S =
      if m ≤ d then insert (M + 1) ((S.erase m).erase (M + 1 - m))
      else insert d (insert (M - d) (S.erase M)) := by
    unfold franklin; rw [dif_pos hne]
  rw [hfrank_def]
  by_cases hmd : m ≤ d
  · -- Move A: m <= d
    rw [if_pos hmd]
    set S' := insert (M + 1) ((S.erase m).erase (M + 1 - m))
    have hm_lt_drop : m < M + 1 - m := by
      by_cases hmeq : m = M + 1 - d
      · have hne_d := (hnot_eq_run hmeq).1
        omega
      · omega
    have hdropS : M + 1 - m ∈ S := hrun_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdrop_in_em : M + 1 - m ∈ S.erase m :=
      mem_erase.mpr ⟨by omega, hdropS⟩
    have hM1_not : M + 1 ∉ (S.erase m).erase (M + 1 - m) := fun h => by
      have := hle_M (M + 1) (mem_of_mem_erase (mem_of_mem_erase h)); omega
    have hS'_pos : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · omega
      · exact hpos x (mem_of_mem_erase (mem_of_mem_erase hx'))
    have hS'_sum : S'.sum id = n := by
      have h1 : S.sum id = m + (S.erase m).sum id := (Finset.add_sum_erase S id hmS).symm
      have h2 : (S.erase m).sum id = (M + 1 - m) + ((S.erase m).erase (M + 1 - m)).sum id :=
        (Finset.add_sum_erase (S.erase m) id hdrop_in_em).symm
      have h3 : S'.sum id = (M + 1) + ((S.erase m).erase (M + 1 - m)).sum id :=
        Finset.sum_insert hM1_not
      omega
    have hS'_card : S'.card + 1 = S.card := by
      have h1 : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hmS
      have h2 : ((S.erase m).erase (M + 1 - m)).card + 1 = (S.erase m).card :=
        Finset.card_erase_add_one hdrop_in_em
      have h3 : S'.card = ((S.erase m).erase (M + 1 - m)).card + 1 := Finset.card_insert_of_notMem hM1_not
      omega
    have hS'_ne : S'.Nonempty := ⟨M + 1, mem_insert_self _ _⟩
    have hS'_0 : 0 ∉ S' := fun h => by have := hS'_pos 0 h; omega
    have hM'_eq : S'.max' hS'_ne = M + 1 := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · have := hle_M x (mem_of_mem_erase (mem_of_mem_erase hx')); omega
      · exact Finset.le_max' S' (M + 1) (mem_insert_self _ _)
    have hm'_gt : m < S'.min' hS'_ne := by
      have hmin_mem : S'.min' hS'_ne ∈ S' := Finset.min'_mem S' hS'_ne
      rcases mem_insert.mp hmin_mem with heq | hx'
      · omega
      · have hne_m : S'.min' hS'_ne ≠ m := (mem_erase.mp (mem_of_mem_erase hx')).1
        have hge_m : m ≤ S'.min' hS'_ne := hm_le _ (mem_of_mem_erase (mem_of_mem_erase hx'))
        omega
    have hd'_eq : stairFrom S' (M + 1) (M + 1) = m := by
      apply stairFrom_eq_of_run S' hS'_0
      · intro i hi
        cases i with
        | zero => exact mem_insert_self _ _
        | succ i =>
          apply mem_insert_of_mem
          refine mem_erase.mpr ⟨by omega, mem_erase.mpr ⟨by omega, ?_⟩⟩
          exact hrun_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
      · intro hmem
        rcases mem_insert.mp hmem with heq | hx'
        · omega
        · exact (mem_erase.mp hx').1 rfl
    refine ⟨mem_DSet_iff.mpr ⟨hS'_pos, hS'_sum⟩, ?_, by omega⟩
    unfold franklin
    rw [dif_pos hS'_ne]
    dsimp only
    rw [hM'_eq, hd'_eq, if_neg (by omega)]
    rw [Finset.erase_insert hM1_not, Finset.insert_erase hdrop_in_em, Finset.insert_erase hmS]
  · -- Move B: d < m
    rw [if_neg hmd]
    push Not at hmd
    set S' := insert d (insert (M - d) (S.erase M))
    have hd_lt_drop : d < M - d := by
      by_cases hmeq : m = M + 1 - d
      · have hne_d1 := (hnot_eq_run hmeq).2
        omega
      · omega
    have hdrop_not : M - d ∉ S.erase M := fun h => hd_not (mem_of_mem_erase h)
    have hd_not_S : d ∉ S := fun h => by have := hm_le d h; omega
    have hd_not_ins : d ∉ insert (M - d) (S.erase M) := by
      intro h
      rcases mem_insert.mp h with heq | h'
      · omega
      · exact hd_not_S (mem_of_mem_erase h')
    have hS'_pos : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact hd_pos
      · rcases mem_insert.mp hx1 with rfl | hx2
        · omega
        · exact hpos x (mem_of_mem_erase hx2)
    have hS'_sum : S'.sum id = n := by
      have h1 : S.sum id = M + (S.erase M).sum id := (Finset.add_sum_erase S id hMS).symm
      have h2 : (insert (M - d) (S.erase M)).sum id = (M - d) + (S.erase M).sum id :=
        Finset.sum_insert hdrop_not
      have h3 : S'.sum id = d + (insert (M - d) (S.erase M)).sum id :=
        Finset.sum_insert hd_not_ins
      omega
    have hS'_card : S'.card = S.card + 1 := by
      have h1 : (S.erase M).card + 1 = S.card := Finset.card_erase_add_one hMS
      have h2 : (insert (M - d) (S.erase M)).card = (S.erase M).card + 1 :=
        Finset.card_insert_of_notMem hdrop_not
      have h3 : S'.card = (insert (M - d) (S.erase M)).card + 1 :=
        Finset.card_insert_of_notMem hd_not_ins
      omega
    have hS'_ne : S'.Nonempty := ⟨d, mem_insert_self _ _⟩
    have hS'_0 : 0 ∉ S' := fun h => by have := hS'_pos 0 h; omega
    have hm'_eq : S'.min' hS'_ne = d := by
      apply le_antisymm
      · exact Finset.min'_le S' d (mem_insert_self _ _)
      · apply Finset.le_min'
        intro x hx
        rcases mem_insert.mp hx with rfl | hx1
        · exact le_rfl
        · rcases mem_insert.mp hx1 with rfl | hx2
          · omega
          · have := hm_le x (mem_of_mem_erase hx2); omega
    have hM'_eq : S'.max' hS'_ne = M - 1 := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        rcases mem_insert.mp hx with rfl | hx1
        · omega
        · rcases mem_insert.mp hx1 with rfl | hx2
          · omega
          · have hneM := (mem_erase.mp hx2).1
            have hleM := hle_M x (mem_of_mem_erase hx2)
            omega
      · apply Finset.le_max' S' (M - 1)
        apply mem_insert_of_mem
        by_cases hd1 : d = 1
        · rw [hd1]; exact mem_insert_self _ _
        · apply mem_insert_of_mem
          refine mem_erase.mpr ⟨by omega, ?_⟩
          exact hrun_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hd'_ge : d ≤ stairFrom S' (M - 1) (M - 1) := by
      obtain ⟨_, hnot', _⟩ := stairFrom_spec S' hS'_0 (M - 1) (M - 1) le_rfl
      by_contra hlt
      push Not at hlt
      set k := stairFrom S' (M - 1) (M - 1)
      have hmemk : (M - 1) - k ∈ S' := by
        apply mem_insert_of_mem
        by_cases hk : k + 1 = d
        · rw [show M - 1 - k = M - d by omega]; exact mem_insert_self _ _
        · apply mem_insert_of_mem
          refine mem_erase.mpr ⟨by omega, ?_⟩
          exact hrun_sub (mem_Icc.mpr ⟨by omega, by omega⟩)
      exact hnot' hmemk
    refine ⟨mem_DSet_iff.mpr ⟨hS'_pos, hS'_sum⟩, ?_, by omega⟩
    unfold franklin
    rw [dif_pos hS'_ne]
    dsimp only
    rw [hm'_eq, hM'_eq, if_pos hd'_ge]
    rw [show M - 1 + 1 = M by omega]
    rw [Finset.erase_insert hd_not_ins, Finset.erase_insert hdrop_not, Finset.insert_erase hMS]

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp at hn; omega⟩
    · set t := (s.erase a).erase (f a)
      have hfa : f a ∈ s := hmem a ha
      have hfa_ne : f a ≠ a := hne a ha
      have hfa_in_ea : f a ∈ s.erase a := mem_erase.mpr ⟨hfa_ne, hfa⟩
      have hcard : t.card + 2 = s.card := by
        have h1 := Finset.card_erase_add_one ha
        have h2 := Finset.card_erase_add_one hfa_in_ea
        have ht : t.card = ((s.erase a).erase (f a)).card := rfl
        omega
      have ht_mem : ∀ x ∈ t, f x ∈ t := by
        intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hfx : f x ∈ s := hmem x hx2.2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hfx⟩⟩
        · intro heq
          have := congrArg f heq
          rw [hinv x hx2.2, hinv a ha] at this
          exact hx2.1 this
        · intro heq
          have := congrArg f heq
          rw [hinv x hx2.2] at this
          exact hx1.1 this
      have ht_even : Even t.card :=
        ih t.card (by omega) t ht_mem
          (fun x hx => hinv x (mem_of_mem_erase (mem_of_mem_erase hx)))
          (fun x hx => hne x (mem_of_mem_erase (mem_of_mem_erase hx))) rfl
      rcases ht_even with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

theorem even_q_of_not_pentagonal {n : ℕ} (hn : 1 ≤ n) (hnp : ¬ IsPentagonal n) :
    Even (OMA.S_oeis_a234644.q n) := by
  unfold OMA.S_oeis_a234644.q
  rw [card_distincts_eq_card_DSet]
  refine even_card_of_fpf_involution (DSet n) franklin ?_ ?_ ?_
  · intro S hS; exact (franklin_involution hn hnp hS).1
  · intro S hS; exact (franklin_involution hn hnp hS).2.1
  · intro S hS heq; exact (franklin_involution hn hnp hS).2.2 (congrArg Finset.card heq)

end OMA.FranklinPentagonal

theorem OMA.solution : OMA.R_oeis_a234644_R1.H1 := by
  intro p hp hp7
  have hnp := OMA.FranklinPentagonal.not_pentagonal_of_prime_gt_seven hp hp7
  have heven := OMA.FranklinPentagonal.even_q_of_not_pentagonal (by omega) hnp
  have hq_pos : 1 ≤ OMA.S_oeis_a234644.q p := by
    unfold OMA.S_oeis_a234644.q
    rw [OMA.FranklinPentagonal.card_distincts_eq_card_DSet]
    exact Finset.card_pos.mpr ⟨{p}, OMA.FranklinPentagonal.mem_DSet_iff.mpr
      ⟨fun x hx => by simp only [Finset.mem_singleton] at hx; omega, by simp⟩⟩
  rcases heven with ⟨r, hr⟩
  exact ⟨r - 1, by omega⟩
