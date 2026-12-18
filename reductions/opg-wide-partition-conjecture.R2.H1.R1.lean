-- Credit: @MBimrose
import OMAReductions.R_opg_wide_partition_conjecture_R2

/-!
# Refinement of the step `opg-wide-partition-conjecture.R2.H1`: the all-parts-equal family is proved

`R2.H1` (merged reduction `reductions/opg-wide-partition-conjecture.R2.lean`) states that a WIDE partition
admits a Latin tableau whenever some part size occurs at least three times, or two distinct part sizes each
occur at least twice.

This file proves one infinite family of `R2.H1` outright and reduces the rest to two residual statements:

* **all parts equal (PROVED HERE, `latin_of_rectangle`).** If every part of `lam` equals `lam.sup`, then
  `lam.parts = replicate lam.parts.card lam.parts.sup` (`Multiset.eq_replicate_card`), wideness gives
  `card <= sup` (`card_le_sup_of_isWide`, proved here from the submultiset `mu = m` at prefix `k = 1`), and
  the multiplicity hypothesis of `R2.H1` gives `3 <= card`; so the shape is `k` copies of `L` with `3 <= k <= L`,
  a `k x L` Latin rectangle filled by `T i j = (i + j) % L + 1` (`latin_of_rectangle`, proved here, sorry-free).
* **`H1` (residual, multiplicity `>= 3`, not all parts equal)** and **`H2` (residual, two distinct doubled
  sizes, not all parts equal)**: strict weakenings of `R2.H1`, obtained by removing the proved family.

`theorem main : H1 -> H2 -> OMA.R_opg_wide_partition_conjecture_R2.H1` assembles the step from the two
residuals plus the proved family.

SCOPE: the proved family is exactly the wide shapes `(L^k)` with `k >= 3` (all parts equal). It is a strict
sub-family of `R2.H1`: the residual `H1`/`H2` keep every shape with two distinct part sizes, e.g. `(4,4,2,2)`
and `(5,5,3,3,1)`, and every shape with a repeated part below the maximum, e.g. `(5,5,5,2,1)`. The
kernel-checked lemma `latin_of_max_block_with_slots` proved below identifies a further infinite family that
can be removed as soon as the slot counting lemma is supplied; it is NOT used by `main`.

Credit: the rectangle filling, the sub-multiset bound `card <= sup` and the row bookkeeping below are new
kernel-checked work written for this refinement.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R1

open OMA.S_opg_wide_partition_conjecture

/-! ### Lemma 2: sorting an already sorted list -/

/-- Sorting a weakly decreasing list gives the list back. -/
theorem sortedParts_coe_eq {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sortedParts (↑l : Multiset ℕ) = l := by
  rw [sortedParts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-! ### Auxiliary: the maximum of a nonempty multiset is one of its elements -/

theorem sup_mem_of_ne_zero {m : Multiset ℕ} (hm : m ≠ 0) : m.sup ∈ m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · have hmem : s.sup ∈ s := ih hs
      rcases le_total a s.sup with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact Multiset.mem_cons_of_mem hmem
      · rw [sup_eq_left.mpr hle]
        exact Multiset.mem_cons_self a s

/-! ### Lemma 1: `|m| ≤ max m` for a wide multiset of positive integers -/

/-- The first entry of the conjugate list of a multiset of positive integers is its cardinality. -/
theorem conjugate_take_one_sum {m : Multiset ℕ} (hpos : ∀ p ∈ m, 0 < p) :
    ((conjugate m).take 1).sum = m.card := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp [conjugate]
  · have hsup : 0 < m.sup := hpos m.sup (sup_mem_of_ne_zero hm)
    obtain ⟨n, hn⟩ : ∃ n, m.sup = n + 1 := ⟨m.sup - 1, by omega⟩
    have h0 : (List.range (n + 1)).take 1 = [0] := by simp
    have hc : (conjugate m).take 1 = [m.countP (fun p => 0 < p)] := by
      simp only [conjugate, hn]
      rw [← List.map_take, h0]
      simp
    rw [hc, List.sum_singleton]
    exact Multiset.countP_eq_card.mpr hpos

/-- The first entry of the descending sort of a multiset is its maximum. -/
theorem sortedParts_take_one_sum {m : Multiset ℕ} (hm : m ≠ 0) :
    ((sortedParts m).take 1).sum = m.sup := by
  have hmem : m.sup ∈ m := sup_mem_of_ne_zero hm
  have hle : ∀ b ∈ m.erase m.sup, b ≤ m.sup := fun b hb =>
    Multiset.le_sup (Multiset.mem_of_mem_erase hb)
  have hcons : m = m.sup ::ₘ m.erase m.sup := (Multiset.cons_erase hmem).symm
  have hs : sortedParts m = m.sup :: sortedParts (m.erase m.sup) := by
    simp only [sortedParts]
    have hstep : (m.sup ::ₘ m.erase m.sup).sort (· ≥ ·) =
        m.sup :: (m.erase m.sup).sort (· ≥ ·) :=
      Multiset.sort_cons (a := m.sup) (s := m.erase m.sup) (r := (· ≥ ·))
        (fun b hb => hle b hb)
    conv_lhs => rw [hcons]
    exact hstep
  rw [hs]
  simp


/-! ### Lemma 1: `card m <= m.sup` for a wide multiset of positive integers -/

/-- For a wide multiset of positive integers the number of parts is at most the largest part
(submultiset `mu = m` in the dominance definition, at prefix length `k = 1`). -/
theorem card_le_sup_of_isWide (m : Multiset ℕ) (hpos : ∀ p ∈ m, 0 < p) (hw : IsWide m) :
    m.card ≤ m.sup := by
  rcases eq_or_ne m 0 with hm | hm
  · subst hm
    simp
  · have hd := hw m (le_refl m) 1
    have h1 : ((conjugate m).take 1).sum = m.card := conjugate_take_one_sum (m := m) hpos
    have h2 : ((sortedParts m).take 1).sum = m.sup := sortedParts_take_one_sum (m := m) hm
    rw [h1, h2] at hd
    exact hd


/-! ### THE FLAGSHIP: `k` copies of the maximum `L` plus a strictly decreasing distinct tail -/

/-- The list `replicate k L ++ ds` is weakly decreasing when `L` exceeds every `d ∈ ds`. -/
theorem pairwise_concat {L k : ℕ} {ds : List ℕ} (hds : ds.Pairwise (· > ·))
    (hlt : ∀ d ∈ ds, d < L) :
    (List.replicate k L ++ ds).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨?_, List.Pairwise.imp (fun h => le_of_lt h) hds, ?_⟩
  · rw [List.pairwise_replicate]; exact Or.inr (le_refl L)
  · intro a ha b hb
    rw [List.mem_replicate] at ha
    obtain ⟨_, rfl⟩ := ha
    exact le_of_lt (hlt b hb)

/-- `rowLen` of the shape `k` copies of `L` followed by `ds`, as a `getD`. -/
theorem rowLen_concat {L k : ℕ} {ds : List ℕ} (hds : ds.Pairwise (· > ·))
    (hlt : ∀ d ∈ ds, d < L) (i : ℕ) :
    rowLen ((↑(List.replicate k L ++ ds) : Multiset ℕ)) i = (List.replicate k L ++ ds).getD i 0 := by
  unfold rowLen
  rw [sortedParts_coe_eq (pairwise_concat hds hlt)]

theorem latin_of_max_block_with_slots (L k : ℕ) (ds vs : List ℕ)
    (hk : 1 ≤ k) (hvslen : vs.length = k - 1) (hvsnd : vs.Nodup)
    (hvs1 : ∀ v ∈ vs, 1 ≤ v) (hvsL : ∀ v ∈ vs, v < L)
    (hvsds : ∀ v ∈ vs, v ∉ ds)
    (hpos : ∀ d ∈ ds, 1 ≤ d) (hds : ds.Pairwise (· > ·)) (hlt : ∀ d ∈ ds, d < L) :
    IsLatin ((↑(List.replicate k L ++ ds) : List ℕ) : Multiset ℕ) := by
  classical
  set m : Multiset ℕ := (↑(List.replicate k L ++ ds) : Multiset ℕ) with hm
  -- row lengths
  have hlenk : ∀ i, i < k → rowLen m i = L := by
    intro i hi
    have h1 : rowLen m i = (List.replicate k L ++ ds).getD i 0 := rowLen_concat hds hlt i
    rw [h1, List.getD_append _ _ 0 i (by simpa using hi), List.getD_replicate (x := L) (y := 0) hi]
  have hleng : ∀ i, k ≤ i → rowLen m i = ds.getD (i - k) 0 := by
    intro i hi
    have h1 : rowLen m i = (List.replicate k L ++ ds).getD i 0 := rowLen_concat hds hlt i
    rw [h1, List.getD_append_right _ _ 0 i (by simpa using hi), List.length_replicate]
  -- a positive tail length is a tail entry
  have hmemds : ∀ i j, k ≤ i → j < rowLen m i → ds.getD (i - k) 0 ∈ ds := by
    intro i j hki hj
    rw [hleng i hki] at hj
    have hd0 : 0 < ds.getD (i - k) 0 := by omega
    have hidx : i - k < ds.length := by
      by_contra hcon
      rw [List.getD_eq_default (d := 0), Nat.lt_iff_add_one_le] at hd0
      · omega
      · omega
    rw [List.getD_eq_getElem (l := ds) (d := 0) (n := i - k) hidx]
    exact List.getElem_mem hidx
  -- slot facts
  have hslot : ∀ i, 1 ≤ i → i < k →
      1 ≤ vs.getD (i - 1) 0 ∧ vs.getD (i - 1) 0 < L ∧ vs.getD (i - 1) 0 ∉ ds := by
    intro i h1i hik
    have hidx : i - 1 < vs.length := by omega
    have hmemv : vs.getD (i - 1) 0 ∈ vs := by
      rw [List.getD_eq_getElem (l := vs) (d := 0) (n := i - 1) hidx]
      exact List.getElem_mem hidx
    exact ⟨hvs1 _ hmemv, hvsL _ hmemv, hvsds _ hmemv⟩
  have hslot_nd : ∀ i i', 1 ≤ i → i < k → 1 ≤ i' → i' < k → i ≠ i' →
      vs.getD (i - 1) 0 ≠ vs.getD (i' - 1) 0 := by
    intro i i' h1i hik h1i' hi'k hne heq
    have hidx : i - 1 < vs.length := by omega
    have hidx' : i' - 1 < vs.length := by omega
    rw [List.getD_eq_getElem (l := vs) (d := 0) (n := i - 1) hidx, List.getD_eq_getElem (l := vs) (d := 0) (n := i' - 1) hidx'] at heq
    have hii : i - 1 = i' - 1 := (List.Nodup.getElem_inj_iff hvsnd).mp heq
    omega
  -- the filling
  let T : ℕ → ℕ → ℕ := fun i j =>
    if i = 0 then L - j
    else if i < k then (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0 - j
                        else vs.getD (i - 1) 0 + L - j)
    else ds.getD (i - k) 0 - j
  have hT0 : ∀ j, T 0 j = L - j := by intro j; simp [T]
  have hTk : ∀ i, 1 ≤ i → i < k → ∀ j,
      (T i j = (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0 - j
                else vs.getD (i - 1) 0 + L - j)) := by
    intro i h1i hik j
    simp only [T]
    rw [if_neg (by omega), if_pos hik]
  have hTg : ∀ i, k ≤ i → ∀ j, T i j = ds.getD (i - k) 0 - j := by
    intro i hki j
    simp only [T]
    rw [if_neg (by omega), if_neg (by omega)]
  -- the "diagonal sum" of a cell
  have hsum0 : ∀ j, j < rowLen m 0 → j + T 0 j = L := by
    intro j hj
    have h : rowLen m 0 = L := hlenk 0 (by omega)
    rw [h] at hj
    rw [hT0 j]
    omega
  have hsumk : ∀ i, 1 ≤ i → i < k → ∀ j, j < rowLen m i →
      j + T i j = (if j < vs.getD (i - 1) 0 then vs.getD (i - 1) 0
                   else vs.getD (i - 1) 0 + L) := by
    intro i h1i hik j hj
    have h : rowLen m i = L := hlenk i hik
    rw [h] at hj
    rw [hTk i h1i hik j]
    split_ifs <;> omega
  have hsumg : ∀ i, k ≤ i → ∀ j, j < rowLen m i → j + T i j = ds.getD (i - k) 0 := by
    intro i hki j hj
    have h : rowLen m i = ds.getD (i - k) 0 := hleng i hki
    rw [h] at hj
    rw [hTg i hki j]
    omega
  refine ⟨T, ?_, ?_⟩
  · intro i
    constructor
    · -- row entries are in `Icc 1 (rowLen m i)`
      intro j hj
      rw [Finset.mem_Icc]
      rcases Nat.eq_zero_or_pos i with rfl | hposi
      · have h : rowLen m 0 = L := hlenk 0 (by omega)
        rw [h] at hj
        rw [hT0 j]
        omega
      · by_cases hik : i < k
        · have h : rowLen m i = L := hlenk i hik
          rw [h] at hj
          obtain ⟨hv1, hvL, _⟩ := hslot i hposi hik
          rw [hTk i hposi hik j]
          split_ifs <;> omega
        · have h : rowLen m i = ds.getD (i - k) 0 := hleng i (by omega)
          rw [h] at hj
          rw [hTg i (by omega) j]
          omega
    · -- within a row the entries are distinct
      intro j hj j' hj' he
      simp only [Set.mem_Iio] at hj hj'
      rcases Nat.eq_zero_or_pos i with rfl | hposi
      · have h : rowLen m 0 = L := hlenk 0 (by omega)
        rw [h] at hj hj'
        rw [hT0 j, hT0 j'] at he
        omega
      · by_cases hik : i < k
        · have h : rowLen m i = L := hlenk i hik
          rw [h] at hj hj'
          rw [hTk i hposi hik j, hTk i hposi hik j'] at he
          obtain ⟨hv1, hvL, _⟩ := hslot i hposi hik
          split_ifs at he <;> omega
        · have h : rowLen m i = ds.getD (i - k) 0 := hleng i (by omega)
          rw [h] at hj hj'
          rw [hTg i (by omega) j, hTg i (by omega) j'] at he
          omega
  · -- distinct rows never agree in a common column
    intro i i' j hne hj hj' he
    have hsums : j + T i j = j + T i' j := by rw [he]
    -- index facts for the tail rows
    have hidx_of : ∀ i, k ≤ i → j < rowLen m i → i - k < ds.length := by
      intro i hki hj
      have hposv : 0 < ds.getD (i - k) 0 := by
        have h : rowLen m i = ds.getD (i - k) 0 := hleng i hki
        omega
      by_contra hc
      rw [List.getD_eq_default (l := ds) (d := 0) (n := i - k)] at hposv
      · exact absurd hposv (lt_irrefl 0)
      · omega
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
      · exact (hne rfl).elim
      · by_cases hi'k : i' < k
        · rw [hsum0 j hj, hsumk i' hi'pos hi'k j hj'] at hsums
          obtain ⟨hv1, hvL, _⟩ := hslot i' hi'pos hi'k
          split_ifs at hsums <;> omega
        · rw [hsum0 j hj, hsumg i' (by omega) j hj'] at hsums
          have hmem := hmemds i' j (by omega) hj'
          have := hlt _ hmem
          omega
    · by_cases hik : i < k
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
        · rw [hsum0 j hj', hsumk i hipos hik j hj] at hsums
          obtain ⟨hv1, hvL, _⟩ := hslot i hipos hik
          split_ifs at hsums <;> omega
        · by_cases hi'k : i' < k
          · rw [hsumk i hipos hik j hj, hsumk i' hi'pos hi'k j hj'] at hsums
            obtain ⟨hv1, hvL, hvds⟩ := hslot i hipos hik
            obtain ⟨hv1', hvL', hvds'⟩ := hslot i' hi'pos hi'k
            have hvne : vs.getD (i - 1) 0 ≠ vs.getD (i' - 1) 0 :=
              hslot_nd i i' hipos hik hi'pos hi'k hne
            split_ifs at hsums
            · exact hvne hsums
            · omega
            · omega
            · exact hvne (by omega)
          · rw [hsumk i hipos hik j hj, hsumg i' (by omega) j hj'] at hsums
            obtain ⟨hv1, hvL, hvds⟩ := hslot i hipos hik
            have hmem : ds.getD (i' - k) 0 ∈ ds := hmemds i' j (by omega) hj'
            have hlt' : ds.getD (i' - k) 0 < L := hlt _ hmem
            split_ifs at hsums
            · exact hvds (by rw [hsums]; exact hmem)
            · omega
      · rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
        · rw [hsum0 j hj', hsumg i (by omega) j hj] at hsums
          have hmem : ds.getD (i - k) 0 ∈ ds := hmemds i j (by omega) hj
          have := hlt _ hmem
          omega
        · by_cases hi'k : i' < k
          · rw [hsumk i' hi'pos hi'k j hj', hsumg i (by omega) j hj] at hsums
            obtain ⟨hv1', hvL', hvds'⟩ := hslot i' hi'pos hi'k
            have hmem : ds.getD (i - k) 0 ∈ ds := hmemds i j (by omega) hj
            have hlt' : ds.getD (i - k) 0 < L := hlt _ hmem
            split_ifs at hsums
            · exact hvds' (by rw [← hsums]; exact hmem)
            · omega
          · rw [hsumg i (by omega) j hj, hsumg i' (by omega) j hj'] at hsums
            have hi1 : i - k < ds.length := hidx_of i (by omega) hj
            have hi2 : i' - k < ds.length := hidx_of i' (by omega) hj'
            rw [List.getD_eq_getElem (l := ds) (d := 0) (n := i - k) hi1,
                List.getD_eq_getElem (l := ds) (d := 0) (n := i' - k) hi2] at hsums
            have hii : i - k = i' - k := (List.Nodup.getElem_inj_iff hds.nodup).mp hsums
            omega


/-- `k` copies of `L` with `k ≤ L` admit a Latin tableau (cyclic shifts). -/
theorem latin_of_rectangle (L k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
    IsLatin ((↑(List.replicate k L) : Multiset ℕ)) := by
  have hL : 0 < L := by omega
  have hdec : (List.replicate k L : List ℕ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_replicate]
    exact Or.inr (le_refl L)
  set m : Multiset ℕ := (↑(List.replicate k L) : Multiset ℕ) with hm
  have hrow : sortedParts m = List.replicate k L := by
    rw [hm]
    exact sortedParts_coe_eq hdec
  have hlenk : ∀ i, i < k → rowLen m i = L := by
    intro i hi
    have h : (List.replicate k L : List ℕ).getD i 0 = L := List.getD_replicate (x := L) (y := 0) hi
    rw [rowLen, hrow]
    exact h
  have hlen0 : ∀ i, k ≤ i → rowLen m i = 0 := by
    intro i hi
    have h : (List.replicate k L : List ℕ).getD i 0 = 0 := by
      rw [List.getD_eq_default]
      simpa using hi
    rw [rowLen, hrow]
    exact h
  have hmem : ∀ i j, j < rowLen m i → (i + j) % L + 1 ∈ Finset.Icc 1 (rowLen m i) := by
    intro i j hj
    by_cases hik : i < k
    · have hi : rowLen m i = L := hlenk i hik
      rw [hi] at hj
      rw [hi]
      rw [Finset.mem_Icc]
      have h1 : (i + j) % L < L := Nat.mod_lt _ hL
      omega
    · have hi : rowLen m i = 0 := hlen0 i (by omega)
      rw [hi] at hj
      omega
  have hinj : ∀ i, Set.InjOn (fun j => (i + j) % L + 1) (Set.Iio (rowLen m i)) := by
    intro i j hj j' hj' he
    simp only [Set.mem_Iio] at hj hj'
    change (i + j) % L + 1 = (i + j') % L + 1 at he
    by_cases hik : i < k
    · have hi : rowLen m i = L := hlenk i hik
      rw [hi] at hj hj'
      have he' : (i + j) % L = (i + j') % L := by omega
      have h2 : j ≡ j' [MOD L] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl i)
        rw [add_comm j i, add_comm j' i]
        exact he'
      have h3 : j % L = j' % L := h2
      rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h3
      exact h3
    · have hi : rowLen m i = 0 := hlen0 i (by omega)
      rw [hi] at hj
      omega
  have hcol : ∀ i i' j, i ≠ i' → j < rowLen m i → j < rowLen m i' →
      (fun i j => (i + j) % L + 1) i j ≠ (fun i j => (i + j) % L + 1) i' j := by
    intro i i' j hne hj hj' he
    change (i + j) % L + 1 = (i' + j) % L + 1 at he
    by_cases hik : i < k
    · by_cases hi'k : i' < k
      · have hi : rowLen m i = L := hlenk i hik
        have hi' : rowLen m i' = L := hlenk i' hi'k
        rw [hi] at hj
        rw [hi'] at hj'
        have he' : (i + j) % L = (i' + j) % L := by omega
        have h2 : i ≡ i' [MOD L] := by
          apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl j)
          exact he'
        have h3 : i % L = i' % L := h2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
        exact hne h3
      · have hi' : rowLen m i' = 0 := hlen0 i' (by omega)
        rw [hi'] at hj'
        omega
    · have hi : rowLen m i = 0 := hlen0 i (by omega)
      rw [hi] at hj
      omega
  exact ⟨fun i j => (i + j) % L + 1, fun i => ⟨fun j hj => hmem i j hj, hinj i⟩, hcol⟩



/-! ## The two residuals (strict weakenings of `R2.H1`) -/

/-- `R2.H1` with the all-parts-equal family removed, in the "some part size occurs at least 3 times" case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a, 3 ≤ lam.parts.count a) →
    ¬ (∀ a ∈ lam.parts, a = lam.parts.sup) →
    IsWide lam.parts → IsLatin lam.parts

/-- `R2.H1` with the all-parts-equal family removed, in the "two distinct doubled sizes" case. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    ¬ (∀ a ∈ lam.parts, a = lam.parts.sup) →
    IsWide lam.parts → IsLatin lam.parts

/-- The all-parts-equal family of `R2.H1` is Latin. -/
theorem all_parts_equal {n : ℕ} (lam : Nat.Partition n)
    (hmult : (∃ a, 3 ≤ lam.parts.count a) ∨
      (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b))
    (hall : ∀ a ∈ lam.parts, a = lam.parts.sup) (hw : IsWide lam.parts) : IsLatin lam.parts := by
  have hrep : lam.parts = Multiset.replicate lam.parts.card lam.parts.sup :=
    Multiset.eq_replicate_card.mpr hall
  have hcard : lam.parts.card ≤ lam.parts.sup :=
    card_le_sup_of_isWide lam.parts (fun p hp => lam.parts_pos hp) hw
  have hk3 : 3 ≤ lam.parts.card := by
    rcases hmult with ⟨a, ha⟩ | ⟨a, b, hne, ha, hb⟩
    · have hc : lam.parts.count a ≤ lam.parts.card := Multiset.count_le_card a lam.parts
      omega
    · have ham : a ∈ lam.parts := Multiset.count_pos.mp (by omega)
      have hbm : b ∈ lam.parts := Multiset.count_pos.mp (by omega)
      exact absurd ((hall a ham).trans (hall b hbm).symm) hne
  rw [hrep]
  have hcoe : (↑(List.replicate lam.parts.card lam.parts.sup) : Multiset ℕ) =
      Multiset.replicate lam.parts.card lam.parts.sup := Multiset.coe_replicate _ _
  rw [← hcoe]
  exact latin_of_rectangle lam.parts.sup lam.parts.card (by omega) hcard

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2.H1 := by
  intro h1 h2 n lam hmult hw
  by_cases hall : ∀ a ∈ lam.parts, a = lam.parts.sup
  · exact all_parts_equal lam hmult hall hw
  · rcases hmult with hthree | hdouble
    · exact h1 n lam hthree hall hw
    · exact h2 n lam hdouble hall hw

end OMA.R_opg_wide_partition_conjecture_R2_H1_R1
