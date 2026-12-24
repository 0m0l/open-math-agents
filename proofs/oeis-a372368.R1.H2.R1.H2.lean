import OMAReductions.R_oeis_a372368_R1_H2_R1

/-!
# Uniqueness for OEIS A372368

We prove that the sequence `seqList k` always has length `k + 1`, contains only positive integers,
and is duplicate-free (`Nodup`). Every step appends a fresh positive integer (either the smallest
novel prime, or the smallest novel positive multiple of `primeBelow (gpf last)`, which is at least
`2` whenever `rad last` is not a primorial). Since `a n` agrees with `(seqList k)[n - 1]` for all
`1 ≤ n ≤ k`, injectivity follows directly from `List.Nodup.getElem_inj_iff`.
-/

namespace OMA.OeisA372368Unique

open OMA.S_oeis_a372368
open Classical

private theorem le_list_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl | htl
    · omega
    · have := ih htl
      omega

private theorem primeBelow_gpf_pos {x : ℕ} (hnp : ¬ IsPrimorial (rad x)) :
    0 < primeBelow (gpf x) := by
  have hex : ∃ r ∈ x.primeFactors, 2 < r := by
    by_contra hall
    push Not at hall
    have hsub : x.primeFactors ⊆ ({2} : Finset ℕ) := by
      intro p hp
      simp only [Finset.mem_singleton]
      have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
      have hple : p ≤ 2 := hall p hp
      omega
    rcases Finset.subset_singleton_iff.mp hsub with hempty | htwo
    · apply hnp
      refine ⟨0, ?_⟩
      simp only [rad, hempty, Finset.prod_empty]
      decide
    · apply hnp
      refine ⟨2, ?_⟩
      simp only [rad, htwo, Finset.prod_singleton]
      decide
  obtain ⟨r, hr_mem, hr_gt⟩ := hex
  have hgpf_gt : 2 < gpf x :=
    hr_gt.trans_le (le_csSup (Finset.bddAbove _) (Finset.mem_coe.mpr hr_mem))
  have h2_mem : (2 : ℕ) ∈ {p : ℕ | Nat.Prime p ∧ p < gpf x} := ⟨Nat.prime_two, hgpf_gt⟩
  have hbdd : BddAbove {p : ℕ | Nat.Prime p ∧ p < gpf x} := ⟨gpf x, fun _ hp ↦ hp.2.le⟩
  have hge : 2 ≤ primeBelow (gpf x) := le_csSup hbdd h2_mem
  omega

private theorem seqList_inv (k : ℕ) :
    (seqList k).length = k + 1 ∧ (seqList k).Nodup ∧ ∀ x ∈ seqList k, 0 < x := by
  induction k with
  | zero => simp [seqList]
  | succ k ih =>
    obtain ⟨hlen, hnd, hpos⟩ := ih
    let last := (seqList k).getD ((seqList k).length - 1) 0
    have hidx : (seqList k).length - 1 < (seqList k).length := by omega
    have hlast_mem : last ∈ seqList k := by
      change (seqList k).getD ((seqList k).length - 1) 0 ∈ seqList k
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    let nxt :=
      if IsPrimorial (rad last) then
        sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqList k}
      else
        sInf {m : ℕ | 0 < m ∧ primeBelow (gpf last) ∣ m ∧ m ∉ seqList k}
    have hnxt : 0 < nxt ∧ nxt ∉ seqList k := by
      by_cases hpr : IsPrimorial (rad last)
      · have hdef : nxt = sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqList k} := by
          simp [nxt, hpr]
        rw [hdef]
        obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((seqList k).sum + 1)
        have hne : {p : ℕ | Nat.Prime p ∧ p ∉ seqList k}.Nonempty :=
          ⟨p, hp_prime, fun hmem ↦ by have := le_list_sum hmem; omega⟩
        have hmem := Nat.sInf_mem hne
        exact ⟨hmem.1.pos, hmem.2⟩
      · have hdef : nxt = sInf {m : ℕ | 0 < m ∧ primeBelow (gpf last) ∣ m ∧ m ∉ seqList k} := by
          simp [nxt, hpr]
        rw [hdef]
        let q := primeBelow (gpf last)
        have hq : 0 < q := primeBelow_gpf_pos hpr
        have hmul_pos : 0 < q * ((seqList k).sum + 1) := Nat.mul_pos hq (by omega)
        have hmul_not : q * ((seqList k).sum + 1) ∉ seqList k := fun hmem ↦ by
          have hle := le_list_sum hmem
          nlinarith
        have hne : {m : ℕ | 0 < m ∧ q ∣ m ∧ m ∉ seqList k}.Nonempty :=
          ⟨q * ((seqList k).sum + 1), hmul_pos, dvd_mul_right q _, hmul_not⟩
        have hmem := Nat.sInf_mem hne
        exact ⟨hmem.1, hmem.2.2⟩
    have hseq : seqList (k + 1) = seqList k ++ [nxt] := by
      simp [seqList, last, nxt]
    rw [hseq]
    refine ⟨by simp [hlen], ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun y hy z hz ↦ ?_⟩
      simp only [List.mem_singleton] at hz
      subst hz
      exact fun heq ↦ hnxt.2 (heq ▸ hy)
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact hpos x hx'
      · exact hnxt.1

private theorem seqList_getD_succ (k i : ℕ) (hi : i < k + 1) :
    (seqList (k + 1)).getD i 0 = (seqList k).getD i 0 := by
  have hlen : (seqList k).length = k + 1 := (seqList_inv k).1
  have hi_k : i < (seqList k).length := by omega
  rw [seqList, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ hi_k, List.getElem_append_left hi_k]

private theorem seqList_getD_le {j k i : ℕ} (hjk : j ≤ k) (hi : i < j + 1) :
    (seqList j).getD i 0 = (seqList k).getD i 0 := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · rw [ih (by omega), ← seqList_getD_succ m i (by omega)]

private theorem a_eq_getElem {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k)
    (hlt : n - 1 < (seqList k).length) : a n = (seqList k)[n - 1] := by
  unfold a
  rw [seqList_getD_le hnk (by omega), List.getD_eq_getElem _ _ hlt]

end OMA.OeisA372368Unique

open OMA.S_oeis_a372368 OMA.OeisA372368Unique

theorem OMA.solution : OMA.R_oeis_a372368_R1_H2_R1.H2 := by
  intro m _ n n' ⟨hn1, hna⟩ ⟨hn'1, hn'a⟩
  let k := max n n'
  have hlen : (seqList k).length = k + 1 := (seqList_inv k).1
  have hnd : (seqList k).Nodup := (seqList_inv k).2.1
  have hlt1 : n - 1 < (seqList k).length := by omega
  have hlt2 : n' - 1 < (seqList k).length := by omega
  have heq : (seqList k)[n - 1]'hlt1 = (seqList k)[n' - 1]'hlt2 := by
    rw [← a_eq_getElem hn1 (le_max_left n n') hlt1,
        ← a_eq_getElem hn'1 (le_max_right n n') hlt2, hna, hn'a]
  have hidx : n - 1 = n' - 1 := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega
