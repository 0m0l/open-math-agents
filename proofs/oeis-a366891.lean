import OMAStatements.S_oeis_a366891
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic

namespace OMA.X_oeis_a366891

open OMA.S_oeis_a366891

theorem growth_eq_iff {α : Type} [BEq α] [LawfulBEq α]
    (f : ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    restrictedGrowth f i = restrictedGrowth f j ↔ f i = f j := by
  let xs := (List.range (i + 1)).map f
  let ys := (List.range (j + 1)).map f
  have hprefix : (List.range (i + 1)).map f <+: (List.range (j + 1)).map f := by
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ j h ih =>
      refine ih.trans ?_
      have hr := @List.range_succ (j + 1)
      change (List.range (j + 1)).map f <+: (List.range (j + 1 + 1)).map f
      rw [hr, List.map_append]
      exact List.prefix_append _ _
  have hp : xs.eraseDups <+: ys.eraseDups := by
    obtain ⟨zs, hz⟩ := hprefix
    change xs ++ zs = ys at hz
    rw [← hz, List.eraseDups_append]
    exact List.prefix_append _ _
  have hi : f i ∈ xs.eraseDups :=
    List.mem_eraseDups.mpr <| List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have hj : f j ∈ ys.eraseDups :=
    List.mem_eraseDups.mpr <| List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hi' := hp.subset hi
  unfold restrictedGrowth
  change xs.eraseDups.idxOf (f i) + 1 = ys.eraseDups.idxOf (f j) + 1 ↔ _
  rw [hp.idxOf_eq_of_mem hi, Nat.add_right_cancel_iff]
  constructor
  · intro h
    have h' := congrArg (fun v => ys.eraseDups[v]?) h
    simpa only [List.getElem?_idxOf hi', List.getElem?_idxOf hj, Option.some.injEq] using h'
  · intro h
    rw [h]

theorem primeAt {k p : ℕ} (hp : p.Prime) (h : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := h ▸ Nat.nth_count hp

theorem prime8 : Nat.nth Nat.Prime 8 = 23 := by
  apply primeAt <;> decide +kernel

theorem prime14 : Nat.nth Nat.Prime 14 = 47 := by
  apply primeAt <;> decide +kernel

theorem prime24 : Nat.nth Nat.Prime 24 = 97 := by
  apply primeAt <;> decide +kernel

theorem prime5 : Nat.nth Nat.Prime 5 = 13 := by
  apply primeAt <;> decide +kernel

theorem prime42 : Nat.nth Nat.Prime 42 = 191 := by
  apply primeAt <;> decide +kernel

theorem bin_even (j n : ℕ) (hn : 1 < n) (he : n % 2 = 0) :
    binaryPrimeProduct j n = Nat.nth Nat.Prime j * binaryPrimeProduct j (n / 2) := by
  rw [binaryPrimeProduct]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, he]

theorem bin_odd (j n : ℕ) (hn : 1 < n) (he : n % 2 ≠ 0) :
    binaryPrimeProduct j n = binaryPrimeProduct (j + 1) (n / 2) := by
  rw [binaryPrimeProduct]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, he]

theorem bin_one (j : ℕ) : binaryPrimeProduct j 1 = Nat.nth Nat.Prime j := by
  rw [binaryPrimeProduct]
  simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem xval : a163511 68694183827 = 1689439791457775 := by
  simp (disch := decide) only [a163511, bin_even, bin_odd, bin_one, Nat.reduceDiv,
    Nat.reduceAdd, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    prime8, prime14, prime24, Nat.reduceMul]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem yval : a163511 13510798881907741 = 1575773496518793 := by
  simp (disch := decide) only [a163511, bin_even, bin_odd, bin_one, Nat.reduceDiv,
    Nat.reduceAdd, Nat.nth_prime_one_eq_three, Nat.nth_prime_four_eq_eleven,
    prime5, prime8, prime42, Nat.reduceMul]

def x : ℕ := 1689439791457775
def y : ℕ := 1575773496518793

theorem a000593_eq_sigma {m : ℕ} (hm : m % 2 = 1) :
    a000593 m = ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply, a000593]
  congr 1
  refine Finset.filter_true_of_mem ?_
  intro d hd
  have hnd : ¬ 2 ∣ m := by omega
  by_contra h
  have hzero : d % 2 = 0 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 2)
    omega
  exact hnd ((Nat.dvd_of_mod_eq_zero hzero).trans (Nat.dvd_of_mem_divisors hd))

theorem xSum : a000593 x = 2629895649374448 := by
  rw [a000593_eq_sigma (by decide),
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide)]
  decide +kernel

theorem ySum : a000593 y = 2629895649374448 := by
  rw [a000593_eq_sigma (by decide),
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide)]
  decide +kernel

theorem xOldProduct : a336467 x = 964467 := by
  decide +kernel

theorem yOldProduct : a336467 y = 964467 := by
  decide +kernel

theorem xNewProduct : a206787 x = 5419008 := by
  decide +kernel

theorem yNewProduct : a206787 y = 3096576 := by
  decide +kernel

theorem xSupport : oddPrimeFactors x = [5, 7, 23, 47, 97].toFinset := by
  decide +kernel

theorem ySupport : oddPrimeFactors y = [11, 13, 23, 191, 3].toFinset := by
  decide +kernel

theorem sort_eq_of_perm {as bs : List ℕ} (h : as.Perm bs) :
    as.mergeSort (fun a b => decide (b ≤ a)) =
      bs.mergeSort (fun a b => decide (b ≤ a)) := by
  let cmp := fun a b : ℕ => decide (b ≤ a)
  have ha := List.mergeSort_perm as cmp
  have hb := List.mergeSort_perm bs cmp
  apply ((ha.trans h).trans hb.symm).eq_of_pairwise' (r := fun a b : ℕ => b ≤ a)
  · exact List.pairwise_mergeSort' (fun a b : ℕ => b ≤ a) _
  · exact List.pairwise_mergeSort' (fun a b : ℕ => b ≤ a) _

theorem sorted_exponents {m : ℕ} {ps : List ℕ}
    (hs : oddPrimeFactors m = ps.toFinset) (hp : ps.Nodup) :
    ((oddPrimeFactors m).toList.map m.factorization).mergeSort (fun a b => decide (b ≤ a)) =
      (ps.map m.factorization).mergeSort (fun a b => decide (b ≤ a)) := by
  have hperm : (oddPrimeFactors m).toList.Perm ps := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hp).mpr
    intro a
    rw [Finset.mem_toList, hs, List.mem_toFinset]
  exact sort_eq_of_perm (hperm.map m.factorization)

theorem xExps : [5, 7, 23, 47, 97].map x.factorization = [2, 2, 5, 2, 1] := by
  decide +kernel

theorem yExps : [11, 13, 23, 191, 3].map y.factorization = [5, 2, 2, 2, 1] := by
  decide +kernel

theorem oldExps : a336158 x = a336158 y := by
  unfold a336158
  dsimp only
  rw [sorted_exponents xSupport (by decide), sorted_exponents ySupport (by decide),
    xExps, yExps]
  have hp : ([2, 2, 5, 2, 1] : List ℕ).Perm [5, 2, 2, 2, 1] :=
    (List.Perm.cons 2 (List.Perm.swap 5 2 [2, 1])).trans
      (List.Perm.swap 5 2 [2, 2, 1])
  rw [sort_eq_of_perm hp]

theorem oldLabel : a351040Original x = a351040Original y := by
  unfold a351040Original
  symm
  apply (growth_eq_iff _ (show y - 1 ≤ x - 1 by decide)).2
  rw [show y - 1 + 1 = y by decide, show x - 1 + 1 = x by decide,
    xSum, ySum, oldExps, xOldProduct, yOldProduct]

theorem oldOuterLabels :
    restrictedGrowth (fun k => a351040Original (a163511 k)) 68694183827 =
      restrictedGrowth (fun k => a351040Original (a163511 k)) 13510798881907741 := by
  apply (growth_eq_iff _ (show 68694183827 ≤ 13510798881907741 by decide)).2
  rw [xval, yval]
  exact oldLabel

theorem newLabelsDifferent : a366891 68694183827 ≠ a366891 13510798881907741 := by
  intro h
  unfold a366891 at h
  have h' := (growth_eq_iff _ (show 68694183827 ≤ 13510798881907741 by decide)).1 h
  have hc := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h'
  change a206787 (a163511 68694183827) = a206787 (a163511 13510798881907741) at hc
  rw [xval, yval] at hc
  change a206787 x = a206787 y at hc
  rw [xNewProduct, yNewProduct] at hc
  exact (by decide : (5419008 : ℕ) ≠ 3096576) hc

end OMA.X_oeis_a366891

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a366891.main) := by
  intro h
  exact OMA.X_oeis_a366891.newLabelsDifferent <|
    (h 68694183827).trans (OMA.X_oeis_a366891.oldOuterLabels.trans (h 13510798881907741).symm)
