import OMAStatements.S_oeis_a340527

namespace OMA.S_oeis_a340527

open Finset
open Multiset (replicate le_count_iff_replicate_le sum_replicate mem_of_le mem_replicate)

-- Choosing j copies of d leaves weight n - j * d, for j from one to the multiplicity.
private theorem marked_count {n d : ℕ} (p : Nat.Partition n) (hd : 0 < d) :
    ((range n).filter (fun k => d ∣ n - k ∧ n - k ≤ p.parts.count d * d)).card =
      p.parts.count d := by
  let c := p.parts.count d
  have hr : replicate c d ≤ p.parts := le_count_iff_replicate_le.mp le_rfl
  have mass := congrArg Multiset.sum (tsub_add_cancel_of_le hr)
  simp only [Multiset.sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, p.parts_sum] at mass
  have bound {j : ℕ} (hj : j ∈ range c) : (j + 1) * d ≤ c * d :=
    Nat.mul_le_mul_right d (mem_range.mp hj)
  change _ = c
  conv_rhs => rw [← card_range c]
  symm
  refine card_bij (fun j _ => n - (j + 1) * d) ?_ ?_ ?_
  · intro j hj
    have h := bound hj
    have : 0 < (j + 1) * d := by positivity
    simp only [mem_filter, mem_range, Nat.sub_sub_self (show (j + 1) * d ≤ n by omega)]
    exact ⟨by omega, dvd_mul_left _ _, h⟩
  · intro i hi j hj e
    have := bound hi
    have := bound hj
    have : (i + 1) * d = (j + 1) * d := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hd this)
  · intro k hk
    obtain ⟨hk, ⟨q, hq⟩, hb⟩ := mem_filter.mp hk
    rw [Nat.mul_comm] at hq
    have : k < n := mem_range.mp hk
    have : 0 < q := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq; omega
    have : q ≤ c := Nat.le_of_mul_le_mul_right (hq ▸ hb) hd
    refine ⟨q - 1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel (by omega), ← hq]
    omega

-- Removing a fixed number of copies of d gives a partition of the smaller weight.
private theorem count_partitions {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) (hdiv : d ∣ n - k) :
    ((univ : Finset (Nat.Partition n)).filter (fun p => n - k ≤ p.parts.count d * d)).card =
      A000041 k := by
  classical
  let j := (n - k) / d
  let r := replicate j d
  have hj : j * d = n - k := Nat.div_mul_cancel hdiv
  have hr : r.sum = n - k := by simpa [r, sum_replicate] using hj
  let P := {p : Nat.Partition n // n - k ≤ p.parts.count d * d}
  have rem (p : P) : r ≤ p.val.parts :=
    le_count_iff_replicate_le.mp (Nat.div_le_of_le_mul (p.property.trans_eq (Nat.mul_comm _ _)))
  let cut (p : P) : Nat.Partition k :=
    ⟨p.val.parts - r, fun h => p.val.parts_pos (mem_of_le tsub_le_self h), by
      have e := congrArg Multiset.sum (tsub_add_cancel_of_le (rem p))
      simp only [Multiset.sum_add, hr, p.val.parts_sum] at e
      omega⟩
  let glue (p : Nat.Partition k) : P :=
    ⟨⟨p.parts + r, fun h => (Multiset.mem_add.mp h).elim (fun h => p.parts_pos h)
        (fun h => (mem_replicate.mp h).2.symm ▸ hd), by rw [Multiset.sum_add, hr, p.parts_sum, Nat.add_sub_of_le hk]⟩, by
      change n - k ≤ (p.parts + r).count d * d
      simp [r, Nat.add_mul, hj]⟩
  let e : P ≃ Nat.Partition k :=
    ⟨cut, glue, fun p => Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le (rem p))),
      fun p => Nat.Partition.ext (add_tsub_cancel_right p.parts r)⟩
  change _ = Fintype.card (Nat.Partition k)
  rw [← Fintype.card_congr e]
  exact (Fintype.card_of_subtype _ (fun p => by simp)).symm

private theorem part_size_count {n d : ℕ} (hd : 0 < d) :
    (∑ k ∈ range n, if d ∣ n - k then A000041 k else 0) =
      ∑ p : Nat.Partition n, p.parts.count d := by
  have expand (p : Nat.Partition n) : p.parts.count d =
      ∑ k ∈ range n, if d ∣ n - k ∧ n - k ≤ p.parts.count d * d then 1 else 0 := by
    rw [sum_boole, marked_count p hd, Nat.cast_id]
  conv_rhs => enter [2, p]; rw [expand p]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : d ∣ n - k
  · simp only [h, if_true, true_and, sum_boole]
    exact (count_partitions (mem_range.mp hk).le hd h).symm
  · simp [h]

-- Sum over part sizes, then over the partitions containing each part.
private theorem convolution (n : ℕ) :
    (∑ k ∈ range n, A000041 k * A000203 (n - k)) = A066186 n := by
  calc
    _ = ∑ k ∈ range n, ∑ d ∈ Icc 1 n, (if d ∣ n - k then A000041 k else 0) * d := by
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.mp hk
      have hs : (n - k).divisors = (Icc 1 n).filter (fun d => d ∣ n - k) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h, hn⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans (by omega)⟩, h⟩
        · rintro ⟨_, h⟩
          exact ⟨h, by omega⟩
      simp [A000203, hs, mul_sum, sum_filter, ite_mul]
    _ = ∑ d ∈ Icc 1 n, ∑ p : Nat.Partition n, p.parts.count d * d := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_mul, ← sum_mul, part_size_count (mem_Icc.mp hd).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [p.parts_sum]
      exact (mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1

private def term (k m : ℕ) := A000041 (k - 1) * A000203 (m - k + 1)

private theorem entry {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    T n k = ∑ m ∈ Icc k n, term k m := by
  unfold T A024916 term
  rw [Nat.mul_comm, mul_sum]
  refine sum_bij' (fun i _ => i + k - 1) (fun m _ => m - k + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc] <;> intros <;> first | omega | (congr 2; omega)

private theorem row (m : ℕ) : (∑ k ∈ Icc 1 m, term k m) = A066186 m := by
  rw [← convolution]
  unfold term
  refine sum_bij' (fun k _ => k - 1) (fun j _ => j + 1) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_Icc, mem_range] <;> intros <;> first | omega | (congr 2; omega)

end OMA.S_oeis_a340527

open Finset OMA.S_oeis_a340527 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340527.main := by
  constructor
  · intro n k hk hkn
    simp [entry hk hkn, block, List.sum_replicate, term]
  · intro n _
    unfold A182738
    calc
      _ = ∑ k ∈ Icc 1 n, ∑ m ∈ Icc k n, term k m :=
        sum_congr rfl fun k hk => entry (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      _ = ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, term k m := by
        simpa only [Ico_add_one_right_eq_Icc] using sum_Ico_Ico_comm 1 (n + 1) term
      _ = _ := sum_congr rfl fun m _ => row m
