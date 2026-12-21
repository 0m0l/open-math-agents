import OMAReductions.R_oeis_a154727_R1_H2_R1
import Mathlib.Data.List.Sublists
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a154727.R1.H2.R1.H2.R2 of step oeis-a154727.R1.H2.R1.H2
-- Credit: @0thomas

/-!
For N = 2n let q = N - p, with p an odd prime below n. Keep squarefree
complements with all prime factors greater than N^(1/400). On the ordered
list L of the logarithms of those factors, take the alternating subset sum
of the positive part of 0.496 log N minus the subset sum.

H1 asks for a lower bound with the Liouville multiplier 1 - lambda(q).
H2 is an upper bound on a sum of nonnegative weights on composite factor
patterns. Both are open estimates here.

In H2, fix the first four factors (two for triples). For each sublist of
the remaining factors, pair it with the complementary sublist. Do all
cancellation within the first block and within the pair before taking
the positive part. This can only decrease the upper bound. In particular
there is no assumption on the sign of a truncated divisor sum. The identity
on positions works even with repeated factors. The estimates exclude
repetitions because high prime powers can have large sublist weights.
-/

namespace OMA.R_oeis_a154727_R1_H2_R1_H2_R2

open Finset

/-- Lower estimate on rough complements with odd factor count. -/
def H1 : Prop :=
  ∀ n : ℕ, 1500 < n →
    let N := 2*n
    let B := (207:ℝ)/200 * (n:ℝ) / Real.log N *
      ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r:ℝ)-1) / ((r:ℝ)-2)
    let S := ((range n).filter Nat.Prime).filter (fun p =>
      2 < p ∧ (N-p).primeFactorsList.Nodup ∧ N < ((N-p).minFac ^ 200)^2)
    let L := fun p : ℕ => (N-p).primeFactorsList.map (fun r : ℕ => Real.log (r:ℝ))
    let f := fun z : ℝ => max (62/125 * Real.log N - z) 0
    B < ∑ p ∈ S, (1 - (-1:ℝ)^(L p).length) *
      ((L p).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum

/-- Upper estimate after grouping the first factors of each odd composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1500 < n →
    let N := 2*n
    let B := (207:ℝ)/200 * (n:ℝ) / Real.log N *
      ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r:ℝ)-1) / ((r:ℝ)-2)
    let S := ((range n).filter Nat.Prime).filter (fun p =>
      2 < p ∧ (N-p).primeFactorsList.Nodup ∧ N < ((N-p).minFac ^ 200)^2)
    let L := fun p : ℕ => (N-p).primeFactorsList.map (fun r : ℕ => Real.log (r:ℝ))
    let f := fun z : ℝ => max (62/125 * Real.log N - z) 0
    (∑ p ∈ S,
      let k := if 5 ≤ (L p).length then 4 else 2
      let X := (L p).take k
      let Y := (L p).drop k
      let K := fun z : ℝ => (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum+z)).sum
      if 3 ≤ (L p).length ∧ (L p).length % 2 = 1 then
        (Y.sublists'.map fun t => max ((-1:ℝ)^t.length * (K t.sum - K (Y.sum - t.sum))) 0).sum
      else 0) ≤ B

lemma sum_sub {α : Type} (L : List α) (f g : α → ℝ) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_max {α : Type} (L : List α) (f : α → ℝ) :
    max (L.map f).sum 0 ≤ (L.map (fun x => max (f x) 0)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact max_le (add_le_add (le_max_left _ _) ((le_max_left _ _).trans ih))
      (add_nonneg (le_max_right _ _) ((le_max_right _ _).trans ih))

lemma signed_cons (a : ℝ) (X : List ℝ) (f : ℝ → ℝ) :
    ((a :: X).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum =
      (X.sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum -
      (X.sublists'.map fun t => (-1:ℝ)^t.length * f (a + t.sum)).sum := by
  rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def, List.sum_cons, List.length_cons, pow_succ]
  simp_rw [mul_comm _ (-1:ℝ), mul_assoc, List.sum_map_mul_left]
  ring

lemma reflect (X : List ℝ) (f : ℝ → ℝ) :
    (-1:ℝ)^X.length *
      (X.sublists'.map fun t => (-1:ℝ)^t.length * f (X.sum - t.sum)).sum =
      (X.sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum := by
  induction X generalizing f with
  | nil => simp
  | cons a X ih =>
    rw [signed_cons a X (fun x => f ((a :: X).sum - x)), signed_cons a X f]
    simp only [List.length_cons, List.sum_cons, pow_succ, add_sub_add_left_eq_sub]
    simp only [add_sub_assoc, mul_neg, mul_one, neg_mul, mul_sub]
    rw [ih (fun x => f (a + x)), ih f]
    ring

lemma split_sum (X Y : List ℝ) (f : ℝ → ℝ) :
    ((X ++ Y).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum =
      (Y.sublists'.map fun t => (-1:ℝ)^t.length *
        (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum + t.sum)).sum).sum := by
  induction X generalizing f with
  | nil => simp
  | cons a X ih =>
    rw [List.cons_append, signed_cons, ih f, ih (fun x => f (a+x))]
    rw [← sum_sub]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    rw [signed_cons a X (fun x => f (x + t.sum)), mul_sub]
    simp only [add_assoc]

lemma complementary_sum (X Y : List ℝ) (f : ℝ → ℝ) (hy : (-1:ℝ)^Y.length = -1) :
    let K := fun z : ℝ => (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum+z)).sum
    2 * ((X ++ Y).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum =
      (Y.sublists'.map fun t => (-1:ℝ)^t.length * (K t.sum - K (Y.sum - t.sum))).sum := by
  intro K
  rw [split_sum X Y f]
  have h := reflect Y K
  rw [hy, neg_one_mul] at h
  simp_rw [mul_sub, sum_sub]
  change 2 * (Y.sublists'.map fun t => (-1:ℝ)^t.length * K t.sum).sum = _
  linarith only [h]

lemma paired_bound (X Y : List ℝ) (f : ℝ → ℝ) (hy : (-1:ℝ)^Y.length = -1) :
    let K := fun z : ℝ => (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum+z)).sum
    2 * ((X ++ Y).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum ≤
      (Y.sublists'.map fun t => max ((-1:ℝ)^t.length * (K t.sum - K (Y.sum - t.sum))) 0).sum := by
  intro K
  rw [complementary_sum X Y f hy]
  exact (le_max_left _ _).trans (sum_max _ _)

lemma odd_sign (n : ℕ) (hn : n % 2 = 1) : (-1:ℝ)^n = -1 := by
  calc
    _ = (-1:ℝ)^(2 * (n / 2) + 1) := by rw [show 2 * (n / 2) + 1 = n by omega]
    _ = -1 := by rw [pow_succ, pow_mul]; simp

lemma even_sign (n : ℕ) (hn : n % 2 ≠ 1) : (-1:ℝ)^n = 1 := by
  calc
    _ = (-1:ℝ)^(2 * (n / 2)) := by rw [show 2 * (n / 2) = n by omega]
    _ = 1 := by rw [pow_mul]; simp

lemma composite_bound (L : List ℝ) (f : ℝ → ℝ) (hne : L.length ≠ 1) :
    let k := if 5 ≤ L.length then 4 else 2
    let X := L.take k
    let Y := L.drop k
    let K := fun z : ℝ => (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum+z)).sum
    (1 - (-1:ℝ)^L.length) * (L.sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum ≤
      if 3 ≤ L.length ∧ L.length % 2 = 1 then
        (Y.sublists'.map fun t => max ((-1:ℝ)^t.length * (K t.sum - K (Y.sum - t.sum))) 0).sum
      else 0 := by
  intro k X Y K
  by_cases ho : L.length % 2 = 1
  · have hl : 3 ≤ L.length := by omega
    have hy : (-1:ℝ)^Y.length = -1 := by
      apply odd_sign
      dsimp only [Y, k]
      rw [List.length_drop]
      split <;> omega
    have he : X ++ Y = L := List.take_append_drop k L
    rw [if_pos ⟨hl,ho⟩, odd_sign _ ho, show (1:ℝ) - -1 = 2 by ring]
    have h := paired_bound X Y f hy
    rw [he] at h
    exact h
  · rw [if_neg (fun h => ho h.2), even_sign _ ho, sub_self, zero_mul]

lemma prime_of_one {q : ℕ} (hq : q ≠ 0) (h : q.primeFactorsList.length = 1) :
    q.Prime := by
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h
  have hprime := Nat.prime_of_mem_primeFactorsList (n:=q) (p:=p) (by simp [hp])
  have he := Nat.prod_primeFactorsList hq
  rw [hp, List.prod_singleton] at he
  rwa [← he]

lemma force_pair (n : ℕ) (S : Finset ℕ) (hs : S ⊆ (range n).filter Nat.Prime)
    (w : ℕ → ℝ) (f : ℝ → ℝ) (B : ℝ) :
    let L := fun p : ℕ => (2*n-p).primeFactorsList.map w
    B < (∑ p ∈ S, (1 - (-1:ℝ)^(L p).length) *
      ((L p).sublists'.map fun t => (-1:ℝ)^t.length * f t.sum).sum) →
    (∑ p ∈ S,
      let k := if 5 ≤ (L p).length then 4 else 2
      let X := (L p).take k
      let Y := (L p).drop k
      let K := fun z : ℝ => (X.sublists'.map fun u => (-1:ℝ)^u.length * f (u.sum+z)).sum
      if 3 ≤ (L p).length ∧ (L p).length % 2 = 1 then
        (Y.sublists'.map fun t => max ((-1:ℝ)^t.length * (K t.sum - K (Y.sum - t.sum))) 0).sum
      else 0) ≤ B →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2*n := by
  intro L hlow hupp
  by_contra miss
  apply (not_le_of_gt hlow)
  refine le_trans (sum_le_sum ?_) hupp
  intro p hp
  apply composite_bound (L p) f
  intro h
  have hlt : p < n := mem_range.mp (mem_filter.mp (hs hp)).1
  have hpr : p.Prime := (mem_filter.mp (hs hp)).2
  have hq : (2*n-p).Prime := prime_of_one (by omega) (by simpa only [L, List.length_map] using h)
  exact miss ⟨p,2*n-p,hpr,hq,hlt,by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a154727_R1_H2_R1.H2 := by
  intro low high n hn
  let N := 2*n
  let B := (207:ℝ)/200 * (n:ℝ) / Real.log N *
    ∏ r ∈ n.primeFactors.filter (fun r => 2 < r), ((r:ℝ)-1) / ((r:ℝ)-2)
  let S := ((range n).filter Nat.Prime).filter (fun p =>
      2 < p ∧ (N-p).primeFactorsList.Nodup ∧ N < ((N-p).minFac ^ 200)^2)
  have hs : S ⊆ (range n).filter Nat.Prime := filter_subset _ _
  exact force_pair n S hs (fun r => Real.log (r:ℝ))
    (fun z : ℝ => max (62/125 * Real.log N - z) 0) B (low n hn) (high n hn)

end OMA.R_oeis_a154727_R1_H2_R1_H2_R2
