import OMAStatements.S_oeis_a362728
import Mathlib
/-!
# A362728: the cubic supercongruence for every prime p ≥ 7 and all heights

This proves the single diagonal named in the OEIS entry, with the
shifted seed C_n = A108628(n−1), not the separate family conjecture.

1. Establish the two input Apéry supercongruences and recurrences.
2. Transfer a full two-by-two Apéry system across a block of length p^r.
   At each step, composition of p neighboring blocks gives p-adic
   regularity but loses powers of p. Recover them by interpolating at
   small block indices; a four-row determinant is 4500.
3. Lift the mixed first variation of the transfer. Only the upper left
   entry can miss one factor of p, and the obstruction is constant in
   both block indices. Evaluate it at (0,0) via a terminating deformation
   at parameter 1; the second-order remainder gains eight powers of p
   before block normalization.
4. Pair with the reversed Apéry solution to recover the convolution
   of C_i/i on complementary open blocks. Treat the block endpoints by
   the seed itself. This supplies the quadratic moment at *every* level.
5. The formal-logarithmic split reduces higher moments to this one
   and the linear moment, and gives the diagonal result.

This is self-contained relative to the registered statement and Mathlib.
The central transfer/first-variation argument is shared with my solution
of the related odd-log problem A362729. No other proof is imported.
-/

/-! Binomial input lemmas selected from the merged A362729 reduction
  reductions/oeis-a362729.R1.H3.R1.H3.R1.lean (adammcarter).
  In the Gauss congruence we drop the unused odd-prime hypothesis:
  its mod-p^s branch uses only primality, including at 2. -/

namespace BalaSources.SisterSeed

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM

  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'

  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      push_cast at h2
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this

  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega

  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring

  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)

  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'

theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _

  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring

end BalaSources.SisterSeed


namespace BalaSources.SisterSeed

open Finset

theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this

end BalaSources.SisterSeed


namespace BalaSources.SisterRank1

open Finset
open scoped Nat

theorem cq (N a b : ℕ) (h : N = a + b) :
    (N.choose a : ℚ) = (N ! : ℚ) / ((a ! : ℚ) * (b ! : ℚ)) := by
  subst h; exact Nat.cast_add_choose ℚ

theorem f1 (N x : ℕ) (h : N = x + 1) : (N ! : ℚ) = ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [Nat.factorial_succ]; push_cast; ring

theorem f2 (N x : ℕ) (h : N = x + 2) :
    (N ! : ℚ) = ((x : ℚ) + 2) * ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [show x + 2 = x + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

theorem f0 (N x : ℕ) (h : N = x) : (N ! : ℚ) = (x ! : ℚ) := by subst h; rfl

theorem Gt_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Gt_zero (n : ℕ) : Classical.choose Gt_ex n 0 = 0 := (Classical.choose_spec Gt_ex n).1

theorem Gt_succ (n k : ℕ) : Classical.choose Gt_ex n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) := (Classical.choose_spec Gt_ex n).2 k

theorem wz_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
          ((n + 1 + k).choose k : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Gt_ex) n (k + 1) - (Classical.choose Gt_ex) n k := by
  rcases k with _ | j
  · simp [Gt_zero, Gt_succ]; ring
  · simp only [Gt_zero, Gt_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 2) (j + 1) (t + 2) (by omega), cq (n + 2 + (j + 1)) (j + 1) (n + 2) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq n (j + 1) t (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq (n + 1) j (t + 2) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f2 (n + 2) n rfl, f1 (n + 1) n rfl, f1 (j + 1) j rfl, f2 (t + 2) t rfl, f1 (t + 1) t rfl,
        f2 (n + 2 + (j + 1)) (n + j + 1) (by omega), f1 (n + 1 + (j + 1)) (n + j + 1) (by omega),
        f1 (n + (j + 1) + 1) (n + j + 1) (by omega), f0 (n + (j + 1)) (n + j + 1) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      rw [cq (j + 2) (j + 1) 1 (by omega), cq (j + 2 + (j + 1)) (j + 1) (j + 2) (by omega),
        cq (j + 1) (j + 1) 0 (by omega), cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),
        cq (j + (j + 1) + 1) (j + 1) (j + 1) (by omega), cq (j + 1) j 1 (by omega),
        cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 2) j rfl, f1 (j + 1) j rfl,
        f2 (j + 2 + (j + 1)) (j + j + 1) (by omega), f1 (j + 1 + (j + 1)) (j + j + 1) (by omega),
        f1 (j + (j + 1) + 1) (j + j + 1) (by omega)]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j + 1) ! : ℚ) ≠ 0 := by positivity
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
      push_cast
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1)]
      simp only [Nat.choose_self]
      rw [cq (n + 2 + (n + 1 + 1)) (n + 1 + 1) (n + 2) (by omega),
        cq (n + (n + 1) + 1) (n + 1) (n + 1) (by omega)]
      rw [f2 (n + 2 + (n + 1 + 1)) (n + (n + 1) + 1) (by omega), f1 (n + 2) (n + 1) rfl]
      have h1 : ((n + 1) ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + (n + 1) + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
      simp

theorem Ht_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Ht_zero (n : ℕ) : Classical.choose Ht_ex n 0 = 0 := (Classical.choose_spec Ht_ex n).1

theorem Ht_succ (n k : ℕ) : Classical.choose Ht_ex n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) := (Classical.choose_spec Ht_ex n).2 k

theorem h_term (n k : ℕ) :
    5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
      - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Ht_ex) n (k + 1) - (Classical.choose Ht_ex) n k := by
  rcases k with _ | j
  · simp [Ht_zero, Ht_succ]; ring
  · simp only [Ht_zero, Ht_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega), cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega), f1 (n + j + 1) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem bb_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ), fun _ => rfl⟩

theorem bb_def : ∀ (n : ℕ), Classical.choose bb_ex n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  Classical.choose_spec bb_ex

theorem cc_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ), fun _ => rfl⟩

theorem cc_def : ∀ (n : ℕ), Classical.choose cc_ex n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  Classical.choose_spec cc_ex

theorem sum_ext (n N : ℕ) (hN : n + 1 ≤ N) (f : ℕ → ℚ) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ range N, f k = ∑ k ∈ range (n + 1), f k := by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    exact hf k (by omega)

theorem bb_q (n N : ℕ) (hN : n + 1 ≤ N) :
    (((Classical.choose bb_ex) n : ℤ) : ℚ) = ∑ k ∈ range N, (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) := by
  rw [sum_ext n N hN]
  · simp only [bb_def]; push_cast; rfl
  · intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp

theorem apery_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) =
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) + ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n := by
  have hq : ((n : ℚ) + 2) ^ 2 * (((Classical.choose bb_ex) (n + 2) : ℤ) : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 3),
        (((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
        - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
            ((n + 1 + k).choose k : ℚ)
        - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => wz_term n k), sum_range_sub]
      simp [Gt_zero, Gt_succ]
    rw [bb_q (n + 2) (n + 3) (by omega), bb_q (n + 1) (n + 3) (by omega), bb_q n (n + 3) (by omega),
      ← hs, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) - ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n : ℤ)
      : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

theorem cc_succ (n : ℕ) :
    (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) = ∑ k ∈ range (n + 2),
      ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) := by
  simp only [cc_def]; push_cast
  apply sum_congr rfl
  intro k _
  rw [show n + 1 + k - 1 = n + k by omega]

theorem five_c (n : ℕ) : 5 * (Classical.choose cc_ex) (n + 1) = (Classical.choose bb_ex) (n + 1) + 2 * (Classical.choose bb_ex) n := by
  have hq : 5 * (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) - (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ) - 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 2),
        (5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
        - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
        - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => h_term n k), sum_range_sub]
      simp [Ht_zero, Ht_succ]
    rw [cc_succ, bb_q (n + 1) (n + 2) (by omega), bb_q n (n + 2) (by omega), ← hs, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((5 * (Classical.choose cc_ex) (n + 1) - (Classical.choose bb_ex) (n + 1) - 2 * (Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

end BalaSources.SisterRank1
namespace BalaSources.Seed729

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

/-- C(pM+k, k) * P(k) = C(M + k/p, k/p) * prod (pM + i). -/
theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

/-- C(pM-1, k) * P(k) = C(M-1, k/p) * prod (pM - i), for M >= 1. -/
theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

/-- Terms with p not dividing j vanish mod p^E when p^E divides N. -/
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

-- The next three lemmas are copied from work/Proofs/A357506Steps/JacobsthalH3.lean.

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

/-- Inverses agree under reduction from p^E to p^w. -/
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

/-- An element of ZMod (p^E) vanishing in ZMod (p^w) is a multiple of p^w. -/
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

/-- Block sums of inverse squares: over a block of length p^w c starting at a multiple of p^w,
the sum of 1/a^2 over the a prime to p is a multiple of p^w in ZMod (p^E) (p at least 5). -/
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  -- G + F is prime to p
  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

/-- K(pM', x) = K(M', x / p) mod p^t when p^t divides p M'. -/
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

/-- K(N, x) = K(N/p, x/p) in ZMod (p^t) when p^t divides N = p M'. -/
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

/-- The sum over j not divisible by p, mod p^s, of K(N, j)/j^2 vanishes (N = m p^s). -/
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _
  -- shift K(N, j - 1) to K(N, j)
  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring


theorem pk_pred_div (p k : ℕ) (hp : 0 < p) (hk : 0 < k) : (p * k - 1) / p = k - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [show p * (k' + 1) - 1 = p * k' + (p - 1) by rw [mul_add, mul_one]; omega,
    Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p)]
  simp

/-- C(pM, pk) F = C(M, k) Q for k >= 1 (F, Q: products over i < pk prime to p of i, pM - i). -/
theorem cq_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    (((p * M).choose (p * k) : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      ((M.choose k : ℕ) : ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hpM : 0 < p * M := Nat.mul_pos hp hM
  have ha := choose_sub_id p M hM hp (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at ha
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  have e1 := Nat.add_one_mul_choose_eq (p * M - 1) (p * k - 1)
  rw [show p * M - 1 + 1 = p * M by omega, show p * k - 1 + 1 = p * k by omega] at e1
  have e2 := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
  rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e2
  have e1' : ((p : ℤ) * M) * (((p * M - 1).choose (p * k - 1) : ℕ) : ℤ) =
      (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * k) := by exact_mod_cast e1
  have e2' : (M : ℤ) * (((M - 1).choose (k - 1) : ℕ) : ℤ) = ((M.choose k : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast e2
  have hne : (p : ℤ) * k ≠ 0 := by
    have : (0 : ℤ) < p * k := by exact_mod_cast hpk
    omega
  apply mul_right_cancel₀ hne
  linear_combination (-F) * e1' + ((p : ℤ) * Q) * e2' + ((p : ℤ) * M) * ha

/-- C(pM + pk - 1, pk - 1) F = C(M + k - 1, k - 1) R for k >= 1 (R: product of pM + i). -/
theorem cr_id (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + (k - 1)).choose (k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hb := choose_add_id p M (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega, pk_pred_div p k hp hk] at hb
  exact hb

theorem choose_shift (N k : ℕ) (hk : 0 < k) : (N + k - 1).choose N = (N + (k - 1)).choose (k - 1) := by
  rw [show N + k - 1 = N + (k - 1) by omega, Nat.choose_symm_add]

/-- The exact termwise identity: v(pM, pk) F^3 = v(M, k) Q^2 R for k >= 1. -/
theorem v_term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hc := cq_id p M k hp hM hk
  have hd := cr_id p M k hp hk
  rw [choose_shift (p * M) (p * k) hpk, choose_shift M k hk]
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F + ((M.choose k : ℕ) : ℤ) * Q) *
      (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) * F * hc
    + ((M.choose k : ℕ) : ℤ) ^ 2 * Q ^ 2 * hd

theorem v_zero (N : ℕ) (hN : 0 < N) : (N.choose 0) ^ 2 * (N + 0 - 1).choose N = 0 := by
  rw [Nat.choose_eq_zero_of_lt (by omega : N + 0 - 1 < N), mul_zero]

/-- The terms k = p k' at level 3s (p >= 5). -/
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hid := v_term_id p M k hp.pos hM hk0
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  -- the factor p^(2(s - σ)) of v(M, k), from C(M, k)^2
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣ (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ (M.choose k) ^ 2 * (M + k - 1).choose M := by
      rw [mul_comm 2 (s - σ), pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      (((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : (((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))) ^ 2 *
          (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ)) * F ^ 3 =
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

/-- The terms k = p k' mod p^E whenever p^E divides p M (any prime). -/
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero, v_zero (p * M) (Nat.mul_pos hp.pos hM), v_zero M hM]
    simp
  have hid := v_term_id p M k hp.pos hM hk0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ E)) * (M : ZMod (p ^ E))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M) (p ^ E)).2 hE
    push_cast at this; exact this
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
  push_cast at h2
  rw [hN] at h2
  simp only [zero_sub, zero_add] at h2
  have hQ : (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  rw [hQ] at h2
  have hu := isUnit_F p E (p * k) hp
  set F := ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
  have hu3 : IsUnit (F ^ 3) := hu.pow 3
  push_cast
  have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) ^ 2 *
        (((p * M + p * k - 1).choose (p * M) : ℕ) : ZMod (p ^ E))
      - ((M.choose k : ℕ) : ZMod (p ^ E)) ^ 2 * (((M + k - 1).choose M : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
    linear_combination h2
  exact (hu3.mul_left_eq_zero).1 this

/-- v(N, j) j^2 = N^2 K(N, j - 1). -/
theorem v_id (N j : ℕ) (hj : 0 < j) :
    (((N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) * (j : ℤ) ^ 2 =
      (N : ℤ) ^ 2 * ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  rw [choose_shift N j hj]
  push_cast
  linear_combination (-((((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)) *
    (((N.choose j : ℕ) : ℤ) * (j : ℤ) + (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ))) * a'

/-- The terms k prime to p vanish mod p^(3s) (p >= 5, N = m p^s). -/
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) := by
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ZMod (p ^ (3 * s))) =
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (v_id (m * p ^ s) j hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * (J * J⁻¹ + 1)) * hu + (J⁻¹) ^ 2 * h
  rw [sum_congr rfl hterm, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y)
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * ((m : ZMod (p ^ (3 * s))) ^ 2 * y) := by ring
    _ = 0 := by rw [h0, zero_mul]

/-- The seed congruence for the second form, mod p^(3s), for every prime p >= 5. -/
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          ((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          ((m * p ^ (s - 1)).choose j) ^ 2 * (m * p ^ (s - 1) + j - 1).choose (m * p ^ (s - 1))
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

/-- The seed congruence for the second form mod p^E, for every prime, when p^E divides p M. -/
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1), ((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), (M.choose j) ^ 2 * (M + j - 1).choose M : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j) ^ 2 * (p * M + j - 1).choose (p * M) : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    exact term_modE p M k E hp hM hE
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h' ⊢
    exact Dvd.dvd.mul_right (dvd_pow h' two_ne_zero) _

/-- One telescoping step: u(k+1) - v(k+1) = K(k+1) - K(k). -/
theorem tele_term (n x : ℕ) :
    ((n.choose (x + 1) * (n + 1).choose (x + 1) * (n + (x + 1) + 1).choose (x + 1) : ℕ) : ℚ) -
      ((((n + 1).choose (x + 1)) ^ 2 * (n + 1 + (x + 1) - 1).choose (n + 1) : ℕ) : ℚ) =
    ((((n.choose (x + 1)) ^ 2 * (n + 1 + (x + 1)).choose (x + 1)) : ℕ) : ℚ) -
      ((((n.choose x) ^ 2 * (n + 1 + x).choose x) : ℕ) : ℚ) := by
  have f1 := Nat.add_one_mul_choose_eq n x
  have f2 := ch_succ_int n x
  have f3 := Nat.add_one_mul_choose_eq (n + 1 + x) x
  have f4 : (n + 1 + (x + 1) - 1).choose (n + 1) = (n + 1 + x).choose x := by
    rw [show n + 1 + (x + 1) - 1 = n + 1 + x by omega, Nat.choose_symm_add]
  rw [f4, show n + (x + 1) + 1 = n + 1 + x + 1 by ring, show n + 1 + (x + 1) = n + 1 + x + 1 by ring]
  have hx : ((x : ℚ) + 1) ≠ 0 := by positivity
  have g1 : (((n + 1).choose (x + 1) : ℕ) : ℚ) = ((n : ℚ) + 1) * ((n.choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f1
    push_cast at this
    linarith
  have g2 : ((n.choose (x + 1) : ℕ) : ℚ) = ((n.choose x : ℕ) : ℚ) * ((n : ℚ) - x) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℤ => (t : ℚ)) f2
    push_cast at this
    linarith
  have g3 : (((n + 1 + x + 1).choose (x + 1) : ℕ) : ℚ) =
      ((n : ℚ) + 1 + x + 1) * (((n + 1 + x).choose x : ℕ) : ℚ) / ((x : ℚ) + 1) := by
    rw [eq_div_iff hx]
    have := congrArg (fun t : ℕ => (t : ℚ)) f3
    push_cast at this
    linarith
  push_cast
  rw [g1, g2, g3]
  field_simp
  ring

/-- The second form of A108628: c(n) = Sum_k C(n+1,k)^2 C(n+k,n+1). -/
theorem c_eq (n : ℕ) : ((OMA.S_oeis_a362728.A108628 n : ℕ) : ℚ) =
    ∑ j ∈ range (n + 1 + 1), ((((n + 1).choose j) ^ 2 * (n + 1 + j - 1).choose (n + 1) : ℕ) : ℚ) := by
  have step : ∀ L : ℕ, ∑ k ∈ range (L + 1),
      (((n.choose k * (n + 1).choose k * (n + k + 1).choose k : ℕ) : ℚ) -
        ((((n + 1).choose k) ^ 2 * (n + 1 + k - 1).choose (n + 1) : ℕ) : ℚ)) =
      ((((n.choose L) ^ 2 * (n + 1 + L).choose L) : ℕ) : ℚ) := by
    intro L
    induction L with
    | zero =>
      simp
    | succ x ih =>
      rw [sum_range_succ, ih, tele_term n x]
      ring
  have h := step (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), sum_sub_distrib] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Nat.cast_zero] at h
  rw [sub_eq_zero] at h
  rw [← h, sum_range_succ, Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
  unfold OMA.S_oeis_a362728.A108628
  push_cast
  ring

theorem c_eq_int (N : ℕ) (hN : 0 < N) : ((OMA.S_oeis_a362728.A108628 (N - 1) : ℕ) : ℤ) =
    ((∑ j ∈ range (N + 1), (N.choose j) ^ 2 * (N + j - 1).choose N : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := c_eq n
  exact_mod_cast this

/-- The full seed congruence: mod p^(3s) for p >= 7 (indeed p >= 5), mod p^s for every prime. -/
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (OMA.S_oeis_a362728.A108628 (m * p ^ s - 1) : ℤ) - (OMA.S_oeis_a362728.A108628 (m * p ^ (s - 1) - 1) : ℤ) := by
  intro p hp m s hm hs
  have hN1 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [c_eq_int _ hN1, c_eq_int _ hM]
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    exact_mod_cast this

end BalaSources.Seed729
namespace BalaSources.SisterH3d

open PowerSeries Finset BalaSources.SisterSeed BalaSources.SisterRank1
open scoped Nat

theorem aa_ex : ∃ f : ℕ → ℤ, ∀ n, f n = ((OMA.S_oeis_a362728.A108628 (n - 1) : ℕ) : ℤ) :=
  ⟨fun n => ((OMA.S_oeis_a362728.A108628 (n - 1) : ℕ) : ℤ), fun _ => rfl⟩

theorem aa_def (n : ℕ) : (Classical.choose aa_ex) n = ((OMA.S_oeis_a362728.A108628 (n - 1) : ℕ) : ℤ) :=
  Classical.choose_spec aa_ex n

theorem Ha_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Ha_zero (n : ℕ) : Classical.choose Ha_ex n 0 = 0 := (Classical.choose_spec Ha_ex n).1

theorem Ha_succ (n k : ℕ) : Classical.choose Ha_ex n (k + 1) = 4 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  (Classical.choose_spec Ha_ex n).2 k

theorem ha_term (n k : ℕ) :
    5 * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ)
      - 2 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      + (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Ha_ex) n (k + 1) - (Classical.choose Ha_ex) n k := by
  rcases k with _ | j
  · simp [Ha_zero, Ha_succ]; ring
  · simp only [Ha_zero, Ha_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega), cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega), f1 (n + j + 1) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem c_q (n : ℕ) :
    ((OMA.S_oeis_a362728.A108628 n : ℕ) : ℚ) = ∑ k ∈ range (n + 2),
      (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ) := by
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
  simp only [OMA.S_oeis_a362728.A108628]
  push_cast
  ring

theorem five_a (n : ℕ) : 5 * ((OMA.S_oeis_a362728.A108628 n : ℕ) : ℤ) = 2 * (Classical.choose bb_ex) (n + 1) - (Classical.choose bb_ex) n := by
  have hq : 5 * (((OMA.S_oeis_a362728.A108628 n : ℕ) : ℤ) : ℚ) - 2 * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ) + (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 2),
        (5 * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ)
        - 2 * ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
        + (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => ha_term n k), sum_range_sub]
      simp [Ha_zero, Ha_succ]
    rw [Int.cast_natCast, c_q, bb_q (n + 1) (n + 2) (by omega), bb_q n (n + 2) (by omega), ← hs, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((5 * ((OMA.S_oeis_a362728.A108628 n : ℕ) : ℤ) - 2 * (Classical.choose bb_ex) (n + 1) + (Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    push_cast; push_cast at hq; linarith
  have := (Int.cast_eq_zero).1 this
  linear_combination this

theorem two_a (n : ℕ) (hn : 1 ≤ n) :
    2 * (Classical.choose aa_ex) n = (Classical.choose bb_ex) n - (Classical.choose cc_ex) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := five_a m
  have h2 := five_c m
  rw [aa_def, show m + 1 - 1 = m by omega]
  omega

end BalaSources.SisterH3d

/-! The terminating rational deformation used below. These are selected
lemmas from the merged companion step oeis-a362729.R1.H3.R1.H3.R1.H1
(Deform and HeightTwo.Terminating), owing to the work of yizhizhangxiu
and jiyongparkphysics, PRs 228159 and 196794, licensed Apache-2.0. -/
/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec


end A362728.Deform
end

section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]


def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)


def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr


end A362728.HeightTwo.Terminating
end

/-! Divided differences on one p-adic residue disc. -/
namespace Bala
noncomputable section

def Intg (p : ℕ) (u : ℚ) : Prop :=
  ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ (b : ℚ) * u = a

variable {p : ℕ} [Fact p.Prime] {a b c t : ℚ}

lemma pp : p.Prime := Fact.out
lemma ppz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp pp
lemma pn : (p : ℚ) ≠ 0 := by exact_mod_cast (pp (p := p)).ne_zero

lemma iz (n : ℤ) : Intg p n := ⟨n, 1, (ppz (p := p)).not_dvd_one, by simp⟩
lemma inat (n : ℕ) : Intg p n := by exact_mod_cast (iz (p := p) (n : ℤ))
lemma izero : Intg p 0 := by simpa using (iz (p := p) 0)
lemma ione : Intg p 1 := by simpa using (iz (p := p) 1)
lemma ndmul {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ a*b := fun h => ((ppz (p := p)).dvd_or_dvd h).elim ha hb

lemma Intg.add (ha : Intg p a) (hb : Intg p b) : Intg p (a+b) := by
  obtain ⟨A,B,h,h'⟩ := ha
  obtain ⟨C,D,k,k'⟩ := hb
  refine ⟨A*D+B*C,B*D,ndmul h k,?_⟩
  push_cast
  linear_combination D*h' + B*k'

lemma Intg.neg (ha : Intg p a) : Intg p (-a) := by
  obtain ⟨A,B,h,h'⟩ := ha
  exact ⟨-A,B,h,by rw [mul_neg,h',Int.cast_neg]⟩
lemma Intg.sub (ha : Intg p a) (hb : Intg p b) : Intg p (a-b) :=
  by rw [sub_eq_add_neg]; exact ha.add hb.neg
lemma Intg.mul (ha : Intg p a) (hb : Intg p b) : Intg p (a*b) := by
  obtain ⟨A,B,h,h'⟩ := ha
  obtain ⟨C,D,k,k'⟩ := hb
  refine ⟨A*C,B*D,ndmul h k,?_⟩
  push_cast
  rw [← h',← k']; ring

lemma Intg.pow (ha : Intg p a) (n : ℕ) : Intg p (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ione
  | succ n ih => rw [pow_succ]; exact ih.mul ha

lemma invz {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : Intg p (n:ℚ)⁻¹ := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from fun e => h (e ▸ dvd_zero _))
  exact ⟨1,n,h,by simp [hn]⟩

lemma Intg.neq (ha : Intg p (a / p)) : a ≠ 1 := by
  obtain ⟨A,B,h,h'⟩ := ha
  intro e; rw [e] at h'
  apply h; refine ⟨A,?_⟩
  have hh : (B : ℚ) = (p : ℚ)*A := by field_simp [pn (p := p)] at h'; linarith
  exact_mod_cast hh

lemma Intg.one_inv (ha : Intg p ((1-a) / p)) : Intg p a⁻¹ ∧ a ≠ 0 := by
  have hn : a ≠ 0 := fun h => ha.neq (by rw [h,sub_zero])
  obtain ⟨A,B,h,h'⟩ := ha
  have hh : ((B-p*A : ℤ) : ℚ) = (B:ℚ)*a := by
    push_cast
    field_simp [pn (p := p)] at h'
    linarith
  refine ⟨⟨B,B-p*A,fun hd => h (by simpa using dvd_add hd (dvd_mul_right (p : ℤ) A)),?_⟩,hn⟩
  rw [hh]; field_simp

lemma inv_perturb (ha : Intg p a⁻¹) (han : a ≠ 0) (hb : Intg p ((a-b)/p)) :
    Intg p b⁻¹ ∧ b ≠ 0 := by
  have h : Intg p ((1-b/a)/p) := by
    convert hb.mul ha using 1
    field_simp
  have h' := h.one_inv
  refine ⟨?_,fun e => h'.2 (by simp [e])⟩
  convert h'.1.mul ha using 1
  rw [inv_div,div_eq_mul_inv]
  field_simp

abbrev FF := ℤ → ℚ
def Disc (p : ℕ) (w : ℚ) (S : FF → Prop) : Prop :=
  ∀ f, S f → ∀ i : ℤ, Intg p (f i) ∧ ∃ g, S g ∧ ∀ x : ℤ, f x = f i + w*(x-i)*g x
def Sm (p : ℕ) (w : ℚ) (f : FF) : Prop :=
  ∃ S, Disc p w S ∧ S f

variable {w : ℚ} {f g : FF}

lemma Sm.iff : Sm p w f ↔ ∀ i : ℤ, Intg p (f i) ∧
    ∃ g, Sm p w g ∧ ∀ x : ℤ, f x = f i + w*(x-i)*g x := by
  constructor
  · rintro ⟨S,h,k⟩ i
    obtain ⟨u,g,hg,e⟩ := h _ k i
    exact ⟨u,g,⟨S,h,hg⟩,e⟩
  intro h
  refine ⟨fun g => g=f ∨ Sm p w g,?_,Or.inl rfl⟩
  rintro g (rfl|⟨S,d,k⟩) i
  · obtain ⟨u,t,ht,e⟩ := h i
    exact ⟨u,t,Or.inr ht,e⟩
  obtain ⟨u,t,ht,e⟩ := d _ k i
  exact ⟨u,t,Or.inr ⟨S,d,ht⟩,e⟩

lemma Sm.ev (h : Sm p w f) (i : ℤ) : Intg p (f i) := (Sm.iff.mp h i).1
lemma Sm.dx (h : Sm p w f) (i : ℤ) :
    ∃ g, Sm p w g ∧ ∀ x : ℤ, f x = f i + w*(x-i)*g x := (Sm.iff.mp h i).2

lemma sc (h : Intg p a) : Sm p w (fun _ => a) := by
  refine ⟨fun f => ∃ c, Intg p c ∧ f = fun _ => c,?_,a,h,rfl⟩
  rintro _ ⟨c,hc,rfl⟩ i
  exact ⟨hc,fun _ => 0,⟨0,izero,rfl⟩,by simp⟩

lemma Sm.add (hf : Sm p w f) (hg : Sm p w g) : Sm p w (fun i => f i + g i) := by
  refine ⟨fun h => ∃ u v, Sm p w u ∧ Sm p w v ∧ h = fun i => u i + v i,?_,f,g,hf,hg,rfl⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩ i
  obtain ⟨l,hl,e⟩ := hu.dx i
  obtain ⟨r,hr,d⟩ := hv.dx i
  refine ⟨(hu.ev i).add (hv.ev i),_,⟨l,r,hl,hr,rfl⟩,?_⟩
  intro x; dsimp; linear_combination e x + d x

lemma Sm.cmul (ha : Intg p a) (hf : Sm p w f) : Sm p w (fun i => a * f i) := by
  refine ⟨fun h => ∃ u, Sm p w u ∧ h = fun i => a * u i,?_,f,hf,rfl⟩
  rintro _ ⟨u,hu,rfl⟩ i
  obtain ⟨l,hl,e⟩ := hu.dx i
  refine ⟨ha.mul (hu.ev i),_,⟨l,hl,rfl⟩,?_⟩
  intro x; dsimp; linear_combination a * e x

lemma Sm.neg (hf : Sm p w f) : Sm p w (fun i => -f i) := by
  simpa only [neg_one_mul] using Sm.cmul (ione (p := p)).neg hf

lemma Sm.sub (hf : Sm p w f) (hg : Sm p w g) : Sm p w (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

lemma Sm.mul (hf : Sm p w f) (hg : Sm p w g) : Sm p w (fun i => f i * g i) := by
  refine ⟨fun h => ∃ u z, Sm p w u ∧ Sm p w z ∧ h = fun i => z i + u i * g i,?_,
    f,fun _ => 0,hf,sc izero,by simp⟩
  rintro _ ⟨u,z,hu,hz,rfl⟩ i
  obtain ⟨l,hl,e⟩ := hu.dx i
  obtain ⟨r,hr,d⟩ := hg.dx i
  obtain ⟨s,hs,k⟩ := hz.dx i
  refine ⟨(hz.ev i).add ((hu.ev i).mul (hg.ev i)),_,
    ⟨l,_,hl,hs.add (Sm.cmul (hu.ev i) hr),rfl⟩,?_⟩
  intro x; dsimp; linear_combination k x + g x * e x + u i * d x

lemma Sm.pow (hf : Sm p w f) (k : ℕ) : Sm p w (fun i => f i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact sc ione
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

lemma Sm.inv (hf : Sm p w f) (h : ∀ i, Intg p (f i)⁻¹ ∧ f i ≠ 0) :
    Sm p w (fun i => (f i)⁻¹) := by
  refine ⟨fun z => ∃ u, Sm p w u ∧ z = fun i => u i * (f i)⁻¹,?_,
    fun _ => 1,sc ione,by simp⟩
  rintro _ ⟨u,hu,rfl⟩ i
  obtain ⟨l,hl,e⟩ := hu.dx i
  obtain ⟨r,hr,d⟩ := hf.dx i
  refine ⟨(hu.ev i).mul (h i).1,_,⟨_,hl.sub (Sm.cmul ((hu.ev i).mul (h i).1) hr),rfl⟩,?_⟩
  intro x; dsimp
  have hi := (h i).2
  have hx := (h x).2
  field_simp
  linear_combination (f i) * e x - u i * d x

lemma Sm.comp (hf : Sm p w f) (t : ℤ) (i : ℤ) :
    Sm p (w * t) (fun x => f (t*x+i)) := by
  refine ⟨fun z => ∃ u, Sm p w u ∧ z = fun x => u (t*x+i),?_,f,hf,rfl⟩
  rintro _ ⟨u,hu,rfl⟩ j
  obtain ⟨l,hl,e⟩ := hu.dx (t*j+i)
  refine ⟨hu.ev _,_,⟨l,hl,rfl⟩,?_⟩
  intro x;dsimp;rw [e (t*x+i)]; push_cast;ring

lemma Sm.weak (hf : Sm p (p : ℚ) f) : Sm p 1 f := by
  refine ⟨fun z => ∃ u a, Sm p (p : ℚ) u ∧ Intg p a ∧ z = fun x => a*u x,?_,
    f,1,hf,ione,by simp⟩
  rintro _ ⟨u,a,hu,ha,rfl⟩ j
  obtain ⟨l,hl,e⟩ := hu.dx j
  refine ⟨ha.mul (hu.ev j),_,⟨l,a*p,hl,ha.mul (inat p),rfl⟩,?_⟩
  intro x;dsimp;rw [e x];ring

lemma Sm.shift (hf : Sm p 1 f) (i : ℤ) : Sm p p (fun x => f (p*x+i)) := by
  simpa only [Int.cast_natCast,one_mul] using hf.comp (p : ℤ) i

lemma svar : Sm p 1 (fun i => (i : ℚ)) := by
  refine Sm.iff.mpr fun i => ⟨iz _,fun _ => 1,sc ione,?_⟩
  intro x; dsimp; ring

lemma svar' : Sm p p (fun i => (p : ℚ)*i) := by
  simpa using (svar (p := p)).shift 0

end
end Bala

namespace Bala
noncomputable section
variable {p : ℕ} [Fact p.Prime] {a b c t u v : ℚ} {w : ℚ} {f g : FF}

lemma Intg.congr (ha : Intg p a) (e : b = a) : Intg p b := e.symm ▸ ha
lemma Sm.congr (hf : Sm p w f) (e : ∀ i, g i = f i) : Sm p w g := funext e ▸ hf
lemma ip : Intg p (p : ℚ) := inat p
lemma ipow (n : ℕ) : Intg p ((p : ℚ)^n) := ip.pow n
lemma shiftInt (i : ℕ) (hi : 0 < i) (hp : i < p) :
    Intg p (i : ℚ)⁻¹ ∧ (i : ℚ) ≠ 0 := by
  have hn : ¬ (p : ℤ) ∣ i := by
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt hi hp)
  exact ⟨by simpa using invz hn,by positivity⟩

lemma Intg.lo {k j : ℕ} (h : Intg p (a / (p:ℚ)^k)) (le : j ≤ k) :
    Intg p (a / (p:ℚ)^j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  apply (h.mul (ipow n)).congr
  rw [pow_add];field_simp [pn (p := p)]

lemma Sm.lo {k j : ℕ} (h : Sm p w (fun x => f x / (p:ℚ)^k)) (le : j ≤ k) :
    Sm p w (fun x => f x / (p:ℚ)^j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  apply (h.mul (sc (ipow n))).congr
  intro i;rw [pow_add];field_simp [pn (p := p)]

lemma Sm.undo {k : ℕ} (h : Sm p w (fun x => f x / (p:ℚ)^k)) :
    Sm p w f := by simpa using (h.lo (Nat.zero_le k))

lemma Intg.invMul (ha : Intg p (a*b)) (hb : Intg p b⁻¹) (h : b ≠ 0) : Intg p a :=
  (ha.mul hb).congr (by field_simp)

lemma Sm.divide (hf : Sm p p f) (i : ℤ) (h : Intg p (f i / p)) :
    Sm p 1 (fun x => f x / p) := by
  obtain ⟨l,hl,e⟩ := hf.dx i
  apply ((sc h).add ((svar.sub (sc (iz i))).mul hl.weak)).congr
  intro j;rw [e j];field_simp [pn (p := p)]

lemma Sm.interp (hf : Sm p p f) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·)) (hp : ∀ i ∈ xs, i < p)
    (h : ∀ i ∈ xs, Intg p (f i / (p : ℚ)^xs.length)) :
    Sm p 1 (fun x => f x / (p : ℚ)^xs.length) := by
  induction xs generalizing f with
  | nil => simpa using hf.weak
  | cons i xs ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons] at h ⊢
    obtain ⟨l,hl,e⟩ := hf.dx i
    have hl' : Sm p 1 (fun x => l x / (p:ℚ)^xs.length) := by
      apply ih hl hs.2 (fun j hj => hp _ (List.mem_cons_of_mem _ hj))
      intro j hj
      have hn := shiftInt (p := p) (j-i) (Nat.sub_pos_of_lt (hs.1 j hj))
        (lt_of_le_of_lt (Nat.sub_le _ _) (hp _ (List.mem_cons_of_mem _ hj)))
      have ht := (h j (List.mem_cons_of_mem _ hj)).sub (h i List.mem_cons_self)
      apply (ht.mul hn.1).congr
      rw [e j, Nat.cast_sub (le_of_lt (hs.1 j hj)), Int.cast_natCast, Int.cast_natCast,pow_succ]
      have hji : (j:ℚ) - i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hs.1 j hj))
      field_simp [pn (p := p)]; ring
    apply ((sc (h i List.mem_cons_self)).add ((svar.sub (sc (inat i))).mul hl')).congr
    intro j;rw [e j,Int.cast_natCast,pow_succ];field_simp [pn (p := p)]

lemma Sm.first2 (h : Sm p p f)
    (h₀ : Intg p (f 0 / (p : ℚ)^2)) (h₁ : Intg p (f 1 / (p : ℚ)^2)) :
    Sm p 1 (fun x => f x / (p : ℚ)^2) := by
  apply h.interp [0,1] (by simp)
  · intro j hj; have := (pp (p := p)).two_le
    simp at hj;omega
  · intro j hj; simp at hj
    rcases hj with rfl|rfl <;> simpa

lemma Sm.taylor3 (h : Sm p p f) :
    ∃ a b c, ∀ i : ℕ, Intg p ((f i - (a+b*i+c*(i:ℚ)^2))/(p : ℚ)^3) := by
  obtain ⟨l,hl,e⟩ := h.dx 0
  obtain ⟨m,hm,d⟩ := hl.dx 0
  obtain ⟨n,hn,k⟩ := hm.dx 0
  refine ⟨f 0,p*l 0,(p:ℚ)^2*m 0,fun i => ?_⟩
  apply ((inat i).pow 3 |>.mul (hn.ev i)).congr
  rw [e i,d i,k i,Int.cast_natCast,Int.cast_zero];field_simp [pn (p := p)];ring

lemma Sm.delta0 (h : Sm p p f) (i : ℕ) : Intg p ((f i - f 0) / p) := by
  obtain ⟨l,hl,e⟩ := h.dx 0
  apply ((inat i).mul (hl.ev i)).congr
  rw [e i,Int.cast_zero,Int.cast_natCast];field_simp [pn (p := p)];ring

end
end Bala

namespace Bala
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b c d t u v : ℚ} {w : ℚ} {f g : FF}

lemma small (h7 : 7 ≤ p) {k : ℕ} (h₁ : 0 < k) (h₂ : k < 7) :
    Intg p (k : ℚ)⁻¹ := (shiftInt k h₁ (lt_of_lt_of_le h₂ h7)).1

lemma inv4500 (h7 : 7 ≤ p) : Intg p (4500 : ℚ)⁻¹ := by
  have h2 := small h7 (k:=2) (by decide) (by decide)
  have h3 := small h7 (k:=3) (by decide) (by decide)
  have h5 := small h7 (k:=5) (by decide) (by decide)
  apply (((h2.pow 2).mul (h3.pow 2)).mul (h5.pow 3)).congr
  norm_num

lemma Intg.ns (ha : Intg p a) (n : ℕ) : Intg p ((n : ℚ) * a) := (inat n).mul ha

lemma four_sample (h7 : 7 ≤ p) (hf : Sm p p f) (hg : Sm p p g)
    (h₀ : Intg p (f 0 / (p:ℚ)^3))
    (h₁ : Intg p ((3*f 1 + (p:ℚ)^2*g 1) / (p:ℚ)^3))
    (h₂ : Intg p ((19*f 2 + (p:ℚ)^2*12*g 2) / (p:ℚ)^3))
    (h₃ : Intg p ((147*f 3 + (p:ℚ)^2*171*g 3) / (p:ℚ)^3)) :
    Sm p 1 (fun i => g i / p) := by
  obtain ⟨a,b,c,h⟩ := hf.taylor3
  have f₀ := h 0
  have f₁ := (h 1).ns 3
  have f₂ := (h 2).ns 19
  have f₃ := (h 3).ns 147
  have g₁ := hg.delta0 1
  have g₂ := (hg.delta0 2).ns 12
  have g₃ := (hg.delta0 3).ns 171
  norm_num at f₀ f₁ f₂ f₃ g₁ g₂ g₃
  have c₀ := (h₀.sub f₀).ns 16758
  have c₁ := ((h₁.sub f₁).sub g₁).ns 16758
  have c₂ := ((h₂.sub f₂).sub g₂).ns 2646
  have c₃ := ((h₃.sub f₃).sub g₃).ns 114
  apply hg.divide 0
  apply ((((c₁.sub c₀).sub c₂).add c₃).mul (inv4500 h7)).congr
  push_cast
  field_simp [pn (p := p)]
  ring

def base (i : ℕ) : ℕ := [1,3,19,147,1251,11253].getD i 0
lemma base_lt (h7 : 7 ≤ p) : ∃ xs : List ℕ,
    xs.Pairwise (· < ·) ∧ xs.length = 5 ∧
    ∀ i ∈ xs, i < 6 ∧ ¬ p ∣ base i := by
  have n0 : ¬ p ∣ base 0 := (pp (p:=p)).not_dvd_one
  have n1 : ¬ p ∣ base 1 := Nat.not_dvd_of_pos_of_lt (by decide) (by change 3<p;omega)
  have nn : ∀ i j, 2 ≤ i → i < j → j ≤ 5 → p ∣ base i → ¬ p ∣ base j := by
    intro i j h₂ hij h₅ hi hj
    have hu : i ≤ 4 := by omega
    have hl : 3 ≤ j := by omega
    have le := Nat.le_of_dvd (show 0 < Nat.gcd (base i) (base j) by
      interval_cases i <;> interval_cases j <;> decide) (Nat.dvd_gcd hi hj)
    have lt : Nat.gcd (base i) (base j) < 7 := by
      interval_cases i <;> interval_cases j <;> first | decide | omega
    omega
  by_cases n2 : p ∣ base 2
  · have n3 := nn 2 3 (by decide) (by decide) (by decide) n2
    have n4 := nn 2 4 (by decide) (by decide) (by decide) n2
    have n5 := nn 2 5 (by decide) (by decide) (by decide) n2
    refine ⟨[0,1,3,4,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  by_cases n3 : p ∣ base 3
  · have n4 := nn 3 4 (by decide) (by decide) (by decide) n3
    have n5 := nn 3 5 (by decide) (by decide) (by decide) n3
    refine ⟨[0,1,2,4,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  by_cases n4 : p ∣ base 4
  · have n5 := nn 4 5 (by decide) (by decide) (by decide) n4
    refine ⟨[0,1,2,3,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  refine ⟨[0,1,2,3,4],by simp,rfl,?_⟩
  intro i hi; simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩

lemma samples (h7 : 7 ≤ p) (hf : Sm p p f) (k : ℕ) (hk : k ≤ 5)
    (h : ∀ i : ℕ, i < 6 → ¬ p ∣ base i → Intg p (f i / (p:ℚ)^k)) :
    Sm p 1 (fun i => f i / (p:ℚ)^k) := by
  obtain ⟨xs,hs,hl,hb⟩ := base_lt h7
  have hl' : (xs.take k).length = k := by simp [hl,hk]
  have hb' : ∀ i ∈ xs.take k, i < 6 ∧ ¬ p ∣ base i :=
    fun i hi => hb i (List.mem_of_mem_take hi)
  have h1 := hf.interp (xs.take k) (hs.sublist (List.take_sublist _ _))
    (fun i hi => lt_of_lt_of_le (hb' i hi).1 (by omega))
    (fun i hi => by rw [hl']; exact h i (hb' i hi).1 (hb' i hi).2)
  rw [hl'] at h1
  exact h1

end
end Bala

namespace Bala
noncomputable section

/-! Two-by-two transfer matrices, laid out by rows. -/
structure V where x : ℚ
                  y : ℚ
structure M where a : ℚ
                  b : ℚ
                  c : ℚ
                  d : ℚ

lemma V.extV {a b : V} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; simp_all
lemma M.extM {u v : M} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) :
    u = v := by
  cases u; cases v; simp_all

def V.area (u v : V) : ℚ := u.x*v.y-u.y*v.x
def M.act (A : M) (u : V) : V := ⟨A.a*u.x+A.b*u.y,A.c*u.x+A.d*u.y⟩
def M.det (A : M) : ℚ := A.a*A.d-A.b*A.c
def M.mul (A B : M) : M :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def M.add (A B : M) : M := ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
def M.sub (A B : M) : M := ⟨A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d⟩
def M.sc (q : ℚ) (A : M) : M := ⟨q*A.a,q*A.b,q*A.c,q*A.d⟩
def M.div (A : M) (q : ℚ) : M := ⟨A.a/q,A.b/q,A.c/q,A.d/q⟩
def mz : M := ⟨0,0,0,0⟩
def M.out (t : ℚ) (A : M) : M := ⟨A.a/t^2,A.b,A.c,t^2*A.d⟩
def M.mid (t : ℚ) (A : M) : M := ⟨t^2*A.a,A.b,A.c,A.d/t^2⟩

lemma M.mul_assoc (A B C : M) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply M.extM <;> simp only [M.mul] <;> ring
lemma M.mul_act (A B : M) (u : V) : (A.mul B).act u = A.act (B.act u) := by
  apply V.extV <;> simp only [M.mul,M.act] <;> ring
lemma M.mul_det (A B : M) : (A.mul B).det = A.det*B.det := by
  simp only [M.mul,M.det];ring
lemma M.out_det {t : ℚ} (ht : t ≠ 0) (A : M) : (A.out t).det = A.det := by
  simp only [M.out,M.det];field_simp
lemma M.area (A : M) (u v : V) :
    (A.act u).area (A.act v) = A.det * u.area v := by
  simp only [M.det,M.act,V.area];ring
lemma M.out_out (A : M) (s t : ℚ) : (A.out s).out t = A.out (s*t) := by
  apply M.extM <;> simp only [M.out,div_div,mul_pow] <;> ring
lemma M.glue {s : ℚ} (hs : s ≠ 0) (A B U : M) :
    (A.mul (U.mul B)).out s = (A.out s).mul ((U.mid s).mul (B.out s)) := by
  apply M.extM <;> simp only [M.out,M.mid,M.mul] <;> field_simp <;> ring

def node (u : ℚ) : M := ⟨11*u*(u+1)+3,1,1,0⟩
def wire (m : ℚ) : M := ⟨(m⁻¹)^2,0,0,m^2⟩
def tangent (m n : ℚ) : M := ⟨(m⁻¹)^3*(n⁻¹)^3,2*(m⁻¹)^3*n⁻¹,
    2*m⁻¹*(n⁻¹)^3,4*m⁻¹*n⁻¹⟩
def deform (m z : ℚ) : M :=
  ⟨m^2/(m^4-z),2*z/(m^4-z),2*z/(m^4-z),m^2*(m^4+3*z)/(m^4-z)⟩
lemma node_det (u : ℚ) : (node u).det = -1 := by simp [node,M.det]
lemma wire_det {m : ℚ} (hm : m ≠ 0) : (wire m).det = 1 := by
  simp [wire,M.det,hm]
lemma wire_scale {u : ℚ} (hu : u ≠ 0) (m : ℚ) : (wire (u*m)).mid u = wire m := by
  apply M.extM <;> simp only [wire,M.mid,mul_inv] <;> field_simp
lemma tangent_scale {u : ℚ} (hu : u ≠ 0) (m n : ℚ) :
    ((tangent (u*m) (u*n)).mid u).sc (u^4) = tangent m n := by
  apply M.extM <;> simp only [tangent,M.sc,M.mid,mul_inv] <;> field_simp <;> ring
lemma deform_scale {u : ℚ} (hu : u ≠ 0) (m z : ℚ) :
    (deform (u*m) (u^4*z)).mid u = deform m z := by
  apply M.extM <;> simp only [deform,M.mid,mul_pow,← mul_sub] <;> field_simp <;> ring

variable {p : ℕ} [Fact p.Prime] {w q : ℚ} {f g : FF}
abbrev MF := ℤ → M
structure MS (p : ℕ) (w : ℚ) (A : MF) : Prop where
  a : Sm p w (fun i => (A i).a)
  b : Sm p w (fun i => (A i).b)
  c : Sm p w (fun i => (A i).c)
  d : Sm p w (fun i => (A i).d)

variable {A B C D : MF}

lemma MS.congr (ha : MS p w A) (e : ∀ i, B i = A i) : MS p w B := funext e ▸ ha
lemma MS.weak (ha : MS p p A) : MS p 1 A := ⟨ha.a.weak,ha.b.weak,ha.c.weak,ha.d.weak⟩
lemma MS.shift (ha : MS p 1 A) (i : ℤ) : MS p p (fun x => A (p*x+i)) :=
  ⟨ha.a.shift i,ha.b.shift i,ha.c.shift i,ha.d.shift i⟩
lemma MS.const (ha : MS p w A) (i : ℤ) (t : ℚ) : MS p t (fun _ => A i) :=
  ⟨sc (ha.a.ev i),sc (ha.b.ev i),sc (ha.c.ev i),sc (ha.d.ev i)⟩
lemma MS.add (ha : MS p w A) (hb : MS p w B) : MS p w (fun i => (A i).add (B i)) :=
  ⟨ha.a.add hb.a,ha.b.add hb.b,ha.c.add hb.c,ha.d.add hb.d⟩
lemma MS.sub (ha : MS p w A) (hb : MS p w B) : MS p w (fun i => (A i).sub (B i)) :=
  ⟨ha.a.sub hb.a,ha.b.sub hb.b,ha.c.sub hb.c,ha.d.sub hb.d⟩
lemma MS.scale (ha : MS p w A) (hq : Intg p q) : MS p w (fun i => (A i).sc q) :=
  ⟨Sm.cmul hq ha.a,Sm.cmul hq ha.b,Sm.cmul hq ha.c,Sm.cmul hq ha.d⟩
lemma MS.mul (ha : MS p w A) (hb : MS p w B) : MS p w (fun i => (A i).mul (B i)) :=
  ⟨(ha.a.mul hb.a).add (ha.b.mul hb.c),(ha.a.mul hb.b).add (ha.b.mul hb.d),
    (ha.c.mul hb.a).add (ha.d.mul hb.c),(ha.c.mul hb.b).add (ha.d.mul hb.d)⟩
lemma msz : MS p w (fun _ => mz) := ⟨sc izero,sc izero,sc izero,sc izero⟩
lemma MS.refl (A : MF) (q : ℚ) : MS p w (fun i => ((A i).sub (A i)).div q) :=
  msz.congr (by intro i;apply M.extM <;> simp [M.sub,M.div,mz])
lemma MS.deltaMul (ha : MS p w A) (hd : MS p w D)
    (hab : MS p w (fun i => ((A i).sub (B i)).div q))
    (hcd : MS p w (fun i => ((C i).sub (D i)).div q)) :
    MS p w (fun i => (((A i).mul (C i)).sub ((B i).mul (D i))).div q) := by
  apply ((ha.mul hcd).add (hab.mul hd)).congr
  intro i;apply M.extM <;> simp only [M.sub,M.mul,M.add,M.div] <;> ring
lemma MS.deltaAdd
    (hab : MS p w (fun i => ((A i).sub (B i)).div q))
    (hcd : MS p w (fun i => ((C i).sub (D i)).div q)) :
    MS p w (fun i => (((A i).add (C i)).sub ((B i).add (D i))).div q) := by
  apply (hab.add hcd).congr
  intro i;apply M.extM <;> simp only [M.sub,M.add,M.div] <;> ring

lemma node_sm (h : Sm p w f) : MS p w (fun i => node (f i)) :=
  ⟨((((sc (inat 11)).mul h).mul (h.add (sc ione))).add (sc (inat 3))).congr
    (by intro i;norm_num [node]),sc ione,sc ione,sc izero⟩
lemma wire_sm (h : Sm p w f) (hi : Sm p w (fun i => (f i)⁻¹)) :
    MS p w (fun i => wire (f i)) := ⟨hi.pow 2,sc izero,sc izero,h.pow 2⟩
lemma tangent_sm (hf : Sm p w (fun i => (f i)⁻¹)) (hg : Sm p w (fun i => (g i)⁻¹)) :
    MS p w (fun i => tangent (f i) (g i)) := by
  have t : Sm p w (fun _ => 2) := sc (by simpa using (inat (p:=p) 2))
  have s : Sm p w (fun _ => 4) := sc (by simpa using (inat (p:=p) 4))
  exact ⟨(hf.pow 3).mul (hg.pow 3),(t.mul (hf.pow 3)).mul hg,
    (t.mul hf).mul (hg.pow 3),(s.mul hf).mul hg⟩

end
end Bala

namespace Bala
noncomputable section

/-! The transfer and its mixed first variation travel together. The final
component separately tracks a genuine, non-infinitesimal deformation. -/
structure H where
  l : M
  r : M
  k : M
  z : M

lemma H.extH {u v : H} (hl : u.l = v.l) (hr : u.r = v.r) (hk : u.k = v.k) (hz : u.z = v.z) :
    u = v := by
  cases u; cases v; simp_all

def H.mul (A B : H) : H := ⟨A.l.mul B.l,A.r.mul B.r,
  (A.l.mul B.k).add (A.k.mul B.r),A.z.mul B.z⟩
def H.phase (e : ℚ) (A : H) : H := ⟨A.l,A.r,A.k.sc e,A.z⟩
def H.out (s : ℚ) (A : H) : H := ⟨A.l.out s,A.r.out s,
  (A.k.out s).sc (s^4),A.z.out s⟩
def H.mid (s : ℚ) (A : H) : H := ⟨A.l.mid s,A.r.mid s,
  (A.k.mid s).sc (s^4),A.z.mid s⟩
def leaf (x y : ℚ) : H := ⟨node x,node y,mz,node x⟩
def link (x y a e : ℚ) : H :=
  ⟨wire x,wire y,(tangent x y).sc e,deform x a⟩

lemma H.mul_assoc (A B C : H) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply H.extH
  · exact M.mul_assoc _ _ _
  · exact M.mul_assoc _ _ _
  · apply M.extM <;> simp only [H.mul,M.mul,M.add] <;> ring
  exact M.mul_assoc _ _ _

lemma H.phase_mul (A B : H) (e : ℚ) : (A.mul B).phase e =
    (A.phase e).mul (B.phase e) := by
  apply H.extH <;> try rfl
  apply M.extM <;> simp only [H.mul,H.phase,M.mul,M.add,M.sc] <;> ring

lemma H.phase_phase (A : H) (a b : ℚ) : (A.phase a).phase b = A.phase (b*a) := by
  apply H.extH <;> apply M.extM <;> simp only [H.phase,M.sc] <;> ring
lemma H.phase_one (A : H) : A.phase 1 = A := by
  apply H.extH <;> apply M.extM <;> simp [H.phase,M.sc]
lemma H.phase_out (A : H) (e s : ℚ) :
    (A.phase e).out s = (A.out s).phase e := by
  apply H.extH <;> apply M.extM <;> simp only [H.out,H.phase,M.out,M.sc] <;> ring
lemma H.out_one (A : H) : A.out 1 = A := by
  apply H.extH <;> apply M.extM <;> simp [H.out,M.out,M.sc]
lemma H.out_out (A : H) (s t : ℚ) :
    (A.out s).out t = A.out (s*t) := by
  apply H.extH
  · exact M.out_out _ _ _
  · exact M.out_out _ _ _
  · apply M.extM <;> simp only [H.out,M.out,M.sc,div_eq_mul_inv,mul_inv] <;> ring
  exact M.out_out _ _ _

set_option maxHeartbeats 800000 in
lemma H.glue {s : ℚ} (hs : s ≠ 0) (A B U : H) :
    (A.mul (U.mul B)).out s = (A.out s).mul ((U.mid s).mul (B.out s)) := by
  apply H.extH
  · exact M.glue hs _ _ _
  · exact M.glue hs _ _ _
  · apply M.extM <;> simp only [H.out,H.mid,H.mul,M.out,M.mid,M.mul,M.add,M.sc] <;>
      field_simp <;> ring
  exact M.glue hs _ _ _

lemma phase_leaf (x y e : ℚ) : (leaf x y).phase e = leaf x y := by
  apply H.extH <;> apply M.extM <;> simp [H.phase,leaf,mz,M.sc]
lemma phase_link (x y z a b : ℚ) :
    (link x y z a).phase b = link x y z (b*a) := by
  apply H.extH <;> apply M.extM <;> simp only [H.phase,link,M.sc] <;> ring
lemma mid_link {u : ℚ} (hu : u ≠ 0) (x y z e : ℚ) :
    (link (u*x) (u*y) (u^4*z) e).mid u = link x y z e := by
  apply H.extH
  · exact wire_scale hu _
  · exact wire_scale hu _
  · change (((tangent (u*x) (u*y)).sc e).mid u).sc (u^4) = (tangent x y).sc e
    rw [← tangent_scale hu x y]
    apply M.extM <;> simp only [M.mid,M.sc] <;> ring
  exact deform_scale hu _ _

/-- Count by number of links, equivalently one less than the number of nodes. -/
def chain (x y z e : ℚ) : ℕ → H
  | 0 => leaf x y
  | n+1 => (leaf (x+(n+1:ℕ)) (y+(n+1:ℕ))).mul
      ((link (x+(n+1:ℕ)) (y+(n+1:ℕ)) z (e^(n+1))).mul (chain x y z e n))

lemma chain_append (x y z e : ℚ) (a b : ℕ) :
    chain x y z e (a+1+b) =
      ((chain (x+(a+1:ℕ)) (y+(a+1:ℕ)) z e b).phase (e^(a+1))).mul
        ((link (x+(a+1:ℕ)) (y+(a+1:ℕ)) z (e^(a+1))).mul (chain x y z e a)) := by
  induction b with
  | zero => rw [Nat.add_zero,chain,chain,phase_leaf]
  | succ b ih =>
    rw [Nat.add_succ,chain,chain,ih,H.phase_mul,phase_leaf,H.phase_mul,
      phase_link,← pow_add]
    simp only [Nat.cast_add,add_assoc,Nat.add_assoc,H.mul_assoc]

/-- A packet of N nodes, normalized at the coarse scale. -/
def pack (N : ℕ) (x y z e : ℚ) : H :=
  (chain (N*x) (N*y) ((N:ℚ)^4*z) e (N-1)).out N

lemma pack_one (x y z e : ℚ) : pack 1 x y z e = leaf x y := by
  simp [pack,chain,H.out_one]

def run (N : ℕ) (x y z e : ℚ) : ℕ → H
  | 0 => pack N x y z e
  | i+1 => ((pack N (x+(i+1:ℕ)) (y+(i+1:ℕ)) z e).phase (e^(i+1))).mul
      ((link (x+(i+1:ℕ)) (y+(i+1:ℕ)) z (e^(i+1))).mul (run N x y z e i))

lemma run_eq {N : ℕ} (hN : 0 < N) (x y z e : ℚ) (he : e^N = e) (j : ℕ) :
    run N x y z e j =
      (chain (N*x) (N*y) ((N:ℚ)^4*z) e (N*(j+1)-1)).out N := by
  induction j with
  | zero => simp [run,pack]
  | succ j ih =>
    have hn : (N : ℚ) ≠ 0 := by positivity
    have h : N*(j+1)-1+1 = N*(j+1) := Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos j))
    have h' : N*(j+1+1)-1 = N*(j+1)-1+1+(N-1) := by
      rw [h,Nat.mul_succ N (j+1)];omega
    rw [run,ih,h',chain_append,H.glue hn,H.phase_out,h,pow_mul,he]
    simp only [Nat.cast_mul,← mul_add,mid_link hn,pack]

lemma pack_comp {N : ℕ} (hN : 0 < N) (p : ℕ) (hp : 0 < p) (x y z e : ℚ)
    (he : e^N = e) :
    pack (N*p) x y z e =
      (run N (p*x) (p*y) ((p:ℚ)^4*z) e (p-1)).out p := by
  rw [run_eq hN _ _ _ _ he,H.out_out,Nat.sub_add_cancel hp]
  simp only [pack,Nat.cast_mul,mul_pow,mul_assoc]

end
end Bala

namespace Bala
noncomputable section

open BalaSources.SisterRank1 BalaSources.SisterH3d BalaSources.Seed729 BalaSources.SisterSeed

def B (n : ℕ) : ℚ := ((Classical.choose bb_ex n : ℤ) : ℚ)
def C (n : ℕ) : ℚ := (OMA.S_oeis_a362728.A108628 (n-1) : ℚ)
def D (n : ℕ) : ℚ := ((Classical.choose cc_ex n : ℤ) : ℚ)

theorem bb_zero : (Classical.choose bb_ex) 0 = 1 := by simp [bb_def]
theorem bb_one : (Classical.choose bb_ex) 1 = 3 := by simp [bb_def, Finset.sum_range_succ]

lemma B0 : B 0 = 1 := by simp [B,bb_zero]
lemma B1 : B 1 = 3 := by simp [B,bb_one]
lemma Brecur (n : ℕ) :
    ((n:ℚ)+1)^2 * B (n+1) =
      (11*(n:ℚ)*(n+1)+3)*B n + (n:ℚ)^2*B (n-1) := by
  cases n with
  | zero => norm_num [B0,B1]
  | succ n =>
    have h := congrArg (Int.cast : ℤ → ℚ) (BalaSources.SisterRank1.apery_rec n)
    push_cast at h ⊢
    unfold B
    linear_combination h

lemma Bsmall (i : ℕ) (hi : i < 6) : B i = base i := by
  have h2 := Brecur 1
  have h3 := Brecur 2
  have h4 := Brecur 3
  have h5 := Brecur 4
  norm_num [B0,B1] at h2 h3 h4 h5
  interval_cases i <;> norm_num [base,List.getD,B0,B1] <;> linarith

lemma fiveC {n : ℕ} (hn : 0 < n) : 5 * C n = 2 * B n - B (n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := congrArg (Int.cast : ℤ → ℚ) (five_a k)
  push_cast at h
  exact h
lemma twoC {n : ℕ} (hn : 0 < n) : 2 * C n = B n - D n := by
  have h := congrArg (Int.cast : ℤ → ℚ) (two_a n hn)
  rw [aa_def] at h
  push_cast at h
  exact h

variable {p : ℕ} [Fact p.Prime]

def q (p r : ℕ) : ℚ := (p:ℚ)^(3*r)
lemma q0 : q p 0 = 1 := by simp [q]
lemma qsucc (r : ℕ) : q p (r+1) = q p r * (p:ℚ)^3 := by
  rw [q,q,Nat.mul_add,Nat.mul_one,pow_add]
lemma qnz (r : ℕ) : q p r ≠ 0 := pow_ne_zero _ pn
lemma iq (r : ℕ) : Intg p (q p r) := ipow _
lemma iB (n : ℕ) : Intg p (B n) := iz _
lemma iC (n : ℕ) : Intg p (C n) := inat _

lemma seedCD (h7 : 7 ≤ p) (m r : ℕ) (hm : 0 < m) :
    ∃ a b : ℤ, C (m*p^(r+1)) - C (m*p^r) = q p (r+1) * a ∧
               D (m*p^(r+1)) - D (m*p^r) = q p (r+1) * b := by
  have hp := pp (p := p)
  have hc := BalaSources.Seed729.seed_full p hp m (r+1) hm (by omega)
  rw [if_pos h7,Nat.add_sub_cancel] at hc
  have hd := BalaSources.SisterSeed.seed_strong p (r+1) m hp (by omega) (by omega) hm
  rw [Nat.add_sub_cancel,← cc_def,← cc_def] at hd
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  exact ⟨a,b,by unfold C q; exact_mod_cast ha,by unfold D q;exact_mod_cast hb⟩

lemma seedB (h7 : 7 ≤ p) (m r : ℕ) :
    Intg p ((B (m*p^(r+1)) - B (m*p^r)) / q p (r+1)) ∧
    Intg p ((B (m*p^(r+1)-1) - B (m*p^r-1)) / q p (r+1)) := by
  by_cases hm : m = 0
  · simp only [hm,zero_mul,sub_self,zero_div];exact ⟨izero,izero⟩
  have hp := (pp (p := p)).pos
  have hm' := Nat.pos_of_ne_zero hm
  have hn : 0 < m*p^(r+1) := by positivity
  have hn' : 0 < m*p^r := by positivity
  obtain ⟨a,b,ha,hb⟩ := seedCD h7 m r hm'
  have eq : B (m*p^(r+1)) - B (m*p^r) = q p (r+1)*(2*a + (b:ℚ)) := by
    linear_combination -twoC hn + twoC hn' + 2 * ha + hb
  refine ⟨(iz (2*a+b)).congr ?_,(iz (2*b-a)).congr ?_⟩
  · rw [eq];push_cast;field_simp [qnz (p:=p)]
  · push_cast
    apply (div_eq_iff (qnz _)).mpr
    linear_combination fiveC hn - fiveC hn' + 2 * eq - 5 * ha

lemma seedRed (h7 : 7 ≤ p) (m r : ℕ) :
    Intg p ((B (m*p^r) - B m) / p) ∧
    Intg p ((B (m*p^r-1) - B (m-1)) / p) := by
  induction r with
  | zero => simp only [pow_zero,mul_one,sub_self,zero_div];exact ⟨izero,izero⟩
  | succ r ih =>
    obtain ⟨ha,hb⟩ := seedB h7 m r
    unfold q at ha hb
    have ha' := ha.lo (j:=1) (by omega)
    have hb' := hb.lo (j:=1) (by omega)
    rw [pow_one] at ha' hb'
    exact ⟨(ha'.add ih.1).congr (by ring),(hb'.add ih.2).congr (by ring)⟩

lemma unitBn (h7 : 7 ≤ p) (r i : ℕ) (hi : i < 6) (hu : ¬ p ∣ base i) :
    Intg p (B (i*p^r))⁻¹ ∧ B (i*p^r) ≠ 0 := by
  have h := (seedRed h7 i r).1.neg
  rw [Bsmall _ hi,← neg_div,neg_sub] at h
  have hi' : ¬ (p : ℤ) ∣ (base i : ℤ) := by exact_mod_cast hu
  apply inv_perturb _ _ h
  · simpa using invz hi'
  exact_mod_cast (show base i ≠ 0 from fun e => hu (e ▸ dvd_zero _))

end
end Bala

namespace Bala
noncomputable section

def trans (N : ℕ) (x : ℤ) := (pack N x x 0 1).l
lemma chain_l (x y z e a b c : ℚ) (n : ℕ) :
    (chain x y z e n).l = (chain x a b c n).l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,leaf,H.mul,link,ih]
lemma chain_r (x y z e a b c : ℚ) (n : ℕ) :
    (chain x y z e n).r = (chain y a b c n).l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,leaf,H.mul,link,ih]
lemma pack_l (N : ℕ) (x : ℤ) (y z e : ℚ) :
    (pack N x y z e).l = trans N x := by
  simp only [pack,trans,H.out];exact congrArg (M.out N) (chain_l ..)
lemma pack_r (N : ℕ) (x : ℚ) (y : ℤ) (z e : ℚ) :
    (pack N x y z e).r = trans N y := by
  simp only [pack,trans,H.out];exact congrArg (M.out N) (chain_r ..)
lemma trans1 (x : ℤ) : trans 1 x = node x := by rw [trans,pack_one];rfl

lemma nzLink (N i : ℕ) (hi : 0 < i) (hi' : i < N) (x : ℤ) :
    (N:ℚ)*x+i ≠ 0 := by
  suffices (N:ℤ)*x+i ≠ 0 by exact_mod_cast this
  by_cases hx : 0 ≤ x
  · have := mul_nonneg (Int.natCast_nonneg N) hx
    omega
  have hh : (N:ℤ)*x ≤ (N:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

lemma chain_det (N : ℕ) (x : ℤ) (y z e : ℚ) (n : ℕ) (hn : n < N) :
    (chain ((N:ℚ)*x) y z e n).l.det = (-1:ℚ)^(n+1) := by
  induction n with
  | zero => simp [chain,leaf,node_det]
  | succ n ih =>
    simp only [chain,H.mul,M.mul_det,leaf,link,node_det,wire_det (nzLink N _ (by omega) hn x),
      ih (by omega)]
    rw [pow_succ _ (n+1)];ring

lemma trans_det {N : ℕ} (hN : 0 < N) (ho : Odd N) (x : ℤ) :
    (trans N x).det = -1 := by
  simp only [trans,pack,H.out]
  rw [M.out_det (by positivity),chain_det N x _ _ _ _ (by omega),
    Nat.sub_add_cancel hN,ho.neg_one_pow]

def vin (N i : ℕ) : V := ⟨B (i*N),(i:ℚ)^2*B (i*N-1)⟩
def vout (N i : ℕ) : V := ⟨((i:ℚ)+1)^2*B ((i+1)*N),B ((i+1)*N-1)⟩
def U (m : ℕ) : V := ⟨B m,(m:ℚ)^2*B (m-1)⟩
def Z (m : ℕ) : V := ⟨(m:ℚ)^2*B m,B (m-1)⟩

lemma node_U (m : ℕ) : (node m).act (U m) = Z (m+1) := by
  apply V.extV <;> simp [M.act,U,Z,node,Brecur]
lemma wire_Z (m : ℕ) (hm : 0 < m) : (wire m).act (Z m) = U m := by
  have hn : (m:ℚ) ≠ 0 := by positivity
  apply V.extV <;> simp [M.act,U,Z,wire] <;> field_simp

lemma chain_U (m : ℕ) (y z e : ℚ) (n : ℕ) :
    (chain m y z e n).l.act (U m) = Z (m+(n+1)) := by
  induction n with
  | zero => exact node_U m
  | succ n ih =>
    simp only [chain,H.mul,M.mul_act,leaf,link,ih]
    rw [← Nat.cast_add,wire_Z _ (by omega),node_U]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc]

lemma M.act_out {N : ℕ} (hN : 0 < N) (A : M) (u v : V)
    (h : A.act ⟨u.x,(N:ℚ)^2*u.y⟩ = ⟨(N:ℚ)^2*v.x,v.y⟩) :
    (A.out N).act u = v := by
  have h₁ := congrArg V.x h
  have h₂ := congrArg V.y h
  simp only [M.act] at h₁ h₂
  apply V.extV <;> simp only [M.out,M.act]
  · field_simp;linear_combination h₁
  linear_combination h₂

lemma trans_vin {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (trans N i).act (vin N i) = vout N i := by
  simp only [trans,pack,H.out,Int.cast_natCast]
  apply M.act_out hN
  have hh := chain_U (i*N) ((N:ℚ)*i) ((N:ℚ)^4*0) 1 (N-1)
  rw [Nat.sub_add_cancel hN,← Nat.succ_mul] at hh
  have e : (↑(i*N) : ℚ) = N*(i:ℚ) := by push_cast; ring
  rw [e] at hh
  convert hh using 2
  · apply V.extV <;> simp only [vin,U,Nat.cast_mul] <;> ring
  all_goals simp only [vout,Z,Nat.succ_eq_add_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;> ring

end
end Bala

namespace Bala
noncomputable section

def size (p r : ℕ) : MF := trans (p^r)
def diff (p r : ℕ) : MF := fun i =>
  ((size p (r+1) i).sub (size p r i)).div (q p (r+1))
def gap (p r : ℕ) : MF := fun i =>
  (((size p (r+1) i).sub (size p r i)).mid p).div (q p r)

variable {p r : ℕ} [Fact p.Prime]

lemma spos (r : ℕ) : 0 < p^r := pow_pos (pp (p := p)).pos _
lemma sodd (h7 : 7 ≤ p) (r : ℕ) : Odd (p^r) :=
  ((pp (p:=p)).odd_of_ne_two (by omega)).pow
lemma size_det (h7 : 7 ≤ p) (r : ℕ) (i : ℤ) : (size p r i).det = -1 :=
  trans_det (spos _) (sodd h7 _) i
lemma size_act (p r : ℕ) [Fact p.Prime] (i : ℕ) :
    (size p r i).act (vin (p^r) i) = vout (p^r) i := trans_vin (spos _) _

lemma input_diffs (h7 : 7 ≤ p) (r i : ℕ) :
    Intg p (((vin (p^(r+1)) i).x - (vin (p^r) i).x)/q p (r+1)) ∧
    Intg p (((vin (p^(r+1)) i).y - (vin (p^r) i).y)/q p (r+1)) ∧
    Intg p (((vout (p^(r+1)) i).x - (vout (p^r) i).x)/q p (r+1)) ∧
    Intg p (((vout (p^(r+1)) i).y - (vout (p^r) i).y)/q p (r+1)) := by
  obtain ⟨a,b⟩ := seedB h7 i r
  obtain ⟨c,d⟩ := seedB h7 (i+1) r
  refine ⟨a,?_,?_,d⟩
  · apply (b.mul ((inat i).pow 2)).congr;dsimp [vin];ring
  apply (c.mul (((inat i).add ione).pow 2)).congr;dsimp [vout];ring

lemma testcols (h7 : 7 ≤ p) (h : MS p 1 (size p r)) (i : ℕ) :
    Intg p (((gap p r i).a * B (i*p^(r+1)) + (p:ℚ)^2*(gap p r i).b *
       i^2 * B (i*p^(r+1)-1))/(p:ℚ)^5) ∧
    Intg p (((gap p r i).c * B (i*p^(r+1)) + (p:ℚ)^2*(gap p r i).d *
       i^2 * B (i*p^(r+1)-1))/(p:ℚ)^3) := by
  obtain ⟨a,b,c,d⟩ := input_diffs h7 r i
  have t := size_act p (r+1) i
  have u := size_act p r i
  have ha := (c.sub ((h.a.ev i).mul a)).sub ((h.b.ev i).mul b)
  have hc := (d.sub ((h.c.ev i).mul a)).sub ((h.d.ev i).mul b)
  simp only [←t,←u,M.act,vin] at ha hc
  change Intg p _ ∧ Intg p _
  constructor
  · apply ha.congr
    simp only [gap,M.mid,M.sub,M.div,qsucc]; field_simp [pn (p:=p),qnz (p:=p)];ring
  apply hc.congr
  simp only [gap,M.mid,M.sub,M.div,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring

lemma extract_one {f g x y : ℚ} {k : ℕ}
    (h : Intg p ((f*x+(p:ℚ)^2*g*y)/(p:ℚ)^k))
    (ix : Intg p x⁻¹) (xn : x ≠ 0)
    (ig : Intg p (((p:ℚ)^2*g)/(p:ℚ)^k)) (iy : Intg p y) :
    Intg p (f/(p:ℚ)^k) := by
  apply ((h.sub (ig.mul iy)).mul ix).congr
  field_simp [pn (p:=p)];ring

lemma gap_first (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s : MS p p (gap p r)) :
    Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^2) ∧
    Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^2) := by
  have lead (i : ℕ) (hi : i < 6) (hu : ¬ p ∣ base i) :
      Intg p ((gap p r i).a/(p:ℚ)^2) ∧ Intg p ((gap p r i).c/(p:ℚ)^2) := by
    obtain ⟨ix,xn⟩ := unitBn h7 (r+1) i hi hu
    obtain ⟨ha,hc⟩ := testcols h7 h i
    have iy := ((inat (p:=p) i).pow 2).mul (iB (i*p^(r+1)-1))
    rw [mul_assoc ((p:ℚ)^2*_)] at ha hc
    exact ⟨extract_one (ha.lo (j:=2) (by decide)) ix xn
      ((s.b.ev i).congr (by field_simp [pn (p:=p)])) iy,
      extract_one (hc.lo (j:=2) (by decide)) ix xn
      ((s.d.ev i).congr (by field_simp [pn (p:=p)])) iy⟩
  have h₀ := lead 0 (by decide) (pp (p:=p)).not_dvd_one
  have h₁ := lead 1 (by decide)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by change 3<p;omega))
  norm_num only [Nat.cast_zero,Nat.cast_one] at h₀ h₁
  exact ⟨s.a.first2 h₀.1 h₁.1,s.c.first2 h₀.2 h₁.2⟩

lemma lower_fix (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s : MS p p (gap p r)) (sc : Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^2)) :
    Sm p 1 (fun i => (gap p r i).d/p) := by
  have step (i : ℕ) :
      Intg p (((gap p r i).c * B i + (p:ℚ)^2*(gap p r i).d *
        i^2 * B (i-1))/(p:ℚ)^3) := by
    have hh := (testcols h7 h i).2
    obtain ⟨t,u⟩ := seedRed h7 i (r+1)
    apply ((hh.sub ((sc.ev i).mul t)).sub
        (((s.d.ev i).mul ((inat i).pow 2)).mul u)).congr
    field_simp [pn (p:=p)];ring
  have h₀ := step 0
  have h₁ := step 1
  have h₂ := step 2
  have h₃ := step 3
  have b2 : B 2 = 19 := by rw [Bsmall _ (by decide)]; norm_num [base,List.getD]
  have b3 : B 3 = 147 := by rw [Bsmall _ (by decide)]; norm_num [base,List.getD]
  norm_num [B0,B1,b2,b3] at h₀ h₁ h₂ h₃
  apply four_sample h7 s.c s.d h₀
  · apply h₁.congr;ring
  · apply h₂.congr;ring
  apply h₃.congr;ring

end
end Bala

namespace Bala
noncomputable section

variable {p r : ℕ} [Fact p.Prime]

lemma lower_div (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s : MS p p (gap p r)) (sd : Sm p 1 (fun i => (gap p r i).d/p)) :
    Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^3) := by
  apply samples h7 s.c 3 (by decide)
  intro i hi hu
  obtain ⟨ix,xn⟩ := unitBn h7 (r+1) i hi hu
  have hc := (testcols h7 h i).2
  rw [mul_assoc ((p:ℚ)^2*_)] at hc
  apply extract_one hc ix xn _ (((inat i).pow 2).mul (iB _))
  apply (sd.ev i).congr
  field_simp [pn (p:=p)]

structure Regular (p r : ℕ) : Prop where
  sm : MS p 1 (size p r)
  d : Sm p 1 (fun i => (size p r i).d/(p:ℚ)^3)
  c : Sm p 1 (fun i => (1-(size p r i).c)/p)

lemma reg0 : Regular p 0 := by
  have h : size p 0 = fun x : ℤ => node (x:ℚ) := by funext x; simp [size,trans1]
  constructor <;> rw [h]
  · exact node_sm svar
  · simp only [node,zero_div];exact sc izero
  simp only [node,sub_self,zero_div];exact sc izero

lemma Regular.succ (s : Regular p r) (d : MS p 1 (diff p r)) :
    Regular p (r+1) := by
  constructor
  · apply (s.sm.add (d.scale (iq (r+1)))).congr
    intro i;apply M.extM <;> simp only [M.add,M.sc,diff,M.div,M.sub] <;> field_simp [qnz (p:=p)] <;> ring
  · apply (s.d.add (Sm.cmul (iq r) d.d)).congr
    intro i;simp only [diff,M.div,M.sub,qsucc]; field_simp [pn (p:=p),qnz (p:=p)];ring
  apply (s.c.sub (Sm.cmul ((iq r).mul (ipow 2)) d.c)).congr
  intro i;simp only [diff,M.div,M.sub,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring

lemma upper_fix (h7 : 7 ≤ p) (s : Regular p r)
    (sa : Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^2))
    (sd : Sm p 1 (fun i => (gap p r i).d/p))
    (sc : Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^3)) :
    Sm p 1 (fun i => (gap p r i).b/(p:ℚ)^3) := by
  have a : Sm p 1 (fun i => (size p (r+1) i).a) := by
    apply (s.sm.a.add (Sm.cmul (iq r) sa)).congr
    intro i;simp only [gap,M.mid,M.div,M.sub];field_simp [pn (p:=p),qnz (p:=p)];ring
  have c : Sm p 1 (fun i => (size p (r+1) i).c) := by
    apply (s.sm.c.add (Sm.cmul (iq (r+1)) sc)).congr
    intro i;simp only [gap,M.mid,M.div,M.sub,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring
  have inv (i : ℤ) : Intg p ((size p (r+1) i).c)⁻¹ ∧ (size p (r+1) i).c ≠ 0 := by
    apply Intg.one_inv
    apply ((s.c.ev i).sub (((iq r).mul (ipow 2)).mul (sc.ev i))).congr
    simp only [gap,M.mid,M.div,M.sub];field_simp [pn (p:=p),qnz (p:=p)];ring
  apply ((((sa.mul s.d).add (a.mul sd)).sub (s.sm.b.mul sc)).mul (c.inv inv)).congr
  intro i
  have e := (size_det h7 (r+1) i).trans (size_det h7 r i).symm
  unfold M.det at e
  simp only [gap,M.mid,M.div,M.sub]
  field_simp [pn (p:=p),qnz (p:=p),(inv i).2]
  linear_combination -e

lemma upper_div (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s : MS p p (gap p r)) (sb : Sm p 1 (fun i => (gap p r i).b/(p:ℚ)^3)) :
    Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^5) := by
  apply samples h7 s.a 5 (by decide)
  intro i hi hu
  obtain ⟨ix,xn⟩ := unitBn h7 (r+1) i hi hu
  have ha := (testcols h7 h i).1
  rw [mul_assoc ((p:ℚ)^2*_)] at ha
  apply extract_one ha ix xn _ (((inat i).pow 2).mul (iB _))
  apply (sb.ev i).congr
  field_simp [pn (p:=p)]

lemma lift_gap (h7 : 7 ≤ p) (s : Regular p r) (t : MS p p (gap p r)) :
    MS p 1 (diff p r) := by
  obtain ⟨sa,sc⟩ := gap_first h7 s.sm t
  have d := lower_fix h7 s.sm t sc
  have c := lower_div h7 s.sm t d
  have b := upper_fix h7 s sa d c
  have a := upper_div h7 s.sm t b
  constructor
  · apply a.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];field_simp [pn (p:=p)]
  · apply b.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring
  · apply c.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring
  apply d.congr
  intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring

end
end Bala

namespace Bala
noncomputable section

variable {p r : ℕ} [Fact p.Prime]

def pos (p j : ℕ) (x : ℤ) := (p:ℤ)*x+j
def pt (p j : ℕ) (x : ℤ) : ℚ := (p:ℚ)*x+j
lemma cast_pos (p j : ℕ) (x : ℤ) : (pos p j x : ℚ) = pt p j x := by
  simp [pos,pt]

lemma pt_int (p j : ℕ) [Fact p.Prime] : Sm p p (pt p j) :=
  svar'.add (sc (inat _))
lemma pt_unit {j : ℕ} (hj : 0 < j) (hj' : j < p) (x : ℤ) :
    Intg p (pt p j x)⁻¹ ∧ pt p j x ≠ 0 := by
  obtain ⟨hi,hn⟩ := shiftInt _ hj hj'
  apply inv_perturb hi hn
  apply (iz (p:=p) x).neg.congr
  unfold pt
  field_simp [pn (p:=p)];ring

lemma sWire {j : ℕ} (hj : 0 < j) (hj' : j < p) :
    MS p p (fun x => wire (pt p j x)) :=
  wire_sm (pt_int p j) ((pt_int p j).inv (pt_unit hj hj'))

def slab (p r j : ℕ) : MF :=
  fun x => (run (p^r) ((p:ℚ)*x) 0 0 1 j).l

lemma slab0 (p r : ℕ) (x : ℤ) : slab p r 0 x = size p r (pos p 0 x) := by
  rw [slab,run,size,← pack_l _ _ 0 0 1,cast_pos]
  simp [pt]
lemma slabS (p r j : ℕ) (x : ℤ) :
    slab p r (j+1) x = (size p r (pos p (j+1) x)).mul
      ((wire (pt p (j+1) x)).mul (slab p r j x)) := by
  simp only [slab,run,H.mul,H.phase,link]
  rw [show (p:ℚ)*x+(↑(j+1 : ℕ):ℚ) = (pos p (j+1) x : ℚ) from (cast_pos ..).symm,pack_l,cast_pos];rfl

lemma run_l (N : ℕ) (x y z e a b c : ℚ) (j : ℕ) :
    (run N x y z e j).l = (run N x a b c j).l := by
  induction j with
  | zero =>
    simp only [run,pack,H.out]
    exact congrArg (M.out N) (chain_l ..)
  | succ j ih =>
    simp only [run,H.mul,H.phase,link,ih]
    congr 1
    simp only [pack,H.out];exact congrArg (M.out N) (chain_l ..)

lemma slab_end (p r : ℕ) [Fact p.Prime] (x : ℤ) :
    (slab p r (p-1) x).out p = size p (r+1) x := by
  rw [size,trans,pow_succ,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ (one_pow _)]
  exact congrArg (M.out p) (run_l ..)

lemma slab_sm (s : MS p 1 (size p r)) (j : ℕ) (hj : j < p) :
    MS p p (slab p r j) := by
  induction j with
  | zero => exact (s.shift (0:ℕ)).congr (slab0 p r)
  | succ j ih =>
    exact ((s.shift (j+1:ℕ)).mul ((sWire (by omega) hj).mul
      (ih (by omega)))).congr (slabS p r j)

lemma slab_diff (s : Regular p r) (s' : Regular p (r+1)) (h : MS p 1 (diff p r))
    (j : ℕ) (hj : j < p) :
    MS p p (fun i => ((slab p (r+1) j i).sub (slab p r j i)).div (q p (r+1))) := by
  induction j with
  | zero =>
    simp only [slab0,diff] at *
    exact h.shift (0:ℕ)
  | succ j ih =>
    simp only [slabS]
    exact MS.deltaMul (s'.sm.shift (j+1:ℕ))
      ((sWire (by omega) hj).mul (slab_sm s.sm _ (by omega)))
      (h.shift (j+1:ℕ)) (MS.deltaMul (sWire (by omega) hj)
        (slab_sm s.sm _ (by omega)) (MS.refl _ _) (ih (by omega)))

lemma gap0 : MS p p (gap p 0) := by
  have st : MS p p (fun x => (size p 0 x).mid p) := by
    have H : Sm p p (fun x : ℤ => (p:ℚ)^2*(11*(x:ℚ)*(x+1)+3)) := by
      apply ((((sc (inat 11)).mul svar').mul (svar'.add (sc ip))).add
        (sc ((ipow 2).mul (inat 3)))).congr
      intro i;push_cast;ring
    constructor
    · simpa [size,trans1,node,M.mid] using H
    · simp [size,trans1,node,M.mid];exact sc ione
    · simp [size,trans1,node,M.mid];exact sc ione
    simp [size,trans1,node,M.mid];exact sc izero
  apply ((slab_sm reg0.sm (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).sub st).congr
  intro i
  rw [gap,← slab_end p 0,q0]
  apply M.extM <;> simp only [M.mid,M.sub,M.div,M.out] <;> field_simp [pn (p:=p)]

lemma gapS (s : Regular p r) (s' : Regular p (r+1)) (h : MS p 1 (diff p r)) :
    MS p p (gap p (r+1)) := by
  apply (slab_diff s s' h (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).congr
  intro i;rw [gap,← slab_end p r,← slab_end p (r+1)]
  apply M.extM <;> simp only [M.mid,M.sub,M.div,M.out] <;>
    field_simp [pn (p:=p),qnz (p:=p)] <;> ring

theorem analytic (h7 : 7 ≤ p) (r : ℕ) : Regular p r ∧ MS p 1 (diff p r) := by
  induction r with
  | zero => exact ⟨reg0,lift_gap h7 reg0 gap0⟩
  | succ r ih =>
    have s := ih.1.succ ih.2
    exact ⟨s,lift_gap h7 s (gapS ih.1 s ih.2)⟩

end
end Bala

namespace Bala
noncomputable section

/-! A pair of matrix families together with its normalized difference. -/
variable {p r : ℕ} [Fact p.Prime] {w s e : ℚ}

structure Stable (p : ℕ) (w s : ℚ) (A B : MF) : Prop where
  l : MS p w A
  r : MS p w B
  d : MS p w (fun x => ((A x).sub (B x)).div s)

variable {A B C D : MF}

lemma Stable.mul (u : Stable p w s A B) (v : Stable p w s C D) :
    Stable p w s (fun i => (A i).mul (C i)) (fun i => (B i).mul (D i)) :=
  ⟨u.l.mul v.l,u.r.mul v.r,MS.deltaMul u.l v.r u.d v.d⟩
lemma Stable.add (u : Stable p w s A B) (v : Stable p w s C D) :
    Stable p w s (fun i => (A i).add (C i)) (fun i => (B i).add (D i)) :=
  ⟨u.l.add v.l,u.r.add v.r,MS.deltaAdd u.d v.d⟩
lemma Stable.scale (u : Stable p w s A B) (he : Intg p e) :
    Stable p w s (fun i => (A i).sc e) (fun i => (B i).sc e) := by
  refine ⟨u.l.scale he,u.r.scale he,(u.d.scale he).congr ?_⟩
  intro i;apply M.extM <;> simp only [M.div,M.sc,M.sub] <;> ring
lemma Stable.same (u : MS p w A) : Stable p w s A A := ⟨u,u,MS.refl _ _⟩
lemma Stable.zero (u : MS p w A) : Stable p w 1 A (fun _ => mz) :=
  ⟨u,msz,u.congr (by intro i;apply M.extM <;> simp [M.sub,M.div,mz])⟩
lemma Stable.const (u : Stable p w s A B) (i : ℤ) (t : ℚ) :
    Stable p t s (fun _ => A i) (fun _ => B i) :=
  ⟨u.l.const i t,u.r.const i t,u.d.const i t⟩
lemma Stable.shift (u : Stable p 1 s A B) (i : ℕ) :
    Stable p p s (fun x => A (pos p i x)) (fun x => B (pos p i x)) :=
  ⟨u.l.shift i,u.r.shift i,u.d.shift i⟩
lemma Stable.congr (u : Stable p w s A B) (e : ∀ i, C i = A i) (f : ∀ i, D i = B i) :
    Stable p w s C D := by rw [funext e,funext f];exact u

lemma stable_size (h7 : 7 ≤ p) (r : ℕ) :
    Stable p 1 (q p (r+1)) (size p (r+1)) (size p r) :=
  ⟨(analytic h7 _).1.sm,(analytic h7 _).1.sm,(analytic h7 _).2⟩

abbrev FM := ℤ → ℤ → M
abbrev FH := ℤ → ℤ → H
structure Joint (p : ℕ) (w s : ℚ) (F G : FM) : Prop where
  fst : ∀ y, Stable p w s (fun x => F x y) (fun x => G x y)
  snd : ∀ x, Stable p w s (F x) (G x)
variable {F G I J : FM}

lemma Joint.mul (u : Joint p w s F G) (v : Joint p w s I J) :
    Joint p w s (fun x y => (F x y).mul (I x y)) (fun x y => (G x y).mul (J x y)) :=
  ⟨fun y => (u.fst y).mul (v.fst y),fun x => (u.snd x).mul (v.snd x)⟩
lemma Joint.add (u : Joint p w s F G) (v : Joint p w s I J) :
    Joint p w s (fun x y => (F x y).add (I x y)) (fun x y => (G x y).add (J x y)) :=
  ⟨fun y => (u.fst y).add (v.fst y),fun x => (u.snd x).add (v.snd x)⟩
lemma Joint.scale (u : Joint p w s F G) (he : Intg p e) :
    Joint p w s (fun x y => (F x y).sc e) (fun x y => (G x y).sc e) :=
  ⟨fun y => (u.fst y).scale he,fun x => (u.snd x).scale he⟩
lemma Joint.congr (u : Joint p w s F G) (e : ∀ x y, I x y = F x y)
    (f : ∀ x y, J x y = G x y) : Joint p w s I J := by
  rw [funext (fun x => funext (e x)),funext (fun x => funext (f x))];exact u
lemma Joint.shift (u : Joint p 1 s F G) (i : ℕ) :
    Joint p p s (fun x y => F (pos p i x) (pos p i y))
      (fun x y => G (pos p i x) (pos p i y)) :=
  ⟨fun y => (u.fst _).shift i,fun x => (u.snd _).shift i⟩
lemma Joint.left (u : Stable p w s A B) :
    Joint p w s (fun x _ => A x) (fun x _ => B x) := ⟨fun _ => u,fun x => u.const x _⟩
lemma Joint.right (u : Stable p w s A B) :
    Joint p w s (fun _ y => A y) (fun _ y => B y) := ⟨fun y => u.const y _,fun _ => u⟩

structure Mixed (p : ℕ) (w s : ℚ) (U V : FH) : Prop where
  l : Joint p w s (fun x y => (U x y).l) (fun x y => (V x y).l)
  r : Joint p w s (fun x y => (U x y).r) (fun x y => (V x y).r)
  k : Joint p w s (fun x y => (U x y).k) (fun x y => (V x y).k)

variable {U V X Y : FH}
lemma Mixed.mul (u : Mixed p w s U V) (v : Mixed p w s X Y) :
    Mixed p w s (fun x y => (U x y).mul (X x y)) (fun x y => (V x y).mul (Y x y)) :=
  ⟨u.l.mul v.l,u.r.mul v.r,(u.l.mul v.k).add (u.k.mul v.r)⟩
lemma Mixed.phase (u : Mixed p w s U V) (he : Intg p e) :
    Mixed p w s (fun x y => (U x y).phase e) (fun x y => (V x y).phase e) :=
  ⟨u.l,u.r,u.k.scale he⟩
lemma Mixed.shift (u : Mixed p 1 s U V) (i : ℕ) :
    Mixed p p s (fun x y => U (pos p i x) (pos p i y))
      (fun x y => V (pos p i x) (pos p i y)) :=
  ⟨u.l.shift i,u.r.shift i,u.k.shift i⟩
lemma Mixed.congr (u : Mixed p w s U V) (e : ∀ x y, X x y = U x y)
    (f : ∀ x y, Y x y = V x y) : Mixed p w s X Y := by
  rw [funext (fun x => funext (e x)),funext (fun x => funext (f x))];exact u

lemma link_mixed {j : ℕ} (hj : 0 < j) (hj' : j < p) (he : Intg p e) :
    Mixed p p s (fun x y => link (pt p j x) (pt p j y) 0 e)
      (fun x y => link (pt p j x) (pt p j y) 0 e) := by
  have hw := sWire hj hj'
  have hu := (pt_int p j).inv (pt_unit hj hj')
  refine ⟨Joint.left (Stable.same hw),Joint.right (Stable.same hw),?_⟩
  have h : Joint p p s (fun x y => tangent (pt p j x) (pt p j y))
      (fun x y => tangent (pt p j x) (pt p j y)) :=
    ⟨fun y => Stable.same (tangent_sm hu (sc (hu.ev y))),
      fun x => Stable.same (tangent_sm (sc (hu.ev x)) hu)⟩
  exact h.scale he

end
end Bala

namespace Bala
noncomputable section

def block (p r : ℕ) (e : ℚ) : FH := fun x y => pack (p^r) x y 0 e
def K (p r : ℕ) (e : ℚ) : FM := fun x y => (block p r e x y).k
def pre (p r j : ℕ) (e : ℚ) : FH := fun x y =>
    run (p^r) ((p:ℚ)*x) ((p:ℚ)*y) 0 e j
def mixedGap (p r : ℕ) (e : ℚ) : FM := fun x y =>
    ((((K p (r+1) e x y).sub (K p r e x y)).mid p).div ((p:ℚ)^4)).div (q p r)

variable {p r : ℕ} [Fact p.Prime] {e : ℚ}

lemma pre0 (p r : ℕ) (e : ℚ) (x y : ℤ) :
    pre p r 0 e x y = block p r e (pos p 0 x) (pos p 0 y) := by
  simp [pre,run,block,cast_pos,pt]
lemma preS (p r j : ℕ) (e : ℚ) (x y : ℤ) :
    pre p r (j+1) e x y =
      ((block p r e (pos p (j+1) x) (pos p (j+1) y)).phase (e^(j+1))).mul
        ((link (pt p (j+1) x) (pt p (j+1) y) 0 (e^(j+1))).mul (pre p r j e x y)) := by
  simp only [pre,run,block,cast_pos,pt]

lemma pre_end (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1) (r : ℕ) (x y : ℤ) :
    (pre p r (p-1) e x y).out p = block p (r+1) e x y := by
  have he' : e^(p^r) = e := by
    rcases he with rfl|rfl
    · exact one_pow _
    exact (sodd h7 r).neg_one_pow
  unfold pre block
  rw [pow_succ,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ he',mul_zero]

lemma phaseInt (he : e = 1 ∨ e = -1) : Intg p e := by
  rcases he with rfl|rfl
  · exact ione
  exact ione.neg

lemma pre_mixed (he : e = 1 ∨ e = -1)
    (u : Mixed p 1 (q p r) (block p r e) (block p (r-1) e))
    (j : ℕ) (hj : j < p) :
    Mixed p p (q p r) (pre p r j e) (pre p (r-1) j e) := by
  induction j with
  | zero => exact (u.shift 0).congr (fun x y => pre0 ..) (fun x y => pre0 ..)
  | succ j ih =>
    have h := (phaseInt (p:=p) he).pow (j+1)
    exact (((u.shift (j+1)).phase h).mul
      ((link_mixed (by omega) hj h).mul (ih (by omega)))).congr (fun x y => preS ..) (fun x y => preS ..)

lemma M.mid_out {u : ℚ} (hu : u ≠ 0) (A : M) : (A.out u).mid u = A := by
  apply M.extM <;> simp only [M.mid,M.out] <;> field_simp
lemma M.mid_sc (s u : ℚ) (A : M) : (A.sc s).mid u = (A.mid u).sc s := by
  apply M.extM <;> simp only [M.mid,M.sc] <;> ring
lemma M.mid_sub (s : ℚ) (A B : M) : (A.sub B).mid s = (A.mid s).sub (B.mid s) := by
  apply M.extM <;> simp only [M.mid,M.sub] <;> ring

lemma pre_diff (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1) (r : ℕ) (x y : ℤ) :
    mixedGap p r e x y =
      (((pre p r (p-1) e x y).k).sub
        (if r=0 then mz else (pre p (r-1) (p-1) e x y).k)).div (q p r) := by
  have heq (k : ℕ) :
      (K p (k+1) e x y).mid p = (pre p k (p-1) e x y).k.sc ((p:ℚ)^4) := by
    rw [K,←pre_end h7 he]
    simp only [H.out,M.mid_sc,M.mid_out (pn (p:=p))]
  rw [mixedGap,M.mid_sub,heq]
  cases r with
  | zero =>
    simp only [if_true,if_pos rfl,q0,K,pow_zero,block,pack_one,leaf]
    apply M.extM <;> simp only [M.div,M.sub,M.sc,mz,M.mid] <;> field_simp [pn (p:=p)] <;> ring
  | succ r =>
    rw [heq,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    apply M.extM <;> simp only [M.div,M.sub,M.sc] <;>
      field_simp [pn (p:=p),qnz (p:=p)] <;> ring

structure Duo (p : ℕ) (w : ℚ) (F : FM) : Prop where
  fst : ∀ y, MS p w (fun x => F x y)
  snd : ∀ x, MS p w (F x)

lemma gapK (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1)
    (u : Mixed p 1 (q p r) (block p r e) (block p (r-1) e)) :
    Duo p p (mixedGap p r e) := by
  have t := (pre_mixed he u (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).k
  constructor
  · intro y
    by_cases h : r=0
    · apply (t.fst y).l.congr
      intro x;rw [pre_diff h7 he,if_pos h,h,q0]
      apply M.extM <;> simp [M.sub,M.div,mz]
    apply (t.fst y).d.congr
    intro x;rw [pre_diff h7 he,if_neg h]
  intro x
  by_cases h : r=0
  · apply (t.snd x).l.congr
    intro y;rw [pre_diff h7 he,if_pos h,h,q0]
    apply M.extM <;> simp [M.sub,M.div,mz]
  apply (t.snd x).d.congr
  intro y;rw [pre_diff h7 he,if_neg h]

end
end Bala

namespace Bala
noncomputable section

def DK (p r : ℕ) (e : ℚ) : FM := fun x y =>
    ((K p (r+1) e x y).sub (K p r e x y)).div (q p (r+1))

variable {p r : ℕ} [Fact p.Prime] {e : ℚ}

lemma DK_side (h : Duo p p (mixedGap p r e)) (x y : ℤ) :
    Intg p (DK p r e x y).b ∧ Intg p (DK p r e x y).c ∧
    Intg p (DK p r e x y).d := by
  have t := h.fst y
  refine ⟨((t.b.ev x).mul ip).congr ?_,((t.c.ev x).mul ip).congr ?_,
    ((t.d.ev x).mul (ipow 3)).congr ?_⟩ <;>
      simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]

lemma DK_top (p r : ℕ) [Fact p.Prime] (e : ℚ) (x y : ℤ) :
    (DK p r e x y).a = (mixedGap p r e x y).a/p := by
  simp only [mixedGap,DK,M.mid,M.div,qsucc]
  field_simp [pn (p:=p),qnz (p:=p)]

lemma DK_duo (h : Duo p p (mixedGap p r e)) (u v : ℤ)
    (t : Intg p (DK p r e u v).a) :
    Duo p 1 (DK p r e) := by
  rw [DK_top] at t
  have a := (h.fst v).a.divide u t
  have b := (h.snd u).a.divide v t
  constructor
  · intro y
    have d := h.fst y
    refine ⟨(d.a.divide u (b.ev y)).congr (fun x => DK_top ..),
      (d.b.weak.mul (sc ip)).congr ?_,(d.c.weak.mul (sc ip)).congr ?_,
      (d.d.weak.mul (sc (ipow 3))).congr ?_⟩ <;> intro i <;>
      simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]
  intro x
  have d := h.snd x
  refine ⟨(d.a.divide v (a.ev x)).congr (fun y => DK_top ..),
    (d.b.weak.mul (sc ip)).congr ?_,(d.c.weak.mul (sc ip)).congr ?_,
    (d.d.weak.mul (sc (ipow 3))).congr ?_⟩ <;> intro i <;>
    simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]

lemma MS.next {A B : MF} {s : ℚ} (u : MS p 1 B)
    (h : MS p 1 (fun i => ((A i).sub (B i)).div s)) (hi : Intg p s) (hn : s ≠ 0) :
    Stable p 1 s A B := by
  refine ⟨(u.add (h.scale hi)).congr ?_,u,h⟩
  intro i;apply M.extM <;> simp only [M.div,M.add,M.sc,M.sub] <;> field_simp <;> ring

lemma mixed_next (h7 : 7 ≤ p) (e : ℚ)
    (u : Mixed p 1 (q p r) (block p r e) (block p (r-1) e))
    (h : Duo p 1 (DK p r e)) :
    Mixed p 1 (q p (r+1)) (block p (r+1) e) (block p r e) := by
  have v := stable_size h7 r
  constructor
  · exact (Joint.left v).congr (fun x y => pack_l ..) (fun x y => pack_l ..)
  · exact (Joint.right v).congr (fun x y => pack_r ..) (fun x y => pack_r ..)
  exact ⟨fun y => MS.next (u.k.fst y).l (h.fst y) (iq _) (qnz _),
    fun x => MS.next (u.k.snd x).l (h.snd x) (iq _) (qnz _)⟩

lemma mixed_zero (p : ℕ) [Fact p.Prime] (e : ℚ) :
    Mixed p 1 (q p 0) (block p 0 e) (block p (0-1) e) := by
  have t := Stable.same (s:=q p 0) (reg0 (p:=p)).sm
  constructor
  · exact (Joint.left t).congr (fun x y => pack_l ..) (fun x y => pack_l ..)
  · exact (Joint.right t).congr (fun x y => pack_r ..) (fun x y => pack_r ..)
  simp only [block,Nat.zero_sub,pow_zero,pack_one,leaf]
  exact ⟨fun _ => Stable.same msz,fun _ => Stable.same msz⟩

end
end Bala

namespace Bala
noncomputable section

/-! Exact second-order remainders for a finite deformation. -/
def rem (z : ℚ) (A : H) := ((A.z.sub A.l).sub (A.k.sc z)).div (z^2)

def steady (p : ℕ) (s : ℚ) (A B : M) : Prop :=
  Stable p 1 s (fun _ => A) (fun _ => B)

variable {p r : ℕ} [Fact p.Prime] {s z : ℚ} {A B C D : M}

lemma steady.add (h : steady p s A B) (k : steady p s C D) :
    steady p s (A.add C) (B.add D) := Stable.add h k
lemma steady.mul (h : steady p s A B) (k : steady p s C D) :
    steady p s (A.mul C) (B.mul D) := Stable.mul h k
lemma steady.scale (h : steady p s A B) (hz : Intg p z) :
    steady p s (A.sc z) (B.sc z) := Stable.scale h hz
lemma steady.congr (h : steady p s A B) (a : C = A) (b : D = B) :
    steady p s C D := by rw [a,b];exact h

structure Jet (p : ℕ) (s z : ℚ) (X Y : H) : Prop where
  l : steady p s X.l Y.l
  k : steady p s X.k Y.k
  a : X.r = X.l
  b : Y.r = Y.l
  t : steady p s (rem z X) (rem z Y)

variable {X Y U V : H}

lemma ofrem (hz : z ≠ 0) (X : H) :
    X.z = X.l.add ((X.k.sc z).add ((rem z X).sc (z^2))) := by
  apply M.extM <;> simp only [rem,M.sub,M.sc,M.add,M.div] <;> field_simp <;> ring

lemma Jet.val (h : Jet p s z X Y) (hz : z ≠ 0) (hi : Intg p z) :
    steady p s X.z Y.z := by
  rw [ofrem hz X,ofrem hz Y];exact h.l.add ((h.k.scale hi).add (h.t.scale (hi.pow 2)))

set_option maxHeartbeats 1000000 in
lemma rem_mul (hz : z ≠ 0) (X Y : H) (h : Y.r = Y.l) :
    rem z (X.mul Y) = ((rem z X).mul Y.z).add
      ((X.l.mul (rem z Y)).add (X.k.mul (Y.k.add ((rem z Y).sc z)))) := by
  apply M.extM <;> simp only [rem,H.mul,M.sub,M.add,M.sc,M.div,M.mul,h] <;> field_simp <;> ring

lemma Jet.mul (hz : z ≠ 0) (hi : Intg p z)
    (h : Jet p s z X Y) (k : Jet p s z U V) :
    Jet p s z (X.mul U) (Y.mul V) := by
  constructor
  · exact h.l.mul k.l
  · simp only [H.mul,k.a,k.b]
    exact (h.l.mul k.k).add (h.k.mul k.l)
  · simp only [H.mul,h.a,k.a]
  · simp only [H.mul,h.b,k.b]
  rw [rem_mul hz X U k.a,rem_mul hz Y V k.b]
  exact (h.t.mul (k.val hz hi)).add
    ((h.l.mul k.t).add (h.k.mul (k.k.add (k.t.scale hi))))

lemma wire_rem {m z : ℚ} (hm : m ≠ 0) (hz : z ≠ 0) (he : m^4-z ≠ 0) :
    rem z (link m m z 1) = (tangent m m).sc (m^4-z)⁻¹ := by
  apply M.extM <;> simp only [rem,link,wire,tangent,deform,M.sub,M.sc,M.div] <;>
    field_simp <;> ring

lemma wireJet {m z : ℚ} (im : Intg p m) (hm : m ≠ 0) (iu : Intg p m⁻¹)
    (hz : z ≠ 0) (iz : Intg p (z/p)) :
    Jet p s z (link m m z 1) (link m m z 1) := by
  have inv := inv_perturb (a:=m^4) (b:=m^4-z)
    (by simpa using iu.pow 4) (pow_ne_zero _ hm) (by simpa using iz)
  have st : steady p s (tangent m m) (tangent m m) :=
    Stable.same (tangent_sm (sc iu) (sc iu))
  refine ⟨Stable.same (wire_sm (sc im) (sc iu)),st.scale ione,rfl,rfl,?_⟩
  rw [wire_rem hm hz inv.2]
  exact st.scale inv.1

lemma chain_k (x y z a e : ℚ) (n : ℕ) :
    (chain x y z e n).k = (chain x y a e n).k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chain,leaf,H.mul,link,ih]
    rw [chain_r x y z e x a e,chain_r x y a e x a e]

lemma pack_k (N : ℕ) (x y z a e : ℚ) :
    (pack N x y z e).k = (pack N x y a e).k := by
  simp only [pack,H.out]
  rw [chain_k _ _ _ ((N:ℚ)^4*a)]

lemma pack_diag (N : ℕ) (x z e : ℚ) :
    (pack N x x z e).r = (pack N x x z e).l := by
  simp only [pack,H.out]
  exact congrArg (M.out N) (chain_r ..)

lemma rem_scale {s : ℚ} (hs : s ≠ 0) (z : ℚ) (A : H) :
    rem z (A.out s) = ((rem (s^4*z) A).out s).sc (s^8) := by
  by_cases hz : z = 0
  · subst z; apply M.extM <;> simp [rem,H.out,M.sc,M.div,M.out,M.sub]
  apply M.extM <;> simp only [rem,H.out,M.sc,M.div,M.out,M.sub] <;> field_simp <;> ring

end
end Bala

namespace Bala
noncomputable section

def full (p r : ℕ) (x : ℤ) (z : ℚ) : H := pack (p^r) x x z 1
def stage (p r j : ℕ) (x : ℤ) (z : ℚ) : H :=
  run (p^r) ((p:ℚ)*x) ((p:ℚ)*x) z 1 j
def Jets (p r : ℕ) : Prop := ∀ x : ℤ, ∀ z : ℚ, z ≠ 0 → Intg p z →
  Jet p (q p r) z (full p r x z) (full p (r-1) x z)

variable {p r : ℕ} [Fact p.Prime] {s z : ℚ} {A B : M}

lemma stage0 (p r : ℕ) (x : ℤ) (z : ℚ) :
    stage p r 0 x z = full p r (pos p 0 x) z := by
  simp [stage,run,full,cast_pos,pt]
lemma stageS (p r j : ℕ) (x : ℤ) (z : ℚ) :
    stage p r (j+1) x z =
      (full p r (pos p (j+1) x) z).mul
        ((link (pt p (j+1) x) (pt p (j+1) x) z 1).mul (stage p r j x z)) := by
  simp only [stage,run,full,one_pow,H.phase_one,cast_pos,pt]
lemma stage_end (p r : ℕ) [Fact p.Prime] (x : ℤ) (z : ℚ) :
    (stage p r (p-1) x ((p:ℚ)^4*z)).out p = full p (r+1) x z := by
  rw [full,pow_succ p r,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ (one_pow _)];rfl

lemma stage_jet (h : Jets p r) (x : ℤ) (hz : z ≠ 0) (iz : Intg p z)
    (j : ℕ) (hj : j < p) :
    Jet p (q p r) ((p:ℚ)^4*z) (stage p r j x ((p:ℚ)^4*z))
        (stage p (r-1) j x ((p:ℚ)^4*z)) := by
  have hn := mul_ne_zero (pow_ne_zero 4 (pn (p:=p))) hz
  have ii := (ipow 4).mul iz
  induction j with
  | zero => rw [stage0,stage0];exact h _ _ hn ii
  | succ j ih =>
    rw [stageS,stageS]
    obtain ⟨hu,hu'⟩ := pt_unit (by omega) hj x
    have hh : Intg p ((p:ℚ)^4*z/p) := ((ipow 3).mul iz).congr
      (by field_simp [pn (p:=p)])
    exact Jet.mul hn ii (h _ _ hn ii)
      (Jet.mul hn ii (wireJet ((pt_int p _).ev x) hu' hu hn hh) (ih (by omega)))

def blow (p : ℕ) (A : M) : M := (A.out p).sc ((p:ℚ)^8)
lemma blow_int (h : MS p 1 (fun _ => A)) : MS p 1 (fun _ => blow p A) := by
  refine ⟨(Sm.cmul (ipow 6) h.a).congr ?_,Sm.cmul (ipow 8) h.b,Sm.cmul (ipow 8) h.c,
    Sm.cmul (ipow 8) (Sm.cmul (ipow 2) h.d)⟩
  intro i;simp only [blow,M.out,M.sc];field_simp [pn (p:=p)]

lemma blow_steady (h : steady p (q p r) A B) :
    steady p (q p (r+1)) (blow p A) (blow p B) := by
  unfold steady at h ⊢
  refine ⟨blow_int h.l,blow_int h.r,?_⟩
  refine ⟨(Sm.cmul (ipow 3) h.d.a).congr ?_,(Sm.cmul (ipow 5) h.d.b).congr ?_,
    (Sm.cmul (ipow 5) h.d.c).congr ?_,(Sm.cmul (ipow 7) h.d.d).congr ?_⟩ <;>
      intro i <;> simp only [blow,M.sc,M.out,M.div,M.sub,qsucc] <;>
      field_simp [pn (p:=p),qnz (p:=p)]

lemma full_rem (p r : ℕ) [Fact p.Prime] (x : ℤ) (z : ℚ) :
    rem z (full p (r+1) x z) =
      blow p (rem ((p:ℚ)^4*z) (stage p r (p-1) x ((p:ℚ)^4*z))) := by
  rw [←stage_end,rem_scale (pn (p:=p))];rfl

lemma rem0 (p : ℕ) (x : ℤ) (z : ℚ) : rem z (full p 0 x z) = mz := by
  apply M.extM <;> simp [rem,full,pack_one,leaf,M.div,M.sub,M.sc,mz]

lemma next_rem (h : Jets p r) (x : ℤ) (hz : z ≠ 0) (iz : Intg p z) :
    steady p (q p (r+1)) (rem z (full p (r+1) x z)) (rem z (full p r x z)) := by
  have t := (stage_jet h x hz iz (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).t
  rw [full_rem]
  cases r with
  | zero =>
    rw [rem0]
    unfold steady at t
    have u := Stable.zero t.l
    change steady p (q p 0) _ mz at u
    apply (blow_steady u).congr rfl
    apply M.extM <;> simp [blow,M.sc,M.out,mz]
  | succ r =>
    rw [full_rem]
    exact blow_steady t

lemma jets0 : Jets p 0 := by
  intro x z hz iz
  simp only [Nat.zero_sub]
  have hw : steady p (q p 0) mz mz := Stable.same msz
  refine ⟨?_,?_,pack_diag ..,pack_diag ..,?_⟩
  · rw [full,pack_l]
    exact Stable.same (reg0.sm.const x 1)
  · simp only [full,pow_zero,pack_one,leaf];exact hw
  rw [rem0];exact hw

lemma next_jets (h7 : 7 ≤ p) (h : Jets p r)
    (u : Mixed p 1 (q p (r+1)) (block p (r+1) 1) (block p r 1)) :
    Jets p (r+1) := by
  intro x z hz iz
  rw [Nat.add_sub_cancel]
  refine ⟨?_,?_,pack_diag ..,pack_diag ..,next_rem h x hz iz⟩
  · simp only [full,pack_l]
    exact (stable_size h7 r).const x 1
  simp only [full]
  rw [pack_k _ _ _ _ 0,pack_k (p^r) _ _ _ 0]
  exact (u.k.fst x).const x 1

end
end Bala

namespace Bala
noncomputable section

open A362728.HeightTwo.Terminating

def wt (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => wt N i / (((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2))
lemma wt_rec (N i : ℕ) :
    wt N (i+1)*((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2) = wt N i := by
  rw [wt];field_simp

def mark (z : ℚ) (G : ℕ → ℚ) (i : ℕ) : V :=
  ⟨(i:ℚ)^2*G i-z*((G i+2*G (i-1))/(i:ℚ)^2),G (i-1)⟩

lemma mark_act {N i : ℕ} (hi : 0 < i) (hl : i < N) (G : ℕ → ℚ) :
    (deform i ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G i) =
      ⟨G i,(i:ℚ)^2*G (i-1)+(N:ℚ)^4*(2*G i+4*G (i-1))/(i:ℚ)^2⟩ := by
  have hn : (i:ℚ)^4 - (N:ℚ)^4 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast Nat.pow_lt_pow_left hl (by decide : 4 ≠ 0)))
  apply V.extV <;> simp only [deform,mark,M.act] <;> field_simp <;> ring

lemma mark_step {N i : ℕ} (hi : 0 < i) (hl : i+1 < N) (G : ℕ → ℚ)
    (h : adjoint ((N:ℚ)^4) G (fun j => ((j:ℚ)^2)⁻¹) i) :
    (node i).act ((deform i ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G i)) =
      mark ((N:ℚ)^4) G (i+1) := by
  rw [mark_act hi (by omega)]
  apply V.extV <;> simp only [node,mark,M.act,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  simp only [adjoint,Nat.cast_add,Nat.cast_one] at h
  field_simp at h ⊢
  linear_combination -h
  ring

lemma mark_initial {N : ℕ} (G : ℕ → ℚ) (h0 : G 0 = 1)
    (h1 : G 1 = (3-2*(N:ℚ)^2)*wt N 1) :
    (node 0).act ⟨1,(N:ℚ)^2*(-5)⟩ = mark ((N:ℚ)^4) G 1 := by
  apply V.extV <;> norm_num [M.act,node,mark,h0,h1,wt]
  field_simp;ring

lemma mark_final {N : ℕ} (hn : 3 ≤ N) (G : ℕ → ℚ) (h1 : G (N-1) = 1)
    (h2 : G (N-2) = -(3-5*(N:ℚ)+3*(N:ℚ)^2)*wt N 1) :
    (node (N-1:ℕ)).act ((deform (N-1:ℕ) ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G (N-1))) =
      ⟨(N:ℚ)^2*(-2),1⟩ := by
  rw [mark_act (by omega) (by omega),h1,show N-1-1=N-2 by omega,h2]
  have h : (N:ℚ)-1 ≠ 0 := by
    have : 1 < (N:ℚ) := by exact_mod_cast (show 1<N by omega)
    linarith
  apply V.extV <;> norm_num [node,M.act,wt,Nat.cast_sub (by omega : 1 ≤ N)]
  field_simp;ring

lemma mark_chain {N : ℕ} (hn : 3 ≤ N) (ho : Odd N) :
    (chain 0 0 ((N:ℚ)^4) 1 (N-1)).z.act ⟨1,(N:ℚ)^2*(-5)⟩ =
      ⟨(N:ℚ)^2*(-2),1⟩ := by
  let G := mirror N (wt N)
  have hu : ∀ i, i < N-1 → wt N (i+1)*((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2) = wt N i :=
    fun i _ => wt_rec _ _
  have h1 : wt N 1*(1+(N:ℚ)^2) = 1 := by simpa [wt] using wt_rec N 0
  obtain ⟨e0,e1,e2,e3⟩ := mirror_endpoints N hn ho (wt N) rfl h1
  have hd : ∀ j : ℕ, 0 < j → j < N → (j:ℚ)^2*((j:ℚ)^2)⁻¹=1 := by
    intro j hj _;field_simp
  have hi (n : ℕ) (hl : n+1 < N) :
      (chain 0 0 ((N:ℚ)^4) 1 n).z.act ⟨1,(N:ℚ)^2*(-5)⟩ = mark ((N:ℚ)^4) G (n+1) := by
    induction n with
    | zero => exact mark_initial G e0 e1
    | succ n ih =>
      rw [chain]
      simp only [H.mul,M.mul_act,leaf,link,zero_add,ih (by omega)]
      exact mark_step (by omega) hl G
        (mirror_adjoint N _ _ hu hd _ (by omega) hl)
  rw [show N-1=N-2+1 by omega,chain]
  simp only [H.mul,M.mul_act,leaf,link,zero_add,hi (N-2) (by omega),
    show N-2+1=N-1 by omega]
  exact mark_final hn G e3 e2

lemma mirror_value {N : ℕ} (hn : 0 < N) (ho : Odd N) :
    (pack N 0 0 1 1).z.act ⟨1,-5⟩ = ⟨-2,1⟩ := by
  by_cases h : 3 ≤ N
  · simp only [pack,H.out,mul_zero,mul_one]
    apply M.act_out hn
    exact mark_chain h ho
  obtain ⟨k,hk⟩ := ho
  have : N = 1 := by omega
  rw [this,pack_one]
  apply V.extV <;> norm_num [leaf,node,M.act]

end
end Bala

namespace Bala
noncomputable section

variable {p r : ℕ} [Fact p.Prime]

def R (p r : ℕ) := rem 1 (full p r 0 1)

lemma mirror_row (h7 : 7 ≤ p) (r : ℕ) :
    (size p r 0).a + (K p r 1 0 0).a + (R p r).a -
      5*((size p r 0).b + (K p r 1 0 0).b + (R p r).b) = -2 := by
  have hh : (full p r 0 1).z.act ⟨1,-5⟩ = ⟨-2,1⟩ := by
    simpa [full] using mirror_value (spos (p:=p) r) (sodd h7 r)
  have hl : (full p r 0 1).l = size p r 0 := pack_l ..
  have hk : (full p r 0 1).k = K p r 1 0 0 := pack_k ..
  rw [ofrem (one_ne_zero : (1:ℚ) ≠ 0) (full p r 0 1),hl,hk] at hh
  have h := congrArg V.x hh
  simp only [M.act,M.sc,M.add] at h
  unfold R
  linear_combination h

lemma pos_top (h7 : 7 ≤ p) (h : Jets p r)
    (u : Mixed p 1 (q p r) (block p r 1) (block p (r-1) 1)) :
    Intg p (DK p r 1 0 0).a := by
  have t := (analytic h7 r).2
  have d := (DK_side (gapK h7 (Or.inl rfl) u) 0 0).1
  have m : steady p (q p (r+1)) (R p (r+1)) (R p r) := next_rem h 0 one_ne_zero ione
  unfold steady at m
  have tt := (((t.b.ev 0).add d).add (m.d.b.ev 0)).ns 5
  apply ((tt.sub (t.a.ev 0)).sub (m.d.a.ev 0)).congr
  simp only [DK,diff,M.div,M.sub,Nat.cast_ofNat]
  field_simp [qnz (p:=p)]
  linear_combination mirror_row h7 (r+1) - mirror_row h7 r

theorem positive (h7 : 7 ≤ p) (r : ℕ) :
    Mixed p 1 (q p r) (block p r 1) (block p (r-1) 1) ∧ Jets p r := by
  induction r with
  | zero => exact ⟨mixed_zero p _,jets0⟩
  | succ r ih =>
    have d := DK_duo (gapK h7 (Or.inl rfl) ih.1) 0 0 (pos_top h7 ih.2 ih.1)
    have t := mixed_next h7 1 ih.1 d
    exact ⟨t,next_jets h7 ih.2 t⟩

end
end Bala

namespace Bala
noncomputable section

/-! Running the second copy of the Apéry recurrence backwards. -/
def ur (j n : ℕ) : V :=
  ⟨(-1:ℚ)^j*B (n-1),-(-1:ℚ)^j*(n:ℚ)^2*B n⟩
def zr (j n : ℕ) : V :=
  ⟨(-1:ℚ)^j*(n:ℚ)^2*B (n-1),-(-1:ℚ)^j*B n⟩

lemma wire_zr (j n : ℕ) (hn : 0 < n) :
    (wire (-(n:ℚ))).act (zr j n) = ur j n := by
  apply V.extV <;> simp only [wire,M.act,zr,ur] <;> field_simp <;> ring

lemma node_ur (j n : ℕ) (hn : 0 < n) :
    (node (-(n:ℚ))).act (ur j n) = zr (j+1) (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply V.extV <;> simp only [node,M.act,ur,zr,Nat.succ_sub_one,Nat.cast_succ,pow_succ _ j]
  · linear_combination -((-1:ℚ)^j) * Brecur m
  ring

lemma neg_at (t n : ℕ) (h : n ≤ t) :
    -(t:ℚ)+n = -((t-n:ℕ):ℚ) := by rw [Nat.cast_sub h];ring

lemma chain_ur (t : ℕ) (x z e : ℚ) (n : ℕ) (hn : n < t) :
    (chain x (-(t:ℚ)) z e n).r.act (ur 0 t) = zr (n+1) (t-(n+1)) := by
  induction n with
  | zero => exact node_ur _ _ hn
  | succ n ih =>
    simp only [chain,H.mul,M.mul_act,leaf,link,ih (by omega),neg_at _ _ hn.le]
    rw [wire_zr _ _ (by omega),node_ur _ _ (by omega)]
    simp only [Nat.sub_sub,Nat.succ_eq_add_one]

lemma area_add (a b c : V) :
    a.area ⟨b.x+c.x,b.y+c.y⟩ = a.area b + a.area c := by simp only [V.area];ring
lemma M.area_add (A B : M) (u v : V) :
    u.area ((A.add B).act v) = u.area (A.act v) + u.area (B.act v) := by
  simp only [V.area,M.act,M.add];ring
lemma M.area_scale (A : M) (u v : V) (t : ℚ) :
    u.area ((A.sc t).act v) = t*u.area (A.act v) := by
  simp only [V.area,M.act,M.sc];ring

def pair (A : H) (u v : V) := (A.l.act u).area (A.k.act v)

lemma add_link (x y e : ℚ) (hx : x ≠ 0) (A : H) (u v : V) :
    pair ((leaf x y).mul ((link x y 0 e).mul A)) u v =
      -(pair A u v + e*((wire x).act (A.l.act u)).area
        ((tangent x y).act (A.r.act v))) := by
  have zero (T : M) : mz.mul T = mz := by apply M.extM <;> simp [M.mul,mz]
  have add_zero (T : M) : T.add mz = T := by apply M.extM <;> simp [M.add,mz]
  simp only [pair,H.mul,leaf,link,zero,add_zero,M.mul_act,M.area,node_det]
  rw [M.area_add,M.mul_act,M.area,wire_det hx,M.mul_act,M.area_scale]
  ring

lemma local_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    ((wire m).act (Z m)).area ((tangent m (-(n:ℚ))).act (zr j n)) =
      (-1:ℚ)^j * (25*(C m / m)*(C n / n)) := by
  rw [wire_Z _ hm,
      show C m = (2*B m-B (m-1))/5 from by linarith [fiveC hm],
      show C n = (2*B n-B (n-1))/5 from by linarith [fiveC hn]]
  simp only [tangent,M.act,zr,U,V.area]
  field_simp;ring

open Finset
def summand (m t : ℕ) (e : ℚ) (j : ℕ) : ℚ :=
  e^j * (C (m+j) / ((m+j:ℕ):ℚ)) * (C (t-j) / ((t-j:ℕ):ℚ))
def trace (m t : ℕ) (e : ℚ) (j : ℕ) : ℚ :=
  pair (chain m (-(t:ℚ)) 0 e j) (U m) (ur 0 t)

lemma trace_step (m t : ℕ) (e : ℚ) (i : ℕ) (hi : i+1 < t) :
    trace m t e (i+1) =
      -(trace m t e i + (-1:ℚ)^(i+1)*25*summand m t e (i+1)) := by
  unfold trace
  rw [chain,add_link _ _ _ (by positivity),chain_U,chain_ur _ _ _ _ _ (by omega)]
  rw [neg_at _ _ hi.le,← Nat.cast_add,local_pair (by omega) (by omega)]
  unfold summand;ring

lemma trace_sum (m t : ℕ) (e : ℚ) (i : ℕ) (hi : i < t) :
    trace m t e i = -(-1:ℚ)^i*25*∑ j ∈ range i, summand m t e (j+1) := by
  induction i with
  | zero => simp [trace,pair,chain,leaf,mz,M.act,V.area]
  | succ i ih =>
    rw [trace_step _ _ _ _ hi,ih (by omega),sum_range_succ,pow_succ]
    ring

end
end Bala

namespace Bala
noncomputable section

open Finset
def revIn (N b : ℕ) : V :=
  ⟨B ((b+1)*N-1),-((b:ℚ)+1)^2*B ((b+1)*N)⟩
def negIdx (b : ℕ) : ℤ := -((b:ℤ)+1)
def corr (N a b : ℕ) (e : ℚ) : ℚ :=
  (vout N a).area (((pack N a (negIdx b) 0 e).k).act (revIn N b))
def quad (N a b : ℕ) (e : ℚ) : ℚ :=
  (N:ℚ)^2 * ∑ j ∈ range (N-1), summand (a*N) ((b+1)*N) e (j+1)

lemma pair_out {t : ℚ} (ht : t ≠ 0) (A : H) (u v : V) :
    pair (A.out t) u v =
      t^2 * pair A ⟨u.x,t^2*u.y⟩ ⟨v.x,t^2*v.y⟩ := by
  simp only [pair,H.out,M.sc,M.out,M.act,V.area]
  field_simp

lemma corr_pair {N : ℕ} (hN : 0 < N) (a b : ℕ) (e : ℚ) :
    corr N a b e = pair (pack N a (negIdx b) 0 e) (vin N a) (revIn N b) := by
  unfold corr pair
  have hh : (pack N a (negIdx b) 0 e).l = trans N a := by
    simpa only [Int.cast_natCast] using pack_l N (a:ℤ) (negIdx b) 0 e
  rw [hh,trans_vin hN]

lemma corr_trace {N : ℕ} (hN : 0 < N) (a b : ℕ) (e : ℚ) :
    corr N a b e = (N:ℚ)^2 * trace (a*N) ((b+1)*N) e (N-1) := by
  rw [corr_pair hN,pack,pair_out (by positivity)]
  have hu : (⟨(vin N a).x,(N:ℚ)^2*(vin N a).y⟩ : V) = U (a*N) := by
    apply V.extV <;> simp only [U,vin,Nat.cast_mul] <;> ring
  have hv : (⟨(revIn N b).x,(N:ℚ)^2*(revIn N b).y⟩ : V) = ur 0 ((b+1)*N) := by
    apply V.extV <;> simp only [ur,revIn,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_zero] <;> ring
  rw [hu,hv,trace,mul_zero,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show (N:ℚ)*(negIdx b) = -(((b:ℚ)+1)*N) by simp [negIdx];ring,mul_comm (N:ℚ) a]

lemma corr_quad {N : ℕ} (hN : 0 < N) (ho : Odd N) (a b : ℕ) (e : ℚ) :
    corr N a b e = -25 * quad N a b e := by
  have hn : N-1 < (b+1)*N := by rw [Nat.succ_mul];omega
  have hev : Even (N-1) := by obtain ⟨n,h⟩ := ho; exact ⟨n,by omega⟩
  rw [corr_trace hN,trace_sum _ _ _ _ hn,hev.neg_one_pow,quad]
  ring

end
end Bala

namespace Bala
noncomputable section

structure Twin (p : ℕ) (s a b : ℚ) : Prop where
  l : Intg p a
  r : Intg p b
  d : Intg p ((a-b)/s)

variable {p r : ℕ} [Fact p.Prime] {s a b c d e : ℚ}

lemma Twin.congr (h : Twin p s a b) (ha : c = a) (hb : d = b) : Twin p s c d := by
  rw [ha,hb];exact h
lemma Twin.same (h : Intg p a) : Twin p s a a := ⟨h,h,by rw [sub_self,zero_div];exact izero⟩
lemma Twin.add (h : Twin p s a b) (g : Twin p s c d) : Twin p s (a+c) (b+d) :=
  ⟨h.l.add g.l,h.r.add g.r,(h.d.add g.d).congr (by ring)⟩
lemma Twin.sub (h : Twin p s a b) (g : Twin p s c d) : Twin p s (a-c) (b-d) :=
  ⟨h.l.sub g.l,h.r.sub g.r,(h.d.sub g.d).congr (by ring)⟩
lemma Twin.neg (h : Twin p s a b) : Twin p s (-a) (-b) :=
  ⟨h.l.neg,h.r.neg,h.d.neg.congr (by ring)⟩
lemma Twin.mul (h : Twin p s a b) (g : Twin p s c d) : Twin p s (a*c) (b*d) :=
  ⟨h.l.mul g.l,h.r.mul g.r,((h.l.mul g.d).add (h.d.mul g.r)).congr (by ring)⟩
lemma Twin.inv (h : Twin p s a b)
    (u : Intg p a⁻¹ ∧ a ≠ 0) (v : Intg p b⁻¹ ∧ b ≠ 0) :
    Twin p s a⁻¹ b⁻¹ := by
  refine ⟨u.1,v.1,((h.d.neg.mul u.1).mul v.1).congr ?_⟩
  field_simp [u.2,v.2];ring
lemma Twin.step {r : ℕ} (u : Intg p b) (v : Intg p ((a-b)/q p r)) :
    Twin p (q p r) a b := by
  refine ⟨(u.add (v.mul (iq r))).congr ?_,u,v⟩
  field_simp [qnz (p:=p)];ring

lemma twinB (h7 : 7 ≤ p) (r m : ℕ) :
    Twin p (q p (r+1)) (B (m*p^(r+1))) (B (m*p^r)) ∧
    Twin p (q p (r+1)) (B (m*p^(r+1)-1)) (B (m*p^r-1)) := by
  obtain ⟨u,v⟩ := seedB h7 m r
  exact ⟨⟨iB _,iB _,u⟩,⟨iB _,iB _,v⟩⟩

lemma twinXY (h7 : 7 ≤ p) (r a : ℕ) :
    Twin p (q p (r+1)) (vout (p^(r+1)) a).x (vout (p^r) a).x ∧
    Twin p (q p (r+1)) (vout (p^(r+1)) a).y (vout (p^r) a).y := by
  obtain ⟨h,k⟩ := twinB h7 r (a+1)
  exact ⟨(Twin.same (((inat _).add ione).pow 2)).mul h,k⟩

lemma twinXY' (h7 : 7 ≤ p) (r b : ℕ) :
    Twin p (q p (r+1)) (revIn (p^(r+1)) b).x (revIn (p^r) b).x ∧
    Twin p (q p (r+1)) (revIn (p^(r+1)) b).y (revIn (p^r) b).y := by
  obtain ⟨h,k⟩ := twinB h7 r (b+1)
  exact ⟨k,(Twin.same (((inat _).add ione).pow 2).neg).mul h⟩

lemma K_corr (p r a b : ℕ) (e : ℚ) :
    corr (p^r) a b e =
    (vout (p^r) a).x * ((K p r e a (negIdx b)).c * (revIn (p^r) b).x +
       (K p r e a (negIdx b)).d * (revIn (p^r) b).y) -
    (vout (p^r) a).y * ((K p r e a (negIdx b)).a * (revIn (p^r) b).x +
       (K p r e a (negIdx b)).b * (revIn (p^r) b).y) := by
  simp only [corr,K,block,M.act,V.area,Int.cast_natCast]

lemma corr_d (h7 : 7 ≤ p) (r a b : ℕ) (he : e = 1) :
    Intg p ((corr (p^(r+1)) a b e - corr (p^r) a b e)/q p (r+1)) := by
  have t : Stable p 1 (q p (r+1)) (fun i => K p (r+1) e i (negIdx b))
      (fun i => K p r e i (negIdx b)) := by
    subst e; exact (positive h7 (r+1)).1.k.fst _
  obtain ⟨x,y⟩ := twinXY h7 r a
  obtain ⟨u,v⟩ := twinXY' h7 r b
  have ta := Twin.step (t.r.a.ev a) (t.d.a.ev a)
  have tb := Twin.step (t.r.b.ev a) (t.d.b.ev a)
  have tc := Twin.step (t.r.c.ev a) (t.d.c.ev a)
  have td := Twin.step (t.r.d.ev a) (t.d.d.ev a)
  rw [K_corr,K_corr]
  exact ((x.mul ((tc.mul u).add (td.mul v))).sub (y.mul ((ta.mul u).add (tb.mul v)))).d

lemma quad_d (h7 : 7 ≤ p) (r a b : ℕ) (he : e = 1) :
    Intg p ((quad (p^(r+1)) a b e - quad (p^r) a b e)/q p (r+1)) := by
  have h := corr_d h7 r a b he
  rw [corr_quad (spos _) (sodd h7 _),corr_quad (spos _) (sodd h7 _)] at h
  apply (h.mul ((small h7 (k:=5) (by decide) (by decide)).pow 2).neg).congr
  push_cast;ring

end
end Bala

namespace Bala
noncomputable section

open Finset

def logterm (i : ℕ) : ℚ := C i / i
def coeff (N i : ℕ) : ℚ := N*logterm i - if N ∣ i then logterm (i/N) else 0
def cut (N a b : ℕ) : ℚ :=
  ∑ j ∈ range (N-1), coeff N (a*N+(j+1)) * coeff N ((b+1)*N-(j+1))

lemma coeff_eq {N : ℕ} (hN : 0 < N) (a : ℕ) :
    coeff N (a*N) = (C (a*N)-C a)/a := by
  rw [coeff,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ hN,logterm,logterm,Nat.cast_mul]
  have hn : (N:ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div]
  field_simp [hn] <;> ring

lemma coeff_inside {N i : ℕ} (h : ¬ N ∣ i) :
    coeff N i = N*(C i/i) := by
  rw [coeff,if_neg h,sub_zero,logterm]

lemma cut_eq (N a b : ℕ) : cut N a b = quad N a b 1 := by
  rw [cut,quad,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  let i := j+1
  have hi : 0 < i := Nat.succ_pos _
  have hl : i < N := by unfold i;omega
  have hh : i ≤ (b+1)*N := by rw [Nat.succ_mul];omega
  have hx : ¬ N ∣ a*N+i := fun h =>
    Nat.not_dvd_of_pos_of_lt hi hl ((Nat.dvd_add_right (dvd_mul_left N a)).mp h)
  have hy : ¬ N ∣ (b+1)*N-i := by
    intro h
    have d := Nat.dvd_sub (dvd_mul_left N (b+1)) h
    rw [Nat.sub_sub_self hh] at d
    exact Nat.not_dvd_of_pos_of_lt hi hl d
  rw [coeff_inside hx,coeff_inside hy,summand,one_pow]
  unfold i;ring

variable {p r : ℕ} [Fact p.Prime]
lemma cut_diff (h7 : 7 ≤ p) (r a b : ℕ) :
    Intg p ((cut (p^(r+1)) a b - cut (p^r) a b)/q p (r+1)) := by
  rw [cut_eq,cut_eq]
  exact quad_d h7 r a b rfl

lemma div_seed (h7 : 7 ≤ p) (a r : ℕ) :
    Intg p (((C (a*p^(r+1))-C (a*p^r))/a)/q p (r+1)) := by
  induction a using Nat.strong_induction_on generalizing r with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha];exact izero
    have hap := Nat.pos_of_ne_zero ha
    by_cases hd : p ∣ a
    · obtain ⟨b,hb⟩ := hd
      have hlt : b < a := by
        rw [hb] at hap ⊢
        have hb0 : b ≠ 0 := by intro hb0; simp [hb0] at hap
        have hb1 := Nat.pos_of_ne_zero hb0
        nlinarith
      apply ((ih b hlt (r+1)).mul (ipow 2)).congr
      rw [hb,mul_comm p b,mul_assoc b p,mul_assoc b p,←pow_succ',←pow_succ',qsucc (r+1)]
      push_cast;field_simp [pn (p:=p),qnz (p:=p)]
    obtain ⟨b,c,hb,_⟩ := seedCD h7 a r hap
    have hi : Intg p (a:ℚ)⁻¹ := by
      simpa using invz (p:=p) (n:=a) (by exact_mod_cast hd)
    apply ((iz b).mul hi).congr
    rw [hb];field_simp [qnz (p:=p)]

lemma endpoint_diff (h7 : 7 ≤ p) (r a : ℕ) :
    Intg p ((coeff (p^(r+1)) (a*p^(r+1)) - coeff (p^r) (a*p^r))/q p (r+1)) := by
  rw [coeff_eq (spos _),coeff_eq (spos _)]
  apply (div_seed h7 a r).congr;ring

lemma endpoint_int (h7 : 7 ≤ p) (r a : ℕ) : Intg p (coeff (p^r) (a*p^r)) := by
  induction r with
  | zero => simp [coeff];exact izero
  | succ r ih => exact (Twin.step ih (endpoint_diff h7 r a)).l

lemma endpoint (h7 : 7 ≤ p) (r a : ℕ) :
    Twin p (q p (r+1)) (coeff (p^(r+1)) (a*p^(r+1))) (coeff (p^r) (a*p^r)) :=
  Twin.step (endpoint_int h7 r a) (endpoint_diff h7 r a)

end
end Bala

namespace Bala
noncomputable section

open Finset

lemma sum_blocks (f : ℕ → ℚ) (j N : ℕ) :
    (∑ i ∈ range (j*N), f i) = ∑ a ∈ range j, ∑ i ∈ range N, f (a*N+i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ j]

def part (N j a : ℕ) := coeff N (a*N)*coeff N ((j-a)*N) + cut N a (j-a-1)

lemma coeff_sq (j : ℕ) {N : ℕ} (hN : 0 < N) :
    PowerSeries.coeff (N*j) ((PowerSeries.mk (coeff N))^2) =
      ∑ a ∈ range j, part N j a := by
  rw [sq,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have h0 : coeff N 0 = 0 := by simp [coeff,logterm]
  rw [sum_range_succ,Nat.sub_self,h0,mul_zero,add_zero,Nat.mul_comm N j,sum_blocks]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  rw [show (∑ i ∈ range N, coeff N (a*N+i) * coeff N (j*N-(a*N+i))) =
    (∑ i ∈ range ((N-1)+1), coeff N (a*N+i) * coeff N (j*N-(a*N+i))) by
      rw [Nat.sub_add_cancel hN]]
  rw [sum_range_succ',part,add_comm]
  simp only [Nat.add_zero,Nat.sub_mul]
  congr 1
  unfold cut
  apply sum_congr rfl
  intro i _
  rw [Nat.sub_add_eq,show j-a-1+1=j-a by omega,Nat.sub_mul]

variable {p : ℕ} [Fact p.Prime]

lemma part_diff (h7 : 7 ≤ p) (r j a : ℕ) :
    Intg p ((part (p^(r+1)) j a - part (p^r) j a)/q p (r+1)) := by
  apply (((endpoint h7 r a).mul (endpoint h7 r (j-a))).d.add
    (cut_diff h7 r a (j-a-1))).congr
  unfold part;ring

lemma intSum (f : ℕ → ℚ) (j : ℕ) (h : ∀ a, Intg p (f a)) :
    Intg p (∑ a ∈ range j, f a) := by
  induction j with
  | zero => simp;exact izero
  | succ j ih => rw [sum_range_succ];exact ih.add (h j)

theorem all_levels (h7 : 7 ≤ p) (r j : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p^(r+1)*j) ((PowerSeries.mk (coeff (p^(r+1))))^2) -
      PowerSeries.coeff (p^r*j) ((PowerSeries.mk (coeff (p^r)))^2) =
        (p:ℚ)^(3*(r+1))*u/v := by
  rw [coeff_sq _ (spos _),coeff_sq _ (spos _)]
  have h := intSum _ j (part_diff h7 r j)
  rw [←sum_div,sum_sub_distrib] at h
  obtain ⟨u,v,hv,e⟩ := h
  refine ⟨u,v,hv,?_⟩
  have hn : (v:ℚ) ≠ 0 := by
    exact_mod_cast (show v ≠ 0 from fun eq => hv (eq ▸ dvd_zero _))
  change _ = q p (r+1)*u/v
  field_simp [qnz (p:=p)] at e ⊢
  linear_combination e

end
end Bala


/-! Formal-logarithmic split, integrality, and diagonal assembly.
Adapted from the merged reductions oeis-a362726.R1.lean and
oeis-a362726.R1.H3.R1.lean by adammcarter; also following the work
of Daniel Whorlow on A362730 and the A362722 and A333091 proofs.
We use the shifted crystal-ball sequence in place of its companion
and supply a single quadratic estimate for all heights. -/

def balaC (i : ℕ) : ℕ := OMA.S_oeis_a362728.A108628 (i-1)

namespace A726A
open PowerSeries Finset
open scoped PowerSeries Nat

-- Formal exponential

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    PowerSeries.expand q hq ((exp ℚ).subst f) = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem formalExp_zero : (exp ℚ).subst (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact formalExp_zero
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

-- The bridge: the ODE determines E = exp(L)

theorem bridge {E : ℚ⟦X⟧} (h0 : constantCoeff E = 1)
    (hD : X * derivative ℚ E = E * (PowerSeries.mk fun k => if k = 0 then 0 else (balaC k : ℚ))) :
    E = (exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) := by
  have hL0 : constantCoeff (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hG : (PowerSeries.mk fun k => if k = 0 then 0 else (balaC k : ℚ)) =
      X * (PowerSeries.mk fun k => (balaC (k + 1) : ℚ)) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, if_neg (Nat.succ_ne_zero k)]
  have hdL : derivative ℚ (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) = PowerSeries.mk fun k => (balaC (k + 1) : ℚ) := by
    ext k
    rw [coeff_derivative, coeff_mk, coeff_mk]
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at hk ⊢
    field_simp
  have hE' : derivative ℚ E = (PowerSeries.mk fun k => (balaC (k + 1) : ℚ)) * E := by
    rw [hG] at hD
    ext k
    have h := congrArg (coeff (k + 1)) hD
    rw [coeff_succ_X_mul, show E * (X * (PowerSeries.mk fun k => (balaC (k + 1) : ℚ))) =
      X * ((PowerSeries.mk fun k => (balaC (k + 1) : ℚ)) * E) by ring, coeff_succ_X_mul] at h
    exact h
  apply derivative_equation_unique hE'
  · rw [formalExp_derivative hL0, hdL]
  · rw [h0, formalExp_constant hL0]

-- Valuation bounds, written out as: x = 0 or k ≤ v_p(x)

section Val
variable {ι : Type*}
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem valGE_mono {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : (x = 0 ∨ l ≤ padicValRat p (x))) : (x = 0 ∨ k ≤ padicValRat p (x)) :=
  hx.imp_right (hkl.trans ·)

theorem valGE_add {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x + y = 0 ∨ k ≤ padicValRat p (x + y)) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
theorem valGE_neg {x : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) : (-x = 0 ∨ k ≤ padicValRat p (-x)) := by
  rcases hx with rfl | hx
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])

theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x - y = 0 ∨ k ≤ padicValRat p (x - y)) := by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)

theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ l ≤ padicValRat p (y))) :
    (x * y = 0 ∨ k + l ≤ padicValRat p (x * y)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i = 0 ∨ k ≤ padicValRat p (f i))) :
    (∑ i ∈ s, f i = 0 ∨ k ≤ padicValRat p (∑ i ∈ s, f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

omit [Fact p.Prime] in
theorem valGE_nat (j : ℕ) : ((j : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ))) := by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

omit [Fact p.Prime] in
theorem valGE_int (z : ℤ) : ((z : ℚ) = 0 ∨ (0 : ℤ) ≤ padicValRat p ((z : ℚ))) := by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

theorem valGE_p_pow (k : ℕ) : ((p : ℚ) ^ k = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k)) := by
  have hp := Fact.out (p := p.Prime)
  right
  rw [← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]

theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (hg : ∀ i ≤ n, (coeff i g = 0 ∨ v ≤ padicValRat p (coeff i g))) :
    (coeff n (f * g) = 0 ∨ u + v ≤ padicValRat p (coeff n (f * g))) := by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f))) (k : ℕ) :
    (coeff n (f ^ k) = 0 ∨ (k : ℤ) * u ≤ padicValRat p (coeff n (f ^ k))) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, (coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (n : ℕ) : (coeff n ((exp ℚ).subst f - 1) = 0 ∨ u ≤ padicValRat p (coeff n ((exp ℚ).subst f - 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, formalExp_constant hf0]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn]
  have hfact : (1 / (k ! : ℚ) = 0 ∨ -(padicValNat p (k !) : ℤ) ≤ padicValRat p (1 / (k ! : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := valGE_mul hfact (coeff_pow_valGE (n := n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

theorem local_den {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

theorem norm_le_one_of_val {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) :
    ‖(x : ℚ_[p])‖ ≤ 1 := Padic.norm_rat_le_one (local_den hx)

theorem val_one_of_norm_lt {x : ℚ} (hx : ‖(x : ℚ_[p])‖ < 1) : (x = 0 ∨ (1 : ℤ) ≤ padicValRat p (x)) := by
  rcases eq_or_ne x 0 with h | h
  · exact Or.inl h
  right
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero h] at hx
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hx' : (p : ℚ) ^ (-padicValRat p x) < 1 := by exact_mod_cast hx
  have := (zpow_lt_one_iff_right₀ hp1).mp hx'
  omega

-- Integrality at one prime (Frobenius congruence and the Dieudonne-Dwork step)

private theorem pow_congr_expand {f : ℚ⟦X⟧}
    (hf : ∀ i, (coeff i f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i f))) (n : ℕ) :
    (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (f ^ p - f.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  let g : ℤ_[p]⟦X⟧ := PowerSeries.mk (fun i => ⟨((coeff i f : ℚ) : ℚ_[p]), norm_le_one_of_val (hf i)⟩)
  have hg : g.map PadicInt.Coe.ringHom = f.map (Rat.castHom ℚ_[p]) := by
    ext i
    rw [coeff_map, coeff_map]
    simp only [g]
    erw [coeff_mk]
    rfl
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.toZMod = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero).map
        (frobenius (ZMod p) p) = (g.map PadicInt.toZMod)^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact ZMod.pow_card x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map PadicInt.Coe.ringHom =
      (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero).map (Rat.castHom ℚ_[p]) := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg, map_sub, map_pow, PowerSeries.map_expand]
  have hc := congrArg (coeff n) hMap
  rw [coeff_map, coeff_map] at hc
  apply val_one_of_norm_lt
  rw [PadicInt.norm_def] at hn
  change ‖((coeff n (g^p - g.expand p _) : ℤ_[p]) : ℚ_[p])‖ < 1 at hn
  have : ((coeff n (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero) : ℤ_[p]) : ℚ_[p]) =
    ((coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero) : ℚ) : ℚ_[p]) := hc
  rwa [this] at hn

private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp

private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, coeff_mul_first (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, (coeff j (G - 1) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (G - 1))))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : (coeff n F = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n F)) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, (coeff j f = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff j f)) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := pow_congr_expand hf n
    have h3eq : (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff n (F ^ p - F.expand p (Fact.out (p := p.Prime)).ne_zero))) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero)
        (g := G-1) (n := n) (u := 0) (v := 1)
        (fun i hi => (show (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero))) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact Or.inl rfl)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) =
        coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := valGE_sub h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, pow_first_difference (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · exact Or.inl hc
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

-- Exponential of a logarithm with Gauss-congruent input

theorem log_gauss_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (j : ℕ) :
    (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i : ℚ)).expand p (Fact.out (p := p.Prime)).ne_zero))) := by
  have hp := Fact.out (p := p.Prime)
  rw [map_sub, coeff_C_mul, coeff_expand]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  by_cases hd : p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
    simp only [coeff_mk, Nat.cast_mul]
    have he : (p : ℚ)*(b (p*m)/((p : ℚ)*(m : ℚ))) - b m/(m : ℚ) =
        (b (p*m) - b m) * (m : ℚ)⁻¹ := by
      have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    have hs := hg m hm
    have hv : ((m : ℚ)⁻¹ = 0 ∨ (-(padicValNat p m : ℤ)) ≤ padicValRat p ((m : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [coeff_mk, div_eq_mul_inv]
    have hv : ((j : ℚ)⁻¹ = 0 ∨ (0 : ℤ) ≤ padicValRat p ((j : ℚ)⁻¹)) := by
      right
      rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime : ((p : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat p ((p : ℚ))) := Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using valGE_mul hprime (valGE_mul (hb j) hv)

theorem exp_integral_gen (b : ℕ → ℚ)
    (hb : ∀ j, (b j = 0 ∨ (0 : ℤ) ≤ padicValRat p (b j)))
    (hg : ∀ m, m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (n : ℕ) : (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i : ℚ))))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨L, hLdef⟩ : ∃ L : ℚ⟦X⟧, L = PowerSeries.mk fun i => b i / (i : ℚ) := ⟨_, rfl⟩
  rw [← hLdef]
  have hL0 : constantCoeff L = 0 := by simp [hLdef]
  obtain ⟨d, hddef⟩ : ∃ d : ℚ⟦X⟧, d = C (p : ℚ) * L - L.expand p hp.ne_zero := ⟨_, rfl⟩
  have hd : constantCoeff d = 0 := by
    rw [hddef, ← coeff_zero_eq_constantCoeff, map_sub, coeff_C_mul, coeff_expand]
    simp [coeff_zero_eq_constantCoeff, hL0]
  refine integral_of_prime_factor (F := (exp ℚ).subst L) (G := (exp ℚ).subst d)
    (formalExp_constant hL0)
    (fun j => formalExp_sub_one_valGE le_rfl hd (by
      intro i
      rw [hddef, hLdef]
      exact log_gauss_gen b hb hg i) j) ?_ n
  rw [← formalExp_C_nat_mul hL0 p, formalExp_expand hL0, ← formalExp_add (by simp [hL0]) hd]
  congr 1
  rw [hddef]
  ring

end Val

theorem integral_of_valuations {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → (x = 0 ∨ (0 : ℤ) ≤ padicValRat p x)) : ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact local_den (h p hp) hpdiv

-- Gauss congruence for the input sequence

theorem input_gauss
    (hG : ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (balaC (m * q ^ s) : ℤ) - (balaC (m * q ^ (s - 1)) : ℤ))
    {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    (((balaC (p * m) : ℕ) : ℚ) - ((balaC m : ℕ) : ℚ) = 0 ∨ ((padicValNat p m : ℤ) + 1) ≤
      padicValRat p (((balaC (p * m) : ℕ) : ℚ) - ((balaC m : ℕ) : ℚ))) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h, mul_zero] at hm0
      exact absurd hm0 hm
    · exact h
  have h := hG p hp m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by
    conv_rhs => rw [hm0]
    ring
  have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1, e2] at h
  obtain ⟨w, hw⟩ := h
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht := valGE_mul (valGE_p_pow (p := p) (padicValNat p m + 1)) (valGE_int (p := p) w)
  exact valGE_mono (by omega) ht

-- Integrality of every power of the exponential

theorem integral
    (hG : ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (balaC (m * q ^ s) : ℤ) - (balaC (m * q ^ (s - 1)) : ℤ))
    (n k : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ n) = (z : ℚ) := by
  apply integral_of_valuations
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  simpa only [mul_zero] using coeff_pow_valGE (p := q) (n := k) (u := 0)
    (fun j _ => exp_integral_gen (p := q) (fun i => ((balaC i : ℕ) : ℚ))
      (fun j => valGE_nat _) (fun m hm => input_gauss hG m hm) j) n

end A726A
namespace A726C1
open PowerSeries Finset
open scoped PowerSeries

theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, exp_coeff_sum hf]
  simp

theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply derivative_equation_unique (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc, formalExp_constant hf, formalExp_constant hg]

theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    ((exp ℚ).subst f).expand q hq = (exp ℚ).subst (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c : ℚ) * f) = ((exp ℚ).subst f) ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      formalExp_add (by simp [hf]) hf, ih, pow_succ]

theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1), if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1), f k := by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hk
    have hmul := Nat.mul_div_cancel' h₂
    have hle : k ≤ p*n := by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha', ← hb', he]
  · intro k hk
    have hk' := mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k, ?_, Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))), dvd_mul_right p k⟩
  · intro k _
    rfl

theorem coeff_expand_mul_conv (A G : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    coeff (p * M) (A.expand p hp.ne' * G) =
      ∑ j ∈ range (M+1), coeff (M - j) A * coeff (p * j) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ k ∈ range (p * M + 1),
      coeff k (A.expand p hp.ne') * coeff (p * M - k) G =
        if p ∣ k then (fun t => coeff t A * coeff (p * (M - t)) G) (k / p) else 0 := by
    intro k _
    rw [coeff_expand]
    split_ifs with hk
    · obtain ⟨t, rfl⟩ := hk
      simp only [Nat.mul_div_cancel_left t hp, Nat.mul_sub]
    · simp
  rw [sum_congr rfl h1]
  refine (multiples_sum (fun t => coeff t A * coeff (p * (M - t)) G) hp).trans ?_
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self (by omega : j ≤ M)]

theorem log_split (L : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    C ((p * M : ℕ) : ℚ) * L =
      C (M : ℚ) * L.expand p hp.ne' +
        C ((p * M : ℕ) : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
          PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  ext i
  simp only [map_add, coeff_C_mul, coeff_expand, coeff_mk]
  by_cases h : p ∣ i
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    ring

theorem split (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p) :
    PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L) ^ (p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L) ^ M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L)) - 1) := by
  set D : ℚ⟦X⟧ := PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L -
    PowerSeries.coeff (i / p) L / (p : ℚ) else PowerSeries.coeff i L) with hDdef
  have hD : constantCoeff D = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hDdef, coeff_mk, if_pos (dvd_zero p), Nat.zero_div,
      coeff_zero_eq_constantCoeff, hL]
    simp
  have hCD : constantCoeff (C ((p * M : ℕ) : ℚ) * D) = 0 := by simp [hD]
  have hLe : constantCoeff (L.expand p hp.ne') = 0 := by simp [hL]
  have hCL : constantCoeff (C (M : ℚ) * L.expand p hp.ne') = 0 := by simp [hLe]
  set G : ℚ⟦X⟧ := (exp ℚ).subst (C ((p * M : ℕ) : ℚ) * D) with hG
  have hser : ((exp ℚ).subst L) ^ (p * M) = PowerSeries.expand p hp.ne' (((exp ℚ).subst L) ^ M) * G := by
    rw [← formalExp_C_nat_mul hL (p * M), log_split L hp M, ← hDdef,
      formalExp_add hCL hCD, formalExp_C_nat_mul hLe, ← formalExp_expand hL, map_pow]
    rfl
  rw [hser, coeff_expand_mul_conv _ _ hp M]
  have hG0 : coeff 0 (G - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, hG, formalExp_constant hCD]
    simp
  have hsub : ∑ j ∈ Finset.Icc 1 M, coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) =
      ∑ j ∈ range (M+1), coeff (M - j) (((exp ℚ).subst L) ^ M) * coeff (p * j) (G - 1) := by
    apply sum_subset
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj hn
      have h0 : j = 0 := by
        by_contra hne
        exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, by have := mem_range.mp hj; omega⟩)
      subst h0
      simp [hG0]
  rw [hsub]
  simp only [map_sub, mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    have : p * j ≠ 0 := Nat.mul_ne_zero hp.ne' hj
    simp [coeff_one, this]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos M)) h

end A726C1

namespace A726C3
theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    ∃ w : ℤ, x = (p : ℚ) ^ k * w := by
  obtain ⟨u, v, hv, hx⟩ := hx
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key : z * v = (p : ℤ) ^ k * u := by
    have : (z : ℚ) * v = (p : ℚ) ^ k * u := by
      rw [← hz, hx]; field_simp
    exact_mod_cast this
  have hcop : IsCoprime ((p : ℤ) ^ k) v := by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd : (p : ℤ) ^ k ∣ z := by
    have : (p : ℤ) ^ k ∣ z * v := ⟨u, key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [hz, hw]; push_cast; ring⟩


end A726C3
namespace A726D

theorem gauss_of_H1
    (h1 : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ)) :
    ∀ q : ℕ, q.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (q : ℤ) ^ s ∣ (balaC (m * q ^ s) : ℤ) - (balaC (m * q ^ (s - 1)) : ℤ) := by
  intro q hq m s hm hs
  refine dvd_trans (pow_dvd_pow (q : ℤ) ?_) (h1 q hq m s hm hs)
  split_ifs <;> omega

theorem seed_of_H1
    (h1 : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ) := by
  intro m s hm hs
  have := h1 p hp m s hm hs
  rwa [if_pos hp7] at this

end A726D
namespace A726H3B

open PowerSeries Finset

section Val
variable {p : ℕ} [Fact p.Prime]

theorem vdiv_nat {x : ℚ} {k : ℤ} (hx : x = 0 ∨ k ≤ padicValRat p x) (j : ℕ) (hj : j ≠ 0) :
    x / (j : ℚ) = 0 ∨ k - (padicValNat p j : ℤ) ≤ padicValRat p (x / (j : ℚ)) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_div]
  · right
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
    rw [padicValRat.div hx0 hj', padicValRat.of_nat]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith

theorem valGE_of_pdiv {x : ℚ} {k : ℕ} (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    x = 0 ∨ (k : ℤ) ≤ padicValRat p x := by
  obtain ⟨u, v, hv, rfl⟩ := hx
  by_cases hu : (u : ℚ) = 0
  · left; rw [hu]; simp
  have hv0 : (v : ℚ) ≠ 0 := by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  right
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hu) hv0, padicValRat.mul (pow_ne_zero _ hp0) hu,
    ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow, padicValRat.of_int, padicValRat.of_int]
  have : padicValInt p v = 0 := padicValInt.eq_zero_of_not_dvd hv
  rw [this]
  push_cast
  have : (0 : ℤ) ≤ (padicValInt p u : ℤ) := Int.natCast_nonneg _
  linarith

theorem pdiv_of_valGE {x : ℚ} {k : ℕ} (hx : x = 0 ∨ (k : ℤ) ≤ padicValRat p x) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hx0 : x = 0
  · exact ⟨0, 1, (Nat.prime_iff_prime_int.mp hp).not_dvd_one, by simp [hx0]⟩
  set y := x / (p : ℚ) ^ k with hy
  have hyv : y = 0 ∨ (0 : ℤ) ≤ padicValRat p y := by
    right
    rw [hy, padicValRat.div hx0 (pow_ne_zero _ hp0), ← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith
  have hd := A726A.local_den hyv
  refine ⟨y.num, y.den, ?_, ?_⟩
  · intro h; exact hd (Int.natCast_dvd_natCast.mp h)
  · rw [mul_div_assoc, Int.cast_natCast, Rat.num_div_den, hy]
    field_simp

end Val

section Engine
variable {p : ℕ} [Fact p.Prime]

theorem engine (μ : ℕ → ℕ → ℕ → ℚ) (Dc : ℕ → ℕ → ℚ)
    (hD : ∀ e k, Dc e k = 0 ∨ (0 : ℤ) ≤ padicValRat p (Dc e k))
    (hrec : ∀ r, 1 ≤ r → ∀ d j, μ (r + 1) d j = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k)
    (h0 : ∀ r j, 1 ≤ r → μ r 0 j = 0)
    (h1 : ∀ r j, 1 ≤ r → μ r 1 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 1 j))
    (h2 : ∀ r j, 1 ≤ r → μ r 2 j = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r 2 j))
    (hb : ∀ d j, 3 ≤ d → μ 1 d j = 0 ∨ (d : ℤ) ≤ padicValRat p (μ 1 d j)) :
    ∀ r, 1 ≤ r → ∀ d j, 3 ≤ d → μ r d j = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p (μ r d j) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro d j hd
    exact A726A.valGE_mono (by push_cast; omega) (hb d j hd)
  | succ r hr ih =>
    intro d j hd
    rw [hrec r hr d j]
    have hsum : (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
        3 * (r : ℤ) ≤ padicValRat p (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
      apply A726A.valGE_sum
      intro i _
      have hin : (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
          3 * (r : ℤ) ≤ padicValRat p (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) := by
        apply A726A.valGE_sum
        intro k _
        have hm : μ r i k = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p (μ r i k) := by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
          · left; subst h; exact h0 r k hr
          · subst h; exact h1 r k hr
          · subst h; exact h2 r k hr
          · exact A726A.valGE_mono (by omega) (ih i k h)
        exact A726A.valGE_mono (by simp) (A726A.valGE_mul (hD _ _) hm)
      exact A726A.valGE_mono (by simp) (A726A.valGE_mul (A726A.valGE_nat (p := p) (d.choose i)) hin)
    exact A726A.valGE_mono (by push_cast; omega) (A726A.valGE_mul (A726A.valGE_p_pow (p := p) d) hsum)

end Engine

section Series
variable {p : ℕ} [Fact p.Prime]

theorem T_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) : T 1 = 0 := by
  ext i
  rw [hT]
  simp

theorem T_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (r : ℕ) (hne : p ^ r ≠ 0) :
    T (p ^ (r + 1)) = C (p : ℚ) * (T (p ^ r) + PowerSeries.expand (p ^ r) hne D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  ext i
  rw [coeff_C_mul, map_add, hT, hT, coeff_expand]
  by_cases h1 : p ^ r ∣ i
  · obtain ⟨k, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left k hpr, hD k]
    by_cases h2 : p ∣ k
    · obtain ⟨m, rfl⟩ := h2
      have e1 : p ^ r * (p * m) = p ^ (r + 1) * m := by ring
      rw [if_pos (show p ^ (r + 1) ∣ p ^ r * (p * m) from ⟨m, e1⟩), if_pos (dvd_mul_right _ _), e1,
        Nat.mul_div_cancel_left m (pow_pos hp.pos (r + 1)), Nat.mul_div_cancel_left m hp.pos]
      generalize ((balaC (p ^ (r + 1) * m) : ℚ) / ((p ^ (r + 1) * m : ℕ) : ℚ)) = A
      generalize ((balaC (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) = B
      generalize ((balaC m : ℚ) / ((m : ℕ) : ℚ)) = Cm
      push_cast
      field_simp
      ring
    · have h3 : ¬ p ^ (r + 1) ∣ p ^ r * k := by
        intro h; apply h2; rw [pow_succ] at h; exact (Nat.mul_dvd_mul_iff_left hpr).mp h
      rw [if_neg h3, if_neg h2]
      push_cast
      ring
  · have h3 : ¬ p ^ (r + 1) ∣ i := fun h => h1 (dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h)
    rw [if_neg h1, if_neg h3, if_neg h1]
    push_cast
    ring

theorem R_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (r d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) * coeff (p ^ r * k) (T (p ^ r) ^ i) := by
  have hp := Fact.out (p := p.Prime)
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  rw [T_rec T hT D hD r hpr.ne', mul_pow, ← map_pow, coeff_C_mul, add_pow, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have e : T (p ^ r) ^ i * (PowerSeries.expand (p ^ r) hpr.ne' D) ^ (d - i) * ((d.choose i : ℕ) : PowerSeries ℚ) =
      C ((d.choose i : ℕ) : ℚ) * (PowerSeries.expand (p ^ r) hpr.ne' (D ^ (d - i)) * T (p ^ r) ^ i) := by
    rw [map_pow, map_natCast]; ring
  rw [e, coeff_C_mul, show p ^ (r + 1) * j = p ^ r * (p * j) by ring, A726C1.coeff_expand_mul_conv _ _ hpr (p * j)]

theorem mu_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (r : ℕ) (hr : 1 ≤ r) (d j : ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) - coeff (p ^ (r + 1 - 1) * j) (T (p ^ (r + 1 - 1)) ^ d) =
      (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) *
        (coeff (p ^ r * k) (T (p ^ r) ^ i) - coeff (p ^ (r - 1) * k) (T (p ^ (r - 1)) ^ i)) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_rec T hT D hD (s + 1), R_rec T hT D hD s, ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

end Series

section Bounds
variable {p : ℕ} [Fact p.Prime]

theorem seed1 (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (m : ℕ) (hm : m ≠ 0) :
    ((balaC (p * m) : ℚ) - (balaC m : ℚ)) = 0 ∨
      3 * ((padicValNat p m : ℤ) + 1) ≤ padicValRat p ((balaC (p * m) : ℚ) - (balaC m : ℚ)) := by
  obtain ⟨m0, hm0⟩ : p ^ (padicValNat p m) ∣ m := pow_padicValNat_dvd
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h, mul_zero] at hm0; exact absurd hm0 hm
    · exact h
  have h := hs m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by conv_rhs => rw [hm0]
                                                         ring
  have e2 : m0 * p ^ (padicValNat p m + 1 - 1) = m := by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1, e2] at h
  obtain ⟨w, hw⟩ := h
  have hwq := congrArg (Int.cast : ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht := A726A.valGE_mul (A726A.valGE_p_pow (p := p) (3 * (padicValNat p m + 1))) (A726A.valGE_int (p := p) w)
  exact A726A.valGE_mono (by push_cast; omega) ht

theorem vp_mul_p (m : ℕ) (hm : m ≠ 0) : padicValNat p (p * m) = padicValNat p m + 1 := by
  have hp := Fact.out (p := p.Prime)
  rw [padicValNat.mul hp.ne_zero hm, padicValNat_self]; ring

theorem D_int (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i D = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff i D) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hD]
  by_cases h : p ∣ i
  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    rcases eq_or_ne m 0 with rfl | hm
    · left; simp
    rw [Nat.mul_div_cancel_left m hp.pos]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have e : (balaC (p * m) : ℚ) / ((p * m : ℕ) : ℚ) - (balaC m : ℚ) / (m : ℚ) / (p : ℚ) =
        ((balaC (p * m) : ℚ) - (balaC m : ℚ)) / ((p * m : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [e]
    have := vdiv_nat (seed1 hs m hm) (p * m) (Nat.mul_ne_zero hp.ne_zero hm)
    rw [vp_mul_p m hm] at this
    exact A726A.valGE_mono (by omega) this
  · rw [if_neg h]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have := vdiv_nat (A726A.valGE_nat (p := p) (balaC i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at this
    simpa using this

theorem Tp_dvd (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) (hi : p ∣ i) : coeff i (T p) = 0 ∨ (3 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hT, if_pos hi]
  obtain ⟨m, rfl⟩ := hi
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have e : (p : ℚ) * ((balaC (p * m) : ℚ) / ((p * m : ℕ) : ℚ)) - (balaC m : ℚ) / (m : ℚ) =
      ((balaC (p * m) : ℚ) - (balaC m : ℚ)) / (m : ℚ) := by
    push_cast; field_simp
  rw [e]
  have := vdiv_nat (seed1 hs m hm) m hm
  exact A726A.valGE_mono (by omega) this

theorem Tp_all (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (i : ℕ) : coeff i (T p) = 0 ∨ (1 : ℤ) ≤ padicValRat p (coeff i (T p)) := by
  by_cases h : p ∣ i
  · exact A726A.valGE_mono (by norm_num) (Tp_dvd T hT hs i h)
  · rw [hT, if_neg h, sub_zero]
    have hi : i ≠ 0 := by rintro rfl; exact h (dvd_zero p)
    have h2 := vdiv_nat (A726A.valGE_nat (p := p) (balaC i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at h2
    have h3 := A726A.valGE_mul (A726A.valGE_p_pow (p := p) 1) h2
    rw [pow_one] at h3
    exact A726A.valGE_mono (by norm_num) h3

theorem mu_zero (T : ℕ → PowerSeries ℚ) (r j : ℕ) :
    coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [coeff_one, hj, hp.ne_zero]

theorem mu_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (r j : ℕ) (hr : 1 ≤ r) :
    (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) := by
  have hp := Fact.out (p := p.Prime)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_one]
  rcases eq_or_ne j 0 with rfl | hj
  · left; simp [hT]
  rw [hT, hT, if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos hp.pos _), Nat.mul_div_cancel_left j (pow_pos hp.pos _)]
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have e : ((p ^ (s + 1) : ℕ) : ℚ) * ((balaC (p ^ (s + 1) * j) : ℚ) / ((p ^ (s + 1) * j : ℕ) : ℚ)) -
      (balaC j : ℚ) / (j : ℚ) -
      (((p ^ s : ℕ) : ℚ) * ((balaC (p ^ s * j) : ℚ) / ((p ^ s * j : ℕ) : ℚ)) - (balaC j : ℚ) / (j : ℚ)) =
      ((balaC (p * (p ^ s * j)) : ℚ) - (balaC (p ^ s * j) : ℚ)) / (j : ℚ) := by
    rw [show p * (p ^ s * j) = p ^ (s + 1) * j by ring]
    push_cast; field_simp; ring
  rw [e]
  have hm : p ^ s * j ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hj
  have := vdiv_nat (seed1 hs (p ^ s * j) hm) j hj
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hj, padicValNat.prime_pow] at this
  exact A726A.valGE_mono (by omega) this

omit [Fact p.Prime] in
theorem mu_base (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (d j : ℕ) (hd : d ≠ 0) :
    coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d) =
      coeff (p * j) (T p ^ d) := by
  simp [T_one T hT, zero_pow hd]

theorem mu_high1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (d j : ℕ) : coeff (p * j) (T p ^ d) = 0 ∨ (d : ℤ) ≤ padicValRat p (coeff (p * j) (T p ^ d)) := by
  have := A726A.coeff_pow_valGE (n := p * j) (fun i _ => Tp_all T hT hs i) d
  simpa using this

end Bounds

section Assembly
variable {p : ℕ} [Fact p.Prime]

theorem T_const (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0) (q : ℕ) :
    constantCoeff (T q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hT]; simp

theorem split_T (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (q n : ℕ) (hq : 0 < q) :
    coeff (q * n) (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ (q * n)) -
      coeff n (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ n) =
    ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ n) *
      ∑ d ∈ range (q * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (q * j) (T q ^ d)) := by
  have hL0 : constantCoeff (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [A726C1.split _ hL0 q n hq]
  apply sum_congr rfl
  intro j hj
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  congr 1
  have hCT : C ((q * n : ℕ) : ℚ) * PowerSeries.mk (fun i => if q ∣ i then
      coeff i (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) -
        coeff (i / q) (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) / (q : ℚ)
      else coeff i (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) = C (n : ℚ) * T q := by
    ext i
    rw [coeff_C_mul, coeff_C_mul, coeff_mk, hT]
    simp only [coeff_mk]
    split_ifs with h
    · push_cast; field_simp
    · push_cast; ring
  have hc : constantCoeff (C (n : ℚ) * T q) = 0 := by simp [T_const T hT q]
  have hqj : q * j ≠ 0 := Nat.mul_ne_zero hq.ne' (by omega)
  rw [hCT, map_sub, coeff_one, if_neg hqj, sub_zero, A726A.exp_coeff_sum hc]
  apply sum_congr rfl
  intro d _
  rw [mul_pow, ← map_pow, coeff_C_mul]

theorem term_bound (hp7 : 7 ≤ p) (x : ℚ) (d n r : ℕ) (h0 : d = 0 → x = 0)
    (h12 : 1 ≤ d → d ≤ 2 → x = 0 ∨ 3 * (r : ℤ) ≤ padicValRat p x)
    (h3 : 3 ≤ d → x = 0 ∨ 3 * (r : ℤ) + d - 3 ≤ padicValRat p x) :
    1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x)) := by
  rcases eq_or_ne d 0 with hd | hd
  · left; rw [h0 hd]; simp
  have hfact : (1 / (d.factorial : ℚ) = 0 ∨ -(padicValNat p (d.factorial) : ℤ) ≤ padicValRat p (1 / (d.factorial : ℚ))) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hn : ((n : ℚ) ^ d = 0 ∨ (0 : ℤ) ≤ padicValRat p ((n : ℚ) ^ d)) := by
    rw [← Nat.cast_pow]; exact A726A.valGE_nat _
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p := p) hd
  have h6 : 6 * padicValNat p d.factorial ≤ (p - 1) * padicValNat p d.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  rcases (show d ≤ 2 ∨ 3 ≤ d by omega) with hd2 | hd3
  · have hv : padicValNat p d.factorial = 0 := by omega
    have := A726A.valGE_mul hfact (A726A.valGE_mul hn (h12 (by omega) hd2))
    rw [hv] at this
    exact A726A.valGE_mono (by simp) this
  · have := A726A.valGE_mul hfact (A726A.valGE_mul hn (h3 hd3))
    exact A726A.valGE_mono (by omega) this

theorem deep (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((balaC i : ℚ) / (i : ℚ)) -
      if q ∣ i then (balaC (i / q) : ℚ) / ((i / q : ℕ) : ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (balaC (m * p ^ s) : ℤ) - (balaC (m * p ^ (s - 1)) : ℤ))
    (hint : ∀ n k : ℕ, ∃ z : ℤ, coeff k (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ n) = (z : ℚ))
    (hHQ : ∀ r j : ℕ, 1 ≤ r → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2) = (p : ℚ) ^ (3 * r) * u / v)
    (n r : ℕ) (hr : 1 ≤ r) :
    ∃ z : ℤ, coeff (n * p ^ r) (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ (n * p ^ r)) -
      coeff (n * p ^ (r - 1)) (((exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ))) ^ (n * p ^ (r - 1))) =
      (p : ℚ) ^ (3 * r) * z := by
  have hp := Fact.out (p := p.Prime)
  set F := (exp ℚ).subst (PowerSeries.mk fun i => (balaC i : ℚ) / (i : ℚ)) with hF
  -- moment bounds
  have h0 : ∀ r j : ℕ, 1 ≤ r → coeff (p ^ r * j) (T (p ^ r) ^ 0) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 0) = 0 :=
    fun r j _ => mu_zero T r j
  have h1 := fun (r j : ℕ) (hr : 1 ≤ r) => mu_one T hT hs r j hr
  have h2 : ∀ r j : ℕ, 1 ≤ r → (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) = 0 ∨
      3 * (r : ℤ) ≤ padicValRat p (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) := by
    intro r j hr
    exact valGE_of_pdiv (hHQ r j hr)
  have hb : ∀ d j : ℕ, 3 ≤ d → (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) = 0 ∨
      (d : ℤ) ≤ padicValRat p (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) := by
    intro d j hd
    rw [mu_base T hT d j (by omega)]
    exact mu_high1 T hT hs d j
  have hDc : ∀ e k, coeff k (D ^ e) = 0 ∨ (0 : ℤ) ≤ padicValRat p (coeff k (D ^ e)) := by
    intro e k
    have := A726A.coeff_pow_valGE (n := k) (fun i _ => D_int D hD hs i) e
    simpa using this
  have hhigh := engine (p := p) (fun r d j => coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))
    (fun e k => coeff k (D ^ e)) hDc (fun r hr d j => mu_rec T hT D hD r hr d j) h0 h1 h2 hb
  -- assembly
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : 0 < p ^ (r - 1) := pow_pos hp.pos (r - 1)
  have hX : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) =
      ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (F ^ n) *
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d *
          (coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))) := by
    have e1 := split_T T hT (p ^ r) n hpr
    have e2 := split_T T hT (p ^ (r - 1)) n hpr1
    rw [mul_comm n (p ^ r), mul_comm n (p ^ (r - 1)),
      show coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) =
        (coeff (p ^ r * n) (F ^ (p ^ r * n)) - coeff n (F ^ n)) -
        (coeff (p ^ (r - 1) * n) (F ^ (p ^ (r - 1) * n)) - coeff n (F ^ n)) by ring, e1, e2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hsub : ∑ d ∈ range (p ^ (r - 1) * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) =
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d)) := by
      apply sum_subset
      · intro d hd
        have hle : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
        have := mem_range.mp hd
        exact mem_range.mpr (by nlinarith)
      · intro d _ hd
        have hlt : p ^ (r - 1) * j < d := by have := mem_range.mpr.mt hd; omega
        have hz : coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d) = 0 := by
          apply PowerSeries.coeff_of_lt_order
          exact lt_of_lt_of_le (by exact_mod_cast hlt)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d (T_const T hT _))
        rw [hz]; simp
    rw [hsub, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro d _
    ring
  have hval : (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) = 0 ∨
      ((3 * r : ℕ) : ℤ) ≤ padicValRat p (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) := by
    rw [hX]
    apply A726A.valGE_sum
    intro j _
    obtain ⟨z, hz⟩ := hint n (n - j)
    rw [hz]
    refine A726A.valGE_mono (l := 0 + 3 * (r : ℤ)) (by push_cast; omega) (A726A.valGE_mul (A726A.valGE_int (p := p) z) ?_)
    apply A726A.valGE_sum
    intro d _
    apply term_bound hp7 _ d n r
    · intro hd; subst hd; exact h0 r j hr
    · intro hd1 hd2
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact h1 r j hr
      · exact h2 r j hr
    · intro hd3
      exact hhigh r hr d j hd3
  obtain ⟨z1, hz1⟩ := hint (n * p ^ r) (n * p ^ r)
  obtain ⟨z2, hz2⟩ := hint (n * p ^ (r - 1)) (n * p ^ (r - 1))
  have hzz : coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1))) = ((z1 - z2 : ℤ) : ℚ) := by
    rw [hz1, hz2]; push_cast; ring
  exact A726C3.int_of_pdiv hp (z1 - z2) hzz (pdiv_of_valGE hval)

end Assembly

end A726H3B

theorem OMA.solution : type_of% @OMA.S_oeis_a362728.main := by
  intro E hE0 hED p hp hp7 n hn r hr
  letI : Fact p.Prime := ⟨hp⟩
  have h1 := BalaSources.Seed729.seed_full
  have hbridge := A726A.bridge hE0 hED
  unfold OMA.S_oeis_a362728.diag
  rw [hbridge]
  exact A726H3B.deep (p := p) hp7
    (fun q => PowerSeries.mk (Bala.coeff q))
    (fun q i => PowerSeries.coeff_mk _ _)
    (PowerSeries.mk fun i : ℕ => if p ∣ i then (balaC i : ℚ) / (i : ℚ) -
      (balaC (i / p) : ℚ) / ((i / p : ℕ) : ℚ) / (p : ℚ) else (balaC i : ℚ) / (i : ℚ))
    (fun i => PowerSeries.coeff_mk _ _)
    (A726D.seed_of_H1 h1 p hp hp7)
    (A726A.integral (A726D.gauss_of_H1 h1))
    (fun r j h => by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      exact Bala.all_levels hp7 r j)
    n r hr
