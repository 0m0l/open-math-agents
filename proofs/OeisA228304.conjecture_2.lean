import FormalConjectures.OEIS.«228304»

/-!
A Hankel determinant congruence from OEIS A228304, formalized in OEIS Open
(Adamczewski, arXiv:2608.11941).

The first proof is recorded in Left to Solve PR #960. The Lucas cancellation
argument comes from PR #16033, and the reversal sign calculation follows the
companion A228304 proof in PR #64041. A single digit-splitting
identity handles both halves of the shifted sum. On the diagonal, the
descending factorial evaluates the binomial coefficient as a product of
negated factors, allowing a single cancellation of the invertible factorial.
-/

open Finset OeisA228304

private lemma digits {p k : ℕ} [Fact p.Prime] (hk : k < p) (n a b : ℕ) :
    ((n + p * a).choose (k + p * b) : ZMod p) =
      ((n % p).choose k : ZMod p) * ((n / p + a).choose b : ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp.pos, Nat.mod_eq_of_lt hk,
    Nat.div_eq_of_lt hk] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n + p * a) (k := k + p * b))

private def cent (p k : ℕ) : ZMod p := (2 * k).choose k

private def summand (p n k : ℕ) : ZMod p :=
  (-1) ^ k * (n.choose k : ZMod p) ^ 2 * cent p k * cent p (n - k)

private lemma cast_c (p n : ℕ) : (c n : ZMod p) = ∑ k ∈ range (n + 1), summand p n k := by
  simp [c, summand, cent]

private lemma cent_low {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    cent p k = ((2 * k % p).choose k : ZMod p) := by
  simpa [cent] using digits hk (2 * k) 0 0

private lemma cent_zero {p k : ℕ} [Fact p.Prime] (hk : k < p) (h : p ≤ 2 * k) :
    cent p k = 0 := by
  rw [cent_low hk, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma cent_shift {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    cent p (p + k) = 2 * cent p k := by
  change ((2 * (p + k)).choose (p + k) : ZMod p) = _
  rw [show 2 * (p + k) = 2 * k + p * 2 by omega, show p + k = k + p * 1 by omega,
    digits hk, ← cent_low hk, Nat.choose_one_right]
  by_cases h : 2 * k < p
  · have hk' : k * 2 < p := by omega
    simp [Nat.div_eq_of_lt hk', mul_comm]
  · simp [cent_zero hk (by omega : p ≤ 2 * k)]

private lemma cast_c_shift {p d : ℕ} [Fact p.Prime] (hpodd : Odd p) (hd : d < p) :
    (c (p + d) : ZMod p) = 0 := by
  have hlo {k : ℕ} (hk : k < p) : ((p + d).choose k : ZMod p) = (d.choose k : ZMod p) := by
    simpa [Nat.add_comm, Nat.mod_eq_of_lt hd] using digits hk d 1 0
  have hcut : ∑ k ∈ range (d + 1), summand p (p + d) k = ∑ k ∈ range p, summand p (p + d) k :=
    sum_subset (range_mono (by omega)) fun k hk hn => by
      simp only [mem_range, not_lt] at hk hn
      simp [summand, hlo hk, Nat.choose_eq_zero_of_lt (by omega : d < k)]
  have hp (k : ℕ) (hk : k < d + 1) : summand p (p + d) (p + k) = -summand p (p + d) k := by
    have hhi : ((p + d).choose (p + k) : ZMod p) = (d.choose k : ZMod p) := by
      simpa [Nat.add_comm, Nat.mod_eq_of_lt hd, Nat.div_eq_of_lt hd] using
        digits (show k < p by omega) d 1 1
    rw [summand, summand, hhi, hlo (show k < p by omega), show p + d - (p + k) = d - k by omega,
      show p + d - k = p + (d - k) by omega, cent_shift (by omega), cent_shift (by omega),
      pow_add, hpodd.neg_one_pow]
    ring
  rw [cast_c, Nat.add_assoc, sum_range_add, ← hcut, ← sum_add_distrib]
  exact sum_eq_zero fun k hk => by rw [hp k (mem_range.mp hk), add_neg_cancel]

private lemma choose_last {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1) ^ k := by
  have hp : p.Prime := Fact.out
  have hn : (k.factorial : ZMod p) ≠ 0 := fun h =>
    (not_le_of_gt hk) (hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply mul_left_cancel₀ hn
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  trans ∏ i ∈ range k, -((i + 1 : ℕ) : ZMod p)
  · refine prod_congr rfl fun i hi => eq_neg_of_add_eq_zero_left ?_
    have := mem_range.mp hi
    rw [← Nat.cast_add, show p - 1 - i + (i + 1) = p by omega, ZMod.natCast_self]
  · rw [prod_neg, card_range, ← Nat.cast_prod, ← Nat.factorial_eq_prod_range_add_one, mul_comm]

private lemma cast_c_last {p : ℕ} [Fact p.Prime] (ho : p % 2 = 1) :
    (c (p - 1) : ZMod p) = (-1) ^ ((p - 1) / 2) := by
  let m := (p - 1) / 2
  have hm : 2 * m = p - 1 := by dsimp [m]; omega
  have hmp : m < p := by omega
  have hs : ((-1 : ZMod p) ^ m) ^ 2 = 1 := by rw [pow_right_comm]; simp
  rw [cast_c, sum_eq_single m]
  · simp only [summand, show p - 1 - m = m by omega, cent, hm, choose_last hmp, hs, mul_one]
    rw [mul_assoc, ← pow_two, hs, mul_one]
  · intro k hk hkm
    have := mem_range.mp hk
    unfold summand
    rcases lt_or_gt_of_ne hkm with h | h
    · rw [cent_zero (by omega : p - 1 - k < p) (by omega), mul_zero]
    · rw [cent_zero (by omega : k < p) (by omega), mul_zero, zero_mul]
  · exact fun h => (h (mem_range.mpr (by omega))).elim

theorem OMA.solution : type_of% @OeisA228304.conjecture_2 := by
  classical
  intro p hp hodd
  letI : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two hodd
  have hm : p % 2 = 1 := Nat.odd_iff.mp ho
  let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
  let D := C.map (Int.castRingHom (ZMod p))
  let T := D.submatrix id Fin.revPerm
  let a : ZMod p := (-1) ^ ((p - 1) / 2)
  have htri : T.IsUpperTriangular := fun i j hij => by
    have := i.isLt
    have := j.isLt
    change j.val < i.val at hij
    change (c (i.val + (Fin.rev j).val) : ZMod p) = 0
    rw [Fin.val_rev, show i.val + (p - (j.val + 1)) = p + (i.val - (j.val + 1)) by omega]
    exact cast_c_shift ho (by omega)
  have hdiag (i : Fin p) : T i i = a := by
    change (c (i.val + (Fin.rev i).val) : ZMod p) = a
    rw [Fin.val_rev, show i.val + (p - (i.val + 1)) = p - 1 by have := i.isLt; omega]
    exact cast_c_last hm
  have hdet : (D.submatrix id Fin.revPerm).det = a := by
    change T.det = a
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [hdiag, prod_const, card_univ, Fintype.card_fin, a]
    rw [pow_right_comm, ho.neg_one_pow]
  have hrev : (↑((Fin.revPerm : Equiv.Perm (Fin p)).sign : ℤ) : ZMod p) = a := by
    have hs : (Fin.revPerm : Equiv.Perm (Fin p)) ^ 2 = 1 := by ext i; simp [pow_two]
    have hfix : Function.fixedPoints (Fin.revPerm (n := p)) = {(⟨p / 2, by omega⟩ : Fin p)} := by
      ext i
      have := i.isLt
      change Fin.rev i = i ↔ i = _
      rw [← Fin.val_inj, ← Fin.val_inj]
      simp only [Fin.val_rev]
      omega
    rw [Equiv.Perm.sign_of_pow_two_eq_one hs, Fintype.card_fin, ← Nat.card_eq_fintype_card, hfix]
    simp [a]
  change C.det ≡ 1 [ZMOD p]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  change D.det = 1
  rw [Matrix.det_permute', hrev] at hdet
  exact mul_left_cancel₀ (show a ≠ 0 by simp [a]) (by simpa using hdet)
