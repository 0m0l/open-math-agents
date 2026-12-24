import OMAReductions.R_mo_461569_R2

-- Credit: @MBimrose
-- Reduction of hypothesis H1 of `mo-461569.R2` (MathOverflow 461569).
-- This is a down-tree reduction of the open step `mo-461569.R2.H1`, not a new
-- sibling reduction of the root problem.  It splits H1 by the units digit of
-- `m^2` (which must be 4, 5, 6 or 9 under the strict digit-chain hypothesis)
-- into four explicit residual statements:
--   H1: the units-4 exponential equation `(3m)^2 = 10^P + 10^Q + 16`
--       has no solution with m > 125167 and P,Q >= 2;
--   H2: the units-5 Diophantine equation `u(u+1) = 10^n (10^c + 1)`
--       has only the diagonal solution n = c, u = 10^n (n,c >= 1);
--   H3: the two units-6 digit-weight equations (weight 3 with `r^2=6+25C`
--       and weight 5 with `r^2=1+25C`) have only the finite families
--       `(r,C)=(9,3),(159,1011)`, `r=24,174` and `r=5*10^a+1`;
--   H4: the units-9 branch of H1 (all admissible units-9 roots above 125167
--       have nonincreasing decimal digits), i.e. the structural residue
--       isolated for OEIS A384095.
--
-- The whole units-4, units-5 and units-6 branches are proved outright from
-- H1, H2, H3 by the kernel-checked lemmas below (digit/repunit structure,
-- family digit formulas, units-class reductions).  The units-9 branch is H4.
-- In particular the bridge `main` is not a restatement: the other three
-- branches are reduced to concrete Diophantine equations strictly smaller
-- than H1, and H4 is a strict restriction of H1 to one units class.

namespace OMA.R_mo_461569_R2_H1_R1

def H1 : Prop := ∀ m P Q : ℕ, 125167 < m → 2 ≤ P → 2 ≤ Q → (3 * m) ^ 2 ≠ 10 ^ P + 10 ^ Q + 16

def H2 : Prop := ∀ n c u : ℕ, 1 ≤ n → 1 ≤ c →
    u * (u + 1) = 10 ^ n * (10 ^ c + 1) → n = c ∧ u = 10 ^ n

def H3 : Prop :=
  (∀ C r : ℕ, (Nat.digits 10 C).sum = 3 → r ^ 2 = 6 + 25 * C →
      (r = 9 ∧ C = 3) ∨ (r = 159 ∧ C = 1011)) ∧
    (∀ C r : ℕ, (Nat.digits 10 C).sum = 5 → r ^ 2 = 1 + 25 * C →
      r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5 * 10 ^ a + 1)

def H4 : Prop := ∀ m : ℕ, 125167 < m → m % 10 ≠ 0 → m ^ 2 % 10 = 9 →
    List.IsChain (· ≥ ·) ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10)) →
    List.IsChain (· ≥ ·) (Nat.digits 10 m)

end OMA.R_mo_461569_R2_H1_R1

namespace OMA.R_mo_461569_R2.H1Aux

open OMA.R_mo_461569_R2 (weight_digit borrow_free nine_weight_iff)

/-- The `H1` hypothesis on the digit chain of `n` (normally `n = m^2`). -/
private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

/-! ### Generic list-chain decompositions for `(· ≥ ·)` on `ℕ` -/

/-- A nonincreasing chain headed by `a` is equivalent to every element of the
tail being at most `a`, together with the tail itself being a chain. -/
theorem isChain_ge_cons_iff_forall (a : ℕ) (l : List ℕ) :
    List.IsChain (· ≥ ·) (a :: l) ↔
      (∀ x ∈ l, x ≤ a) ∧ List.IsChain (· ≥ ·) l := by
  rw [List.isChain_iff_pairwise, List.isChain_iff_pairwise]
  simp [List.pairwise_cons]

/-- Every element of the tail of a nonincreasing chain headed by `a` is at
most `a`. -/
theorem le_of_mem_of_isChain_ge_cons {a : ℕ} {l : List ℕ}
    (h : List.IsChain (· ≥ ·) (a :: l)) {x : ℕ} (hx : x ∈ l) : x ≤ a :=
  ((isChain_ge_cons_iff_forall a l).1 h).1 x hx

/-- Decomposition of a nonincreasing chain at two adjacent entries. -/
theorem isChain_ge_append_cons_cons (l₁ l₂ : List ℕ) (a b : ℕ) :
    List.IsChain (· ≥ ·) (l₁ ++ a :: b :: l₂) ↔
      List.IsChain (· ≥ ·) (l₁ ++ [a]) ∧ a ≥ b ∧
        List.IsChain (· ≥ ·) (b :: l₂) :=
  List.isChain_append_cons_cons

/-- A little-endian nonincreasing chain is a most-significant-first
nondecreasing chain after reversal. -/
theorem isChain_ge_iff_reverse_le (l : List ℕ) :
    List.IsChain (· ≥ ·) l ↔ List.IsChain (· ≤ ·) l.reverse :=
  List.isChain_reverse.symm

/-! ### The `Rise` hypothesis, digit bounds, and left-to-right form -/

/-- `hyp_digits_iff`: the `H1` square-chain hypothesis is exactly a bound of
`n % 10 - 1` on all higher digits together with the chain condition on those
higher digits. -/
theorem hyp_digits_iff (n : ℕ) :
    List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10)) ↔
      (∀ x ∈ Nat.digits 10 (n / 10), x ≤ n % 10 - 1) ∧
        List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10)) :=
  isChain_ge_cons_iff_forall _ _

/-- `hyp_digits_iff` specialized to `n = m^2`. -/
theorem hyp_digits_iff_sq (m : ℕ) :
    List.IsChain (· ≥ ·) ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10)) ↔
      (∀ x ∈ Nat.digits 10 (m ^ 2 / 10), x ≤ m ^ 2 % 10 - 1) ∧
        List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2 / 10)) :=
  hyp_digits_iff (m ^ 2)

/-- `Rise n` expressed by a digit bound and a chain on the higher digits. -/
theorem rise_iff (n : ℕ) :
    Rise n ↔
      (∀ x ∈ Nat.digits 10 (n / 10), x ≤ n % 10 - 1) ∧
        List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10)) :=
  hyp_digits_iff n

/-- Every higher digit of `n` is at most `n % 10 - 1` under `Rise n`. -/
theorem rise_all_tail_digits_le (n : ℕ) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), x ≤ n % 10 - 1 :=
  ((rise_iff n).1 h).1

/-- The higher digits of a non-vanishing number satisfying `Rise` are in fact
strictly smaller than its units digit. In particular the units digit is
nonzero. -/
theorem rise_units_ne_zero (n : ℕ) (hn : n ≠ 0) (h : Rise n) :
    n % 10 ≠ 0 := by
  intro h0
  have hle : ∀ x ∈ Nat.digits 10 (n / 10), x ≤ 0 := by
    intro x hx
    have hxle := rise_all_tail_digits_le n h x hx
    omega
  have hq : n / 10 = 0 := by
    by_contra hq
    have hne : Nat.digits 10 (n / 10) ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr hq
    have hmem : (Nat.digits 10 (n / 10)).getLast hne ∈ Nat.digits 10 (n / 10) :=
      List.getLast_mem hne
    have hlast0 : (Nat.digits 10 (n / 10)).getLast hne = 0 := by
      have := hle _ hmem
      omega
    have hlastpos : (Nat.digits 10 (n / 10)).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 hq
    exact hlastpos hlast0
  have hm := Nat.mod_add_div n 10
  rw [hq, h0] at hm
  omega

/-- Under `Rise n` with `n ≠ 0`, every higher digit is strictly less than the
units digit `n % 10`. -/
theorem rise_imp_tail_lt (n : ℕ) (hn : n ≠ 0) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), x < n % 10 := by
  intro x hx
  have h0 := rise_units_ne_zero n hn h
  have hxle := rise_all_tail_digits_le n h x hx
  omega

/-- The `Rise` hypothesis implies the digits of `n` (little-endian) form a
nonincreasing chain, i.e. the ordinary strongly-sorted condition. -/
theorem sorted_of_rise (n : ℕ) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 n) := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    cases htail : Nat.digits 10 (n / 10) with
    | nil => exact List.isChain_singleton _
    | cons x xs =>
      unfold Rise at h
      rw [htail] at h
      rw [List.isChain_cons_cons] at h
      rw [List.isChain_cons_cons]
      exact ⟨by omega, h.2⟩

/-- Left-to-right (most-significant-first) digit monotonicity of `n`. -/
private def DigitsNondec (n : ℕ) : Prop :=
  List.IsChain (· ≤ ·) (Nat.digits 10 n).reverse

theorem digitsNondec_iff (n : ℕ) :
    DigitsNondec n ↔ List.IsChain (· ≥ ·) (Nat.digits 10 n) :=
  (isChain_ge_iff_reverse_le _).symm

/-- `Rise n` implies the most-significant-first digits of `n` are
nondecreasing. -/
theorem rise_imp_digitsNondec (n : ℕ) (h : Rise n) : DigitsNondec n :=
  (digitsNondec_iff n).2 (sorted_of_rise n h)

theorem digits_reverse_eq_tail_append (n : ℕ) (hn : n ≠ 0) :
    (Nat.digits 10 n).reverse =
      (Nat.digits 10 (n / 10)).reverse ++ [n % 10] := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.reverse_cons]

/-- Under `Rise n`, the most-significant-first digit list is a nondecreasing
chain `l` followed by the units digit `n % 10`, and every entry of `l` is
strictly smaller than that units digit: a strict increase at the last
(units) step. -/
theorem rise_imp_reverse_strict_last (n : ℕ) (hn : n ≠ 0) (h : Rise n) :
    ∃ l : List ℕ,
      (Nat.digits 10 n).reverse = l ++ [n % 10] ∧
        List.IsChain (· ≤ ·) l ∧ ∀ x ∈ l, x < n % 10 := by
  refine ⟨(Nat.digits 10 (n / 10)).reverse,
    digits_reverse_eq_tail_append n hn, ?_, ?_⟩
  · have ht := ((rise_iff n).1 h).2
    exact (isChain_ge_iff_reverse_le _).1 ht
  · intro x hx
    have hx' : x ∈ Nat.digits 10 (n / 10) := by
      rw [← List.mem_reverse]
      exact hx
    exact rise_imp_tail_lt n hn h x hx'

/-! ### Units digit `1` vacuity and units digit `9` non-vacuity -/

/-- If the units digit is `1`, the `Rise` hypothesis forces the whole number
to be `1`. -/
theorem eq_one_of_rise_units_one (n : ℕ) (h : Rise n) (h1 : n % 10 = 1) :
    n = 1 := by
  have hle : ∀ x ∈ Nat.digits 10 (n / 10), x ≤ 0 := by
    intro x hx
    have hxle := rise_all_tail_digits_le n h x hx
    omega
  have hnil : Nat.digits 10 (n / 10) = [] := by
    by_contra hne
    have hmem : (Nat.digits 10 (n / 10)).getLast hne ∈ Nat.digits 10 (n / 10) :=
      List.getLast_mem hne
    have hlast0 : (Nat.digits 10 (n / 10)).getLast hne = 0 := by
      have := hle _ hmem
      omega
    have hlastpos : (Nat.digits 10 (n / 10)).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 10 (Nat.digits_ne_nil_iff_ne_zero.mp hne)
    exact hlastpos hlast0
  have hq : n / 10 = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hnil
  have hm := Nat.mod_add_div n 10
  rw [hq] at hm
  omega

/-- Units digit `1` for a square under `Rise` forces the square to be `1`. -/
theorem sq_eq_one_of_rise_units_one (m : ℕ) (h : Rise (m ^ 2))
    (h1 : m ^ 2 % 10 = 1) : m ^ 2 = 1 :=
  eq_one_of_rise_units_one (m ^ 2) h h1

/-- Units digit `1` for a square under `Rise` forces the root to be `1`. -/
theorem m_eq_one_of_rise_units_one (m : ℕ) (h : Rise (m ^ 2))
    (h1 : m ^ 2 % 10 = 1) : m = 1 := by
  have hs : m ^ 2 = 1 := sq_eq_one_of_rise_units_one m h h1
  have hm2 : m < 2 := by
    by_contra hm
    have hge : 2 ≤ m := by omega
    have := Nat.pow_le_pow_left hge 2
    omega
  interval_cases m <;> simp_all

/-- Units digit `9` does *not* force the higher digits of the square to
vanish: `13^2 = 169`. -/
theorem units_nine_not_force_vanish :
    (13 ^ 2) % 10 = 9 ∧
      List.IsChain (· ≥ ·) ((13 ^ 2 % 10 - 1) :: Nat.digits 10 (13 ^ 2 / 10)) ∧
      Nat.digits 10 (13 ^ 2) ≠ [9] := by
  decide

/-- `m = 83` is a counterexample to the unthresholded `H1` implication:
`83^2 = 6889` satisfies the `Rise` chain, while `83` is not strongly sorted. -/
theorem unthresholded_H1_false_at_83 :
    (83 ^ 2) % 10 ≠ 0 ∧
      List.IsChain (· ≥ ·) ((83 ^ 2 % 10 - 1) :: Nat.digits 10 (83 ^ 2 / 10)) ∧
      ¬ List.IsChain (· ≥ ·) (Nat.digits 10 83) := by
  decide

/-! ### `Nat.digits` length and zero-quotient lemmas -/

theorem digits_length_le_of_lt_pow {n k : ℕ} (h : n < 10 ^ k) :
    (Nat.digits 10 n).length ≤ k :=
  (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 h

theorem lt_pow_of_digits_length_le {n k : ℕ}
    (h : (Nat.digits 10 n).length ≤ k) : n < 10 ^ k :=
  (Nat.digits_length_le_iff (by decide : 1 < 10) n).1 h

theorem pow_le_of_lt_digits_length {n k : ℕ}
    (h : k < (Nat.digits 10 n).length) : 10 ^ k ≤ n :=
  (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 h

theorem lt_digits_length_of_pow_le {n k : ℕ} (h : 10 ^ k ≤ n) :
    k < (Nat.digits 10 n).length :=
  (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 h

/-- A square has at most twice as many decimal digits as its root. -/
theorem digits_length_sq_le (m : ℕ) :
    (Nat.digits 10 (m ^ 2)).length ≤ 2 * (Nat.digits 10 m).length := by
  by_cases hm : m = 0
  · subst m
    simp
  have hmlt : m < 10 ^ (Nat.digits 10 m).length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) m).1 le_rfl
  have hsq : m ^ 2 < (10 ^ (Nat.digits 10 m).length) ^ 2 := by
    nlinarith [Nat.zero_le m]
  have hlt : m ^ 2 < 10 ^ (2 * (Nat.digits 10 m).length) := by
    calc m ^ 2 < (10 ^ (Nat.digits 10 m).length) ^ 2 := hsq
      _ = 10 ^ (2 * (Nat.digits 10 m).length) := by
        rw [← pow_mul, mul_comm (Nat.digits 10 m).length 2]
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) (m ^ 2)).2 hlt

/-- A nonzero square has at least `2d - 1` decimal digits when `m` has `d`. -/
theorem digits_length_sq_ge (m : ℕ) (hm : m ≠ 0) :
    2 * (Nat.digits 10 m).length - 1 ≤ (Nat.digits 10 (m ^ 2)).length := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hlen : (Nat.digits 10 m).length ≠ 0 := by
    intro h0
    exact hne (List.length_eq_zero_iff.mp h0)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hlen
  rw [hd]
  have hpow : 10 ^ d ≤ m :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) m).1 (by omega)
  have hsq : 10 ^ (2 * d) ≤ m ^ 2 := by
    calc 10 ^ (2 * d) = (10 ^ d) ^ 2 := by
          rw [← pow_mul, mul_comm 2 d]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hpow 2
  have hlt : 2 * d < (Nat.digits 10 (m ^ 2)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) (m ^ 2)).2 hsq
  omega

/-- If `m^2 / 10 = 0` then `m^2 < 10`. -/
theorem sq_lt_ten_of_div10_zero {m : ℕ} (h : m ^ 2 / 10 = 0) : m ^ 2 < 10 := by
  have hm := Nat.mod_add_div (m ^ 2) 10
  rw [h] at hm
  have hmod := Nat.mod_lt (m ^ 2) (by decide : 0 < 10)
  omega

/-- If `m^2 / 10 = 0` then `m ≤ 3`. -/
theorem le_three_of_sq_div10_zero {m : ℕ} (h : m ^ 2 / 10 = 0) : m ≤ 3 := by
  have hlt := sq_lt_ten_of_div10_zero h
  by_contra hm
  have hge : 4 ≤ m := by omega
  have := Nat.pow_le_pow_left hge 2
  omega

/-- If `m^2 / 10 = 0`, then `m ∈ {0,1,2,3}` and `m^2 ∈ {0,1,4,9}`; no digit
chain hypothesis is needed. -/
theorem m_cases_of_sq_div10_zero {m : ℕ} (h : m ^ 2 / 10 = 0) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  have hm := le_three_of_sq_div10_zero h
  interval_cases m <;> simp

/-- The `H1`-relevant version of `m_cases_of_sq_div10_zero`, with the
nonzero-units hypothesis `m % 10 ≠ 0` excluding `m = 0`. -/
theorem m_cases_of_sq_div10_zero_units_ne_zero {m : ℕ}
    (h : m ^ 2 / 10 = 0) (hm0 : m % 10 ≠ 0) :
    m = 1 ∨ m = 2 ∨ m = 3 := by
  rcases m_cases_of_sq_div10_zero h with rfl | rfl | rfl | rfl
  · simp at hm0
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- If `m^2 / 10 = 0` and the square ends in `1`, the square is `1`. -/
theorem sq_eq_one_of_div10_zero_units_one {m : ℕ}
    (hdiv : m ^ 2 / 10 = 0) (h1 : m ^ 2 % 10 = 1) : m ^ 2 = 1 := by
  have hm := Nat.mod_add_div (m ^ 2) 10
  rw [hdiv, h1] at hm
  omega

/-- Under the `H1` range condition `125167 < m`, `m` has at least six decimal
digits (and `m^2` at least eleven). -/
theorem digits_length_of_gt_125167 (m : ℕ) (hm : 125167 < m) :
    5 < (Nat.digits 10 m).length := by
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) m).2
  norm_num
  omega

theorem digits_length_sq_of_gt_125167 (m : ℕ) (hm : 125167 < m) :
    10 < (Nat.digits 10 (m ^ 2)).length := by
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) (m ^ 2)).2
  have h100 : 100000 ≤ m := by omega
  have hsq : 100000 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h100 2
  norm_num at hsq ⊢
  exact hsq


/-! ### Infinite subcases of `H1`: families `33...34`, `33...35`, `16...67`

An exhaustive finite scan found that every hypothesis hit above
`125167` up to `10^8` lies in one of four families.  We formalize here all
four of these as genuine infinite families, proving for each both
the `H1` square-digit hypothesis (`*_rise`) and the sorted-root conclusion
(`*_sorted`).  The fourth family (`3^a 6^b 7`, i.e. little-endian
`7 :: replicate b 6 ++ replicate a 3`) is formalized in the final section
below as `famD`.
-/

lemma isChain_ge_replicate (d k : ℕ) :
    List.IsChain (· ≥ ·) (List.replicate k d) :=
  List.isChain_replicate_of_rel (r := (· ≥ ·)) k (le_refl d)

lemma isChain_ge_replicate_append_replicate (d e k l : ℕ) (he : e ≤ d) :
    List.IsChain (· ≥ ·) (List.replicate k d ++ List.replicate l e) := by
  induction k with
  | zero => simpa using isChain_ge_replicate e l
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · exact ih

/-! ### Repunits and repeated digits -/

/-- Decimal repunit with `k` ones. -/
private def R (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

lemma R_succ (k : ℕ) : R (k + 1) = 1 + 10 * R k := by
  simp [R, List.replicate_succ, Nat.ofDigits_cons]

lemma nine_mul_R_add_one (k : ℕ) : 9 * R k + 1 = 10 ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [R_succ, pow_succ]
    omega

lemma ofDigits_replicate_eq_mul_R (d k : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, R_succ]
    ring

/-! ### Infinite family A: `m = 33...34` -/

private def famA (a : ℕ) : ℕ := Nat.ofDigits 10 (4 :: List.replicate a 3)

private def famASqDigits (a : ℕ) : List ℕ :=
  6 :: (List.replicate a 5 ++ List.replicate (a + 1) 1)

lemma famA_three_mul (a : ℕ) : 3 * famA a = 10 ^ (a + 1) + 2 := by
  have h := rep_three a
  simp only [famA, Nat.ofDigits_cons]
  rw [pow_succ]
  omega

lemma famA_sq_ofDigits (a : ℕ) :
    famA a ^ 2 = Nat.ofDigits 10 (famASqDigits a) := by
  have h3 : 3 * famA a = 10 ^ (a + 1) + 2 := famA_three_mul a
  have hR : 9 * R a + 1 = 10 ^ a := nine_mul_R_add_one a
  have hR1 : 9 * R (a + 1) + 1 = 10 ^ (a + 1) := nine_mul_R_add_one (a + 1)
  have hpow : 10 ^ (a + 1) = 10 * 10 ^ a := by rw [pow_succ]; ring
  have hLexpand : Nat.ofDigits 10 (famASqDigits a) =
      6 + 10 * (5 * R a + 10 ^ a * R (a + 1)) := by
    rw [famASqDigits, Nat.ofDigits_cons, Nat.ofDigits_append]
    simp only [List.length_replicate]
    rw [ofDigits_replicate_eq_mul_R, ofDigits_replicate_eq_mul_R]
    simp
  have hL : 9 * Nat.ofDigits 10 (famASqDigits a) =
      (10 ^ (a + 1) + 2) ^ 2 := by
    rw [hLexpand]
    nlinarith [hR, hR1, hpow]
  have hsq : 9 * famA a ^ 2 = 9 * Nat.ofDigits 10 (famASqDigits a) := by
    nlinarith [h3, hL]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hsq

lemma famA_sq_digits (a : ℕ) :
    Nat.digits 10 (famA a ^ 2) = famASqDigits a := by
  rw [famA_sq_ofDigits]
  refine Nat.digits_ofDigits 10 (by decide) (famASqDigits a) ?_ ?_
  · intro d hd
    simp only [famASqDigits, List.mem_cons, List.mem_append, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ famASqDigits a, x ≠ 0 := by
      intro x hx
      simp only [famASqDigits, List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hnz _ hmem hz

lemma famA_rise (a : ℕ) : Rise (famA a ^ 2) := by
  unfold Rise
  have hdig := famA_sq_digits a
  have hpos : 0 < famA a := by
    simp only [famA, Nat.ofDigits_cons]
    omega
  have hne : famA a ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (by omega)
  have hdecomp := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hne
  rw [hdig] at hdecomp
  have hp := List.cons.inj hdecomp
  rw [← hp.1, ← hp.2]
  show List.IsChain (· ≥ ·)
    (5 :: (List.replicate a 5 ++ List.replicate (a + 1) 1))
  rw [isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact isChain_ge_replicate_append_replicate 5 1 a (a + 1) (by omega)


/-! ### Infinite family B: `m = 33...35` -/

private def famB (a : ℕ) : ℕ := Nat.ofDigits 10 (5 :: List.replicate a 3)

private def famBSqDigits (a : ℕ) : List ℕ :=
  5 :: (List.replicate (a + 1) 2 ++ List.replicate a 1)

lemma famB_three_mul (a : ℕ) : 3 * famB a = 10 ^ (a + 1) + 5 := by
  have h := rep_three a
  simp only [famB, Nat.ofDigits_cons]
  rw [pow_succ]
  omega

lemma famB_sq_ofDigits (a : ℕ) :
    famB a ^ 2 = Nat.ofDigits 10 (famBSqDigits a) := by
  have h3 : 3 * famB a = 10 ^ (a + 1) + 5 := famB_three_mul a
  have hR : 9 * R a + 1 = 10 ^ a := nine_mul_R_add_one a
  have hR1 : 9 * R (a + 1) + 1 = 10 ^ (a + 1) := nine_mul_R_add_one (a + 1)
  have hpow : 10 ^ (a + 1) = 10 * 10 ^ a := by rw [pow_succ]; ring
  have hLexpand : Nat.ofDigits 10 (famBSqDigits a) =
      5 + 10 * (2 * R (a + 1) + 10 ^ (a + 1) * R a) := by
    rw [famBSqDigits, Nat.ofDigits_cons, Nat.ofDigits_append]
    simp only [List.length_replicate]
    rw [ofDigits_replicate_eq_mul_R, ofDigits_replicate_eq_mul_R]
    simp
  have hL : 9 * Nat.ofDigits 10 (famBSqDigits a) =
      (10 ^ (a + 1) + 5) ^ 2 := by
    rw [hLexpand]
    nlinarith [hR, hR1, hpow]
  have hsq : 9 * famB a ^ 2 = 9 * Nat.ofDigits 10 (famBSqDigits a) := by
    nlinarith [h3, hL]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hsq

lemma famB_sq_digits (a : ℕ) :
    Nat.digits 10 (famB a ^ 2) = famBSqDigits a := by
  rw [famB_sq_ofDigits]
  refine Nat.digits_ofDigits 10 (by decide) (famBSqDigits a) ?_ ?_
  · intro d hd
    simp only [famBSqDigits, List.mem_cons, List.mem_append, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ famBSqDigits a, x ≠ 0 := by
      intro x hx
      simp only [famBSqDigits, List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hnz _ hmem hz

lemma famB_rise (a : ℕ) : Rise (famB a ^ 2) := by
  unfold Rise
  have hdig := famB_sq_digits a
  have hpos : 0 < famB a := by
    simp only [famB, Nat.ofDigits_cons]
    omega
  have hne : famB a ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hdecomp := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hne
  rw [hdig] at hdecomp
  have hp := List.cons.inj hdecomp
  rw [← hp.1, ← hp.2]
  show List.IsChain (· ≥ ·)
    (4 :: (List.replicate (a + 1) 2 ++ List.replicate a 1))
  rw [isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact isChain_ge_replicate_append_replicate 2 1 (a + 1) a (by omega)

/-! ### Infinite family C: `m = 16...67` -/

private def famC (a : ℕ) : ℕ :=
  Nat.ofDigits 10 (7 :: (List.replicate a 6 ++ [1]))

private def famCSqDigits (a : ℕ) : List ℕ :=
  9 :: (List.replicate (a + 1) 8 ++ List.replicate a 7 ++ [2])

lemma famC_three_mul (a : ℕ) : 3 * famC a = 5 * 10 ^ (a + 1) + 1 := by
  have hR : 9 * R a + 1 = 10 ^ a := nine_mul_R_add_one a
  have hpow : 10 ^ (a + 1) = 10 * 10 ^ a := by rw [pow_succ]; ring
  simp only [famC, Nat.ofDigits_cons, Nat.ofDigits_append,
    Nat.ofDigits_nil, ofDigits_replicate_eq_mul_R]
  simp only [List.length_replicate, Nat.pow_succ]
  nlinarith [hR, hpow]

lemma famC_sq_ofDigits (a : ℕ) :
    famC a ^ 2 = Nat.ofDigits 10 (famCSqDigits a) := by
  have h3 : 3 * famC a = 5 * 10 ^ (a + 1) + 1 := famC_three_mul a
  have hR : 9 * R a + 1 = 10 ^ a := nine_mul_R_add_one a
  have hR1 : 9 * R (a + 1) + 1 = 10 ^ (a + 1) := nine_mul_R_add_one (a + 1)
  have hpow : 10 ^ (a + 1) = 10 * 10 ^ a := by rw [pow_succ]; ring
  have hpow2 : 10 ^ (a + 2) = 100 * 10 ^ a := by
    have : a + 2 = (a + 1) + 1 := by omega
    rw [this, pow_succ, hpow]; ring
  have hLexpand : Nat.ofDigits 10 (famCSqDigits a) =
      9 + 10 * (8 * R (a + 1) +
        10 ^ (a + 1) * (7 * R a + 10 ^ a * 2)) := by
    rw [famCSqDigits, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_append]
    simp only [List.length_replicate, List.length_append]
    rw [ofDigits_replicate_eq_mul_R, ofDigits_replicate_eq_mul_R,
      Nat.ofDigits_singleton]
    ring
  have hL : 9 * Nat.ofDigits 10 (famCSqDigits a) =
      (5 * 10 ^ (a + 1) + 1) ^ 2 := by
    rw [hLexpand]
    nlinarith [hR, hR1, hpow]
  have hsq : 9 * famC a ^ 2 = 9 * Nat.ofDigits 10 (famCSqDigits a) := by
    nlinarith [h3, hL]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hsq

lemma famC_sq_digits (a : ℕ) :
    Nat.digits 10 (famC a ^ 2) = famCSqDigits a := by
  rw [famC_sq_ofDigits]
  refine Nat.digits_ofDigits 10 (by decide) (famCSqDigits a) ?_ ?_
  · intro d hd
    simp only [famCSqDigits, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ famCSqDigits a, x ≠ 0 := by
      intro x hx
      simp only [famCSqDigits, List.mem_cons, List.mem_append, List.mem_replicate,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> decide
    exact hnz _ hmem hz

lemma isChain_ge_replicate_append_replicate_append_replicate
    (d e f k l m : ℕ) (he : e ≤ d) (hf : f ≤ e) :
    List.IsChain (· ≥ ·)
      (List.replicate k d ++ List.replicate l e ++ List.replicate m f) := by
  induction k with
  | zero =>
    simpa using isChain_ge_replicate_append_replicate e f l m hf
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    show List.IsChain (· ≥ ·)
      (d :: ((List.replicate k d ++ List.replicate l e) ++
        List.replicate m f))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact ih

lemma famC_rise (a : ℕ) : Rise (famC a ^ 2) := by
  unfold Rise
  have hdig := famC_sq_digits a
  have hpos : 0 < famC a := by
    simp only [famC, Nat.ofDigits_cons, Nat.ofDigits_append,
      Nat.ofDigits_nil, List.length_replicate,
      ofDigits_replicate_eq_mul_R]
    omega
  have hne : famC a ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hdecomp := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hne
  rw [hdig] at hdecomp
  have hp := List.cons.inj hdecomp
  rw [← hp.1, ← hp.2]
  show List.IsChain (· ≥ ·)
    (8 :: (List.replicate (a + 1) 8 ++ List.replicate a 7 ++ [2]))
  rw [isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl <;> omega
  · have h := isChain_ge_replicate_append_replicate_append_replicate
      8 7 2 (a + 1) a 1 (by omega) (by omega)
    simpa using h


/-! ### Sorted root digits of the three infinite families -/

lemma famA_digits (a : ℕ) :
    Nat.digits 10 (famA a) = 4 :: List.replicate a 3 := by
  unfold famA
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ (4 :: List.replicate a 3 : List ℕ), x ≠ 0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> decide
    exact hnz _ hmem hz

lemma famA_sorted (a : ℕ) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (famA a)) := by
  rw [famA_digits, isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    omega
  · exact isChain_ge_replicate 3 a

lemma famB_digits (a : ℕ) :
    Nat.digits 10 (famB a) = 5 :: List.replicate a 3 := by
  unfold famB
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ (5 :: List.replicate a 3 : List ℕ), x ≠ 0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> decide
    exact hnz _ hmem hz

lemma famB_sorted (a : ℕ) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (famB a)) := by
  rw [famB_digits, isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    omega
  · exact isChain_ge_replicate 3 a

lemma famC_digits (a : ℕ) :
    Nat.digits 10 (famC a) = 7 :: (List.replicate a 6 ++ [1]) := by
  unfold famC
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd
    rcases hd with rfl | (⟨_, rfl⟩ | rfl) <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ (7 :: (List.replicate a 6 ++ [1]) : List ℕ), x ≠ 0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (⟨_, rfl⟩ | rfl) <;> decide
    exact hnz _ hmem hz

lemma famC_sorted (a : ℕ) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (famC a)) := by
  rw [famC_digits, isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) <;> omega
  · simpa using isChain_ge_replicate_append_replicate 6 1 a 1 (by omega)

/-! ### Infinite family D: `m = 3^a 6^b 7` (little-endian `7 :: replicate b 6 ++ replicate a 3`) -/

private def famD (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 (7 :: (List.replicate b 6 ++ List.replicate a 3))

lemma famD_three_mul (a b : ℕ) :
    3 * famD a b = 10 ^ (a + b + 1) + 10 ^ (b + 1) + 1 := by
  have h3 : 3 * (3 * R a) + 1 = 10 ^ a := by
    rw [← ofDigits_replicate_eq_mul_R 3 a]
    exact rep_three a
  have h6 : 3 * (6 * R b) + 2 = 2 * 10 ^ b := by
    rw [← ofDigits_replicate_eq_mul_R 6 b]
    exact rep_six b
  have hpow : 10 ^ (b + 1) = 10 * 10 ^ b := by rw [pow_succ]; ring
  have hpow2 : 10 ^ (a + b + 1) = 10 ^ (b + 1) * 10 ^ a := by
    rw [← pow_add]
    congr 1
    omega
  simp only [famD, Nat.ofDigits_cons, Nat.ofDigits_append,
    List.length_replicate, ofDigits_replicate_eq_mul_R]
  nlinarith [h3, h6, hpow, hpow2]

lemma famD_digits (a b : ℕ) :
    Nat.digits 10 (famD a b) = 7 :: (List.replicate b 6 ++ List.replicate a 3) := by
  unfold famD
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hd
    rcases hd with rfl | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> decide
  · intro hne hz
    have hmem := List.getLast_mem hne
    have hnz : ∀ x ∈ (7 :: (List.replicate b 6 ++ List.replicate a 3) : List ℕ), x ≠ 0 := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> decide
    exact hnz _ hmem hz

lemma famD_sorted (a b : ℕ) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (famD a b)) := by
  rw [famD_digits, isChain_ge_cons_iff_forall]
  constructor
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · exact isChain_ge_replicate_append_replicate 6 3 b a (by omega)

/-- Square digit list of `famD a b`, in little-endian order. -/
private def famDSqDigits (a b : ℕ) : List ℕ :=
  if b < a then
    9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
      List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
      List.replicate a 1)
  else if a < b then
    9 :: (List.replicate b 8 ++ List.replicate a 6 ++
      List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
      List.replicate a 1)
  else
    9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
      List.replicate a 3 ++ List.replicate a 1)

lemma famDSqDigits_of_b_lt_a (a b : ℕ) (h : b < a) :
    famDSqDigits a b =
      9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1) := by
  simp [famDSqDigits, h]

lemma famDSqDigits_of_a_lt_b (a b : ℕ) (h : a < b) :
    famDSqDigits a b =
      9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1) := by
  have h1 : ¬ b < a := by omega
  simp [famDSqDigits, h, h1]

lemma famDSqDigits_of_eq (a b : ℕ) (h : a = b) :
    famDSqDigits a b =
      9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1) := by
  have h1 : ¬ b < a := by omega
  have h2 : ¬ a < b := by omega
  simp [famDSqDigits, h1, h2]

lemma R_cast_rat (k : ℕ) :
    ((R k : ℕ) : ℚ) = (((10 : ℚ) ^ k - 1) / 9) := by
  have h := nine_mul_R_add_one k
  have hq : (9 : ℚ) * (R k : ℚ) + 1 = (10 : ℚ) ^ k := by
    exact_mod_cast h
  rw [eq_div_iff (by norm_num : (9 : ℚ) ≠ 0)]
  linarith

lemma famD_sq_ofDigits_gt (a b : ℕ) (h : b < a) :
    famD a b ^ 2 = Nat.ofDigits 10 (famDSqDigits a b) := by
  rw [famDSqDigits_of_b_lt_a a b h]
  have h3 : 3 * famD a b = 10 ^ (a + b + 1) + 10 ^ (b + 1) + 1 :=
    famD_three_mul a b
  have hLexpand : Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1)) =
      9 + 10 * (8 * R b + 10 ^ b * (6 * R (b + 1) +
        10 ^ (b + 1) * (5 * R (a - b - 1) +
        10 ^ (a - b - 1) * (3 * R (b + 1) + 10 ^ (b + 1) * R a)))) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate,
      List.length_append, ofDigits_replicate_eq_mul_R]
    ring
  have hLq : (Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1)) : ℚ) =
      9 + 10 * (8 * (R b : ℚ) + (10 : ℚ) ^ b * (6 * (R (b + 1) : ℚ) +
        (10 : ℚ) ^ (b + 1) * (5 * (R (a - b - 1) : ℚ) +
        (10 : ℚ) ^ (a - b - 1) * (3 * (R (b + 1) : ℚ) +
        (10 : ℚ) ^ (b + 1) * (R a : ℚ))))) := by
    exact_mod_cast hLexpand
  have hpow_b1_q : (10 : ℚ) ^ (b + 1) = 10 * (10 : ℚ) ^ b := by
    rw [pow_succ]; ring
  have hsplit : a = (b + 1) + (a - b - 1) := by omega
  have hpow_a_q : (10 : ℚ) ^ a = (10 : ℚ) ^ (b + 1) * (10 : ℚ) ^ (a - b - 1) := by
    rw [← pow_add, ← hsplit]
  have hpow_ab_q : (10 : ℚ) ^ (a + b + 1) = (10 : ℚ) ^ a * (10 : ℚ) ^ (b + 1) := by
    rw [← pow_add]
    congr 1
  have hmain : (9 : ℚ) * (Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1)) : ℚ) =
      (((10 : ℚ) ^ (a + b + 1) + (10 : ℚ) ^ (b + 1) + 1) ^ 2) := by
    rw [hLq, R_cast_rat b, R_cast_rat (b + 1), R_cast_rat (a - b - 1),
      R_cast_rat a]
    rw [hpow_ab_q, hpow_a_q, hpow_b1_q]
    field_simp
    ring
  have hcast : ((9 * famD a b ^ 2 : ℕ) : ℚ) = ((9 * Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1)) : ℕ) : ℚ) := by
    push_cast
    have h3q : (3 : ℚ) * (famD a b : ℚ) =
        ((10 : ℚ) ^ (a + b + 1) + (10 : ℚ) ^ (b + 1) + 1) := by
      exact_mod_cast h3
    nlinarith [h3q, hmain]
  have hnat : 9 * famD a b ^ 2 = 9 * Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1)) := Nat.cast_injective hcast
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hnat


lemma famD_sq_ofDigits_eq (a : ℕ) :
    famD a a ^ 2 = Nat.ofDigits 10 (famDSqDigits a a) := by
  rw [famDSqDigits_of_eq a a rfl]
  have h3 : 3 * famD a a = 10 ^ (a + a + 1) + 10 ^ (a + 1) + 1 :=
    famD_three_mul a a
  have hLexpand : Nat.ofDigits 10
      (9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1)) =
      9 + 10 * (8 * R a + 10 ^ a * (6 * R a + 10 ^ a *
        (4 + 10 * (3 * R a + 10 ^ a * R a)))) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
      List.length_replicate, List.length_append, List.length_cons,
      List.length_nil, ofDigits_replicate_eq_mul_R]
    ring
  have hLq : (Nat.ofDigits 10
      (9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1)) : ℚ) =
      9 + 10 * (8 * (R a : ℚ) + (10 : ℚ) ^ a * (6 * (R a : ℚ) +
        (10 : ℚ) ^ a * (4 + 10 * (3 * (R a : ℚ) + (10 : ℚ) ^ a * (R a : ℚ))))) := by
    exact_mod_cast hLexpand
  have hpow_a1 : (10 : ℚ) ^ (a + 1) = 10 * (10 : ℚ) ^ a := by
    rw [pow_succ]; ring
  have hpow_2a1 : (10 : ℚ) ^ (a + a + 1) =
      (10 : ℚ) ^ a * (10 : ℚ) ^ (a + 1) := by
    rw [show a + a + 1 = a + (a + 1) by omega, pow_add]
  have hmain : (9 : ℚ) * (Nat.ofDigits 10
      (9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1)) : ℚ) =
      (((10 : ℚ) ^ (a + a + 1) + (10 : ℚ) ^ (a + 1) + 1) ^ 2) := by
    rw [hLq]
    simp only [R_cast_rat]
    rw [hpow_2a1, hpow_a1]
    field_simp
    ring
  have hcast : ((9 * famD a a ^ 2 : ℕ) : ℚ) = ((9 * Nat.ofDigits 10
      (9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1)) : ℕ) : ℚ) := by
    push_cast
    have h3q : (3 : ℚ) * (famD a a : ℚ) =
        ((10 : ℚ) ^ (a + a + 1) + (10 : ℚ) ^ (a + 1) + 1) := by
      exact_mod_cast h3
    nlinarith [h3q, hmain]
  have hnat : 9 * famD a a ^ 2 = 9 * Nat.ofDigits 10
      (9 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1)) := Nat.cast_injective hcast
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hnat

lemma famD_sq_ofDigits_lt (a b : ℕ) (h : a < b) :
    famD a b ^ 2 = Nat.ofDigits 10 (famDSqDigits a b) := by
  rw [famDSqDigits_of_a_lt_b a b h]
  have h3 : 3 * famD a b = 10 ^ (a + b + 1) + 10 ^ (b + 1) + 1 :=
    famD_three_mul a b
  have hLexpand : Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1)) =
      9 + 10 * (8 * R b + 10 ^ b * (6 * R a + 10 ^ a *
        (4 * R (b - a + 1) + 10 ^ (b - a + 1) *
          (3 * R a + 10 ^ a * R a)))) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate,
      List.length_append, ofDigits_replicate_eq_mul_R]
    ring
  have hLq : (Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1)) : ℚ) =
      9 + 10 * (8 * (R b : ℚ) + (10 : ℚ) ^ b * (6 * (R a : ℚ) +
        (10 : ℚ) ^ a * (4 * (R (b - a + 1) : ℚ) +
        (10 : ℚ) ^ (b - a + 1) * (3 * (R a : ℚ) +
        (10 : ℚ) ^ a * (R a : ℚ))))) := by
    exact_mod_cast hLexpand
  have hsplit : b = a + (b - a) := by omega
  have hpow_b : (10 : ℚ) ^ b = (10 : ℚ) ^ a * (10 : ℚ) ^ (b - a) := by
    rw [← pow_add, ← hsplit]
  have hpow_b1 : (10 : ℚ) ^ (b + 1) = 10 * (10 : ℚ) ^ b := by
    rw [pow_succ]; ring
  have hpow_c : (10 : ℚ) ^ (b - a + 1) = 10 * (10 : ℚ) ^ (b - a) := by
    rw [pow_succ]; ring
  have hpow_ab : (10 : ℚ) ^ (a + b + 1) =
      (10 : ℚ) ^ a * (10 : ℚ) ^ (b + 1) := by
    rw [show a + b + 1 = a + (b + 1) by omega, pow_add]
  have hmain : (9 : ℚ) * (Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1)) : ℚ) =
      (((10 : ℚ) ^ (a + b + 1) + (10 : ℚ) ^ (b + 1) + 1) ^ 2) := by
    rw [hLq]
    simp only [R_cast_rat]
    rw [hpow_ab, hpow_b1, hpow_b, hpow_c]
    field_simp
    ring
  have hcast : ((9 * famD a b ^ 2 : ℕ) : ℚ) = ((9 * Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1)) : ℕ) : ℚ) := by
    push_cast
    have h3q : (3 : ℚ) * (famD a b : ℚ) =
        ((10 : ℚ) ^ (a + b + 1) + (10 : ℚ) ^ (b + 1) + 1) := by
      exact_mod_cast h3
    nlinarith [h3q, hmain]
  have hnat : 9 * famD a b ^ 2 = 9 * Nat.ofDigits 10
      (9 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1)) := Nat.cast_injective hcast
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9) hnat


lemma isChain_ge_replicate4 (d e f g k1 k2 k3 k4 : ℕ)
    (he : e ≤ d) (hf : f ≤ e) (hg : g ≤ f) :
    List.IsChain (· ≥ ·)
      (List.replicate k1 d ++ List.replicate k2 e ++
        List.replicate k3 f ++ List.replicate k4 g) := by
  induction k1 with
  | zero =>
    simpa using isChain_ge_replicate_append_replicate_append_replicate
      e f g k2 k3 k4 hf hg
  | succ k1 ih =>
    rw [List.replicate_succ, List.cons_append]
    show List.IsChain (· ≥ ·)
      (d :: (((List.replicate k1 d ++ List.replicate k2 e) ++
        List.replicate k3 f) ++ List.replicate k4 g))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact ih

lemma isChain_ge_replicate5 (d e f g h k1 k2 k3 k4 k5 : ℕ)
    (he : e ≤ d) (hf : f ≤ e) (hg : g ≤ f) (hh : h ≤ g) :
    List.IsChain (· ≥ ·)
      (List.replicate k1 d ++ List.replicate k2 e ++ List.replicate k3 f ++
        List.replicate k4 g ++ List.replicate k5 h) := by
  induction k1 with
  | zero =>
    simpa using isChain_ge_replicate4 e f g h k2 k3 k4 k5 hf hg hh
  | succ k1 ih =>
    rw [List.replicate_succ, List.cons_append]
    show List.IsChain (· ≥ ·)
      (d :: ((((List.replicate k1 d ++ List.replicate k2 e) ++
        List.replicate k3 f) ++ List.replicate k4 g) ++ List.replicate k5 h))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact ih

lemma famD_sq_ofDigits (a b : ℕ) :
    famD a b ^ 2 = Nat.ofDigits 10 (famDSqDigits a b) := by
  rcases lt_trichotomy a b with hab | heq | hba
  · exact famD_sq_ofDigits_lt a b hab
  · subst b
    exact famD_sq_ofDigits_eq a
  · exact famD_sq_ofDigits_gt a b hba

lemma famDSqDigits_lt_ten (a b : ℕ) :
    ∀ d ∈ famDSqDigits a b, d < 10 := by
  intro d hd
  unfold famDSqDigits at hd
  split_ifs at hd with h1 h2 <;>
    simp only [List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd <;>
    omega

lemma famDSqDigits_ne_zero (a b : ℕ) :
    ∀ d ∈ famDSqDigits a b, d ≠ 0 := by
  intro d hd
  unfold famDSqDigits at hd
  split_ifs at hd with h1 h2 <;>
    simp only [List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hd <;>
    omega

lemma famD_sq_digits (a b : ℕ) :
    Nat.digits 10 (famD a b ^ 2) = famDSqDigits a b := by
  rw [famD_sq_ofDigits]
  refine Nat.digits_ofDigits 10 (by decide) (famDSqDigits a b)
    (famDSqDigits_lt_ten a b) ?_
  intro hne hz
  exact famDSqDigits_ne_zero a b _ (List.getLast_mem hne) hz

lemma famD_rise (a b : ℕ) : Rise (famD a b ^ 2) := by
  unfold Rise
  have hpos : 0 < famD a b := by
    simp only [famD, Nat.ofDigits_cons]
    omega
  have hne : famD a b ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hdig := famD_sq_digits a b
  have hdecomp := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hne
  rcases lt_trichotomy a b with hab | heq | hba
  · rw [famDSqDigits_of_a_lt_b a b hab] at hdig
    rw [hdig] at hdecomp
    have hp := List.cons.inj hdecomp
    rw [← hp.1, ← hp.2]
    show List.IsChain (· ≥ ·)
      (8 :: (List.replicate b 8 ++ List.replicate a 6 ++
        List.replicate (b - a + 1) 4 ++ List.replicate a 3 ++
        List.replicate a 1))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact isChain_ge_replicate5 8 6 4 3 1 b a (b - a + 1) a a
        (by omega) (by omega) (by omega) (by omega)
  · subst b
    rw [famDSqDigits_of_eq a a rfl] at hdig
    rw [hdig] at hdecomp
    have hp := List.cons.inj hdecomp
    rw [← hp.1, ← hp.2]
    show List.IsChain (· ≥ ·)
      (8 :: (List.replicate a 8 ++ List.replicate a 6 ++ [4] ++
        List.replicate a 3 ++ List.replicate a 1))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · simpa using isChain_ge_replicate5 8 6 4 3 1 a a 1 a a
        (by omega) (by omega) (by omega) (by omega)
  · rw [famDSqDigits_of_b_lt_a a b hba] at hdig
    rw [hdig] at hdecomp
    have hp := List.cons.inj hdecomp
    rw [← hp.1, ← hp.2]
    show List.IsChain (· ≥ ·)
      (8 :: (List.replicate b 8 ++ List.replicate (b + 1) 6 ++
        List.replicate (a - b - 1) 5 ++ List.replicate (b + 1) 3 ++
        List.replicate a 1))
    rw [isChain_ge_cons_iff_forall]
    constructor
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
    · exact isChain_ge_replicate5 8 6 5 3 1 b (b + 1) (a - b - 1) (b + 1) a
        (by omega) (by omega) (by omega) (by omega)

end OMA.R_mo_461569_R2.H1Aux

/-!
Additional elementary structural lemmas for the H1 square-digit chain:
positivity of every higher digit, hence at least two units digit and
exclusion of root units digits 1 and 9.
-/

namespace OMA.R_mo_461569_R2.H1Extra

/-- In a nonincreasing chain, the last element is at most every member. -/
theorem last_le_of_mem_of_isChain_ge :
    ∀ {l : List ℕ}, ∀ (hne : l ≠ []), List.IsChain (· ≥ ·) l →
      ∀ {x : ℕ}, x ∈ l → l.getLast hne ≤ x := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hc x hx
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst x
      simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.mem_cons] at hx
      have hne' : (b :: bs) ≠ [] := by simp
      have hlast : (a :: b :: bs).getLast hne = (b :: bs).getLast hne' := by
        simp
      rw [hlast]
      rcases hx with rfl | hx
      · have hbl := ih hne' hc.2 (x := b) (by simp)
        exact le_trans hbl hc.1
      · exact ih hne' hc.2 (by simp [hx])

/-- The tail digits of a non-zero number satisfying the H1 rise condition are
all positive. -/
theorem rise_tail_digits_pos (n : ℕ) (hn : n / 10 ≠ 0)
    (h : List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))) :
    ∀ x ∈ Nat.digits 10 (n / 10), 1 ≤ x := by
  intro x hx
  have hc : List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10)) := by
    cases hd : Nat.digits 10 (n / 10) with
    | nil => exact List.isChain_nil
    | cons y ys =>
      exact (List.isChain_cons_cons.mp (by simpa [hd] using h)).2
  have hne : Nat.digits 10 (n / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : 1 ≤ (Nat.digits 10 (n / 10)).getLast hne := by
    have hpos := Nat.getLast_digit_ne_zero 10 hn
    omega
  have hle := last_le_of_mem_of_isChain_ge hne hc hx
  omega

/-- Under the rise condition with at least two digits (`n / 10 ≠ 0`), the
units digit of `n` is at least `2`. -/
theorem rise_units_ge_two (n : ℕ) (hn : n / 10 ≠ 0)
    (h : List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))) :
    2 ≤ n % 10 := by
  cases hd : Nat.digits 10 (n / 10) with
  | nil => exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn hd).elim
  | cons y ys =>
    have hne : (y :: ys) ≠ [] := by simp
    have h' : List.IsChain (· ≥ ·) ((n % 10 - 1) :: y :: ys) := by
      simpa [hd] using h
    have hrel : n % 10 - 1 ≥ y := (List.isChain_cons_cons.mp h').1
    have hy : y ∈ Nat.digits 10 (n / 10) := by simp [hd]
    have hp : 1 ≤ y := rise_tail_digits_pos n hn h y hy
    omega

/-- Under the H1 rise condition for a non-zero number with at least two
digits, the units digit cannot be `1` (it is at least `2`). -/
theorem rise_units_ne_one (n : ℕ) (hn : n / 10 ≠ 0)
    (h : List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))) :
    n % 10 ≠ 1 := by
  have := rise_units_ge_two n hn h
  omega

/-- If `m^2` satisfies the rise condition and `m^2 / 10 ≠ 0`, then
`m % 10` is neither `1` nor `9`. -/
theorem root_units_ne_one_nine (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h : List.IsChain (· ≥ ·) ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10))) :
    m % 10 ≠ 1 ∧ m % 10 ≠ 9 := by
  have hsq : m ^ 2 % 10 ≠ 1 := rise_units_ne_one (m ^ 2) hm h
  constructor
  · intro h1
    apply hsq
    simp [Nat.pow_mod, h1]
  · intro h9
    apply hsq
    simp [Nat.pow_mod, h9]

/-- Under the rise condition for `m^2` with `m^2 / 10 ≠ 0`, the units digit
of `m^2` is at least `2`, hence lies in `{4,5,6,9}` for `m % 10 ≠ 0`. -/
theorem square_units_cases (m : ℕ) (hmten : m ^ 2 / 10 ≠ 0) (hm0 : m % 10 ≠ 0)
    (h : List.IsChain (· ≥ ·) ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10))) :
    m ^ 2 % 10 = 4 ∨ m ^ 2 % 10 = 5 ∨ m ^ 2 % 10 = 6 ∨ m ^ 2 % 10 = 9 := by
  have hge := rise_units_ge_two (m ^ 2) hmten h
  have hmod : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by rw [Nat.pow_mod]
  have ht : m % 10 < 10 := Nat.mod_lt m (by decide)
  have ht0 : m % 10 ≠ 0 := hm0
  interval_cases m % 10 <;> simp_all

end OMA.R_mo_461569_R2.H1Extra

namespace OMA.R_mo_461569_R2

open OMA.R_mo_461569_R2.H1Aux

/-- Direction A of the conditional bridge: if every `H1`-admissible square above
the threshold has root digits equal to one of the four infinite families, then
`H1` holds (each family has sorted root digits). -/
theorem H1_of_family_classification
    (hclass : ∀ m : ℕ, 125167 < m → m % 10 ≠ 0 → H1Aux.Rise (m ^ 2) →
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famA a)) ∨
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famB a)) ∨
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famC a)) ∨
      (∃ a b, Nat.digits 10 m = Nat.digits 10 (H1Aux.famD a b))) :
    H1 := by
  intro m hm hm0 hrise
  rcases hclass m hm hm0 hrise with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, b, hab⟩
  · rw [ha]
    exact H1Aux.famA_sorted a
  · rw [ha]
    exact H1Aux.famB_sorted a
  · rw [ha]
    exact H1Aux.famC_sorted a
  · rw [hab]
    exact H1Aux.famD_sorted a b

/-- Direction B of the conditional bridge: assuming `H1` and the strongly
sorted classification `H2`, every `H1`-admissible square above the threshold
has root digits equal to one of the four infinite families. -/
theorem family_classification_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ m : ℕ, 125167 < m → m % 10 ≠ 0 → H1Aux.Rise (m ^ 2) →
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famA a)) ∨
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famB a)) ∨
      (∃ a, Nat.digits 10 m = Nat.digits 10 (H1Aux.famC a)) ∨
      (∃ a b, Nat.digits 10 m = Nat.digits 10 (H1Aux.famD a b)) := by
  intro m hm hm0 hrise
  have hrise_chain : List.IsChain (· ≥ ·)
      ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10)) := hrise
  have sorted : List.IsChain (· ≥ ·) (Nat.digits 10 m) :=
    h1 m hm hm0 hrise_chain
  have sorted_sq : List.IsChain (· ≥ ·) (Nat.digits 10 (m ^ 2)) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by positivity)]
    cases hd : Nat.digits 10 (m ^ 2 / 10) with
    | nil => exact List.isChain_singleton _
    | cons x xs =>
      have hchain : List.IsChain (· ≥ ·)
          ((m ^ 2 % 10 - 1) :: x :: xs) := by
        simpa [H1Aux.Rise, hd] using hrise
      have hstep := (List.isChain_cons_cons.mp hchain).1
      have hrel : m ^ 2 % 10 ≥ x := by omega
      exact List.isChain_cons_cons.2 ⟨hrel, (List.isChain_cons_cons.mp hchain).2⟩
  rcases h2 m hm sorted sorted_sq with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, b, hab⟩
  · exact Or.inl ⟨a, by rw [H1Aux.famA_digits]; exact ha⟩
  · exact Or.inr (Or.inl ⟨a, by rw [H1Aux.famB_digits]; exact ha⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, by rw [H1Aux.famC_digits]; exact ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, by rw [H1Aux.famD_digits]; exact hab⟩))

end OMA.R_mo_461569_R2

/-!
# Repunit/`a`-vector structure for `mo-461569.R2.H1`

The hypothesis `Rise (m^2)` says that `(m^2 % 10 - 1) :: Nat.digits 10 (m^2 / 10)`
is nonincreasing.  Consequently the little-endian digits
`c = Nat.digits 10 (m^2)` are nonincreasing and strictly drop at the units
position.  Let `a` be the adjacent differences of `c`, ending with the top
digit.  Then:

* `a` has nonnegative entries `< 10`, positive first entry, and positive last
  entry;
* `a.sum = c.head = m^2 % 10`;
* `m^2 = Σ_j a_j * R (j+1)` (`repSum a`, `R k = 11...1` with `k` ones);
* equivalently `9 * m^2 + m^2 % 10 = 10 * Nat.ofDigits 10 a`;
* the decimal digits of `A = Nat.ofDigits 10 a` are exactly `a`, so the digit
  sum of `A` equals `m^2 % 10`;
* the decimal digits of `9 * m^2` are explicitly
  `(10 - m^2 % 10) :: (a_0 - 1) :: a.tail` (when `c` has at least two digits),
  hence `9 * m^2` has digit sum `9` and one more digit than `m^2`.

This is the same repunit characterisation used by Knuth et al.,
STAN-CS-85-1055, Problem 1 (p. 12): a nondecreasing-digit number is a sum of
at most nine repunits.  Here we prove the forward direction from `Rise` and
record the resulting unit-digit/modular constraints.
-/

namespace OMA.R_mo_461569_R2.H1W3

open Nat

/-! ### Repunits -/

/-- Decimal repunit with `k` ones. -/
private def R (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

lemma R_succ (k : ℕ) : R (k + 1) = 1 + 10 * R k := by
  simp [R, List.replicate_succ, Nat.ofDigits_cons]

lemma nine_mul_R_add_one (k : ℕ) : 9 * R k + 1 = 10 ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [R_succ, pow_succ]
    omega

lemma ofDigits_replicate_eq_mul_R (d k : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, R_succ]
    ring

/-! ### The difference (`a`-vector) of a digit list -/

/-- Adjacent differences of a little-endian digit list, ending with the top
digit: `coef [c0,c1,...,cL] = [c0-c1, ..., c_{L-1}-cL, cL]`. -/
private def coef : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: t => (x - y) :: coef (y :: t)

@[simp] lemma coef_nil : coef [] = [] := rfl
@[simp] lemma coef_singleton (x : ℕ) : coef [x] = [x] := rfl
@[simp] lemma coef_cons_cons (x y : ℕ) (t : List ℕ) :
    coef (x :: y :: t) = (x - y) :: coef (y :: t) := rfl

lemma coef_length : ∀ l : List ℕ, (coef l).length = l.length
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      simp only [coef_cons_cons, List.length_cons]
      rw [coef_length (y :: t)]
      cases t <;> simp

lemma coef_ne_nil_of_ne_nil {l : List ℕ} (hl : l ≠ []) : coef l ≠ [] := by
  intro h
  have := coef_length l
  rw [h] at this
  simp at this
  exact hl (List.length_eq_zero_iff.mp this.symm)

lemma coef_getLast? : ∀ l : List ℕ, (coef l).getLast? = l.getLast?
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      have hne : coef (y :: t) ≠ [] :=
        coef_ne_nil_of_ne_nil (by cases t <;> simp)
      cases hc : coef (y :: t) with
      | nil => exact (hne hc).elim
      | cons z zs =>
          rw [coef_cons_cons, hc]
          simp only [List.getLast?_cons_cons]
          rw [← hc]
          exact coef_getLast? (y :: t)

lemma coef_getLast_eq {l : List ℕ} (hl : l ≠ []) (ha : coef l ≠ []) :
    (coef l).getLast ha = l.getLast hl := by
  have h := coef_getLast? l
  rw [List.getLast?_eq_getLast_of_ne_nil ha,
      List.getLast?_eq_getLast_of_ne_nil hl] at h
  exact Option.some.inj h

/-- For a nonincreasing chain, the sum of the adjacent differences telescopes
to the head digit. -/
lemma coef_sum_eq_headD : ∀ {l : List ℕ}, List.IsChain (· ≥ ·) l →
    (coef l).sum = l.headD 0
  | [], _ => by simp [coef]
  | [x], _ => by simp [coef]
  | x :: y :: t, hc => by
      rw [List.isChain_cons_cons] at hc
      have hxy : x ≥ y := hc.1
      have ih := coef_sum_eq_headD hc.2
      simp only [coef_cons_cons, List.sum_cons]
      rw [ih]
      simp only [List.headD_cons]
      omega

lemma coef_lt_ten : ∀ {l : List ℕ}, List.IsChain (· ≥ ·) l →
    (∀ x ∈ l, x < 10) → ∀ y ∈ coef l, y < 10
  | [], _, _, y, hy => by simp [coef] at hy
  | [x], _, hx, y, hy => by
      simp only [coef_singleton, List.mem_singleton] at hy
      subst y
      exact hx x (by simp)
  | x :: y :: t, hc, hx, z, hz => by
      rw [List.isChain_cons_cons] at hc
      simp only [coef_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have hxt : x < 10 := hx x (by simp)
        have hxy : x ≥ y := hc.1
        omega
      · exact coef_lt_ten hc.2 (fun w hw => hx w (by simp [hw])) z hz

/-! ### Repunit expansion from an `a`-vector -/

/-- Sum of `a_j` copies of repunit `R (j+1)` (little-endian coefficient
list `a`).  The recursion uses `R (j+2) = 1 + 10 * R (j+1)`. -/
private def repSum : List ℕ → ℕ
  | [] => 0
  | a₀ :: rest => a₀ + rest.sum + 10 * repSum rest

lemma nine_mul_repSum_add_sum : ∀ a : List ℕ,
    9 * repSum a + a.sum = 10 * Nat.ofDigits 10 a
  | [] => by simp [repSum]
  | a₀ :: rest => by
      have ih := nine_mul_repSum_add_sum rest
      simp only [repSum, List.sum_cons, Nat.ofDigits_cons]
      nlinarith

/-- Key identity relating `ofDigits`, its difference vector, and the head
digit (equivalently `10 * ofDigits (coef l) = 9 * ofDigits l + head`). -/
lemma nine_mul_ofDigits_coef_add_headD : ∀ {l : List ℕ},
    List.IsChain (· ≥ ·) l →
    9 * Nat.ofDigits 10 l + l.headD 0 = 10 * Nat.ofDigits 10 (coef l)
  | [], _ => by simp [coef]
  | [x], _ => by simp [coef]; omega
  | x :: y :: t, hc => by
      rw [List.isChain_cons_cons] at hc
      have hxy : x ≥ y := hc.1
      have ih := nine_mul_ofDigits_coef_add_headD hc.2
      simp only [List.headD_cons, Nat.ofDigits_cons] at ih
      simp only [coef_cons_cons, Nat.ofDigits_cons, List.headD_cons]
      have hsub : x - y + y = x := by omega
      nlinarith [ih, hsub]

/-- If `l` is a digit list in nonincreasing order, then its value is the
repunit expansion of `coef l`. -/
lemma ofDigits_eq_repSum_coef {l : List ℕ}
    (hc : List.IsChain (· ≥ ·) l) :
    Nat.ofDigits 10 l = repSum (coef l) := by
  have h1 := nine_mul_ofDigits_coef_add_headD hc
  have h2 := nine_mul_repSum_add_sum (coef l)
  rw [coef_sum_eq_headD hc] at h2
  omega

/-! ### Applying the structure to `Rise (m^2)` -/

/-- The `H1` hypothesis on the digit chain of `n`. -/
private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

lemma digits_eq_units_cons (n : ℕ) (hn : n ≠ 0) :
    Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
  Nat.digits_eq_cons_digits_div (by decide) hn

lemma rise_digits_chain (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 n) := by
  have hn0 : n ≠ 0 := by intro h0; apply hn; simp [h0]
  rw [digits_eq_units_cons n hn0]
  rw [Rise] at h
  rcases hd : Nat.digits 10 (n / 10) with _ | ⟨y, ys⟩
  · exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn hd).elim
  · rw [hd] at h
    rw [List.isChain_cons_cons] at h
    rw [List.isChain_cons_cons]
    refine ⟨?_, h.2⟩
    omega

lemma rise_head_eq_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (_h : Rise (m ^ 2)) :
    (Nat.digits 10 (m ^ 2)).headD 0 = m ^ 2 % 10 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  rw [digits_eq_units_cons _ hm0]
  simp

lemma rise_digits_lt_ten (m : ℕ) :
    ∀ x ∈ Nat.digits 10 (m ^ 2), x < 10 :=
  fun _ hx => Nat.digits_lt_base (by decide) hx

/-! ### Last element bound in a nonincreasing chain -/

lemma last_le_of_mem_of_isChain_ge :
    ∀ {l : List ℕ}, ∀ (hne : l ≠ []), List.IsChain (· ≥ ·) l →
      ∀ {x : ℕ}, x ∈ l → l.getLast hne ≤ x := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hc x hx
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst x
      simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.mem_cons] at hx
      have hne' : (b :: bs) ≠ [] := by simp
      have hlast : (a :: b :: bs).getLast hne = (b :: bs).getLast hne' := by
        simp
      rw [hlast]
      rcases hx with rfl | hx
      · have hbl := ih hne' hc.2 (x := b) (by simp)
        exact le_trans hbl hc.1
      · exact ih hne' hc.2 (by simp [hx])

lemma rise_units_ge_two (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    2 ≤ n % 10 := by
  have hne : Nat.digits 10 (n / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hn
  rcases hd : Nat.digits 10 (n / 10) with _ | ⟨y, ys⟩
  · exact (hne hd).elim
  · rw [Rise, hd, List.isChain_cons_cons] at h
    have hrel : n % 10 - 1 ≥ y := h.1
    have hlastpos : 1 ≤ (y :: ys).getLast (by simp) := by
      have hp := Nat.getLast_digit_ne_zero 10 hn
      have hcong := List.getLast_congr (l₁ := Nat.digits 10 (n / 10))
        (l₂ := y :: ys) hne (by simp) hd
      rw [hcong] at hp
      omega
    have hyle : (y :: ys).getLast (by simp) ≤ y :=
      last_le_of_mem_of_isChain_ge (by simp) h.2 (x := y) (by simp)
    omega

lemma rise_coef_sum_eq_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (coef (Nat.digits 10 (m ^ 2))).sum = m ^ 2 % 10 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  rw [coef_sum_eq_headD hc, rise_head_eq_units m hm h]

lemma rise_coef_lt_ten (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    ∀ y ∈ coef (Nat.digits 10 (m ^ 2)), y < 10 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  exact coef_lt_ten hc (rise_digits_lt_ten m)

/-- `a_0 = c_0 - c_1` is positive under the strict rise condition. -/
lemma rise_coef_headD_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    0 < (coef (Nat.digits 10 (m ^ 2))).headD 0 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  have hc_eq : Nat.digits 10 (m ^ 2) =
      m ^ 2 % 10 :: Nat.digits 10 (m ^ 2 / 10) :=
    digits_eq_units_cons _ hm0
  have htail : Nat.digits 10 (m ^ 2 / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hm
  rcases ht : Nat.digits 10 (m ^ 2 / 10) with _ | ⟨y, ys⟩
  · exact (htail ht).elim
  · have hge : 2 ≤ m ^ 2 % 10 := rise_units_ge_two (m ^ 2) hm h
    rw [Rise, ht, List.isChain_cons_cons] at h
    have hrel : m ^ 2 % 10 - 1 ≥ y := h.1
    have hcoef : coef (Nat.digits 10 (m ^ 2)) =
        ((m ^ 2 % 10) - y) :: coef (y :: ys) := by
      rw [hc_eq, ht, coef_cons_cons]
    rw [hcoef]
    simp only [List.headD_cons]
    omega

/-- The difference list of the square digits is a valid digit list for
`A = ofDigits 10 (coef (digits (m^2)))`. -/
lemma rise_coef_digits (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    Nat.digits 10 (Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2)))) =
      coef (Nat.digits 10 (m ^ 2)) := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  let l := Nat.digits 10 (m ^ 2)
  let a := coef l
  have hl : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have ha : a ≠ [] := coef_ne_nil_of_ne_nil hl
  have hlt : ∀ y ∈ a, y < 10 := rise_coef_lt_ten m hm h
  have hlast : a.getLast ha ≠ 0 := by
    have hlastl : l.getLast hl ≠ 0 := Nat.getLast_digit_ne_zero 10 hm0
    rw [coef_getLast_eq hl ha]
    exact hlastl
  exact Nat.digits_ofDigits 10 (by decide) a hlt (fun _ => hlast)

lemma rise_A_digit_sum (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (Nat.digits 10 (Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))))).sum =
      m ^ 2 % 10 := by
  rw [rise_coef_digits m hm h]
  exact rise_coef_sum_eq_units m hm h

lemma rise_repSum_eq_sq (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    repSum (coef (Nat.digits 10 (m ^ 2))) = m ^ 2 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  have hrep := ofDigits_eq_repSum_coef hc
  have hdig : Nat.ofDigits 10 (Nat.digits 10 (m ^ 2)) = m ^ 2 :=
    Nat.ofDigits_digits 10 (m ^ 2)
  rw [hdig] at hrep
  exact hrep.symm

lemma rise_nine_mul_add_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    9 * m ^ 2 + m ^ 2 % 10 =
      10 * Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))) := by
  have hc := rise_digits_chain (m ^ 2) hm h
  have h1 := nine_mul_ofDigits_coef_add_headD hc
  rw [Nat.ofDigits_digits, rise_head_eq_units m hm h] at h1
  exact h1

lemma ofDigits_mod_ten_eq_headD (a : List ℕ) (ha : a ≠ [])
    (hhead : a.headD 0 < 10) :
    Nat.ofDigits 10 a % 10 = a.headD 0 := by
  cases h : a with
  | nil => exact (ha h).elim
  | cons x xs =>
      rw [h] at hhead
      simp only [List.headD_cons] at hhead ⊢
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hhead

lemma rise_A_mod_ten_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))) % 10 ≠ 0 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  let l := Nat.digits 10 (m ^ 2)
  let a := coef l
  have hl : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have ha : a ≠ [] := coef_ne_nil_of_ne_nil hl
  have hpos : 0 < a.headD 0 := rise_coef_headD_pos m hm h
  have hlt : ∀ y ∈ a, y < 10 := rise_coef_lt_ten m hm h
  have hheadlt : a.headD 0 < 10 := by
    cases h : a with
    | nil => exact (ha h).elim
    | cons x xs =>
        simp only [List.headD_cons]
        exact hlt x (by rw [h]; simp)
  have hmod := ofDigits_mod_ten_eq_headD a ha hheadlt
  rw [hmod]
  omega

lemma square_units_ge_two (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    2 ≤ m ^ 2 % 10 :=
  rise_units_ge_two (m ^ 2) hm h

lemma rise_units_ne_one (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    n % 10 ≠ 1 := by
  have := rise_units_ge_two n hn h
  omega

lemma root_units_cases_of_rise (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h : Rise (m ^ 2)) :
    (m ^ 2 % 10 = 4 ∧ (m % 10 = 2 ∨ m % 10 = 8)) ∨
    (m ^ 2 % 10 = 5 ∧ m % 10 = 5) ∨
    (m ^ 2 % 10 = 6 ∧ (m % 10 = 4 ∨ m % 10 = 6)) ∨
    (m ^ 2 % 10 = 9 ∧ (m % 10 = 3 ∨ m % 10 = 7)) := by
  have hge : 2 ≤ m ^ 2 % 10 := square_units_ge_two m hm h
  have hsq : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by rw [Nat.pow_mod]
  have hlt : m % 10 < 10 := Nat.mod_lt m (by decide)
  interval_cases h : m % 10
  · exact (hm0 rfl).elim
  · exfalso; norm_num [h] at hsq; omega
  · exact Or.inl ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩))
  · exact Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩))
  · exact Or.inl ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩
  · exfalso; norm_num [h] at hsq; omega

end OMA.R_mo_461569_R2.H1W3

/-!
# Structural lemmas for `OMA.R_mo_461569_R2.H1`

Top-down / leading-digit and trailing-digit constraints on `Rise (m^2)`.

-/

namespace OMA.R_mo_461569_R2.H1W1

/-- The `H1` hypothesis on the digit chain of `n` (intended `n = m^2`). -/
private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

/-- Decimal repunit with `k` ones. -/
private def R (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

lemma R_succ (k : ℕ) : R (k + 1) = 1 + 10 * R k := by
  simp [R, List.replicate_succ, Nat.ofDigits_cons]

lemma nine_mul_R_add_one (k : ℕ) : 9 * R k + 1 = 10 ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [R_succ, pow_succ]
    omega

lemma ofDigits_replicate_eq_mul_R (d k : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, R_succ]
    ring

/-- A list of digits all `≥ a` represents a number at least `a * R length`. -/
lemma ofDigits_ge_mul_R (a : ℕ) (l : List ℕ) (h : ∀ x ∈ l, a ≤ x) :
    a * R l.length ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp [R]
  | cons x xs ih =>
    have hx : a ≤ x := h x (by simp)
    have hxs : ∀ y ∈ xs, a ≤ y := by
      intro y hy
      exact h y (by simp [hy])
    have ih' := ih hxs
    simp only [List.length_cons, Nat.ofDigits_cons]
    rw [R_succ]
    nlinarith

/-- Generic list-chain decomposition for `(· ≥ ·)` on `ℕ`. -/
lemma isChain_ge_cons_iff_forall (a : ℕ) (l : List ℕ) :
    List.IsChain (· ≥ ·) (a :: l) ↔
      (∀ x ∈ l, x ≤ a) ∧ List.IsChain (· ≥ ·) l := by
  rw [List.isChain_iff_pairwise, List.isChain_iff_pairwise]
  simp [List.pairwise_cons]

lemma sorted_of_rise (n : ℕ) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 n) := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    cases htail : Nat.digits 10 (n / 10) with
    | nil => exact List.isChain_singleton _
    | cons x xs =>
      unfold Rise at h
      rw [htail] at h
      rw [List.isChain_cons_cons] at h
      rw [List.isChain_cons_cons]
      exact ⟨by omega, h.2⟩

/-- In a nonincreasing chain in `ℕ`, the last element is at most every member. -/
lemma last_le_of_mem_of_isChain_ge :
    ∀ {l : List ℕ}, ∀ (hne : l ≠ []), List.IsChain (· ≥ ·) l →
      ∀ {x : ℕ}, x ∈ l → l.getLast hne ≤ x := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hc x hx
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst x
      simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.mem_cons] at hx
      have hne' : (b :: bs) ≠ [] := by simp
      have hlast : (a :: b :: bs).getLast hne = (b :: bs).getLast hne' := by
        simp
      rw [hlast]
      rcases hx with rfl | hx
      · have hbl := ih hne' hc.2 (x := b) (by simp)
        exact le_trans hbl hc.1
      · exact ih hne' hc.2 (by simp [hx])

/-- Most-significant decimal digit, defined arithmetically via digit length. -/
private def msd (n : ℕ) : ℕ := n / 10 ^ ((Nat.digits 10 n).length - 1)

lemma digits_length_pos {n : ℕ} (hn : n ≠ 0) : 0 < (Nat.digits 10 n).length := by
  by_contra h
  have h0 : (Nat.digits 10 n).length = 0 := by omega
  have hnil : Nat.digits 10 n = [] := List.length_eq_zero_iff.mp h0
  exact Nat.digits_ne_nil_iff_ne_zero.mpr hn hnil

lemma msd_eq_getLast {n : ℕ} (hn : n ≠ 0) :
    msd n = (Nat.digits 10 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) := by
  unfold msd
  rw [Nat.self_div_pow_eq_ofDigits_drop ((Nat.digits 10 n).length - 1) n (by decide)]
  rw [List.drop_length_sub_one (Nat.digits_ne_nil_iff_ne_zero.mpr hn)]
  simp

lemma msd_mem {n : ℕ} (hn : n ≠ 0) : msd n ∈ Nat.digits 10 n := by
  rw [msd_eq_getLast hn]
  exact List.getLast_mem _

lemma msd_pos {n : ℕ} (hn : n ≠ 0) : 1 ≤ msd n := by
  have hmem := msd_mem hn
  have hne : msd n ≠ 0 := by
    intro h0
    have hrew : msd n = (Nat.digits 10 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) :=
      msd_eq_getLast hn
    have hlast0 : (Nat.digits 10 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) = 0 := by
      rw [← hrew, h0]
    exact Nat.getLast_digit_ne_zero 10 hn hlast0
  omega

lemma msd_le_nine {n : ℕ} (hn : n ≠ 0) : msd n ≤ 9 := by
  have hmem := msd_mem hn
  have hlt := Nat.digits_lt_base (by decide : 1 < 10) hmem
  omega

lemma msd_ge_digit_of_rise {n : ℕ} (hn : n ≠ 0) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 n, msd n ≤ x := by
  intro x hx
  rw [msd_eq_getLast hn]
  exact last_le_of_mem_of_isChain_ge (Nat.digits_ne_nil_iff_ne_zero.mpr hn)
    (sorted_of_rise n h) hx

lemma rise_ge_msd_mul_R {n : ℕ} (hn : n ≠ 0) (h : Rise n) :
    msd n * R (Nat.digits 10 n).length ≤ n := by
  have hge := msd_ge_digit_of_rise hn h
  have hb := ofDigits_ge_mul_R (msd n) (Nat.digits 10 n) hge
  rwa [Nat.ofDigits_digits] at hb

lemma msd_bounds {n : ℕ} (hn : n ≠ 0) :
    msd n * 10 ^ ((Nat.digits 10 n).length - 1) ≤ n ∧
      n < (msd n + 1) * 10 ^ ((Nat.digits 10 n).length - 1) := by
  set D := (Nat.digits 10 n).length
  have hD : 0 < D := digits_length_pos hn
  have hpow : 0 < 10 ^ (D - 1) := by positivity
  constructor
  · unfold msd
    exact Nat.div_mul_le_self n (10 ^ (D - 1))
  · have hdm : 10 ^ (D - 1) * (n / 10 ^ (D - 1)) + n % 10 ^ (D - 1) = n :=
      Nat.div_add_mod n (10 ^ (D - 1))
    have hmod : n % 10 ^ (D - 1) < 10 ^ (D - 1) := Nat.mod_lt n hpow
    unfold msd
    nlinarith

-- Square digit-length bounds
theorem digits_length_sq_le (m : ℕ) :
    (Nat.digits 10 (m ^ 2)).length ≤ 2 * (Nat.digits 10 m).length := by
  by_cases hm : m = 0
  · subst m
    simp
  have hmlt : m < 10 ^ (Nat.digits 10 m).length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) m).1 le_rfl
  have hsq : m ^ 2 < (10 ^ (Nat.digits 10 m).length) ^ 2 := by
    nlinarith [Nat.zero_le m]
  have hlt : m ^ 2 < 10 ^ (2 * (Nat.digits 10 m).length) := by
    calc m ^ 2 < (10 ^ (Nat.digits 10 m).length) ^ 2 := hsq
      _ = 10 ^ (2 * (Nat.digits 10 m).length) := by
        rw [← pow_mul, mul_comm (Nat.digits 10 m).length 2]
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) (m ^ 2)).2 hlt

theorem digits_length_sq_ge (m : ℕ) (hm : m ≠ 0) :
    2 * (Nat.digits 10 m).length - 1 ≤ (Nat.digits 10 (m ^ 2)).length := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hlen : (Nat.digits 10 m).length ≠ 0 := by
    intro h0
    exact hne (List.length_eq_zero_iff.mp h0)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hlen
  rw [hd]
  have hpow : 10 ^ d ≤ m :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) m).1 (by omega)
  have hsq : 10 ^ (2 * d) ≤ m ^ 2 := by
    calc 10 ^ (2 * d) = (10 ^ d) ^ 2 := by
          rw [← pow_mul, mul_comm 2 d]
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hpow 2
  have hlt : 2 * d < (Nat.digits 10 (m ^ 2)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) (m ^ 2)).2 hsq
  omega

lemma sq_mod_four (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  have h : m ^ 2 % 4 = (m % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
  have hm : m % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases m % 4 <;> simp_all

lemma pow10_mod_four {L : ℕ} (hL : 2 ≤ L) : 10 ^ L % 4 = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hL
  rw [hk, pow_add]
  rw [Nat.mul_mod]
  norm_num

lemma lead_le_two_of_sq_digits_odd {m : ℕ} (hm : m ≠ 0)
    (hD : 2 ≤ (Nat.digits 10 m).length)
    (h : Rise (m ^ 2))
    (hL : (Nat.digits 10 (m ^ 2)).length = 2 * (Nat.digits 10 m).length - 1) :
    msd m ≤ 2 := by
  set D := (Nat.digits 10 m).length with hDdef
  set L := (Nat.digits 10 (m ^ 2)).length with hLdef
  set p := 10 ^ (D - 1) with hpdef
  set b := msd m with hbdef
  set a := msd (m ^ 2) with hadef
  have hm2 : m ^ 2 ≠ 0 := by positivity
  have hD1 : 1 ≤ D := by omega
  have hp : 0 < p := by positivity
  have hb := msd_bounds hm
  have ha := msd_bounds hm2
  have hb_low0 := hb.1
  have hb_high0 := hb.2
  have ha_low0 := ha.1
  have ha_high0 := ha.2
  have hrise0 := rise_ge_msd_mul_R hm2 h
  -- convert all occurrences to the set names
  have hb1 : b * p ≤ m := by simpa [hbdef, hpdef, hDdef] using hb.1
  have hb2 : m < (b + 1) * p := by simpa [hbdef, hpdef, hDdef] using hb.2
  have ha1 : a * 10 ^ (L - 1) ≤ m ^ 2 := by simpa [hadef, hLdef] using ha.1
  have ha2 : m ^ 2 < (a + 1) * 10 ^ (L - 1) := by simpa [hadef, hLdef] using ha.2
  have hrise : a * R L ≤ m ^ 2 := by simpa [hadef, hLdef] using hrise0
  have hLsub : L - 1 = (D - 1) * 2 := by omega
  have hLpow : 10 ^ (L - 1) = p ^ 2 := by
    rw [hLsub, pow_mul]
  have ha_low : a * p ^ 2 ≤ m ^ 2 := by simpa [hLpow] using ha1
  have ha_high : m ^ 2 < (a + 1) * p ^ 2 := by simpa [hLpow] using ha2
  have hb_low : b ^ 2 * p ^ 2 ≤ m ^ 2 := by
    have hmul := Nat.mul_le_mul hb1 hb1
    calc b ^ 2 * p ^ 2 = (b * p) * (b * p) := by ring
      _ ≤ m * m := hmul
      _ = m ^ 2 := by ring
  have hb_high : m ^ 2 < (b + 1) ^ 2 * p ^ 2 := by
    have hle : m ≤ (b + 1) * p := le_of_lt hb2
    have hmul := Nat.mul_lt_mul_of_le_of_lt hle hb2 (by positivity)
    calc m ^ 2 = m * m := by ring
      _ < ((b + 1) * p) * ((b + 1) * p) := hmul
      _ = (b + 1) ^ 2 * p ^ 2 := by ring
  have hb_sq_lt : b ^ 2 < a + 1 := by
    have hlt : b ^ 2 * p ^ 2 < (a + 1) * p ^ 2 := lt_of_le_of_lt hb_low ha_high
    exact Nat.lt_of_mul_lt_mul_right hlt
  have ha9 : a ≤ 9 := by simpa [hadef] using msd_le_nine hm2
  have hb_pos : 1 ≤ b := by simpa [hbdef] using msd_pos hm
  have hb_le3 : b ≤ 3 := by
    by_contra hcon
    have hb4 : 4 ≤ b := by omega
    have hsq16 : 16 ≤ b ^ 2 := by nlinarith
    omega
  by_contra hgt
  have hb3 : b = 3 := by omega
  have ha_eq9 : a = 9 := by
    have : b ^ 2 = 9 := by rw [hb3]; norm_num
    omega
  have hLpos : 1 ≤ L := by omega
  have hpowL : 10 ^ L = 10 * 10 ^ (L - 1) := by
    have hL1 : L = (L - 1) + 1 := by omega
    calc 10 ^ L = 10 ^ ((L - 1) + 1) := congrArg (fun e : ℕ => 10 ^ e) hL1
      _ = 10 ^ (L - 1) * 10 := pow_succ _ _
      _ = 10 * 10 ^ (L - 1) := by ring
  have hlow : 10 ^ L - 1 ≤ m ^ 2 := by
    have h9R : 9 * R L + 1 = 10 ^ L := nine_mul_R_add_one L
    have hr : 9 * R L ≤ m ^ 2 := by simpa [ha_eq9] using hrise
    omega
  have hhigh : m ^ 2 < 10 ^ L := by
    have h := ha2
    rw [ha_eq9] at h
    omega
  have hm2eq : m ^ 2 = 10 ^ L - 1 := by omega
  have hL2 : 2 ≤ L := by omega
  have hmod := pow10_mod_four hL2
  have hsq := sq_mod_four m
  omega

lemma pair_cases {a b : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hne : a ≠ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (h1 : b ^ 2 < 10 * (a + 1)) (h2 : 100 * a ≤ 9 * (b + 1) ^ 2) :
    (b = 3 ∧ a = 1) ∨ (b = 4 ∧ a = 1) ∨ (b = 4 ∧ a = 2) ∨
    (b = 5 ∧ a = 2) ∨ (b = 5 ∧ a = 3) ∨ (b = 6 ∧ a = 3) ∨
    (b = 6 ∧ a = 4) ∨ (b = 7 ∧ a = 4) ∨ (b = 7 ∧ a = 5) ∨
    (b = 8 ∧ a = 6) ∨ (b = 8 ∧ a = 7) ∨ (b = 9 ∧ a = 8) := by
  interval_cases b <;> interval_cases a <;> simp_all

lemma lead_pair_table_even {m : ℕ} (hm : m ≠ 0)
    (hD : 2 ≤ (Nat.digits 10 m).length)
    (h : Rise (m ^ 2))
    (hL : (Nat.digits 10 (m ^ 2)).length = 2 * (Nat.digits 10 m).length) :
    let a := msd (m ^ 2)
    let b := msd m
    (b = 3 ∧ a = 1) ∨ (b = 4 ∧ a = 1) ∨ (b = 4 ∧ a = 2) ∨
    (b = 5 ∧ a = 2) ∨ (b = 5 ∧ a = 3) ∨ (b = 6 ∧ a = 3) ∨
    (b = 6 ∧ a = 4) ∨ (b = 7 ∧ a = 4) ∨ (b = 7 ∧ a = 5) ∨
    (b = 8 ∧ a = 6) ∨ (b = 8 ∧ a = 7) ∨ (b = 9 ∧ a = 8) := by
  intro a b
  have hm2 : m ^ 2 ≠ 0 := by positivity
  set D := (Nat.digits 10 m).length with hDdef
  set L := (Nat.digits 10 (m ^ 2)).length with hLdef
  set p := 10 ^ (D - 1) with hpdef
  set b0 := msd m with hbdef
  set a0 := msd (m ^ 2) with hadef
  -- work with a0,b0 and identify at the end
  have hD1 : 1 ≤ D := by omega
  have hp : 0 < p := by positivity
  have hb := msd_bounds hm
  have ha := msd_bounds hm2
  have hrise0 := rise_ge_msd_mul_R hm2 h
  have hb1 : b0 * p ≤ m := by simpa [hbdef, hpdef, hDdef] using hb.1
  have hb2 : m < (b0 + 1) * p := by simpa [hbdef, hpdef, hDdef] using hb.2
  have ha1 : a0 * 10 ^ (L - 1) ≤ m ^ 2 := by simpa [hadef, hLdef] using ha.1
  have ha2 : m ^ 2 < (a0 + 1) * 10 ^ (L - 1) := by simpa [hadef, hLdef] using ha.2
  have hrise : a0 * R L ≤ m ^ 2 := by simpa [hadef, hLdef] using hrise0
  have hLpow : 10 ^ (L - 1) = 10 * p ^ 2 := by
    have hLsub : L - 1 = (D - 1) * 2 + 1 := by omega
    calc 10 ^ (L - 1) = 10 ^ ((D - 1) * 2 + 1) := congrArg (fun e : ℕ => 10 ^ e) hLsub
      _ = 10 ^ ((D - 1) * 2) * 10 := pow_succ _ _
      _ = (10 ^ (D - 1)) ^ 2 * 10 := by rw [pow_mul]
      _ = 10 * p ^ 2 := by rw [hpdef]; ring
  have ha_low : a0 * (10 * p ^ 2) ≤ m ^ 2 := by simpa [hLpow] using ha1
  have ha_high : m ^ 2 < (a0 + 1) * (10 * p ^ 2) := by simpa [hLpow] using ha2
  have hb_low : b0 ^ 2 * p ^ 2 ≤ m ^ 2 := by
    have hmul := Nat.mul_le_mul hb1 hb1
    calc b0 ^ 2 * p ^ 2 = (b0 * p) * (b0 * p) := by ring
      _ ≤ m * m := hmul
      _ = m ^ 2 := by ring
  have hb_high : m ^ 2 < (b0 + 1) ^ 2 * p ^ 2 := by
    have hle : m ≤ (b0 + 1) * p := le_of_lt hb2
    have hmul := Nat.mul_lt_mul_of_le_of_lt hle hb2 (by positivity)
    calc m ^ 2 = m * m := by ring
      _ < ((b0 + 1) * p) * ((b0 + 1) * p) := hmul
      _ = (b0 + 1) ^ 2 * p ^ 2 := by ring
  -- inequality 1: b0^2 < 10*(a0+1)
  have hineq1 : b0 ^ 2 < 10 * (a0 + 1) := by
    have ha_high' : m ^ 2 < (10 * (a0 + 1)) * p ^ 2 := by
      calc m ^ 2 < (a0 + 1) * (10 * p ^ 2) := ha_high
        _ = (10 * (a0 + 1)) * p ^ 2 := by ring
    have hlt : b0 ^ 2 * p ^ 2 < (10 * (a0 + 1)) * p ^ 2 :=
      lt_of_le_of_lt hb_low ha_high'
    exact Nat.lt_of_mul_lt_mul_right hlt
  -- inequality 2: 100*a0 <= 9*(b0+1)^2
  have hpowL : 10 ^ L = 100 * p ^ 2 := by
    have hLexp : L = (D - 1) * 2 + 2 := by omega
    calc 10 ^ L = 10 ^ ((D - 1) * 2 + 2) := congrArg (fun e : ℕ => 10 ^ e) hLexp
      _ = 10 ^ ((D - 1) * 2) * 10 ^ 2 := by rw [pow_add]
      _ = (10 ^ (D - 1)) ^ 2 * 10 ^ 2 := by rw [pow_mul]
      _ = 100 * p ^ 2 := by rw [hpdef]; norm_num; ring
  have h9R : 9 * R L = 10 ^ L - 1 := by
    have := nine_mul_R_add_one L
    omega
  have hKineq : a0 * (100 * p ^ 2 - 1) < 9 * (b0 + 1) ^ 2 * p ^ 2 := by
    have hbase : a0 * R L < (b0 + 1) ^ 2 * p ^ 2 := lt_of_le_of_lt hrise hb_high
    have hmul : 9 * (a0 * R L) < 9 * ((b0 + 1) ^ 2 * p ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hbase (by decide)
    have heq : 9 * (a0 * R L) = a0 * (100 * p ^ 2 - 1) := by
      calc 9 * (a0 * R L) = a0 * (9 * R L) := by ring
        _ = a0 * (10 ^ L - 1) := by rw [h9R]
        _ = a0 * (100 * p ^ 2 - 1) := by rw [hpowL]
    have heq2 : 9 * ((b0 + 1) ^ 2 * p ^ 2) = 9 * (b0 + 1) ^ 2 * p ^ 2 := by ring
    rw [heq, heq2] at hmul
    exact hmul
  have hineq2 : 100 * a0 ≤ 9 * (b0 + 1) ^ 2 := by
    by_contra hcon
    have hKlt : 9 * (b0 + 1) ^ 2 < 100 * a0 := by omega
    have ha0le9 : a0 ≤ 9 := by simpa [hadef] using msd_le_nine hm2
    have ha0pos : 1 ≤ a0 := by simpa [hadef] using msd_pos hm2
    have hp10 : 10 ≤ p := by
      have hDm1 : 1 ≤ D - 1 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hDm1
      have hkpos : 0 < 10 ^ k := by positivity
      rw [hpdef, hk, pow_add]
      norm_num
      nlinarith
    have hp2 : 100 ≤ p ^ 2 := by
      have hmul := Nat.mul_le_mul hp10 hp10
      nlinarith
    have hlt2 : 100 * a0 * p ^ 2 < 9 * (b0 + 1) ^ 2 * p ^ 2 + a0 := by
      have h := hKineq
      have heq : a0 * (100 * p ^ 2 - 1) + a0 = 100 * a0 * p ^ 2 := by
        have hpos : 1 ≤ 100 * p ^ 2 := by
          have : 0 < p ^ 2 := by positivity
          nlinarith
        calc a0 * (100 * p ^ 2 - 1) + a0 = a0 * ((100 * p ^ 2 - 1) + 1) := by ring
          _ = a0 * (100 * p ^ 2) := by rw [Nat.sub_add_cancel hpos]
          _ = 100 * a0 * p ^ 2 := by ring
      omega
    have hsub : (100 * a0 - 9 * (b0 + 1) ^ 2) * p ^ 2 +
        9 * (b0 + 1) ^ 2 * p ^ 2 = 100 * a0 * p ^ 2 := by
      rw [← Nat.add_mul]
      have : 100 * a0 - 9 * (b0 + 1) ^ 2 + 9 * (b0 + 1) ^ 2 = 100 * a0 := by omega
      rw [this]
    have hd_pos : 1 ≤ 100 * a0 - 9 * (b0 + 1) ^ 2 := by omega
    have hsmall : (100 * a0 - 9 * (b0 + 1) ^ 2) * p ^ 2 < a0 := by omega
    have hbig : 100 ≤ (100 * a0 - 9 * (b0 + 1) ^ 2) * p ^ 2 := by
      have hmul := Nat.mul_le_mul_right (p ^ 2) hd_pos
      simp only [one_mul] at hmul
      exact le_trans hp2 hmul
    omega
  -- exclude a0 = 9
  have ha_ne9 : a0 ≠ 9 := by
    intro haeq
    have hLpos : 1 ≤ L := by omega
    have hpowL9 : 10 ^ L = 10 * 10 ^ (L - 1) := by
      have hL1 : L = (L - 1) + 1 := by omega
      calc 10 ^ L = 10 ^ ((L - 1) + 1) := congrArg (fun e : ℕ => 10 ^ e) hL1
        _ = 10 ^ (L - 1) * 10 := pow_succ _ _
        _ = 10 * 10 ^ (L - 1) := by ring
    have hlow : 10 ^ L - 1 ≤ m ^ 2 := by
      have h9R' : 9 * R L + 1 = 10 ^ L := nine_mul_R_add_one L
      have hr : 9 * R L ≤ m ^ 2 := by simpa [haeq] using hrise
      omega
    have hhigh : m ^ 2 < 10 ^ L := by
      have hh := ha2
      rw [haeq] at hh
      omega
    have hm2eq : m ^ 2 = 10 ^ L - 1 := by omega
    have hL2 : 2 ≤ L := by omega
    have hmod := pow10_mod_four hL2
    have hsq := sq_mod_four m
    omega
  have ha1' : 1 ≤ a0 := by simpa [hadef] using msd_pos hm2
  have ha9' : a0 ≤ 9 := by simpa [hadef] using msd_le_nine hm2
  have hb1' : 1 ≤ b0 := by simpa [hbdef] using msd_pos hm
  have hb9' : b0 ≤ 9 := by simpa [hbdef] using msd_le_nine hm
  have hcases := pair_cases ha1' ha9' ha_ne9 hb1' hb9' hineq1 hineq2
  simpa [a, b, hadef, hbdef] using hcases

/-! ### Trailing-digit structural constraints -/

lemma rise_all_tail_digits_le (n : ℕ) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), x ≤ n % 10 - 1 :=
  ((isChain_ge_cons_iff_forall (n % 10 - 1) (Nat.digits 10 (n / 10))).1 h).1

lemma tail_chain_of_rise {n : ℕ} (hn : n / 10 ≠ 0) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10)) := by
  cases hd : Nat.digits 10 (n / 10) with
  | nil => exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn hd).elim
  | cons y ys =>
    unfold Rise at h
    rw [hd] at h
    exact (List.isChain_cons_cons.mp h).2

lemma head_ge_of_mem_of_isChain_ge (a : ℕ) (l : List ℕ)
    (hc : List.IsChain (· ≥ ·) (a :: l)) :
    ∀ x ∈ a :: l, x ≤ a := by
  induction l generalizing a with
  | nil =>
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact le_rfl
  | cons b bs ih =>
    rw [List.isChain_cons_cons] at hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_trans (ih b hc.2 x hx') hc.1

lemma rise_tail_le_tens {n : ℕ} (hn : n / 10 ≠ 0) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), x ≤ (n / 10) % 10 := by
  have hc := tail_chain_of_rise hn h
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at hc
  intro x hx
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at hx
  exact head_ge_of_mem_of_isChain_ge ((n / 10) % 10) _ hc x hx

lemma rise_tail_digits_pos {n : ℕ} (hn : n / 10 ≠ 0) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), 1 ≤ x := by
  intro x hx
  have hc := tail_chain_of_rise hn h
  have hne : Nat.digits 10 (n / 10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : 1 ≤ (Nat.digits 10 (n / 10)).getLast hne := by
    have hp := Nat.getLast_digit_ne_zero 10 hn
    omega
  have hle := last_le_of_mem_of_isChain_ge hne hc hx
  omega

lemma square_units_five_mod100 {m : ℕ} (h : m % 10 = 5) : m ^ 2 % 100 = 25 := by
  have hm : m = 10 * (m / 10) + 5 := by
    have := Nat.div_add_mod m 10
    omega
  rw [hm]
  ring_nf
  omega

lemma tens_eq_two_of_mod100 {n : ℕ} (h : n % 100 = 25) : (n / 10) % 10 = 2 := by
  have hn : n = 100 * (n / 100) + 25 := by
    have := Nat.div_add_mod n 100
    omega
  rw [hn]
  omega

lemma square_units_two_eight_mod20 {m : ℕ} (h : m % 10 = 2 ∨ m % 10 = 8) :
    m ^ 2 % 20 = 4 := by
  rcases h with h2 | h8
  · have hm : m = 10 * (m / 10) + 2 := by
      have := Nat.div_add_mod m 10
      omega
    rw [hm]
    ring_nf
    omega
  · have hm : m = 10 * (m / 10) + 8 := by
      have := Nat.div_add_mod m 10
      omega
    rw [hm]
    ring_nf
    omega

lemma tens_even_of_mod20 {n : ℕ} (h : n % 20 = 4) : (n / 10) % 2 = 0 := by
  have hn : n = 20 * (n / 20) + 4 := by
    have := Nat.div_add_mod n 20
    omega
  rw [hn]
  omega

/-- If `m^2` satisfies `Rise` and ends in `5` (with at least two digits), then
its tens digit is `2` and every other digit above the units is `1` or `2`. -/
theorem rise_square_units_five {m : ℕ} (hm5 : m % 10 = 5)
    (hn : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (m ^ 2 / 10) % 10 = 2 ∧
      ∀ x ∈ Nat.digits 10 (m ^ 2 / 10), x = 1 ∨ x = 2 := by
  have hmod := square_units_five_mod100 hm5
  have htens := tens_eq_two_of_mod100 hmod
  constructor
  · exact htens
  · intro x hx
    have hle := rise_tail_le_tens hn h x hx
    have hpos := rise_tail_digits_pos hn h x hx
    omega

/-- If `m^2` satisfies `Rise` and `m` ends in `2` or `8` (with at least two
digits in `m^2`), then its tens digit is `2` and every other digit above the
units is `1` or `2`. -/
theorem rise_square_units_two_or_eight {m : ℕ}
    (hu : m % 10 = 2 ∨ m % 10 = 8)
    (hn : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (m ^ 2 / 10) % 10 = 2 ∧
      ∀ x ∈ Nat.digits 10 (m ^ 2 / 10), x = 1 ∨ x = 2 := by
  have h4mod10 : m ^ 2 % 10 = 4 := by
    rw [Nat.pow_mod]
    rcases hu with h2 | h8
    · rw [h2]
    · rw [h8]
  have htail_le3 : ∀ x ∈ Nat.digits 10 (m ^ 2 / 10), x ≤ 3 := by
    intro x hx
    have hx' := rise_all_tail_digits_le (m ^ 2) h x hx
    omega
  have hmem_tens : (m ^ 2 / 10) % 10 ∈ Nat.digits 10 (m ^ 2 / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    simp
  have htens_le3 : (m ^ 2 / 10) % 10 ≤ 3 := htail_le3 _ hmem_tens
  have htens_pos : 1 ≤ (m ^ 2 / 10) % 10 :=
    rise_tail_digits_pos hn h _ hmem_tens
  have hmod20 := square_units_two_eight_mod20 hu
  have htens_even : ((m ^ 2 / 10) % 10) % 2 = 0 := by
    have := tens_even_of_mod20 hmod20
    omega
  have htens : (m ^ 2 / 10) % 10 = 2 := by omega
  constructor
  · exact htens
  · intro x hx
    have hle := rise_tail_le_tens hn h x hx
    have hpos := rise_tail_digits_pos hn h x hx
    omega

end OMA.R_mo_461569_R2.H1W1


-- Units-6 branch: conditional classification, depending on the h3/h1 digit-sum equations.

namespace OMA.R_mo_461569_R2.H1Units6

open Nat
open OMA.R_mo_461569_R2.H1W3

/-! ### Tail digits and the first `a`-entry -/

lemma tail_chain_of_rise {n : ℕ} (hn : n / 10 ≠ 0) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 (n / 10)) := by
  cases hd : Nat.digits 10 (n / 10) with
  | nil => exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn hd).elim
  | cons y ys =>
    unfold Rise at h
    rw [hd] at h
    exact (List.isChain_cons_cons.mp h).2

lemma rise_tail_digits_pos {n : ℕ} (hn : n / 10 ≠ 0) (h : Rise n) :
    ∀ x ∈ Nat.digits 10 (n / 10), 1 ≤ x := by
  intro x hx
  have hc := tail_chain_of_rise hn h
  have hne : Nat.digits 10 (n / 10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : 1 ≤ (Nat.digits 10 (n / 10)).getLast hne := by
    have hp := Nat.getLast_digit_ne_zero 10 hn
    omega
  have hle := last_le_of_mem_of_isChain_ge hne hc hx
  omega

lemma units6_tens_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (_h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    1 ≤ (m ^ 2 / 10) % 10 := by
  have hmem : (m ^ 2 / 10) % 10 ∈ Nat.digits 10 (m ^ 2 / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm]
    simp
  exact rise_tail_digits_pos hm hr _ hmem

lemma units6_tens_le_five (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    (m ^ 2 / 10) % 10 ≤ 5 := by
  cases hd : Nat.digits 10 (m ^ 2 / 10) with
  | nil => exact (Nat.digits_ne_nil_iff_ne_zero.mpr hm hd).elim
  | cons c1 rest =>
    have hhd := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm
    rw [hd] at hhd
    have hc1 : c1 = (m ^ 2 / 10) % 10 := (List.cons.inj hhd).1
    have hchain : List.IsChain (· ≥ ·)
        ((m ^ 2 % 10 - 1) :: Nat.digits 10 (m ^ 2 / 10)) := hr
    rw [hd] at hchain
    have hrel := (List.isChain_cons_cons.mp hchain).1
    rw [h6] at hrel
    omega

lemma headD_coef_eq_units_sub_tens (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) :
    (coef (Nat.digits 10 (m ^ 2))).headD 0 =
      m ^ 2 % 10 - (m ^ 2 / 10) % 10 := by
  have hm0 : m ^ 2 ≠ 0 := by
    intro h0
    apply hm
    rw [h0]
  have hl : Nat.digits 10 (m ^ 2) =
      m ^ 2 % 10 :: Nat.digits 10 (m ^ 2 / 10) :=
    Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm0
  cases hd : Nat.digits 10 (m ^ 2 / 10) with
  | nil => exact (Nat.digits_ne_nil_iff_ne_zero.mpr hm hd).elim
  | cons c1 rest =>
    have hhd := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm
    rw [hd] at hhd
    have hc1 : c1 = (m ^ 2 / 10) % 10 := (List.cons.inj hhd).1
    rw [hl, hd]
    simp [hc1]

lemma units6_a0_bounds (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    (coef (Nat.digits 10 (m ^ 2))).headD 0 ≤ 5 ∧
      1 ≤ (coef (Nat.digits 10 (m ^ 2))).headD 0 := by
  have heq := headD_coef_eq_units_sub_tens m hm
  have hpos := units6_tens_pos m hm h6 hr
  have hle := units6_tens_le_five m hm h6 hr
  omega

lemma units6_root_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    m % 10 = 4 ∨ m % 10 = 6 := by
  have hcases := root_units_cases_of_rise m hm hm0 hr
  rcases hcases with ⟨hunit, h⟩ | ⟨hunit, h⟩ | ⟨hunit, h⟩ | ⟨hunit, h⟩
  · exfalso; omega
  · exfalso; omega
  · exact h
  · exfalso; omega

lemma units6_m_even (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) : m % 2 = 0 := by
  have hm0 : m ^ 2 ≠ 0 := by
    intro h0
    apply hm
    rw [h0]
  have hmod2 : m ^ 2 % 2 = 0 := by
    have h1 := Nat.mod_mod_of_dvd (m ^ 2) (show 2 ∣ 10 by norm_num)
    rw [h6] at h1
    norm_num at h1
    exact h1.symm
  have hpow : m ^ 2 % 2 = (m % 2) ^ 2 % 2 := by rw [Nat.pow_mod]
  have hlt : m % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : m % 2 = 0
  · exact h0
  · have h1 : m % 2 = 1 := by omega
    rw [h1] at hpow
    norm_num at hpow
    omega

end OMA.R_mo_461569_R2.H1Units6

namespace OMA.R_mo_461569_R2.H1Units6

open Nat
open OMA.R_mo_461569_R2.H1W3

private def aOf (m : ℕ) : List ℕ := coef (Nat.digits 10 (m ^ 2))
private def AOf (m : ℕ) : ℕ := Nat.ofDigits 10 (aOf m)
private def a0Of (m : ℕ) : ℕ := (aOf m).headD 0
private def COf (m : ℕ) : ℕ := AOf m / 10
private def rOf (m : ℕ) : ℕ := 3 * (m / 2)
private def famA (a : ℕ) : ℕ := Nat.ofDigits 10 (4 :: List.replicate a 3)

lemma units6_a0_lt_ten (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    a0Of m < 10 := by
  have h := (units6_a0_bounds m hm h6 hr).1
  have h' : a0Of m ≤ 5 := by simpa [a0Of, aOf] using h
  omega

lemma units6_a0_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    1 ≤ a0Of m :=
  (units6_a0_bounds m hm h6 hr).2

lemma units6_a_ne_nil (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) :
    aOf m ≠ [] := by
  apply coef_ne_nil_of_ne_nil
  intro hnil
  have hzero : m ^ 2 = 0 := Nat.digits_eq_nil_iff_eq_zero.mp hnil
  apply hm
  rw [hzero]

lemma units6_A_mod_ten (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    AOf m % 10 = a0Of m := by
  unfold AOf a0Of
  exact ofDigits_mod_ten_eq_headD (aOf m) (units6_a_ne_nil m hm)
    (units6_a0_lt_ten m hm h6 hr)

lemma units6_decomp (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    AOf m = a0Of m + 10 * COf m ∧
      (Nat.digits 10 (COf m)).sum = 6 - a0Of m := by
  have hmod := units6_A_mod_ten m hm h6 hr
  have hdiv := Nat.div_add_mod (AOf m) 10
  have hA : AOf m = a0Of m + 10 * COf m := by
    unfold COf
    omega
  refine ⟨hA, ?_⟩
  have hsumA : (Nat.digits 10 (AOf m)).sum = 6 := by
    have h := rise_A_digit_sum m hm hr
    simpa [AOf, aOf, h6] using h
  have hAne : AOf m ≠ 0 := by
    intro h0
    have hpos := units6_a0_pos m hm h6 hr
    rw [h0] at hmod
    simp at hmod
    omega
  have hdig := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hAne
  rw [hmod] at hdig
  have hsum := congrArg List.sum hdig
  simp only [List.sum_cons] at hsum
  rw [hsumA] at hsum
  unfold COf
  omega

lemma units6_m_sq_mod20 (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    m ^ 2 % 20 = 16 := by
  have hroot := units6_root_units m hm hm0 h6 hr
  have hlt : m % 20 < 20 := Nat.mod_lt m (by decide)
  have hmod10 : (m % 20) % 10 = m % 10 := by
    rw [Nat.mod_mod_of_dvd m (show 10 ∣ 20 by norm_num)]
  have hm20 : m % 20 = 4 ∨ m % 20 = 14 ∨
      m % 20 = 6 ∨ m % 20 = 16 := by
    rcases hroot with h4 | h6'
    · omega
    · omega
  have hpow : m ^ 2 % 20 = (m % 20) ^ 2 % 20 := by rw [Nat.pow_mod]
  rcases hm20 with h | h | h | h <;> rw [h] at hpow <;> norm_num at hpow <;> exact hpow

lemma units6_A_odd (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    AOf m % 2 = 1 := by
  have h9 := rise_nine_mul_add_units m hm hr
  rw [h6] at h9
  have hsq20 := units6_m_sq_mod20 m hm hm0 h6 hr
  have h9mod : (9 * m ^ 2) % 20 = 4 := by
    rw [Nat.mul_mod, hsq20]
  have h9' : 9 * m ^ 2 + 6 = 10 * AOf m := by
    simpa [AOf, aOf] using h9
  have h10 : 10 * AOf m = 9 * m ^ 2 + 6 := by omega
  have h10mod : (10 * AOf m) % 20 = 10 := by
    rw [h10]
    rw [Nat.add_mod, h9mod]
  have hdiv2 := Nat.div_add_mod (AOf m) 2
  have hlt2 : AOf m % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmod2 : (10 * AOf m) % 20 = (10 * (AOf m % 2)) % 20 := by
    have hA2 : AOf m = 2 * (AOf m / 2) + AOf m % 2 := by omega
    conv_lhs => rw [hA2]
    have : 10 * (2 * (AOf m / 2) + AOf m % 2) =
        20 * (AOf m / 2) + 10 * (AOf m % 2) := by ring
    rw [this, Nat.add_comm]
    exact Nat.add_mul_mod_self_left (10 * (AOf m % 2)) 20 (AOf m / 2)
  rw [hmod2] at h10mod
  have hcases : AOf m % 2 = 0 ∨ AOf m % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0] at h10mod; norm_num at h10mod
  · exact h1

lemma units6_four_r_sq (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    4 * rOf m ^ 2 = 10 * a0Of m - 6 + 100 * COf m := by
  have h9 := rise_nine_mul_add_units m hm hr
  rw [h6] at h9
  have hA := (units6_decomp m hm h6 hr).1
  have hmeven := units6_m_even m hm h6
  have h3 : 3 * m = 2 * rOf m := by
    unfold rOf
    have hd := Nat.div_add_mod m 2
    omega
  have hmul : 4 * rOf m ^ 2 = 9 * m ^ 2 := by
    calc
      4 * rOf m ^ 2 = (2 * rOf m) ^ 2 := by ring
      _ = (3 * m) ^ 2 := by rw [h3]
      _ = 9 * m ^ 2 := by ring
  have h9' : 9 * m ^ 2 + 6 = 10 * AOf m := by
    simpa [AOf, aOf] using h9
  have hpos := units6_a0_pos m hm h6 hr
  have h10eq : 10 * AOf m = 10 * a0Of m + 100 * COf m := by
    rw [hA]
    ring
  rw [hmul]
  omega


end OMA.R_mo_461569_R2.H1Units6

namespace OMA.R_mo_461569_R2.H1Units6

open Nat
open OMA.R_mo_461569_R2.H1W3

lemma units6_r_sq_cases (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2)) :
    (a0Of m = 1 ∧ rOf m ^ 2 = 1 + 25 * COf m) ∨
    (a0Of m = 3 ∧ rOf m ^ 2 = 6 + 25 * COf m) ∨
    (a0Of m = 5 ∧ rOf m ^ 2 = 11 + 25 * COf m) := by
  have hb := units6_a0_bounds m hm h6 hr
  have hbounds : a0Of m ≤ 5 ∧ 1 ≤ a0Of m := by
    simpa [a0Of, aOf] using hb
  have h4 := units6_four_r_sq m hm h6 hr
  have hA := (units6_decomp m hm h6 hr).1
  have hodd := units6_A_odd m hm hm0 h6 hr
  have hpar : a0Of m % 2 = 1 := by
    have h := congrArg (fun x => x % 2) hA
    rw [Nat.add_mod, Nat.mul_mod] at h
    norm_num at h
    omega
  have hcases : a0Of m = 1 ∨ a0Of m = 3 ∨ a0Of m = 5 := by
    have h1 := hbounds.2
    have h5 := hbounds.1
    have hlt6 : a0Of m < 6 := by omega
    interval_cases a0Of m <;> omega
  rcases hcases with ha1 | ha3 | ha5
  · refine Or.inl ⟨ha1, ?_⟩
    have h4' : 4 * rOf m ^ 2 = 4 * (1 + 25 * COf m) := by
      rw [h4, ha1]
      norm_num
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4'
  · refine Or.inr (Or.inl ⟨ha3, ?_⟩)
    have h4' : 4 * rOf m ^ 2 = 4 * (6 + 25 * COf m) := by
      rw [h4, ha3]
      norm_num
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4'
  · refine Or.inr (Or.inr ⟨ha5, ?_⟩)
    have h4' : 4 * rOf m ^ 2 = 4 * (11 + 25 * COf m) := by
      rw [h4, ha5]
      norm_num
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4'

lemma digits_sum_zero_eq_zero (C : ℕ)
    (h : (Nat.digits 10 C).sum = 0) : C = 0 := by
  by_contra hC
  have hne : Nat.digits 10 C ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hC
  have hmem := List.getLast_mem hne
  have hlast : 1 ≤ (Nat.digits 10 C).getLast hne := by
    have hp := Nat.getLast_digit_ne_zero 10 hC
    omega
  have hle := List.le_sum_of_mem hmem
  omega

lemma eq_pow10_of_digit_sum_one : ∀ C : ℕ,
    (Nat.digits 10 C).sum = 1 → ∃ k : ℕ, C = 10 ^ k := by
  intro C
  induction C using Nat.strong_induction_on with
  | h C ih =>
    intro hsum
    by_cases hC0 : C = 0
    · subst C
      simp at hsum
    have hdig := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hC0
    have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
    have hq : C / 10 < C := Nat.div_lt_self hCpos (by decide)
    rw [hdig, List.sum_cons] at hsum
    have hremlt : C % 10 < 10 := Nat.mod_lt C (by decide)
    by_cases hrem0 : C % 10 = 0
    · have htail : (Nat.digits 10 (C / 10)).sum = 1 := by omega
      obtain ⟨k, hk⟩ := ih (C / 10) hq htail
      refine ⟨k + 1, ?_⟩
      have hdecomp := Nat.div_add_mod C 10
      rw [hrem0, hk] at hdecomp
      calc C = 10 * 10 ^ k := by omega
        _ = 10 ^ (k + 1) := by ring
    · have hrem1 : C % 10 = 1 := by omega
      have htail0 : (Nat.digits 10 (C / 10)).sum = 0 := by omega
      have hq0 : C / 10 = 0 := digits_sum_zero_eq_zero _ htail0
      refine ⟨0, ?_⟩
      have hdecomp := Nat.div_add_mod C 10
      rw [hrem1, hq0] at hdecomp
      norm_num
      omega

lemma sq_mod_eight (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hlt : x % 8 < 8 := Nat.mod_lt x (by decide)
  have hpow : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  interval_cases h : x % 8 <;> norm_num at hpow <;> omega

lemma units6_a0_five (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h6 : m ^ 2 % 10 = 6) (hr : Rise (m ^ 2))
    (ha5 : a0Of m = 5) : m = 4 := by
  have hcases := units6_r_sq_cases m hm hm0 h6 hr
  rcases hcases with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨h5, hrsq⟩
  · omega
  · omega
  have hCsum := (units6_decomp m hm h6 hr).2
  rw [ha5] at hCsum
  norm_num at hCsum
  obtain ⟨k, hk⟩ := eq_pow10_of_digit_sum_one (COf m) hCsum
  have hrsq' : rOf m ^ 2 = 11 + 25 * 10 ^ k := by rw [hrsq, hk]
  have hk0 : k = 0 := by
    by_contra hkne
    have hkpos : 1 ≤ k := by omega
    have hmod8 : rOf m ^ 2 % 8 = (11 + 25 * 10 ^ k) % 8 := by rw [hrsq']
    have hsq8 := sq_mod_eight (rOf m)
    by_cases hk1 : k = 1
    · subst k
      norm_num at hmod8
      rcases hsq8 with h | h | h <;> omega
    · by_cases hk2 : k = 2
      · subst k
        norm_num at hmod8
        rcases hsq8 with h | h | h <;> omega
      · have hk3 : 3 ≤ k := by omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        have h10 : 10 ^ (j + 3) % 8 = 0 := by
          have hmul : 10 ^ (j + 3) = 10 ^ j * 1000 := by
            rw [pow_add]
            norm_num
          rw [hmul, Nat.mul_mod]
          norm_num
        have hrhs : (11 + 25 * 10 ^ (j + 3)) % 8 = 3 := by
          rw [Nat.add_mod, Nat.mul_mod, h10]
        rw [hrhs] at hmod8
        rcases hsq8 with h | h | h <;> omega
  rw [hk0] at hrsq'
  norm_num at hrsq'
  have hrle : rOf m ≤ 6 := by
    by_contra hgt
    have hge7 : 7 ≤ rOf m := by omega
    nlinarith [Nat.zero_le (rOf m)]
  have hrge : 6 ≤ rOf m := by
    by_contra hlt
    have hle5 : rOf m ≤ 5 := by omega
    nlinarith [Nat.zero_le (rOf m)]
  have hr6eq : rOf m = 6 := by omega
  have hmeven := units6_m_even m hm h6
  unfold rOf at hr6eq
  have hd := Nat.div_add_mod m 2
  omega

lemma famA_three_mul (a : ℕ) :
    3 * famA a = 10 ^ (a + 1) + 2 := by
  have h := OMA.R_mo_461569_R2.rep_three a
  simp only [famA, Nat.ofDigits_cons]
  rw [pow_succ]
  omega

lemma units6_classification_of_remaining
    (h3 : ∀ C r : ℕ, (Nat.digits 10 C).sum = 3 →
      r ^ 2 = 6 + 25 * C → (r = 9 ∧ C = 3) ∨ (r = 159 ∧ C = 1011))
    (h1 : ∀ C r : ℕ, (Nat.digits 10 C).sum = 5 →
      r ^ 2 = 1 + 25 * C →
        r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5 * 10 ^ a + 1)
    : ∀ m : ℕ, m ^ 2 / 10 ≠ 0 → m ^ 2 % 10 = 6 → Rise (m ^ 2) →
        (∃ a : ℕ, m = famA a) ∨ m = 6 ∨ m = 16 ∨ m = 106 ∨ m = 116 := by
  intro m hm h6 hr
  have hm0 : m % 10 ≠ 0 := by
    intro h0
    have hpow : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by rw [Nat.pow_mod]
    rw [h0] at hpow
    norm_num at hpow
    omega
  have hcases := units6_r_sq_cases m hm hm0 h6 hr
  have hmeven := units6_m_even m hm h6
  rcases hcases with ⟨ha1, hr1⟩ | ⟨ha3, hr3⟩ | ⟨ha5, hr5⟩
  · have hCsum := (units6_decomp m hm h6 hr).2
    rw [ha1] at hCsum
    norm_num at hCsum
    rcases h1 (COf m) (rOf m) hCsum hr1 with hr24 | hr174 | ⟨a, hapos, hra⟩
    · unfold rOf at hr24
      have hd := Nat.div_add_mod m 2
      have hm16 : m = 16 := by omega
      exact Or.inr (Or.inr (Or.inl hm16))
    · unfold rOf at hr174
      have hd := Nat.div_add_mod m 2
      have hm116 : m = 116 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr hm116)))
    · have h3m : 3 * m = 10 ^ (a + 1) + 2 := by
        have hd := Nat.div_add_mod m 2
        have hm2 : m = 2 * (m / 2) := by omega
        have h3m1 : 3 * m = 6 * (m / 2) := by omega
        calc
          3 * m = 6 * (m / 2) := h3m1
          _ = 2 * rOf m := by unfold rOf; ring
          _ = 2 * (5 * 10 ^ a + 1) := by rw [hra]
          _ = 10 * 10 ^ a + 2 := by ring
          _ = 10 ^ (a + 1) + 2 := by rw [pow_succ]; ring
      have hfam := famA_three_mul a
      have hmeq : m = famA a := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
        rw [hfam]
        exact h3m
      exact Or.inl ⟨a, hmeq⟩
  · have hCsum := (units6_decomp m hm h6 hr).2
    rw [ha3] at hCsum
    norm_num at hCsum
    rcases h3 (COf m) (rOf m) hCsum hr3 with ⟨hr9, _⟩ | ⟨hr159, _⟩
    · unfold rOf at hr9
      have hd := Nat.div_add_mod m 2
      have hm6 : m = 6 := by omega
      exact Or.inr (Or.inl hm6)
    · unfold rOf at hr159
      have hd := Nat.div_add_mod m 2
      have hm106 : m = 106 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl hm106)))
  · have hm4 := units6_a0_five m hm hm0 h6 hr ha5
    exact Or.inl ⟨0, by rw [hm4]; simp [famA]⟩

end OMA.R_mo_461569_R2.H1Units6

namespace OMA.R_mo_461569_R2.H1W5

open Nat

/-! ### Repunits -/

/-- Decimal repunit with `k` ones. -/
private def R (k : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate k 1)

lemma R_succ (k : ℕ) : R (k + 1) = 1 + 10 * R k := by
  simp [R, List.replicate_succ, Nat.ofDigits_cons]

lemma nine_mul_R_add_one (k : ℕ) : 9 * R k + 1 = 10 ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [R_succ, pow_succ]
    omega

lemma ofDigits_replicate_eq_mul_R (d k : ℕ) :
    Nat.ofDigits 10 (List.replicate k d) = d * R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, R_succ]
    ring

/-! ### The difference (`a`-vector) of a digit list -/

/-- Adjacent differences of a little-endian digit list, ending with the top
digit: `coef [c0,c1,...,cL] = [c0-c1, ..., c_{L-1}-cL, cL]`. -/
private def coef : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: t => (x - y) :: coef (y :: t)

@[simp] lemma coef_nil : coef [] = [] := rfl
@[simp] lemma coef_singleton (x : ℕ) : coef [x] = [x] := rfl
@[simp] lemma coef_cons_cons (x y : ℕ) (t : List ℕ) :
    coef (x :: y :: t) = (x - y) :: coef (y :: t) := rfl

lemma coef_length : ∀ l : List ℕ, (coef l).length = l.length
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      simp only [coef_cons_cons, List.length_cons]
      rw [coef_length (y :: t)]
      cases t <;> simp

lemma coef_ne_nil_of_ne_nil {l : List ℕ} (hl : l ≠ []) : coef l ≠ [] := by
  intro h
  have := coef_length l
  rw [h] at this
  simp at this
  exact hl (List.length_eq_zero_iff.mp this.symm)

lemma coef_getLast? : ∀ l : List ℕ, (coef l).getLast? = l.getLast?
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      have hne : coef (y :: t) ≠ [] :=
        coef_ne_nil_of_ne_nil (by cases t <;> simp)
      cases hc : coef (y :: t) with
      | nil => exact (hne hc).elim
      | cons z zs =>
          rw [coef_cons_cons, hc]
          simp only [List.getLast?_cons_cons]
          rw [← hc]
          exact coef_getLast? (y :: t)

lemma coef_getLast_eq {l : List ℕ} (hl : l ≠ []) (ha : coef l ≠ []) :
    (coef l).getLast ha = l.getLast hl := by
  have h := coef_getLast? l
  rw [List.getLast?_eq_getLast_of_ne_nil ha,
      List.getLast?_eq_getLast_of_ne_nil hl] at h
  exact Option.some.inj h

/-- For a nonincreasing chain, the sum of the adjacent differences telescopes
to the head digit. -/
lemma coef_sum_eq_headD : ∀ {l : List ℕ}, List.IsChain (· ≥ ·) l →
    (coef l).sum = l.headD 0
  | [], _ => by simp [coef]
  | [x], _ => by simp [coef]
  | x :: y :: t, hc => by
      rw [List.isChain_cons_cons] at hc
      have hxy : x ≥ y := hc.1
      have ih := coef_sum_eq_headD hc.2
      simp only [coef_cons_cons, List.sum_cons]
      rw [ih]
      simp only [List.headD_cons]
      omega

lemma coef_lt_ten : ∀ {l : List ℕ}, List.IsChain (· ≥ ·) l →
    (∀ x ∈ l, x < 10) → ∀ y ∈ coef l, y < 10
  | [], _, _, y, hy => by simp [coef] at hy
  | [x], _, hx, y, hy => by
      simp only [coef_singleton, List.mem_singleton] at hy
      subst y
      exact hx x (by simp)
  | x :: y :: t, hc, hx, z, hz => by
      rw [List.isChain_cons_cons] at hc
      simp only [coef_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have hxt : x < 10 := hx x (by simp)
        have hxy : x ≥ y := hc.1
        omega
      · exact coef_lt_ten hc.2 (fun w hw => hx w (by simp [hw])) z hz

/-! ### Repunit expansion from an `a`-vector -/

/-- Sum of `a_j` copies of repunit `R (j+1)` (little-endian coefficient
list `a`).  The recursion uses `R (j+2) = 1 + 10 * R (j+1)`. -/
private def repSum : List ℕ → ℕ
  | [] => 0
  | a₀ :: rest => a₀ + rest.sum + 10 * repSum rest

lemma nine_mul_repSum_add_sum : ∀ a : List ℕ,
    9 * repSum a + a.sum = 10 * Nat.ofDigits 10 a
  | [] => by simp [repSum]
  | a₀ :: rest => by
      have ih := nine_mul_repSum_add_sum rest
      simp only [repSum, List.sum_cons, Nat.ofDigits_cons]
      nlinarith

/-- Key identity relating `ofDigits`, its difference vector, and the head
digit (equivalently `10 * ofDigits (coef l) = 9 * ofDigits l + head`). -/
lemma nine_mul_ofDigits_coef_add_headD : ∀ {l : List ℕ},
    List.IsChain (· ≥ ·) l →
    9 * Nat.ofDigits 10 l + l.headD 0 = 10 * Nat.ofDigits 10 (coef l)
  | [], _ => by simp [coef]
  | [x], _ => by simp [coef]; omega
  | x :: y :: t, hc => by
      rw [List.isChain_cons_cons] at hc
      have hxy : x ≥ y := hc.1
      have ih := nine_mul_ofDigits_coef_add_headD hc.2
      simp only [List.headD_cons, Nat.ofDigits_cons] at ih
      simp only [coef_cons_cons, Nat.ofDigits_cons, List.headD_cons]
      have hsub : x - y + y = x := by omega
      nlinarith [ih, hsub]

/-- If `l` is a digit list in nonincreasing order, then its value is the
repunit expansion of `coef l`. -/
lemma ofDigits_eq_repSum_coef {l : List ℕ}
    (hc : List.IsChain (· ≥ ·) l) :
    Nat.ofDigits 10 l = repSum (coef l) := by
  have h1 := nine_mul_ofDigits_coef_add_headD hc
  have h2 := nine_mul_repSum_add_sum (coef l)
  rw [coef_sum_eq_headD hc] at h2
  omega

/-! ### Applying the structure to `Rise (m^2)` -/

/-- The `H1` hypothesis on the digit chain of `n`. -/
private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

lemma digits_eq_units_cons (n : ℕ) (hn : n ≠ 0) :
    Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
  Nat.digits_eq_cons_digits_div (by decide) hn

lemma rise_digits_chain (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    List.IsChain (· ≥ ·) (Nat.digits 10 n) := by
  have hn0 : n ≠ 0 := by intro h0; apply hn; simp [h0]
  rw [digits_eq_units_cons n hn0]
  rw [Rise] at h
  rcases hd : Nat.digits 10 (n / 10) with _ | ⟨y, ys⟩
  · exact (Nat.digits_ne_nil_iff_ne_zero.mpr hn hd).elim
  · rw [hd] at h
    rw [List.isChain_cons_cons] at h
    rw [List.isChain_cons_cons]
    refine ⟨?_, h.2⟩
    omega

lemma rise_head_eq_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (_h : Rise (m ^ 2)) :
    (Nat.digits 10 (m ^ 2)).headD 0 = m ^ 2 % 10 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  rw [digits_eq_units_cons _ hm0]
  simp

lemma rise_digits_lt_ten (m : ℕ) :
    ∀ x ∈ Nat.digits 10 (m ^ 2), x < 10 :=
  fun _ hx => Nat.digits_lt_base (by decide) hx

/-! ### Last element bound in a nonincreasing chain -/

lemma last_le_of_mem_of_isChain_ge :
    ∀ {l : List ℕ}, ∀ (hne : l ≠ []), List.IsChain (· ≥ ·) l →
      ∀ {x : ℕ}, x ∈ l → l.getLast hne ≤ x := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hc x hx
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst x
      simp
    | cons b bs =>
      rw [List.isChain_cons_cons] at hc
      simp only [List.mem_cons] at hx
      have hne' : (b :: bs) ≠ [] := by simp
      have hlast : (a :: b :: bs).getLast hne = (b :: bs).getLast hne' := by
        simp
      rw [hlast]
      rcases hx with rfl | hx
      · have hbl := ih hne' hc.2 (x := b) (by simp)
        exact le_trans hbl hc.1
      · exact ih hne' hc.2 (by simp [hx])

lemma rise_units_ge_two (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    2 ≤ n % 10 := by
  have hne : Nat.digits 10 (n / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hn
  rcases hd : Nat.digits 10 (n / 10) with _ | ⟨y, ys⟩
  · exact (hne hd).elim
  · rw [Rise, hd, List.isChain_cons_cons] at h
    have hrel : n % 10 - 1 ≥ y := h.1
    have hlastpos : 1 ≤ (y :: ys).getLast (by simp) := by
      have hp := Nat.getLast_digit_ne_zero 10 hn
      have hcong := List.getLast_congr (l₁ := Nat.digits 10 (n / 10))
        (l₂ := y :: ys) hne (by simp) hd
      rw [hcong] at hp
      omega
    have hyle : (y :: ys).getLast (by simp) ≤ y :=
      last_le_of_mem_of_isChain_ge (by simp) h.2 (x := y) (by simp)
    omega

lemma rise_coef_sum_eq_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (coef (Nat.digits 10 (m ^ 2))).sum = m ^ 2 % 10 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  rw [coef_sum_eq_headD hc, rise_head_eq_units m hm h]

lemma rise_coef_lt_ten (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    ∀ y ∈ coef (Nat.digits 10 (m ^ 2)), y < 10 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  exact coef_lt_ten hc (rise_digits_lt_ten m)

/-- `a_0 = c_0 - c_1` is positive under the strict rise condition. -/
lemma rise_coef_headD_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    0 < (coef (Nat.digits 10 (m ^ 2))).headD 0 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  have hc_eq : Nat.digits 10 (m ^ 2) =
      m ^ 2 % 10 :: Nat.digits 10 (m ^ 2 / 10) :=
    digits_eq_units_cons _ hm0
  have htail : Nat.digits 10 (m ^ 2 / 10) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr hm
  rcases ht : Nat.digits 10 (m ^ 2 / 10) with _ | ⟨y, ys⟩
  · exact (htail ht).elim
  · have hge : 2 ≤ m ^ 2 % 10 := rise_units_ge_two (m ^ 2) hm h
    rw [Rise, ht, List.isChain_cons_cons] at h
    have hrel : m ^ 2 % 10 - 1 ≥ y := h.1
    have hcoef : coef (Nat.digits 10 (m ^ 2)) =
        ((m ^ 2 % 10) - y) :: coef (y :: ys) := by
      rw [hc_eq, ht, coef_cons_cons]
    rw [hcoef]
    simp only [List.headD_cons]
    omega

/-- The difference list of the square digits is a valid digit list for
`A = ofDigits 10 (coef (digits (m^2)))`. -/
lemma rise_coef_digits (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    Nat.digits 10 (Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2)))) =
      coef (Nat.digits 10 (m ^ 2)) := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  let l := Nat.digits 10 (m ^ 2)
  let a := coef l
  have hl : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have ha : a ≠ [] := coef_ne_nil_of_ne_nil hl
  have hlt : ∀ y ∈ a, y < 10 := rise_coef_lt_ten m hm h
  have hlast : a.getLast ha ≠ 0 := by
    have hlastl : l.getLast hl ≠ 0 := Nat.getLast_digit_ne_zero 10 hm0
    rw [coef_getLast_eq hl ha]
    exact hlastl
  exact Nat.digits_ofDigits 10 (by decide) a hlt (fun _ => hlast)

lemma rise_A_digit_sum (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    (Nat.digits 10 (Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))))).sum =
      m ^ 2 % 10 := by
  rw [rise_coef_digits m hm h]
  exact rise_coef_sum_eq_units m hm h

lemma rise_repSum_eq_sq (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    repSum (coef (Nat.digits 10 (m ^ 2))) = m ^ 2 := by
  have hc := rise_digits_chain (m ^ 2) hm h
  have hrep := ofDigits_eq_repSum_coef hc
  have hdig : Nat.ofDigits 10 (Nat.digits 10 (m ^ 2)) = m ^ 2 :=
    Nat.ofDigits_digits 10 (m ^ 2)
  rw [hdig] at hrep
  exact hrep.symm

lemma rise_nine_mul_add_units (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    9 * m ^ 2 + m ^ 2 % 10 =
      10 * Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))) := by
  have hc := rise_digits_chain (m ^ 2) hm h
  have h1 := nine_mul_ofDigits_coef_add_headD hc
  rw [Nat.ofDigits_digits, rise_head_eq_units m hm h] at h1
  exact h1

lemma ofDigits_mod_ten_eq_headD (a : List ℕ) (ha : a ≠ [])
    (hhead : a.headD 0 < 10) :
    Nat.ofDigits 10 a % 10 = a.headD 0 := by
  cases h : a with
  | nil => exact (ha h).elim
  | cons x xs =>
      rw [h] at hhead
      simp only [List.headD_cons] at hhead ⊢
      rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hhead

lemma rise_A_mod_ten_pos (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))) % 10 ≠ 0 := by
  have hm0 : m ^ 2 ≠ 0 := by intro h0; apply hm; simp [h0]
  let l := Nat.digits 10 (m ^ 2)
  let a := coef l
  have hl : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have ha : a ≠ [] := coef_ne_nil_of_ne_nil hl
  have hpos : 0 < a.headD 0 := rise_coef_headD_pos m hm h
  have hlt : ∀ y ∈ a, y < 10 := rise_coef_lt_ten m hm h
  have hheadlt : a.headD 0 < 10 := by
    cases h : a with
    | nil => exact (ha h).elim
    | cons x xs =>
        simp only [List.headD_cons]
        exact hlt x (by rw [h]; simp)
  have hmod := ofDigits_mod_ten_eq_headD a ha hheadlt
  rw [hmod]
  omega

lemma square_units_ge_two (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (h : Rise (m ^ 2)) :
    2 ≤ m ^ 2 % 10 :=
  rise_units_ge_two (m ^ 2) hm h

lemma rise_units_ne_one (n : ℕ) (hn : n / 10 ≠ 0) (h : Rise n) :
    n % 10 ≠ 1 := by
  have := rise_units_ge_two n hn h
  omega

lemma root_units_cases_of_rise (m : ℕ) (hm : m ^ 2 / 10 ≠ 0)
    (hm0 : m % 10 ≠ 0) (h : Rise (m ^ 2)) :
    (m ^ 2 % 10 = 4 ∧ (m % 10 = 2 ∨ m % 10 = 8)) ∨
    (m ^ 2 % 10 = 5 ∧ m % 10 = 5) ∨
    (m ^ 2 % 10 = 6 ∧ (m % 10 = 4 ∨ m % 10 = 6)) ∨
    (m ^ 2 % 10 = 9 ∧ (m % 10 = 3 ∨ m % 10 = 7)) := by
  have hge : 2 ≤ m ^ 2 % 10 := square_units_ge_two m hm h
  have hsq : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by rw [Nat.pow_mod]
  have hlt : m % 10 < 10 := Nat.mod_lt m (by decide)
  interval_cases h : m % 10
  · exact (hm0 rfl).elim
  · exfalso; norm_num [h] at hsq; omega
  · exact Or.inl ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, Or.inl rfl⟩))
  · exact Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩))
  · exact Or.inl ⟨by norm_num [h] at hsq; omega, Or.inr rfl⟩
  · exfalso; norm_num [h] at hsq; omega

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma ofDigits_eq_zero_of_sum_zero : ∀ l : List ℕ,
    l.sum = 0 → Nat.ofDigits 10 l = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.sum_cons] at h
      have hx : x = 0 := by omega
      have hxs : xs.sum = 0 := by omega
      simp [Nat.ofDigits_cons, hx, ofDigits_eq_zero_of_sum_zero xs hxs]

lemma ofDigits_eq_pow_ten_of_sum_one : ∀ l : List ℕ,
    (∀ x ∈ l, x < 10) → l.sum = 1 →
      ∃ k : ℕ, Nat.ofDigits 10 l = 10 ^ k
  | [], _, h => by simp at h
  | x :: xs, hlt, hsum => by
      simp only [List.sum_cons] at hsum
      have hxlt : x < 10 := hlt x (by simp)
      have hxslt : ∀ y ∈ xs, y < 10 := fun y hy => hlt y (by simp [hy])
      interval_cases x
      · have hxs : xs.sum = 1 := by omega
        obtain ⟨k, hk⟩ := ofDigits_eq_pow_ten_of_sum_one xs hxslt hxs
        refine ⟨k + 1, ?_⟩
        simp only [Nat.ofDigits_cons, hk, pow_succ]
        ring
      · have hxs : xs.sum = 0 := by omega
        have hzero := ofDigits_eq_zero_of_sum_zero xs hxs
        refine ⟨0, ?_⟩
        simp only [Nat.ofDigits_cons, hzero]
        norm_num
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega

lemma ofDigits_eq_forms_of_sum_two : ∀ l : List ℕ,
    (∀ x ∈ l, x < 10) → l.sum = 2 →
      (∃ p : ℕ, Nat.ofDigits 10 l = 2 * 10 ^ p) ∨
      (∃ p q : ℕ, q < p ∧ Nat.ofDigits 10 l = 10 ^ p + 10 ^ q)
  | [], _, h => by simp at h
  | x :: xs, hlt, hsum => by
      simp only [List.sum_cons] at hsum
      have hxlt : x < 10 := hlt x (by simp)
      have hxslt : ∀ y ∈ xs, y < 10 := fun y hy => hlt y (by simp [hy])
      interval_cases x
      · have hxs : xs.sum = 2 := by omega
        rcases ofDigits_eq_forms_of_sum_two xs hxslt hxs with
          ⟨p, hp⟩ | ⟨p, q, hpq, hpqeq⟩
        · left
          refine ⟨p + 1, ?_⟩
          simp only [Nat.ofDigits_cons, hp, pow_succ]
          ring
        · right
          refine ⟨p + 1, q + 1, by omega, ?_⟩
          simp only [Nat.ofDigits_cons, hpqeq, pow_succ]
          ring
      · have hxs : xs.sum = 1 := by omega
        obtain ⟨k, hk⟩ := ofDigits_eq_pow_ten_of_sum_one xs hxslt hxs
        right
        refine ⟨k + 1, 0, by omega, ?_⟩
        simp only [Nat.ofDigits_cons, hk, pow_succ]
        ring
      · have hxs : xs.sum = 0 := by omega
        have hzero := ofDigits_eq_zero_of_sum_zero xs hxs
        left
        refine ⟨0, ?_⟩
        simp only [Nat.ofDigits_cons, hzero]
        ring
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma units5_A_shapes (A : ℕ) (hAmod : A % 10 = 3)
    (hAsum : (Nat.digits 10 A).sum = 5) :
    (∃ a : ℕ, 1 ≤ a ∧ A = 3 + 2 * 10 ^ a) ∨
    (∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ A = 3 + 10 ^ a + 10 ^ b) := by
  have hA0 : A ≠ 0 := by
    intro h; rw [h] at hAmod; norm_num at hAmod
  have hdig : Nat.digits 10 A = 3 :: Nat.digits 10 (A / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hA0, hAmod]
  rw [hdig, List.sum_cons] at hAsum
  have htail : (Nat.digits 10 (A / 10)).sum = 2 := by omega
  have hlt : ∀ x ∈ Nat.digits 10 (A / 10), x < 10 :=
    fun x hx => Nat.digits_lt_base (by decide : 1 < 10) hx
  have hB : A = 3 + 10 * (A / 10) := by
    have hdm := Nat.div_add_mod A 10
    omega
  have hBval : Nat.ofDigits 10 (Nat.digits 10 (A / 10)) = A / 10 :=
    Nat.ofDigits_digits 10 (A / 10)
  rcases ofDigits_eq_forms_of_sum_two (Nat.digits 10 (A / 10)) hlt htail with
    ⟨p, hp⟩ | ⟨p, q, hpq, hpqeq⟩
  · left
    refine ⟨p + 1, by omega, ?_⟩
    have hBp : A / 10 = 2 * 10 ^ p := by rw [← hBval, hp]
    rw [hB, hBp, pow_succ]
    ring
  · right
    refine ⟨p + 1, q + 1, by omega, by omega, ?_⟩
    have hBpq : A / 10 = 10 ^ p + 10 ^ q := by rw [← hBval, hpqeq]
    rw [hB, hBpq, pow_succ, pow_succ]
    ring

lemma sq_mod_ten_of_mod_ten_five (m : ℕ) (hm : m % 10 = 5) :
    m ^ 2 % 10 = 5 := by
  have hm' : m = 10 * (m / 10) + 5 := by
    have := Nat.div_add_mod m 10
    omega
  rw [hm']
  have h : (10 * (m / 10) + 5) ^ 2 % 10 = 5 := by
    have h10 : (10 * (m / 10) + 5) ^ 2 =
        10 * (10 * (m / 10) ^ 2 + 10 * (m / 10) + 2) + 5 := by ring
    rw [h10]
    omega
  exact h

lemma units5_A_mod_ten (m : ℕ) (hm : m ^ 2 / 10 ≠ 0) (hm5 : m % 10 = 5)
    (h : Rise (m ^ 2)) :
    Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2))) % 10 = 3 := by
  let A := Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2)))
  let t := m / 10
  have h9 := rise_nine_mul_add_units m hm h
  have hsq : m ^ 2 % 10 = 5 := sq_mod_ten_of_mod_ten_five m hm5
  rw [hsq] at h9
  have hm' : m = 10 * t + 5 := by
    have := Nat.div_add_mod m 10
    dsimp [t]
    omega
  have hm2 : 9 * m ^ 2 + 5 = 10 * (90 * t * t + 90 * t + 23) := by
    conv_lhs => rw [hm']
    ring
  have hAeq : A = 90 * t * t + 90 * t + 23 := by
    have : 10 * A = 10 * (90 * t * t + 90 * t + 23) := by
      omega
    omega
  have hAeq' : A = 10 * (9 * t * t + 9 * t + 2) + 3 := by
    rw [hAeq]
    ring
  have hAmod : A % 10 = 3 := by
    rw [hAeq']
    omega
  exact hAmod

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma two_pow_add_one_le_five_pow_pred : ∀ k : ℕ,
    2 ^ (k + 2) + 1 ≤ 5 ^ (k + 1)
  | 0 => by norm_num
  | k + 1 => by
      have ih := two_pow_add_one_le_five_pow_pred k
      have hpos : 0 < 5 ^ (k + 1) := pow_pos (by decide) _
      calc
        2 ^ (k + 1 + 2) + 1 = 2 * 2 ^ (k + 2) + 1 := by
          rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
          ring
        _ ≤ 5 ^ (k + 1 + 1) := by
          have h5 : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := by
            rw [pow_succ]; ring
          rw [h5]
          nlinarith

lemma two_pow_add_two_le_five_pow_pred : ∀ k : ℕ,
    2 ^ (k + 3) + 2 ≤ 5 ^ (k + 2)
  | 0 => by norm_num
  | k + 1 => by
      have ih := two_pow_add_two_le_five_pow_pred k
      have hpos : 0 < 5 ^ (k + 2) := pow_pos (by decide) _
      calc
        2 ^ (k + 1 + 3) + 2 = 2 * 2 ^ (k + 3) + 2 := by
          rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
          ring
        _ ≤ 5 ^ (k + 2 + 1) := by
          have h5 : 5 ^ (k + 2 + 1) = 5 * 5 ^ (k + 2) := by
            rw [pow_succ]; ring
          rw [h5]
          nlinarith

lemma two_pow_eq_five_pow_add_one {a : ℕ} (ha : 1 ≤ a)
    (h : 2 ^ a = 5 ^ (a - 1) + 1) : a = 1 := by
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  let k := a - 2
  have hae : a = k + 2 := by dsimp [k]; omega
  have hpred : a - 1 = k + 1 := by dsimp [k]; omega
  have hle := two_pow_add_one_le_five_pow_pred k
  rw [← hae, ← hpred] at hle
  omega

lemma five_pow_eq_two_pow_add_one {a : ℕ} (ha : 1 ≤ a)
    (h : 5 ^ (a - 1) = 2 ^ a + 1) : a = 2 := by
  by_cases ha1 : a = 1
  · subst a; norm_num at h
  · have ha2 : 2 ≤ a := by omega
    by_cases ha2eq : a = 2
    · exact ha2eq
    · have ha3 : 3 ≤ a := by omega
      let k := a - 3
      have hae : a = k + 3 := by dsimp [k]; omega
      have hpred : a - 1 = k + 2 := by dsimp [k]; omega
      have hle := two_pow_add_two_le_five_pow_pred k
      rw [← hae, ← hpred] at hle
      omega

lemma prime_five : Nat.Prime 5 := by norm_num

lemma five_pow_dvd_mul_coprime {k x y : ℕ}
    (hcop : Nat.Coprime x y) (hdvd : 5 ^ k ∣ x * y) :
    5 ^ k ∣ x ∨ 5 ^ k ∣ y := by
  by_cases hx : 5 ∣ x
  · left
    have hy : ¬ 5 ∣ y := by
      intro hy
      have hg : 5 ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
      rw [hcop] at hg
      norm_num at hg
    have hc : Nat.Coprime (5 ^ k) y :=
      (prime_five.coprime_pow_of_not_dvd hy).symm
    exact (hc.dvd_mul_right).mp hdvd
  · right
    have hc : Nat.Coprime (5 ^ k) x :=
      (prime_five.coprime_pow_of_not_dvd hx).symm
    exact (hc.dvd_mul_left).mp hdvd

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma eq_one_of_odd_dvd_two_pow {z a : ℕ} (hodd : z % 2 = 1)
    (hdvd : z ∣ 2 ^ a) : z = 1 := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨m, hm, rfl⟩
  by_cases hm0 : m = 0
  · subst m; simp
  · have hm1 : 1 ≤ m := by omega
    have h2dvd : 2 ∣ 2 ^ m := by
      have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      rw [hp]
      exact dvd_mul_right 2 _
    rcases h2dvd with ⟨c, hc⟩
    omega

lemma dioph_case1 (a u : ℕ) (ha : 1 ≤ a)
    (hu : u * (u + 1) = 2 * 10 ^ (a - 1)) :
    (a = 1 ∧ u = 1) ∨ (a = 2 ∧ u = 4) := by
  have hpow : 2 * 10 ^ (a - 1) = 2 ^ a * 5 ^ (a - 1) := by
    have hae : a = (a - 1) + 1 := by omega
    calc
      2 * 10 ^ (a - 1) = 2 * (2 * 5) ^ (a - 1) := by norm_num
      _ = 2 * (2 ^ (a - 1) * 5 ^ (a - 1)) := by rw [mul_pow]
      _ = (2 * 2 ^ (a - 1)) * 5 ^ (a - 1) := by ring
      _ = 2 ^ a * 5 ^ (a - 1) := by
        have h2 : 2 * 2 ^ (a - 1) = 2 ^ a := by
          conv_rhs => rw [hae]
          rw [pow_succ, mul_comm]
        rw [h2]
  have hu' : u * (u + 1) = 2 ^ a * 5 ^ (a - 1) := by
    rw [← hpow]
    exact hu
  have hcop : Nat.Coprime u (u + 1) := by
    rw [Nat.coprime_self_add_right]
    simp
  have hdvd : 5 ^ (a - 1) ∣ u * (u + 1) := by
    refine ⟨2 ^ a, ?_⟩
    rw [mul_comm (5 ^ (a - 1)) (2 ^ a)]
    exact hu'
  have hsplit := five_pow_dvd_mul_coprime hcop hdvd
  rcases hsplit with hleft | hright
  · rcases hleft with ⟨w, hw⟩
    have hw_eq : w * (5 ^ (a - 1) * w + 1) = 2 ^ a := by
      apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 5) (a - 1))
      calc
        5 ^ (a - 1) * (w * (5 ^ (a - 1) * w + 1))
            = (5 ^ (a - 1) * w) * (5 ^ (a - 1) * w + 1) := by ring
        _ = u * (u + 1) := by rw [← hw]
        _ = 2 ^ a * 5 ^ (a - 1) := hu'
        _ = 5 ^ (a - 1) * 2 ^ a := by ring
    have hwdvd : w ∣ 2 ^ a := ⟨5 ^ (a - 1) * w + 1, hw_eq.symm⟩
    obtain ⟨j, hjle, hwj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hwdvd
    have hjeq : 2 ^ j * (5 ^ (a - 1) * 2 ^ j + 1) = 2 ^ a := by
      rw [← hwj]
      exact hw_eq
    have hj0 : j = 0 := by
      by_contra hjn
      have hj1 : 1 ≤ j := by omega
      let Y := 5 ^ (a - 1) * 2 ^ j + 1
      have hYodd : Y % 2 = 1 := by
        dsimp [Y]
        have hjp : j = (j - 1) + 1 := by omega
        rw [hjp, pow_succ]
        have heven : 5 ^ (a - 1) * (2 ^ (j - 1) * 2) + 1 =
            2 * (5 ^ (a - 1) * 2 ^ (j - 1)) + 1 := by ring
        rw [heven]
        omega
      have hYeq : Y = 2 ^ (a - j) := by
        apply Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) j)
        calc
          2 ^ j * Y = 2 ^ a := hjeq
          _ = 2 ^ (j + (a - j)) := by rw [show j + (a - j) = a by omega]
          _ = 2 ^ j * 2 ^ (a - j) := by rw [pow_add]
      have hYge2 : 2 ≤ Y := by
        dsimp [Y]
        have h1 : 0 < 5 ^ (a - 1) := pow_pos (by decide) _
        have h2 : 0 < 2 ^ j := pow_pos (by decide) _
        nlinarith
      by_cases hzero : a - j = 0
      · rw [hzero] at hYeq
        norm_num at hYeq
        omega
      · have hpos : 1 ≤ a - j := by omega
        have h2dvd : 2 ∣ 2 ^ (a - j) := by
          have hp : 2 ^ (a - j) = 2 * 2 ^ (a - j - 1) := by
            conv_lhs => rw [show a - j = (a - j - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          rw [hp]
          exact dvd_mul_right 2 _
        rcases h2dvd with ⟨c, hc⟩
        rw [hYeq, hc] at hYodd
        omega
    have hw1 : w = 1 := by rw [hwj, hj0]; norm_num
    have hfive : 5 ^ (a - 1) + 1 = 2 ^ a := by
      have h := hw_eq
      rw [hw1] at h
      simpa using h
    have ha1 : a = 1 := two_pow_eq_five_pow_add_one ha hfive.symm
    left
    refine ⟨ha1, ?_⟩
    rw [hw, hw1, ha1]
    norm_num
  · rcases hright with ⟨w, hw⟩
    have hwz : w * u = 2 ^ a := by
      apply Nat.mul_right_cancel (pow_pos (by decide : 0 < 5) (a - 1))
      calc
        w * u * 5 ^ (a - 1) = u * (5 ^ (a - 1) * w) := by ring
        _ = u * (u + 1) := by rw [← hw]
        _ = 2 ^ a * 5 ^ (a - 1) := hu'
    have hwdvd : w ∣ 2 ^ a := ⟨u, hwz.symm⟩
    obtain ⟨j, hjle, hwj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hwdvd
    have hwj' : 2 ^ j * u = 2 ^ a := by
      rw [← hwj]
      exact hwz
    have hu1 : u + 1 = 5 ^ (a - 1) * 2 ^ j := by
      rw [← hwj]
      exact hw
    by_cases hj0 : j = 0
    · have hw1 : w = 1 := by rw [hwj, hj0]; norm_num
      have hu_eq : u = 2 ^ a := by
        have h := hwz
        rw [hw1] at h
        simpa using h
      have hfive : 5 ^ (a - 1) = 2 ^ a + 1 := by
        have h := hu1
        rw [hu_eq, hj0] at h
        simpa using h.symm
      have ha2 : a = 2 := five_pow_eq_two_pow_add_one ha hfive
      right
      refine ⟨ha2, ?_⟩
      rw [hu_eq, ha2]
      norm_num
    · have hj1 : 1 ≤ j := by omega
      have huodd : u % 2 = 1 := by
        have h2dvd : 2 ∣ 5 ^ (a - 1) * 2 ^ j := by
          have hp : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          rw [hp]
          exact ⟨5 ^ (a - 1) * 2 ^ (j - 1), by ring⟩
        rcases h2dvd with ⟨c, hc⟩
        have h2eq : u + 1 = 2 * c := by rw [hu1, hc]
        omega
      have hudvd : u ∣ 2 ^ a := by
        refine ⟨2 ^ j, ?_⟩
        rw [mul_comm u (2 ^ j)]
        exact hwj'.symm
      have hu_eq1 : u = 1 := eq_one_of_odd_dvd_two_pow huodd hudvd
      have ha1 : a = 1 := by
        by_contra han
        have ha2 : 2 ≤ a := by omega
        have h5dvd : 5 ∣ 5 ^ (a - 1) := by
          refine ⟨5 ^ (a - 2), ?_⟩
          rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]
          ring
        have h5div2 : 5 ^ (a - 1) ∣ 2 := by
          refine ⟨2 ^ j, ?_⟩
          have h := hu1
          rw [hu_eq1] at h
          omega
        have h52 : 5 ∣ 2 := dvd_trans h5dvd h5div2
        norm_num at h52
      left
      exact ⟨ha1, hu_eq1⟩

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma case1_m (m a : ℕ) (ha : 1 ≤ a) (hm5 : m % 10 = 5)
    (h : 9 * m ^ 2 = 25 + 2 * 10 ^ (a + 1)) :
    m = 5 ∨ m = 15 := by
  let X := 3 * m
  have hXsq : X ^ 2 = 25 + 2 * 10 ^ (a + 1) := by
    dsimp [X]
    calc (3 * m) ^ 2 = 9 * m ^ 2 := by ring
      _ = 25 + 2 * 10 ^ (a + 1) := h
  have hXmod : X % 10 = 5 := by
    have hm' : m = 10 * (m / 10) + 5 := by
      have := Nat.div_add_mod m 10
      omega
    have hXeq : X = 10 * (3 * (m / 10) + 1) + 5 := by
      dsimp [X]
      conv_lhs => rw [hm']
      ring
    rw [hXeq]
    omega
  let t := X / 10
  have ht : X = 10 * t + 5 := by
    have := Nat.div_add_mod X 10
    dsimp [t]
    omega
  have hprod : t * (t + 1) = 2 * 10 ^ (a - 1) := by
    have h2pow : 2 * 10 ^ (a + 1) = 200 * 10 ^ (a - 1) := by
      have hae : a + 1 = (a - 1) + 2 := by omega
      rw [hae, pow_add]
      norm_num
      ring
    have hsq : (10 * t + 5) ^ 2 = 100 * (t * (t + 1)) + 25 := by ring
    have h1 : 100 * (t * (t + 1)) = 200 * 10 ^ (a - 1) := by
      have hX2 : (10 * t + 5) ^ 2 = 25 + 2 * 10 ^ (a + 1) := by
        rw [← ht]
        exact hXsq
      rw [hsq, h2pow] at hX2
      omega
    apply Nat.mul_left_cancel (by decide : 0 < 100)
    calc
      100 * (t * (t + 1)) = 200 * 10 ^ (a - 1) := h1
      _ = 100 * (2 * 10 ^ (a - 1)) := by ring
  rcases dioph_case1 a t ha hprod with ⟨ha1, ht1⟩ | ⟨ha2, ht4⟩
  · left
    have hX15 : X = 15 := by rw [ht, ht1]
    dsimp [X] at hX15
    omega
  · right
    have hX45 : X = 45 := by rw [ht, ht4]
    dsimp [X] at hX45
    omega

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma prime_pow_dvd_mul_coprime {p k x y : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime x y) (hdvd : p ^ k ∣ x * y) :
    p ^ k ∣ x ∨ p ^ k ∣ y := by
  by_cases hx : p ∣ x
  · left
    have hy : ¬ p ∣ y := by
      intro hy
      have hg : p ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
      rw [hcop] at hg
      exact hp.not_dvd_one hg
    have hc : Nat.Coprime (p ^ k) y :=
      (hp.coprime_pow_of_not_dvd hy).symm
    exact (hc.dvd_mul_right).mp hdvd
  · right
    have hc : Nat.Coprime (p ^ k) x :=
      (hp.coprime_pow_of_not_dvd hx).symm
    exact (hc.dvd_mul_left).mp hdvd

lemma ten_pow_eq_two_mul_five (n : ℕ) : 10 ^ n = 2 ^ n * 5 ^ n := by
  have h : 10 = 2 * 5 := by norm_num
  rw [h, mul_pow]

lemma coprime_two_pow_five_pow (n : ℕ) : Nat.Coprime (2 ^ n) (5 ^ n) :=
  Nat.coprime_pow_primes n n Nat.prime_two prime_five (by norm_num)

lemma dioph_case2_split {n c u : ℕ}
    (h : u * (u + 1) = 10 ^ n * (10 ^ c + 1)) :
    (∃ d, u = 10 ^ n * d ∧ d * (10 ^ n * d + 1) = 10 ^ c + 1) ∨
    (∃ e, u + 1 = 10 ^ n * e ∧ e * (10 ^ n * e - 1) = 10 ^ c + 1) ∨
    (∃ d e, u = 2 ^ n * d ∧ u + 1 = 5 ^ n * e ∧ d * e = 10 ^ c + 1) ∨
    (∃ d e, u = 5 ^ n * d ∧ u + 1 = 2 ^ n * e ∧ d * e = 10 ^ c + 1) := by
  have hcop : Nat.Coprime u (u + 1) := by
    rw [Nat.coprime_self_add_right]
    simp
  have h10 := ten_pow_eq_two_mul_five n
  have hdvd2 : 2 ^ n ∣ u * (u + 1) := by
    refine ⟨5 ^ n * (10 ^ c + 1), ?_⟩
    rw [h, h10]
    ring
  have hdvd5 : 5 ^ n ∣ u * (u + 1) := by
    refine ⟨2 ^ n * (10 ^ c + 1), ?_⟩
    rw [h, h10]
    ring
  have h2 := prime_pow_dvd_mul_coprime Nat.prime_two hcop hdvd2
  have h5 := prime_pow_dvd_mul_coprime prime_five hcop hdvd5
  rcases h2 with h2u | h2u1
  all_goals rcases h5 with h5u | h5u1
  · left
    have h10u : 10 ^ n ∣ u := by
      rw [h10]
      exact (coprime_two_pow_five_pow n).mul_dvd_of_dvd_of_dvd h2u h5u
    rcases h10u with ⟨d, hd⟩
    refine ⟨d, hd, ?_⟩
    have hcancel : 10 ^ n * (d * (10 ^ n * d + 1)) =
        10 ^ n * (10 ^ c + 1) := by
      calc
        10 ^ n * (d * (10 ^ n * d + 1))
            = (10 ^ n * d) * (10 ^ n * d + 1) := by ring
        _ = u * (u + 1) := by rw [← hd]
        _ = 10 ^ n * (10 ^ c + 1) := h
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 10) n) hcancel
  · right; right; left
    rcases h2u with ⟨d, hd⟩
    rcases h5u1 with ⟨e, he⟩
    refine ⟨d, e, hd, he, ?_⟩
    have hcancel : 10 ^ n * (d * e) = 10 ^ n * (10 ^ c + 1) := by
      calc
        10 ^ n * (d * e) = (2 ^ n * d) * (5 ^ n * e) := by
          rw [h10]
          ring
        _ = u * (u + 1) := by rw [← hd, ← he]
        _ = 10 ^ n * (10 ^ c + 1) := h
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 10) n) hcancel
  · right; right; right
    rcases h5u with ⟨d, hd⟩
    rcases h2u1 with ⟨e, he⟩
    refine ⟨d, e, hd, he, ?_⟩
    have hcancel : 10 ^ n * (d * e) = 10 ^ n * (10 ^ c + 1) := by
      calc
        10 ^ n * (d * e) = (5 ^ n * d) * (2 ^ n * e) := by
          rw [h10]
          ring
        _ = u * (u + 1) := by rw [← hd, ← he]
        _ = 10 ^ n * (10 ^ c + 1) := h
    exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 10) n) hcancel
  · right; left
    have h10u1 : 10 ^ n ∣ u + 1 := by
      rw [h10]
      exact (coprime_two_pow_five_pow n).mul_dvd_of_dvd_of_dvd h2u1 h5u1
    rcases h10u1 with ⟨e, he⟩
    refine ⟨e, he, ?_⟩
    have hue : u * e = 10 ^ c + 1 := by
      have hcancel : 10 ^ n * (u * e) = 10 ^ n * (10 ^ c + 1) := by
        calc
          10 ^ n * (u * e) = u * (10 ^ n * e) := by ring
          _ = u * (u + 1) := by rw [← he]
          _ = 10 ^ n * (10 ^ c + 1) := h
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 10) n) hcancel
    have hueq : u = 10 ^ n * e - 1 := by omega
    rw [hueq, mul_comm] at hue
    exact hue

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

lemma case2_dioph_of_X (X u a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a)
    (hX : X = 10 * u + 5)
    (h : X ^ 2 = 25 + 10 ^ (a + 1) + 10 ^ (b + 1)) :
    u * (u + 1) = 10 ^ (b - 1) * (10 ^ (a - b) + 1) := by
  have hsq : X ^ 2 = 100 * (u * (u + 1)) + 25 := by
    rw [hX]
    ring
  have h1 : 10 ^ (a + 1) = 10 ^ (b + 1) * 10 ^ (a - b) := by
    rw [← pow_add]
    congr 1
    omega
  have heq : 100 * (u * (u + 1)) + 25 =
      25 + 10 ^ (b + 1) * (10 ^ (a - b) + 1) := by
    rw [← hsq, h, h1]
    ring
  have hmain : 100 * (u * (u + 1)) = 10 ^ (b + 1) * (10 ^ (a - b) + 1) := by
    omega
  have hpowb : 10 ^ (b + 1) = 100 * 10 ^ (b - 1) := by
    have hbe : b + 1 = (b - 1) + 2 := by omega
    rw [hbe, pow_add]
    norm_num
    ring
  have hmain' : 100 * (u * (u + 1)) =
      100 * (10 ^ (b - 1) * (10 ^ (a - b) + 1)) := by
    rw [hmain, hpowb]
    ring
  exact Nat.mul_left_cancel (by decide : 0 < 100) hmain'

lemma ten_pow_mod_two_of_pos {c : ℕ} (hc : 1 ≤ c) : 10 ^ c % 2 = 0 := by
  have hce : c = (c - 1) + 1 := by omega
  rw [hce, pow_succ]
  have heq : 10 ^ (c - 1) * 10 = 2 * (5 * 10 ^ (c - 1)) := by ring
  rw [heq]
  omega

lemma dioph_case2_n_zero_impossible {c u : ℕ} (hc : 1 ≤ c)
    (h : u * (u + 1) = 10 ^ 0 * (10 ^ c + 1)) : False := by
  rw [pow_zero, one_mul] at h
  have hR : (10 ^ c + 1) % 2 = 1 := by
    have h0 := ten_pow_mod_two_of_pos hc
    omega
  have hL : (u * (u + 1)) % 2 = 0 := by
    have hlt := Nat.mod_lt u (by decide : 0 < 2)
    have hdm := Nat.div_add_mod u 2
    have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hu2 with hu0 | hu1
    · have hu : u = 2 * (u / 2) := by omega
      rw [hu]
      have heq : (2 * (u / 2)) * (2 * (u / 2) + 1) =
          2 * ((u / 2) * (2 * (u / 2) + 1)) := by ring
      rw [heq]
      omega
    · have hu : u = 2 * (u / 2) + 1 := by omega
      rw [hu]
      have heq : (2 * (u / 2) + 1) * (2 * (u / 2) + 1 + 1) =
          2 * ((2 * (u / 2) + 1) * (u / 2 + 1)) := by ring
      rw [heq]
      omega
  omega

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1W5

private def famB (a : ℕ) : ℕ := Nat.ofDigits 10 (5 :: List.replicate a 3)

lemma famB_three_mul (a : ℕ) : 3 * famB a = 10 ^ (a + 1) + 5 := by
  have h := rep_three a
  simp only [famB, Nat.ofDigits_cons]
  rw [pow_succ]
  omega

lemma three_mul_eq_ten_div_add_five (m : ℕ) (hm5 : m % 10 = 5) :
    3 * m = 10 * (3 * m / 10) + 5 := by
  have hm' : m = 10 * (m / 10) + 5 := by
    have := Nat.div_add_mod m 10
    omega
  have h3 : 3 * m = 10 * (3 * (m / 10) + 1) + 5 := by
    conv_lhs => rw [hm']
    ring
  have hmod : (3 * m) % 10 = 5 := by
    rw [h3]
    omega
  have hdm := Nat.div_add_mod (3 * m) 10
  omega

theorem units5_reduction_of_dioph
    (Dioph : ∀ n c u : ℕ, 1 ≤ n → 1 ≤ c →
      u * (u + 1) = 10 ^ n * (10 ^ c + 1) → n = c ∧ u = 10 ^ n)
    {m : ℕ} (hm : m ^ 2 / 10 ≠ 0) (hm0 : m % 10 ≠ 0)
    (hm5 : m ^ 2 % 10 = 5) (h : Rise (m ^ 2)) :
    m = 15 ∨ ∃ k : ℕ, m = famB k := by
  have hunit5 : m % 10 = 5 := by
    rcases root_units_cases_of_rise m hm hm0 h with
      ⟨h4, _⟩ | ⟨_, h5⟩ | ⟨h6, _⟩ | ⟨h9, _⟩
    · omega
    · exact h5
    · omega
    · omega
  let A := Nat.ofDigits 10 (coef (Nat.digits 10 (m ^ 2)))
  have hAmod : A % 10 = 3 := units5_A_mod_ten m hm hunit5 h
  have hAsum : (Nat.digits 10 A).sum = 5 := by
    simpa [A, hm5] using rise_A_digit_sum m hm h
  have h9 : 9 * m ^ 2 + 5 = 10 * A := by
    have := rise_nine_mul_add_units m hm h
    rw [hm5] at this
    exact this
  rcases units5_A_shapes A hAmod hAsum with ⟨a, ha1, hA1⟩ | ⟨a, b, hb1, hba, hA2⟩
  · have hpA : 2 * 10 ^ (a + 1) = 20 * 10 ^ a := by
      rw [pow_succ]
      ring
    have heq : 9 * m ^ 2 = 25 + 2 * 10 ^ (a + 1) := by
      rw [hpA]
      have hh := h9
      rw [hA1] at hh
      ring_nf at hh ⊢
      omega
    rcases case1_m m a ha1 hunit5 heq with hm5' | hm15'
    · right
      exact ⟨0, by rw [hm5']; simp [famB]⟩
    · left
      exact hm15'
  · have hpA : 10 ^ (a + 1) = 10 * 10 ^ a := by
      rw [pow_succ]
      ring
    have hpB : 10 ^ (b + 1) = 10 * 10 ^ b := by
      rw [pow_succ]
      ring
    have heq : 9 * m ^ 2 = 25 + 10 ^ (a + 1) + 10 ^ (b + 1) := by
      rw [hpA, hpB]
      have hh := h9
      rw [hA2] at hh
      ring_nf at hh ⊢
      omega
    have hX : 3 * m = 10 * (3 * m / 10) + 5 :=
      three_mul_eq_ten_div_add_five m hunit5
    have hXsq : (3 * m) ^ 2 = 25 + 10 ^ (a + 1) + 10 ^ (b + 1) := by
      calc
        (3 * m) ^ 2 = 9 * m ^ 2 := by ring
        _ = 25 + 10 ^ (a + 1) + 10 ^ (b + 1) := heq
    have hu := case2_dioph_of_X (3 * m) (3 * m / 10) a b hb1 (by omega) hX hXsq
    have hb2 : 2 ≤ b := by
      by_contra hbnot
      have hb_eq1 : b = 1 := by omega
      have hc1 : 1 ≤ a - b := by omega
      have hu0 : (3 * m / 10) * (3 * m / 10 + 1) =
          10 ^ 0 * (10 ^ (a - b) + 1) := by
        simpa [hb_eq1] using hu
      exact dioph_case2_n_zero_impossible hc1 hu0
    have hc1 : 1 ≤ a - b := by omega
    have hn1 : 1 ≤ b - 1 := by omega
    obtain ⟨hnc, hue⟩ := Dioph (b - 1) (a - b) (3 * m / 10) hn1 hc1 hu
    have h3m : 3 * m = 10 ^ b + 5 := by
      calc
        3 * m = 10 * (3 * m / 10) + 5 := hX
        _ = 10 * 10 ^ (b - 1) + 5 := by rw [hue]
        _ = 10 ^ b + 5 := by
          have hbe : b = (b - 1) + 1 := by omega
          have hpowb : 10 ^ b = 10 * 10 ^ (b - 1) := by
            conv_lhs => rw [hbe]
            rw [pow_succ]
            ring
          rw [hpowb]
    right
    refine ⟨b - 1, ?_⟩
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    rw [h3m]
    have h3f := famB_three_mul (b - 1)
    rw [show b - 1 + 1 = b by omega] at h3f
    exact h3f.symm

end OMA.R_mo_461569_R2.H1W5

namespace OMA.R_mo_461569_R2.H1Units9Core

open Nat
open OMA.R_mo_461569_R2 (weight_digit borrow_free nine_weight_iff rep_three rep_six)

private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

private def A9 (m : ℕ) : ℕ := (9 * m^2 + 9) / 10

lemma sq_mod_four (m : ℕ) : m^2 % 4 = 0 ∨ m^2 % 4 = 1 := by
  have h : m^2 % 4 = (m % 4)^2 % 4 := by rw [Nat.pow_mod]
  have ht : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases h0 : m % 4 <;> simp_all

lemma nine_mod_four (m : ℕ) : (9*m^2 + 9) % 4 ≠ 0 := by
  rcases sq_mod_four m with h | h
  · have hq := Nat.mod_add_div (m^2) 4
    have : (9*m^2 + 9) % 4 = 1 := by omega
    omega
  · have hq := Nat.mod_add_div (m^2) 4
    have : (9*m^2 + 9) % 4 = 2 := by omega
    omega

lemma units_of_sq_mod10_nine (m : ℕ) (h : m^2 % 10 = 9) : m % 10 = 3 ∨ m % 10 = 7 := by
  have hsq : m^2 % 10 = (m % 10)^2 % 10 := by rw [Nat.pow_mod]
  have ht : m % 10 < 10 := Nat.mod_lt m (by decide)
  interval_cases h0 : m % 10 <;> simp_all

lemma mod10_of_units_three_seven (m : ℕ) (h : m % 10 = 3 ∨ m % 10 = 7) :
    m^2 % 10 = 9 := by
  have hsq : m^2 % 10 = (m % 10)^2 % 10 := by rw [Nat.pow_mod]
  rcases h with h | h
  · rw [h] at hsq; exact hsq
  · rw [h] at hsq; exact hsq

lemma nine_sq_add_nine_mod10 (m : ℕ) (h : m % 10 = 3 ∨ m % 10 = 7) :
    (9*m^2 + 9) % 10 = 0 := by
  have hm := mod10_of_units_three_seven m h
  have hmod : 9*m^2 + 9 = 9*(m^2) + 9 := rfl
  have hq := Nat.mod_add_div (m^2) 10
  omega

lemma sq_mod10_nine_of_eq {A m : ℕ} (heq : 9*m^2 + 9 = 10*A) : m^2 % 10 = 9 := by
  have h0 : (9*m^2 + 9) % 10 = 0 := by rw [heq]; norm_num
  have hq := Nat.mod_add_div (m^2) 10
  have hlt : m^2 % 10 < 10 := Nat.mod_lt (m^2) (by decide)
  omega

lemma A9_ten_mul (m : ℕ) (h9 : m^2 % 10 = 9) : 10 * A9 m = 9*m^2 + 9 := by
  have hu := units_of_sq_mod10_nine m h9
  have h0 := nine_sq_add_nine_mod10 m hu
  have hq := Nat.mod_add_div (9*m^2 + 9) 10
  unfold A9
  omega

lemma A9_mod10_ne_zero (m : ℕ) (h9 : m^2 % 10 = 9) : A9 m % 10 ≠ 0 := by
  intro h0
  have hten := A9_ten_mul m h9
  have hq := Nat.mod_add_div (A9 m) 10
  have hA : A9 m = 10 * (A9 m / 10) := by omega
  have hN : 9*m^2 + 9 = 100 * (A9 m / 10) := by omega
  have h4 := nine_mod_four m
  have hzero : (100 * (A9 m / 10)) % 4 = 0 := by omega
  rw [hN] at h4
  exact h4 hzero

lemma A_mod10_ne_zero_of_eq {A m : ℕ} (heq : 9*m^2 + 9 = 10*A) : A % 10 ≠ 0 := by
  intro h0
  have hq := Nat.mod_add_div A 10
  have hA : A = 10 * (A / 10) := by omega
  have hN : 9*m^2 + 9 = 100 * (A / 10) := by omega
  have h4 := nine_mod_four m
  have hzero : (100 * (A / 10)) % 4 = 0 := by omega
  rw [hN] at h4
  exact h4 hzero

lemma digits_sum_pred_of_mod_ne_zero (A : ℕ) (h : A % 10 ≠ 0) :
    (Nat.digits 10 (A - 1)).sum + 1 = (Nat.digits 10 A).sum := by
  let r := A % 10
  let q := A / 10
  have hr : r < 10 := Nat.mod_lt A (by decide)
  have hrpos : 1 ≤ r := by
    have ht : A % 10 < 10 := Nat.mod_lt A (by decide)
    change A % 10 ≠ 0 at h
    omega
  have hA : r + 10*q = A := Nat.mod_add_div A 10
  have hA1 : (r - 1) + 10*q = A - 1 := by omega
  have h1 := weight_digit q (r - 1) (by omega)
  have h2 := weight_digit q r hr
  have h1' : (Nat.digits 10 (A - 1)).sum = (r - 1) + (Nat.digits 10 q).sum := by
    rwa [hA1] at h1
  have h2' : (Nat.digits 10 A).sum = r + (Nat.digits 10 q).sum := by
    rwa [hA] at h2
  omega

/-- Core direction: under `Rise(m^2)` with units digit `9`,
`A = (9m^2+9)/10` has decimal digit sum 9. -/
theorem digit_sum_A9_of_rise (m : ℕ) (hm0 : m^2 % 10 ≠ 0) (h9 : m^2 % 10 = 9)
    (hr : Rise (m^2)) :
    (Nat.digits 10 (A9 m)).sum = 9 ∧ A9 m % 10 ≠ 0 := by
  have hten := A9_ten_mul m h9
  have hAmod := A9_mod10_ne_zero m h9
  have hweight9 : (Nat.digits 10 (9*m^2)).sum = 9 :=
    (nine_weight_iff (m^2) hm0).2 hr
  have hN : 9*m^2 = 1 + 10*(A9 m - 1) := by omega
  have hsumN : (Nat.digits 10 (9*m^2)).sum =
      1 + (Nat.digits 10 (A9 m - 1)).sum := by
    rw [hN, weight_digit (A9 m - 1) 1 (by decide)]
  have hp := digits_sum_pred_of_mod_ne_zero (A9 m) hAmod
  omega

/-- Converse: any `A` of decimal digit sum 9 solving `9m^2+9 = 10A`
forces the strict `Rise` condition at `m^2`. -/
theorem rise_of_digit_sum_A {A m : ℕ}
    (heq : 9*m^2 + 9 = 10*A)
    (hsum : (Nat.digits 10 A).sum = 9) :
    Rise (m^2) ∧ m^2 % 10 = 9 ∧ A % 10 ≠ 0 := by
  have hAmod := A_mod10_ne_zero_of_eq heq
  have h9 := sq_mod10_nine_of_eq heq
  have hm0 : m^2 % 10 ≠ 0 := by omega
  have hN : 9*m^2 = 1 + 10*(A - 1) := by omega
  have hsumN : (Nat.digits 10 (9*m^2)).sum =
      1 + (Nat.digits 10 (A - 1)).sum := by
    rw [hN, weight_digit (A - 1) 1 (by decide)]
  have hp := digits_sum_pred_of_mod_ne_zero A hAmod
  have hw : (Nat.digits 10 (9*m^2)).sum = 9 := by omega
  exact ⟨(nine_weight_iff (m^2) hm0).1 hw, h9, hAmod⟩

/-- Exact A-space characterization for strict units-9 hits. -/
theorem rise_units9_iff_digit_sum_A9 (m : ℕ) (h9 : m^2 % 10 = 9) :
    Rise (m^2) ↔ (Nat.digits 10 (A9 m)).sum = 9 := by
  constructor
  · intro hr
    exact (digit_sum_A9_of_rise m (by omega) h9 hr).1
  · intro hs
    exact (rise_of_digit_sum_A (A9_ten_mul m h9).symm hs).1

/-- Exact existential A-space characterization without dividing by 10. -/
theorem rise_units9_iff_exists_A (m : ℕ) :
    (Rise (m^2) ∧ m^2 % 10 = 9) ↔
      ∃ A : ℕ, 9*m^2 + 9 = 10*A ∧ (Nat.digits 10 A).sum = 9 := by
  constructor
  · rintro ⟨hr, h9⟩
    refine ⟨A9 m, (A9_ten_mul m h9).symm, ?_⟩
    exact (digit_sum_A9_of_rise m (by omega) h9 hr).1
  · rintro ⟨A, heq, hsum⟩
    have h := rise_of_digit_sum_A heq hsum
    exact ⟨h.1, h.2.1⟩

lemma sq_mod_forty_of_units (m : ℕ) (h : m % 10 = 3 ∨ m % 10 = 7) :
    m^2 % 40 = 9 := by
  have hsq : m^2 % 40 = (m % 40)^2 % 40 := by rw [Nat.pow_mod]
  have hmod : m % 40 % 10 = m % 10 := Nat.mod_mod_of_dvd m (by decide : 10 ∣ 40)
  have ht : m % 40 < 40 := Nat.mod_lt m (by decide)
  rcases h with h | h
  · rw [h] at hmod
    interval_cases h0 : m % 40 <;> simp_all
  · rw [h] at hmod
    interval_cases h0 : m % 40 <;> simp_all

/-- Any units-9 solution of `9m^2+9 = 10A` has `A ≡ 9 (mod 36)`. -/
theorem A_mod36_of_eq {A m : ℕ} (heq : 9*m^2 + 9 = 10*A) : A % 36 = 9 := by
  have h9 := sq_mod10_nine_of_eq heq
  have hu := units_of_sq_mod10_nine m h9
  have h40 := sq_mod_forty_of_units m hu
  have hq := Nat.mod_add_div (m^2) 40
  have hmod : 10*A = 90 + 360 * (m^2 / 40) := by omega
  have hdiv : 10 * A = 10 * (9 + 36 * (m^2 / 40)) := by omega
  have hA : A = 9 + 36 * (m^2 / 40) := by omega
  omega

theorem A9_mod36 (m : ℕ) (h9 : m^2 % 10 = 9) : A9 m % 36 = 9 :=
  A_mod36_of_eq (A9_ten_mul m h9).symm

end OMA.R_mo_461569_R2.H1Units9Core

namespace OMA.R_mo_461569_R2.H1Units9Fam

open Nat
open OMA.R_mo_461569_R2 (weight_digit borrow_free nine_weight_iff rep_three rep_six)

private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

private def famC (a : ℕ) : ℕ := Nat.ofDigits 10 (7 :: (List.replicate a 6 ++ [1]))

private def AC (a : ℕ) : ℕ := 25 * 10^(2*a+1) + 10^(a+1) + 1

lemma ofDigits_replicate_zero (k : ℕ) : Nat.ofDigits 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma ofDigits_replicate_zero_append (k : ℕ) (L : List ℕ) :
    Nat.ofDigits 10 (List.replicate k 0 ++ L) = 10^k * Nat.ofDigits 10 L := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih]
      rw [pow_succ]
      ring

lemma famC_three_mul (a : ℕ) : 3 * famC a = 5 * 10^(a+1) + 1 := by
  have h6 := rep_six a
  have hp : 10^(a+1) = 10 * 10^a := by rw [pow_succ]; ring
  simp only [famC, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil,
    Nat.ofDigits_singleton, List.length_replicate]
  nlinarith [h6, hp]

lemma famC_A_closed (a : ℕ) : 9 * famC a ^ 2 + 9 = 10 * AC a := by
  have h3 := famC_three_mul a
  have hsq : 9 * famC a ^ 2 = (3 * famC a)^2 := by ring
  rw [hsq, h3]
  unfold AC
  have hp1 : 10^(2*a+1) = 10 * (10^a)^2 := by
    rw [show 2*a+1 = a + a + 1 by omega, pow_add, pow_add, pow_one]
    ring
  have hp2 : 10^(a+1) = 10 * 10^a := by rw [pow_succ]; ring
  rw [hp1, hp2]
  ring

lemma famC_A_ofDigits_ge_one (a : ℕ) (ha : 1 ≤ a) :
    Nat.ofDigits 10 ([1] ++ List.replicate a 0 ++ [1] ++
      List.replicate (a - 1) 0 ++ [5, 2]) = AC a := by
  have hpow : 10^a = 10 * 10^(a-1) := by
    have h := pow_succ 10 (a-1)
    rw [show a - 1 + 1 = a by omega] at h
    rw [h]; ring
  have h2a : 10^(2*a+1) = 10 * (10^a)^2 := by
    rw [show 2*a+1 = a + a + 1 by omega, pow_add, pow_add, pow_one]
    ring
  have ha1 : 10^(a+1) = 100 * 10^(a-1) := by
    have h := pow_succ 10 a
    rw [h, hpow]; ring
  simp only [List.append_assoc, Nat.ofDigits_append, List.length_replicate,
    List.length_cons, List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
    ofDigits_replicate_zero, ofDigits_replicate_zero_append,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_one, pow_zero]
  unfold AC
  rw [h2a, hpow, ha1]
  ring

lemma famC_A_digits_zero : Nat.digits 10 (AC 0) = [1, 6, 2] := by
  norm_num [AC]

lemma famC_A_digits_of_ge_one (a : ℕ) (ha : 1 ≤ a) :
    Nat.digits 10 (AC a) =
      [1] ++ List.replicate a 0 ++ [1] ++
        List.replicate (a - 1) 0 ++ [5, 2] := by
  rw [← famC_A_ofDigits_ge_one a ha]
  refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
  · intro d hd
    simp only [List.mem_append, List.mem_cons, List.mem_replicate,
      List.not_mem_nil, or_false] at hd
    omega
  · intro hne
    have h2 : ([1] ++ List.replicate a 0 ++ [1] ++
        List.replicate (a - 1) 0 ++ [5, 2] : List ℕ).getLast? = some 2 := by
      rw [List.getLast?_eq_some_iff]
      refine ⟨[1] ++ List.replicate a 0 ++ [1] ++ List.replicate (a - 1) 0 ++ [5], ?_⟩
      simp [List.append_assoc]
    have hg := List.getLast?_eq_some_getLast hne
    rw [h2] at hg
    have hv : ([1] ++ List.replicate a 0 ++ [1] ++
        List.replicate (a - 1) 0 ++ [5, 2] : List ℕ).getLast hne = 2 := (Option.some.inj hg).symm
    rw [hv]
    decide

lemma famC_A_digit_sum (a : ℕ) : (Nat.digits 10 (AC a)).sum = 9 := by
  rcases Nat.eq_zero_or_pos a with hzero | hpos
  · rw [hzero, famC_A_digits_zero]
    norm_num
  · rw [famC_A_digits_of_ge_one a hpos]
    simp

end OMA.R_mo_461569_R2.H1Units9Fam

namespace OMA.R_mo_461569_R2.H1Units9FamD

open Nat
open OMA.R_mo_461569_R2 (weight_digit borrow_free nine_weight_iff rep_three rep_six)

private def famD (a b : ℕ) : ℕ :=
  Nat.ofDigits 10 (7 :: (List.replicate b 6 ++ List.replicate a 3))

private def AD (a b : ℕ) : ℕ :=
  10^(2*a+2*b+1) + 10^(2*b+1) + 2*10^(a+2*b+1) +
    2*10^(a+b) + 2*10^b + 1

lemma famD_three_mul (a b : ℕ) :
    3 * famD a b = 10^(a+b+1) + 10^(b+1) + 1 := by
  have h3 := rep_three a
  have h6 := rep_six b
  have hpa : 10^(a+b+1) = 10 * 10^b * 10^a := by
    rw [show a+b+1 = 1 + b + a by omega, pow_add, pow_add, pow_one]
  have hpb : 10^(b+1) = 10 * 10^b := by rw [pow_succ]; ring
  have h6m : 30 * Nat.ofDigits 10 (List.replicate b 6) + 20 = 20 * 10^b := by
    calc
      30 * Nat.ofDigits 10 (List.replicate b 6) + 20 =
          10 * (3 * Nat.ofDigits 10 (List.replicate b 6) + 2) := by ring
      _ = 10 * (2 * 10^b) := by rw [h6]
      _ = 20 * 10^b := by ring
  have h3m : 30 * 10^b * Nat.ofDigits 10 (List.replicate a 3) + 10 * 10^b =
      10 * 10^b * 10^a := by
    calc
      30 * 10^b * Nat.ofDigits 10 (List.replicate a 3) + 10 * 10^b =
          10 * 10^b * (3 * Nat.ofDigits 10 (List.replicate a 3) + 1) := by ring
      _ = 10 * 10^b * 10^a := by rw [h3]
  simp only [famD, Nat.ofDigits_cons, Nat.ofDigits_append,
    List.length_replicate]
  nlinarith [h6m, h3m, hpa, hpb]

lemma famD_A_closed (a b : ℕ) :
    9 * famD a b ^ 2 + 9 = 10 * AD a b := by
  have h3 := famD_three_mul a b
  have hsq : 9 * famD a b ^ 2 = (3 * famD a b)^2 := by ring
  rw [hsq, h3]
  unfold AD
  let x := 10^(a+b)
  let y := 10^b
  have hx : 10^(a+b+1) = 10 * x := by rw [pow_succ]; ring
  have hy : 10^(b+1) = 10 * y := by rw [pow_succ]; ring
  have hx2 : 10^(2*a+2*b+1) = 10 * x^2 := by
    rw [show 2*a+2*b+1 = (a+b)*2 + 1 by omega, pow_succ, pow_mul]
    ring
  have hy2 : 10^(2*b+1) = 10 * y^2 := by
    rw [show 2*b+1 = b*2 + 1 by omega, pow_succ, pow_mul]
    ring
  have hxy : 10^(a+2*b+1) = 10 * x * y := by
    rw [show a+2*b+1 = a + b + b + 1 by omega, pow_add, pow_add, pow_succ,
      show 10^(a+b) = x by rfl, show 10^b = y by rfl]
    ring
  have hX : 10^(a+b) = x := rfl
  have hY : 10^b = y := rfl
  rw [hx2, hy2, hxy, hX, hY, hx, hy]
  ring

lemma ofDigits_replicate_zero (k : ℕ) : Nat.ofDigits 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih]

lemma ofDigits_replicate_zero_append (k : ℕ) (L : List ℕ) :
    Nat.ofDigits 10 (List.replicate k 0 ++ L) = 10^k * Nat.ofDigits 10 L := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih]
      rw [pow_succ]
      ring

lemma ofDigits_cons_replicate_zero_append (d k : ℕ) (L : List ℕ) :
    Nat.ofDigits 10 (d :: (List.replicate k 0 ++ L)) =
      d + 10^(k+1) * Nat.ofDigits 10 L := by
  rw [Nat.ofDigits_cons, ofDigits_replicate_zero_append, pow_succ]
  ring

lemma AD_a0_ofDigits (b : ℕ) (hb : 1 ≤ b) :
    Nat.ofDigits 10 (1 :: (List.replicate (b-1) 0 ++
      4 :: (List.replicate b 0 ++ [4]))) = AD 0 b := by
  rw [ofDigits_cons_replicate_zero_append]
  have hrest : Nat.ofDigits 10 (4 :: (List.replicate b 0 ++ [4])) =
      4 + 10^(b+1) * 4 := by
    rw [ofDigits_cons_replicate_zero_append]
    norm_num
  rw [hrest]
  have hbe : b - 1 + 1 = b := by omega
  rw [hbe]
  have hpow : 10^b * 10^(b+1) = 10^(2*b+1) := by
    rw [← pow_add]; congr 1; omega
  unfold AD
  rw [show 2*0 + 2*b + 1 = 2*b+1 by omega]
  simp only [Nat.zero_add]
  nlinarith [hpow]

lemma AD_b0_ofDigits (a : ℕ) (ha : 2 ≤ a) :
    Nat.ofDigits 10 (3 :: (List.replicate 0 0 ++
      1 :: (List.replicate (a-2) 0 ++
      2 :: (List.replicate 0 0 ++
      2 :: (List.replicate (a-1) 0 ++ [1]))))) = AD a 0 := by
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add, Nat.mul_one, pow_one]
  have h1 : a - 2 + 1 = a - 1 := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2]
  have hleft : 10 * 10^(a-1) = 10^a := by
    rw [mul_comm, ← pow_succ, h2]
  have hpow : 10^a * 10^(a+1) = 10^(2*a+1) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : 10^a * 10^a = 10^(2*a) := by
    rw [← pow_add]; congr 1; omega
  have hten : 10 * 10^a = 10^(a+1) := by
    rw [mul_comm, ← pow_succ]
  have hL : 3 + 10 * (1 + 10^(a-1) * (2 + 10*(2+10^a)))
      = 13 + 22 * 10^a + 10^a * 10^(a+1) := by
    calc
      3 + 10 * (1 + 10^(a-1) * (2 + 10*(2+10^a)))
          = 13 + (10 * 10^(a-1)) * (2 + 10*(2+10^a)) := by ring
      _ = 13 + 10^a * (2 + 10*(2+10^a)) := by rw [hleft]
      _ = 13 + 2*10^a + 10^a*(10 * (2 + 10^a)) := by ring
      _ = 13 + 2*10^a + 10^a*(20 + 10*10^a) := by ring
      _ = 13 + 2*10^a + 10^a*(20 + 10^(a+1)) := by rw [hten]
      _ = 13 + 22*10^a + 10^a*10^(a+1) := by ring
  rw [hL, hpow]
  unfold AD
  rw [show 2*a + 2*0 + 1 = 2*a+1 by omega]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, pow_one, pow_zero]
  rw [← hten]
  ring

lemma AD_le_ofDigits (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) :
    Nat.ofDigits 10 (1 :: (List.replicate (b-1) 0 ++
      2 :: (List.replicate (a-1) 0 ++
      2 :: (List.replicate (b-a) 0 ++
      1 :: (List.replicate (a-1) 0 ++
      2 :: (List.replicate (a-1) 0 ++ [1])))))) = AD a b := by
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero,
    Nat.zero_add, Nat.mul_one, pow_one, pow_zero]
  have h1 : b - 1 + 1 = b := by omega
  have h2 : a - 1 + 1 = a := by omega
  rw [h1, h2]
  set x := 10^a with hx
  set y := 10^b with hy
  set z := 10^(b-a+1) with hz
  have hx2 : 10^(2*a) = x^2 := by
    rw [show 2*a = a*2 by omega, pow_mul, ← hx]
  have hy2 : 10^(2*b) = y^2 := by
    rw [show 2*b = b*2 by omega, pow_mul, ← hy]
  have hp1 : 10^(2*a+2*b+1) = 10 * x^2 * y^2 := by
    rw [show 2*a+2*b+1 = 1 + 2*a + 2*b by omega, pow_add, pow_add,
      pow_one, hx2, hy2]
  have hp2 : 10^(2*b+1) = 10 * y^2 := by
    rw [pow_succ, hy2]; ring
  have hp3 : 10^(a+2*b+1) = 10 * x * y^2 := by
    rw [show a+2*b+1 = (2*b+1) + a by omega, pow_add, hp2, ← hx]
    ring
  have hp4 : 10^(a+b) = x * y := by
    rw [pow_add, ← hx, ← hy]
  have hp5 : 10^b = y := by rw [← hy]
  have hxz : x * z = 10 * y := by
    rw [hx, hz, ← pow_add]
    have he : a + (b - a + 1) = b + 1 := by omega
    rw [he, pow_succ]
    rw [← hy]
    ring
  unfold AD
  rw [hp1, hp2, hp3, hp4, hp5]
  have hE : 1 + y * (2 + x * (2 + z * (1 + x * (2 + x))))
      = 1 + 2*y + 2*x*y + (x*z) * y * (1 + 2*x + x^2) := by ring
  rw [hE, hxz]
  ring

lemma AD_eq_ofDigits (a b : ℕ) (hab : a = b + 1) (hb : 1 ≤ b) :
    Nat.ofDigits 10 (1 :: (List.replicate (b-1) 0 ++
      2 :: (List.replicate b 0 ++
      3 :: (List.replicate b 0 ++
      2 :: (List.replicate b 0 ++ [1]))))) = AD a b := by
  rw [hab]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, pow_one, pow_zero]
  have h1 : b - 1 + 1 = b := by omega
  rw [h1]
  set y := 10^b with hy
  have hw : 10^(b+1) = 10 * y := by
    rw [pow_succ, ← hy]; ring
  have hy2 : 10^(2*b) = y^2 := by
    rw [show 2*b = b*2 by omega, pow_mul, ← hy]
  have hy3 : 10^(3*b) = y^3 := by
    rw [show 3*b = b*3 by omega, pow_mul, ← hy]
  have hy4 : 10^(4*b) = y^4 := by
    rw [show 4*b = b*4 by omega, pow_mul, ← hy]
  unfold AD
  rw [hw, ← hy]
  -- now normalize AD exponents and target
  have e1 : 2 * (b + 1) + 2 * b + 1 = 4*b + 3 := by omega
  have e2 : 2 * b + 1 = 2*b + 1 := rfl
  have e3 : b + 1 + 2 * b + 1 = 3*b + 2 := by omega
  have e4 : b + 1 + b = 2*b + 1 := by omega
  rw [e1, e3, e4]
  -- expand 10^(4b+3), 10^(3b+2), 10^(2b+1)
  have hp1 : 10^(4*b + 3) = 1000 * y^4 := by
    rw [show 4*b+3 = 3 + b*4 by omega, pow_add, pow_mul, ← hy]
    norm_num
  have hp2 : 10^(2*b + 1) = 10 * y^2 := by
    rw [pow_succ, hy2]; ring
  have hp3 : 10^(3*b + 2) = 100 * y^3 := by
    rw [show 3*b+2 = 2 + b*3 by omega, pow_add, pow_mul, ← hy]
    norm_num
  rw [hp1, hp2, hp3]
  ring

lemma AD_gt_ofDigits (a b : ℕ) (hb : 1 ≤ b) (hab : b + 2 ≤ a) :
    Nat.ofDigits 10 (1 :: (List.replicate (b-1) 0 ++
      2 :: (List.replicate b 0 ++
      1 :: (List.replicate (a-b-2) 0 ++
      2 :: (List.replicate b 0 ++
      2 :: (List.replicate (a-1) 0 ++ [1])))))) = AD a b := by
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  rw [ofDigits_cons_replicate_zero_append]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, pow_one, pow_zero]
  have h1 : b - 1 + 1 = b := by omega
  have h3 : a - b - 2 + 1 = a - b - 1 := by omega
  have h4 : a - 1 + 1 = a := by omega
  rw [h1, h3, h4]
  set x := 10^a with hx
  set y := 10^b with hy
  set w := 10^(b+1) with hwdef
  set z := 10^(a-b-1) with hz
  have hw : w = 10 * y := by
    rw [hwdef, pow_succ, ← hy]; ring
  have hwz : w * z = x := by
    rw [hwdef, hz, ← pow_add]
    have he : b + 1 + (a - b - 1) = a := by omega
    rw [he, ← hx]
  have hx2 : 10^(2*a) = x^2 := by
    rw [show 2*a = a*2 by omega, pow_mul, ← hx]
  have hy2 : 10^(2*b) = y^2 := by
    rw [show 2*b = b*2 by omega, pow_mul, ← hy]
  have hp1 : 10^(2*a+2*b+1) = 10 * x^2 * y^2 := by
    rw [show 2*a+2*b+1 = 1 + 2*a + 2*b by omega, pow_add, pow_add,
      pow_one, hx2, hy2]
  have hp2 : 10^(2*b+1) = 10 * y^2 := by
    rw [pow_succ, hy2]; ring
  have hp3 : 10^(a+2*b+1) = 10 * x * y^2 := by
    rw [show a+2*b+1 = (2*b+1) + a by omega, pow_add, hp2, ← hx]
    ring
  have hp4 : 10^(a+b) = x * y := by
    rw [pow_add, ← hx, ← hy]
  have hp5 : 10^b = y := by rw [← hy]
  unfold AD
  rw [hp1, hp2, hp3, hp4, hp5]
  have hyw : y * w = 10 * y^2 := by rw [hw]; ring
  have hywz : y * w * z = x * y := by
    calc
      y * w * z = y * (w * z) := by ring
      _ = y * x := by rw [hwz]
      _ = x * y := by ring
  have hE : 1 + y * (2 + w * (1 + z * (2 + w * (2 + x))))
      = 1 + 2*y + (y*w) + (y*w*z) * (2 + w * (2 + x)) := by ring
  rw [hE, hywz, hyw, hw]
  ring

lemma digit_sum_ofDigits (L : List ℕ)
    (hdig : ∀ d ∈ L, d < 10)
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    (Nat.digits 10 (Nat.ofDigits 10 L)).sum = L.sum := by
  rw [Nat.digits_ofDigits 10 (by decide) L hdig hlast]

lemma getLast_of_append_singleton (p : List ℕ) (d : ℕ)
    (hne : (p ++ [d]) ≠ []) :
    (p ++ [d]).getLast hne = d := by
  have hsome : (p ++ [d]).getLast? = some d := by
    rw [List.getLast?_eq_some_iff]
    exact ⟨p, rfl⟩
  have hg := List.getLast?_eq_some_getLast hne
  rw [hsome] at hg
  exact (Option.some.inj hg).symm

lemma AD_digit_sum (a b : ℕ) : (Nat.digits 10 (AD a b)).sum = 9 := by
  by_cases ha0 : a = 0
  · subst a
    by_cases hb0 : b = 0
    · subst b
      norm_num [AD]
    · have hb : 1 ≤ b := by omega
      rw [← AD_a0_ofDigits b hb]
      rw [digit_sum_ofDigits
        (1 :: (List.replicate (b-1) 0 ++ 4 :: (List.replicate b 0 ++ [4])))]
      · simp
      · intro d hd
        simp only [List.mem_cons, List.mem_append, List.mem_replicate,
          List.not_mem_nil, or_false] at hd
        omega
      · intro hne
        have hsome : (1 :: (List.replicate (b-1) 0 ++
            4 :: (List.replicate b 0 ++ [4]))).getLast? = some 4 := by
          rw [List.getLast?_eq_some_iff]
          refine ⟨1 :: (List.replicate (b-1) 0 ++ 4 :: List.replicate b 0), ?_⟩
          simp [List.append_assoc]
        have hg := List.getLast?_eq_some_getLast hne
        rw [hsome] at hg
        rw [(Option.some.inj hg).symm]
        decide
  · by_cases hb0 : b = 0
    · subst b
      by_cases ha1 : a = 1
      · subst a
        norm_num [AD]
      · have ha : 2 ≤ a := by omega
        rw [← AD_b0_ofDigits a ha]
        rw [digit_sum_ofDigits
          (3 :: (List.replicate 0 0 ++ 1 :: (List.replicate (a-2) 0 ++
            2 :: (List.replicate 0 0 ++ 2 :: (List.replicate (a-1) 0 ++ [1])))))]
        · simp
        · intro d hd
          simp only [List.mem_cons, List.mem_append, List.mem_replicate,
            List.not_mem_nil, or_false] at hd
          omega
        · intro hne
          have hsome : (3 :: (List.replicate 0 0 ++ 1 :: (List.replicate (a-2) 0 ++
              2 :: (List.replicate 0 0 ++ 2 :: (List.replicate (a-1) 0 ++ [1]))))).getLast? = some 1 := by
            rw [List.getLast?_eq_some_iff]
            refine ⟨3 :: (List.replicate 0 0 ++ 1 :: (List.replicate (a-2) 0 ++
              2 :: (List.replicate 0 0 ++ 2 :: List.replicate (a-1) 0))), ?_⟩
            simp [List.append_assoc]
          have hg := List.getLast?_eq_some_getLast hne
          rw [hsome] at hg
          rw [(Option.some.inj hg).symm]
          decide
    · have hb : 1 ≤ b := by omega
      have ha : 1 ≤ a := by omega
      by_cases hle : a ≤ b
      · rw [← AD_le_ofDigits a b ha hb hle]
        rw [digit_sum_ofDigits
          (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate (a-1) 0 ++
            2 :: (List.replicate (b-a) 0 ++ 1 :: (List.replicate (a-1) 0 ++
            2 :: (List.replicate (a-1) 0 ++ [1]))))))]
        · simp
        · intro d hd
          simp only [List.mem_cons, List.mem_append, List.mem_replicate,
            List.not_mem_nil, or_false] at hd
          omega
        · intro hne
          have hsome : (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate (a-1) 0 ++
              2 :: (List.replicate (b-a) 0 ++ 1 :: (List.replicate (a-1) 0 ++
              2 :: (List.replicate (a-1) 0 ++ [1])))))).getLast? = some 1 := by
            rw [List.getLast?_eq_some_iff]
            refine ⟨1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate (a-1) 0 ++
              2 :: (List.replicate (b-a) 0 ++ 1 :: (List.replicate (a-1) 0 ++
              2 :: List.replicate (a-1) 0)))), ?_⟩
            simp [List.append_assoc]
          have hg := List.getLast?_eq_some_getLast hne
          rw [hsome] at hg
          rw [(Option.some.inj hg).symm]
          decide
      · have hgt : b < a := by omega
        by_cases heq : a = b + 1
        · rw [← AD_eq_ofDigits a b heq hb]
          rw [digit_sum_ofDigits
            (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
              3 :: (List.replicate b 0 ++ 2 :: (List.replicate b 0 ++ [1])))))]
          · simp
          · intro d hd
            simp only [List.mem_cons, List.mem_append, List.mem_replicate,
              List.not_mem_nil, or_false] at hd
            omega
          · intro hne
            have hsome : (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
                3 :: (List.replicate b 0 ++ 2 :: (List.replicate b 0 ++ [1]))))).getLast? = some 1 := by
              rw [List.getLast?_eq_some_iff]
              refine ⟨1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
                3 :: (List.replicate b 0 ++ 2 :: List.replicate b 0))), ?_⟩
              simp [List.append_assoc]
            have hg := List.getLast?_eq_some_getLast hne
            rw [hsome] at hg
            rw [(Option.some.inj hg).symm]
            decide
        · have hge : b + 2 ≤ a := by omega
          rw [← AD_gt_ofDigits a b hb hge]
          rw [digit_sum_ofDigits
            (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
              1 :: (List.replicate (a-b-2) 0 ++ 2 :: (List.replicate b 0 ++
              2 :: (List.replicate (a-1) 0 ++ [1]))))))]
          · simp
          · intro d hd
            simp only [List.mem_cons, List.mem_append, List.mem_replicate,
              List.not_mem_nil, or_false] at hd
            omega
          · intro hne
            have hsome : (1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
                1 :: (List.replicate (a-b-2) 0 ++ 2 :: (List.replicate b 0 ++
                2 :: (List.replicate (a-1) 0 ++ [1])))))).getLast? = some 1 := by
              rw [List.getLast?_eq_some_iff]
              refine ⟨1 :: (List.replicate (b-1) 0 ++ 2 :: (List.replicate b 0 ++
                1 :: (List.replicate (a-b-2) 0 ++ 2 :: (List.replicate b 0 ++
                2 :: List.replicate (a-1) 0)))), ?_⟩
              simp [List.append_assoc]
            have hg := List.getLast?_eq_some_getLast hne
            rw [hsome] at hg
            rw [(Option.some.inj hg).symm]
            decide

end OMA.R_mo_461569_R2.H1Units9FamD

namespace OMA.R_mo_461569_R2.H1U4

open OMA.R_mo_461569_R2

/-- `Rise n` is the H1 monotonicity hypothesis on the square `n`. -/
private def Rise (n : ℕ) : Prop :=
  List.IsChain (· ≥ ·) ((n % 10 - 1) :: Nat.digits 10 (n / 10))

lemma sum_eq_zero_imp_all_zero : ∀ {l : List ℕ}, l.sum = 0 → ∀ x ∈ l, x = 0 := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
      intro h x hx
      simp only [List.sum_cons] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact ih (by omega) x hx

lemma ofDigits_all_zero : ∀ {l : List ℕ}, (∀ x ∈ l, x = 0) → Nat.ofDigits 10 l = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      have ha : a = 0 := h a (by simp)
      have hl : ∀ x ∈ l, x = 0 := fun x hx => h x (by simp [hx])
      simp [Nat.ofDigits_cons, ha, ih hl]

lemma digits_sum_zero_iff (u : ℕ) : (Nat.digits 10 u).sum = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hall := sum_eq_zero_imp_all_zero h
    have : Nat.ofDigits 10 (Nat.digits 10 u) = 0 := ofDigits_all_zero hall
    rw [Nat.ofDigits_digits] at this
    exact this
  · intro hu; subst u; simp

lemma digits_sum_one (u : ℕ) (h : (Nat.digits 10 u).sum = 1) :
    ∃ i, u = 10 ^ i := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u = 0
    · subst u; simp at h
    have hd : u % 10 < 10 := Nat.mod_lt u (by decide)
    have hds : Nat.digits 10 u = u % 10 :: Nat.digits 10 (u / 10) :=
      Nat.digits_eq_cons_digits_div (by decide) hu
    rw [hds, List.sum_cons] at h
    have hsplit : u % 10 + 10 * (u / 10) = u := Nat.mod_add_div u 10
    have hu10 : u / 10 < u := Nat.div_lt_self (by omega) (by decide)
    by_cases hd0 : u % 10 = 0
    · have ht : (Nat.digits 10 (u / 10)).sum = 1 := by omega
      obtain ⟨i, hi⟩ := ih (u / 10) hu10 ht
      refine ⟨i + 1, ?_⟩
      rw [pow_succ]
      omega
    · have htail0 : (Nat.digits 10 (u / 10)).sum = 0 := by omega
      have hzero := (digits_sum_zero_iff (u / 10)).1 htail0
      have : u % 10 = 1 := by omega
      refine ⟨0, ?_⟩
      simp only [pow_zero]
      omega

lemma digits_sum_two (u : ℕ) (h : (Nat.digits 10 u).sum = 2) :
    ∃ i j, u = 10 ^ i + 10 ^ j := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hu : u = 0
    · subst u; simp at h
    have hd : u % 10 < 10 := Nat.mod_lt u (by decide)
    have hds : Nat.digits 10 u = u % 10 :: Nat.digits 10 (u / 10) :=
      Nat.digits_eq_cons_digits_div (by decide) hu
    rw [hds, List.sum_cons] at h
    have hsplit : u % 10 + 10 * (u / 10) = u := Nat.mod_add_div u 10
    have hu10 : u / 10 < u := Nat.div_lt_self (by omega) (by decide)
    have hd_le : u % 10 ≤ 2 := by omega
    interval_cases hdigit : u % 10
    · have ht : (Nat.digits 10 (u / 10)).sum = 2 := by omega
      obtain ⟨i, j, hij⟩ := ih (u / 10) hu10 ht
      refine ⟨i + 1, j + 1, ?_⟩
      rw [pow_succ, pow_succ]
      omega
    · have ht : (Nat.digits 10 (u / 10)).sum = 1 := by omega
      obtain ⟨i, hi⟩ := digits_sum_one (u / 10) ht
      refine ⟨0, i + 1, ?_⟩
      rw [pow_zero, pow_succ, ← hi]
      omega
    · have ht : (Nat.digits 10 (u / 10)).sum = 0 := by omega
      have hzero := (digits_sum_zero_iff (u / 10)).1 ht
      refine ⟨0, 0, ?_⟩
      simp only [pow_zero]
      omega

lemma le_of_mem_of_isChain_ge_cons {a : ℕ} {l : List ℕ}
    (h : List.IsChain (· ≥ ·) (a :: l)) : ∀ x ∈ l, x ≤ a := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b l ih =>
      rw [List.isChain_cons_cons] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact h.1
      · exact le_trans (ih h.2 x hx') h.1

/-- If a square has units digit 4, a strict rise, and at least one further
digit (i.e. `m ≠ 2`), then `(3m)^2` is of the form `10^P+10^Q+16`
with `P,Q ≥ 2`. -/
theorem units4_reduction (m : ℕ) (hunit : m ^ 2 % 10 = 4)
    (hm10 : m ^ 2 / 10 ≠ 0) (hrise : Rise (m ^ 2)) :
    ∃ P Q : ℕ, 2 ≤ P ∧ 2 ≤ Q ∧ (3 * m) ^ 2 = 10 ^ P + 10 ^ Q + 16 := by
  set n := m ^ 2 with hn
  have hn0 : n ≠ 0 := by intro h0; rw [h0] at hunit; simp at hunit
  -- Units digit of n is 4, so the chains starts with 3.
  have hrise' : List.IsChain (· ≥ ·)
      (3 :: Nat.digits 10 (n / 10)) := by
    have : (n % 10 - 1) = 3 := by omega
    unfold Rise at hrise
    rw [this] at hrise
    exact hrise
  have hd_ne : n / 10 ≠ 0 := hm10
  let d := (n / 10) % 10
  let C := (n / 10) / 10
  have hdig1 : Nat.digits 10 (n / 10) = d :: Nat.digits 10 C := by
    exact Nat.digits_eq_cons_digits_div (by decide) hd_ne
  rw [hdig1] at hrise'
  rw [List.isChain_cons_cons] at hrise'
  -- 3 ≥ d and chain 2? we need d=2.
  have h3d : 3 ≥ d := hrise'.1
  have hchain_d : List.IsChain (· ≥ ·) (d :: Nat.digits 10 C) := hrise'.2
  -- parity: n = m^2 ending in 4 implies n ≡ 4 mod 20.
  have hm_even : m % 2 = 0 := by
    have h1 : (m ^ 2) % 2 = 0 := by omega
    rw [Nat.pow_mod] at h1
    have hlt2 : m % 2 < 2 := Nat.mod_lt m (by decide)
    interval_cases hm2 : m % 2
    · rfl
    · norm_num [hm2] at h1
  have hparity : n % 20 = 4 := by
    have hn4 : n % 4 = 0 := by
      rw [hn, Nat.pow_mod]
      have hm4 : m % 4 = 0 ∨ m % 4 = 2 := by omega
      rcases hm4 with h | h <;> simp [h]
    omega
  have hd_even : d % 2 = 0 := by
    have hdecomp : n = 20 * (n / 20) + 4 := by omega
    have hdiv10 : n / 10 = 2 * (n / 20) := by omega
    show ((n / 10) % 10) % 2 = 0
    rw [hdiv10]
    omega
  have hd_le : d ≤ 3 := h3d
  have hd_cases : d = 0 ∨ d = 2 := by omega
  rcases hd_cases with hd0 | hd2
  · -- d=0 forces all digits of C to be 0, so n/10 = 0, contradiction
    exfalso
    have hall := le_of_mem_of_isChain_ge_cons hchain_d
    have hCzero : C = 0 := by
      have hsum0 : (Nat.digits 10 C).sum = 0 := by
        apply List.sum_eq_zero_iff.2
        intro x hx
        have := hall x hx
        omega
      exact (digits_sum_zero_iff C).1 hsum0
    have hsplit : n / 10 = d + 10 * C := (Nat.mod_add_div (n / 10) 10).symm
    omega
  · -- d=2; borrow_free gives digit sum 2 for D=9C+2
    have hchain2 : List.IsChain (· ≥ ·) (2 :: Nat.digits 10 C) := by
      have : d = 2 := hd2
      rw [this] at hchain_d
      exact hchain_d
    have hw := (borrow_free C 2 (by decide)).2
    have hsumD : (Nat.digits 10 (9 * C + 2)).sum = 2 := hw.mpr hchain2
    obtain ⟨i, j, hij⟩ := digits_sum_two (9 * C + 2) hsumD
    refine ⟨i + 2, j + 2, by omega, by omega, ?_⟩
    -- n = 100 C + 24 and (3m)^2 = 9n = 16 + 100*(9C+2)
    have hn_eq : n = 100 * C + 24 := by
      have hsplit : n / 10 = d + 10 * C := (Nat.mod_add_div (n / 10) 10).symm
      have hrem : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
      omega
    have h9 : (3 * m) ^ 2 = 9 * n := by
      rw [hn]; ring
    have hD : 9 * (100 * C + 24) = 16 + 100 * (9 * C + 2) := by ring
    rw [h9, hn_eq, hD, hij]
    rw [pow_add, pow_add]
    ring

/-- Full units-4 dichotomy under the strict-rise hypothesis: either `m = 2`
(the one-digit square `4`), or `(3m)^2 = 10^P + 10^Q + 16` with `P,Q ≥ 2`. -/
theorem units4_dichotomy (m : ℕ) (hunit : m ^ 2 % 10 = 4) (hrise : Rise (m ^ 2)) :
    m = 2 ∨ ∃ P Q : ℕ, 2 ≤ P ∧ 2 ≤ Q ∧ (3 * m) ^ 2 = 10 ^ P + 10 ^ Q + 16 := by
  by_cases hm10 : m ^ 2 / 10 = 0
  · left
    have hn4 : m ^ 2 = 4 := by
      have h := Nat.div_add_mod (m ^ 2) 10
      omega
    have hmle : m ≤ 4 := by
      by_contra h
      have hge : 5 ≤ m := by omega
      have h25 : 25 ≤ m * m := by simpa using Nat.mul_le_mul hge hge
      have hmul : m ^ 2 = m * m := by ring
      omega
    interval_cases m <;> first | rfl | norm_num at hn4
  · right
    exact units4_reduction m hunit hm10 hrise

end OMA.R_mo_461569_R2.H1U4


namespace OMA.R_mo_461569_R2.H1W5Eq
open Nat

lemma pow_two_ten (k : ℕ) : (10^k)^2 = 10^(2*k) := by
  rw [← pow_mul]
  congr 1
  omega

lemma sq_two_pow (k : ℕ) : (2*10^k)^2 = 4*10^(2*k) := by
  rw [mul_pow, pow_two_ten]
  norm_num

lemma sq_two_pow_add (a k : ℕ) :
    (2*10^k + a)^2 = 4*10^(2*k) + 4*10^k*a + a^2 := by
  have h := sq_two_pow k
  rw [pow_two (2*10^k + a)]
  nlinarith

lemma sq_two_pow_add_one (k : ℕ) :
    (2*10^k + 1)^2 = 4*10^(2*k) + 4*10^k + 1 := by
  have h := sq_two_pow_add 1 k
  nlinarith

lemma lt_of_sq_lt_sq_nat {a b : ℕ} (h : a^2 < b^2) : a < b := by
  by_contra hle
  have hba : b ≤ a := Nat.le_of_not_lt hle
  have hb : b^2 ≤ a^2 := Nat.pow_le_pow_left hba 2
  omega

lemma mono_quad (C a b : ℕ) (h : b ≤ a) : b^2 + C*b ≤ a^2 + C*a := by
  have h1 : b^2 ≤ a^2 := Nat.pow_le_pow_left h 2
  have h2 : C*b ≤ C*a := Nat.mul_le_mul_left C h
  omega

lemma quad_bound (P Q : ℕ) (hP : 10 ≤ P) (hQ : P^2 ≤ Q) :
    (P-1)^2 + 4*Q*(P-1) < 4*Q*P + 1 := by
  obtain ⟨B, rfl⟩ : ∃ B, P = B + 1 := ⟨P - 1, by omega⟩
  have hB : 9 ≤ B := by omega
  have hQ2 : (B+1)^2 ≤ Q := by simpa using hQ
  have hsub : B + 1 - 1 = B := by omega
  rw [hsub]
  nlinarith

lemma pow10_ge_ten {s : ℕ} (hs : 1 ≤ s) : 10 ≤ 10^s := by
  have h := (Nat.pow_le_pow_iff_right (a := 10) (by norm_num : 1 < 10)).mpr hs
  simpa using h

lemma pow10_strict {a b : ℕ} (h : a < b) : 10^a < 10^b := by
  exact (Nat.pow_lt_pow_iff_right (a := 10) (by norm_num : 1 < 10)).mpr h

lemma pow10_le {a b : ℕ} (h : a ≤ b) : 10^a ≤ 10^b := by
  exact (Nat.pow_le_pow_iff_right (a := 10) (by norm_num : 1 < 10)).mpr h

lemma dioph_square_form {n c u : ℕ}
    (h : u*(u+1) = 10^n * (10^c + 1)) :
    (2*u+1)^2 = 4*10^(n+c) + 4*10^n + 1 := by
  rw [pow_add]
  nlinarith [h]

lemma no_solution_even_gt {n c u k : ℕ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hnc : n + c = 2*k) (hnk : n < k)
    (h : u*(u+1) = 10^n * (10^c + 1)) : False := by
  have hsq := dioph_square_form h
  rw [hnc] at hsq
  have hlow : (2*10^k)^2 < (2*u+1)^2 := by
    rw [hsq, sq_two_pow]
    have hpos : 0 < 10^n := pow_pos (by norm_num : 0 < 10) n
    omega
  have hXgt : 2*10^k < 2*u+1 := lt_of_sq_lt_sq_nat hlow
  have hXge : 2*10^k + 1 ≤ 2*u+1 := by omega
  have hup : (2*10^k + 1)^2 ≤ (2*u+1)^2 := Nat.pow_le_pow_left hXge 2
  have hpowk : 10^n < 10^k := pow10_strict hnk
  have hcontr : (2*u+1)^2 < (2*10^k + 1)^2 := by
    rw [hsq, sq_two_pow_add_one]
    omega
  omega

lemma no_solution_even_lt {c s u : ℕ}
    (hc : 1 ≤ c) (hs : 1 ≤ s) (hsc : s ≤ c)
    (h : u*(u+1) = 10^(c + 2*s) * (10^c + 1)) : False := by
  let n := c + 2*s
  let k := c + s
  have hsq := dioph_square_form (n := n) (c := c) (u := u) (by simpa [n] using h)
  have hnsum : n + c = 2*k := by simp [n, k]; ring
  rw [hnsum] at hsq
  have hpow : 10^(n) = 10^(k+s) := by
    congr 1
    simp [n, k]
    ring
  rw [hpow] at hsq
  have hlow : (2*10^k)^2 < (2*u+1)^2 := by
    rw [hsq, sq_two_pow]
    have hpos : 0 < 10^(k+s) := pow_pos (by norm_num : 0 < 10) (k+s)
    omega
  have hXgt : 2*10^k < 2*u+1 := lt_of_sq_lt_sq_nat hlow
  let X := 2*u+1
  let a := X - 2*10^k
  have hXeq : X = 2*10^k + a := by omega
  have ha1 : 1 ≤ a := by omega
  have hfa : a^2 + 4*10^k*a = 4*10^(k+s) + 1 := by
    have hsqX : X^2 = 4*10^(2*k) + 4*10^(k+s) + 1 := by simpa [X] using hsq
    have hXexp : X^2 = 4*10^(2*k) + 4*10^k*a + a^2 := by
      rw [hXeq]
      exact sq_two_pow_add a k
    omega
  have ha_le : a ≤ 10^s := by
    by_contra hnot
    have hage : 10^s + 1 ≤ a := by omega
    have hmono : (10^s + 1)^2 + 4*10^k*(10^s+1) ≤ a^2 + 4*10^k*a :=
      mono_quad (4*10^k) a (10^s+1) hage
    have htarget : 4*10^(k+s) + 1 < (10^s + 1)^2 + 4*10^k*(10^s+1) := by
      have hPpos : 0 < 10^s := pow_pos (by norm_num : 0 < 10) s
      have hQpos : 0 < 10^k := pow_pos (by norm_num : 0 < 10) k
      have hmul : 10^k * 10^s = 10^(k+s) := by rw [← pow_add]
      nlinarith [hPpos, hQpos, hmul]
    omega
  have ha_ne : a ≠ 10^s := by
    intro heq
    have hP10 : 10 ≤ 10^s := pow10_ge_ten hs
    have hmul : 10^k * 10^s = 10^(k+s) := by rw [← pow_add]
    have hval : (10^s)^2 + 4*10^k*(10^s) = 4*10^(k+s) + 1 := by
      simpa [heq] using hfa
    nlinarith [hP10, hmul, hval]
  have hPpos : 1 ≤ 10^s := by
    have := pow_pos (by norm_num : 0 < 10) s
    omega
  have ha_lt : a ≤ 10^s - 1 := by omega
  have hmonoB : a^2 + 4*10^k*a ≤ (10^s - 1)^2 + 4*10^k*(10^s-1) :=
    mono_quad (4*10^k) (10^s-1) a ha_lt
  have hP10 : 10 ≤ 10^s := pow10_ge_ten hs
  have hks : 2*s ≤ k := by simp [k]; omega
  have hQ : (10^s)^2 ≤ 10^k := by
    rw [pow_two_ten]
    exact pow10_le hks
  have hbound := quad_bound (10^s) (10^k) hP10 hQ
  have hmul : 10^k * 10^s = 10^(k+s) := by rw [← pow_add]
  have hbound' : (10^s - 1)^2 + 4*10^k*(10^s-1) < 4*10^(k+s)+1 := by
    calc
      (10^s - 1)^2 + 4*10^k*(10^s-1)
          = (10^s - 1)^2 + 4*(10^k*(10^s-1)) := by ring
      _ < 4*(10^k*10^s) + 1 := by simpa [mul_assoc] using hbound
      _ = 4*10^(k+s)+1 := by rw [hmul]
  have hle : 4*10^(k+s)+1 ≤ (10^s - 1)^2 + 4*10^k*(10^s-1) := by
    rw [← hfa]
    exact hmonoB
  exact (not_lt_of_ge hle) hbound'

lemma between_squares_false {d S : ℕ} (h1 : d^2 < S^2) (h2 : S^2 < (d+1)^2) : False := by
  have hd : d < S := lt_of_sq_lt_sq_nat h1
  have hS : S < d + 1 := lt_of_sq_lt_sq_nat h2
  omega

lemma case1_even_diff_impossible {n r d : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h : d * (10^n * d + 1) = 10^(n + 2*r) + 1) : False := by
  let U := 10^n
  let K := 10^(2*r)
  have hUpos : 0 < U := by dsimp [U]; exact pow_pos (by norm_num) n
  have hdpos : 1 ≤ d := by
    by_contra hd
    have hd0 : d = 0 := by omega
    rw [hd0] at h
    simp at h
  have hpowc : 10^(n + 2*r) = U*K := by
    dsimp [U, K]
    rw [pow_add]
  have hEq : d + U*d^2 = U*K + 1 := by
    have hleft : d + U*d^2 = d*(U*d+1) := by ring
    rw [hleft, h]
    rw [hpowc]
  have hd2le : d^2 ≤ K := by
    have hmul : U*d^2 ≤ U*K := by omega
    exact Nat.le_of_mul_le_mul_left hmul hUpos
  have hd1mul : d - 1 = U * (K - d^2) := by
    have hsub : U * (K - d^2) = U*K - U*d^2 := Nat.mul_sub_left_distrib U K (d^2)
    rw [hsub]
    have hmulK : U*d^2 ≤ U*K := Nat.mul_le_mul_left U hd2le
    omega
  let t := K - d^2
  have hdt : d - 1 = U*t := by simpa [t] using hd1mul
  have hdeq : d = U*t + 1 := by omega
  have hdt_eq : d^2 + t = K := by
    have h1 : U*(d^2+t) = U*K := by
      calc
        U*(d^2+t) = U*d^2 + U*t := by ring
        _ = U*d^2 + (d - 1) := by rw [hdt]
        _ = U*K := by omega
    exact Nat.mul_left_cancel hUpos h1
  have hKval : d^2 + t = 10^(2*r) := by simpa [K] using hdt_eq
  have htpos : 1 ≤ t := by
    by_contra ht
    have ht0 : t = 0 := by omega
    have hd1 : d = 1 := by
      rw [ht0] at hdeq
      simpa using hdeq
    have hKone : 10^(2*r) = 1 := by
      rw [hd1, ht0] at hKval
      simpa using hKval.symm
    have hKge : 10 ≤ 10^(2*r) := pow10_ge_ten (by omega : 1 ≤ 2*r)
    omega
  have hUge1 : 1 ≤ U := by omega
  have ht_lt_d : t < d := by
    have ht_le : t ≤ U*t := by
      have := Nat.mul_le_mul_right t hUge1
      simpa using this
    omega
  have hpowr : (10^r)^2 = 10^(2*r) := pow_two_ten r
  have h1 : d^2 < (10^r)^2 := by
    rw [hpowr]
    omega
  have h2 : (10^r)^2 < (d+1)^2 := by
    rw [hpowr]
    nlinarith [hKval, ht_lt_d]
  exact between_squares_false h1 h2

lemma case2_even_diff_impossible {n r e : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h : e * (10^n * e - 1) = 10^(n + 2*r) + 1) : False := by
  let U := 10^n
  let K := 10^(2*r)
  have hUpos : 0 < U := by dsimp [U]; exact pow_pos (by norm_num) n
  have hUge10 : 10 ≤ U := by dsimp [U]; exact pow10_ge_ten hn
  have hepos : 1 ≤ e := by
    by_contra he
    have he0 : e = 0 := by omega
    rw [he0] at h
    simp at h
  have hUe1 : 1 ≤ U*e := by
    have := Nat.mul_pos hUpos (by omega : 0 < e)
    omega
  have hprod_add : e*(U*e - 1) + e = U*e^2 := by
    calc
      e*(U*e - 1) + e = e*(U*e - 1) + e*1 := by ring
      _ = e*((U*e - 1) + 1) := by rw [Nat.mul_add]
      _ = e*(U*e) := by rw [Nat.sub_add_cancel hUe1]
      _ = U*e^2 := by ring
  have hpowc : 10^(n + 2*r) = U*K := by
    dsimp [U, K]
    rw [pow_add]
  have hEq : U*e^2 = e + U*K + 1 := by
    have hEq' : U*e^2 = e + 10^(n + 2*r) + 1 := by
      rw [← hprod_add, h]
      omega
    simpa [hpowc] using hEq'
  have hKlt : K < e^2 := by
    have hmul : U*K < U*e^2 := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have he1 : e + 1 = U*(e^2 - K) := by
    have hsub : U*(e^2 - K) = U*e^2 - U*K := Nat.mul_sub_left_distrib U (e^2) K
    rw [hsub]
    omega
  let t := e^2 - K
  have het : e + 1 = U*t := by simpa [t] using he1
  have htpos : 1 ≤ t := by
    by_contra ht
    have ht0 : t = 0 := by omega
    rw [ht0] at het
    simp at het
  have hsq : e^2 = t + K := by
    have h1 : U*e^2 = U*(t + K) := by
      rw [hEq]
      calc
        e + U*K + 1 = (e + 1) + U*K := by omega
        _ = U*t + U*K := by rw [het]
        _ = U*(t + K) := by ring
    exact Nat.mul_left_cancel hUpos h1
  have h2t : 2*t ≤ e + 1 := by
    have hmul : 2*t ≤ U*t := Nat.mul_le_mul_right t (by omega : 2 ≤ U)
    omega
  have ht_le_e : t ≤ e := by omega
  have he_ge9 : 9 ≤ e := by
    have hUt_ge10 : 10 ≤ U*t := by
      have := Nat.mul_le_mul hUge10 htpos
      simpa using this
    omega
  have hpowr : (10^r)^2 = 10^(2*r) := pow_two_ten r
  obtain ⟨E, rfl⟩ : ∃ E, e = E + 1 := ⟨e - 1, by omega⟩
  have hEge : 8 ≤ E := by omega
  have hsq' : (E+1)^2 = t + 10^(2*r) := by
    have := hsq
    dsimp [K] at this
    omega
  have htexp : (E+1)^2 = E^2 + 2*E + 1 := by ring
  have ht_lt : t < 2*E + 1 := by omega
  have h1 : E^2 < (10^r)^2 := by
    rw [hpowr]
    omega
  have h2 : (10^r)^2 < (E+1)^2 := by
    rw [hpowr]
    omega
  exact between_squares_false h1 h2

lemma even_gap_impossible_le {n c u : ℕ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hpar : (n + c) % 2 = 0) (hne : n ≠ c)
    (hn3 : n ≤ 3*c)
    (h : u*(u+1) = 10^n * (10^c + 1)) : False := by
  rcases Nat.lt_or_gt_of_ne hne with hnc | hcn
  · let k := (n + c)/2
    have hsum : n + c = 2*k := by
      dsimp [k]
      omega
    have hnk : n < k := by
      dsimp [k]
      omega
    exact no_solution_even_gt hn hc hsum hnk h
  · let s := (n - c)/2
    have hdiff : n - c = 2*s := by
      dsimp [s]
      omega
    have hs : 1 ≤ s := by
      dsimp [s]
      omega
    have hn_eq : n = c + 2*s := by omega
    have hsc : s ≤ c := by omega
    rw [hn_eq] at h
    exact no_solution_even_lt hc hs hsc h

lemma mul_succ_injective {a b : ℕ} (h : a*(a+1) = b*(b+1)) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hba
  · have hb : a + 1 ≤ b := by omega
    have h1 : (a+1)*(a+2) ≤ b*(b+1) := Nat.mul_le_mul hb (by omega)
    nlinarith [h, h1]
  · have ha : b + 1 ≤ a := by omega
    have h1 : (b+1)*(b+2) ≤ a*(a+1) := Nat.mul_le_mul ha (by omega)
    nlinarith [h, h1]

theorem even_gap_le_dioph_eq {n c u : ℕ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hpar : (n + c) % 2 = 0) (hn3 : n ≤ 3*c)
    (h : u*(u+1) = 10^n * (10^c + 1)) : n = c ∧ u = 10^n := by
  by_cases hne : n = c
  · subst c
    constructor
    · rfl
    · exact mul_succ_injective h
  · exfalso
    exact even_gap_impossible_le hn hc hpar hne hn3 h

end OMA.R_mo_461569_R2.H1W5Eq

namespace OMA.R_mo_461569_R2.H1Units9Core

open OMA.R_mo_461569_R2.H1Units9Fam
open OMA.R_mo_461569_R2.H1Units9FamD

lemma famC_units (a : ℕ) : famC a % 10 = 7 := by
  unfold famC
  rw [Nat.ofDigits_cons]
  omega

lemma famD_units (a b : ℕ) : famD a b % 10 = 7 := by
  unfold famD
  rw [Nat.ofDigits_cons]
  omega

lemma famC_sq_mod10 (a : ℕ) : (famC a)^2 % 10 = 9 := by
  rw [Nat.pow_mod, famC_units]

lemma famD_sq_mod10 (a b : ℕ) : (famD a b)^2 % 10 = 9 := by
  rw [Nat.pow_mod, famD_units]

lemma A9_famC (a : ℕ) : A9 (famC a) = AC a := by
  unfold A9
  have hten : 9 * famC a ^ 2 + 9 = 10 * AC a := famC_A_closed a
  rw [hten]
  exact Nat.mul_div_right (AC a) (by decide : 0 < 10)

lemma A9_famD (a b : ℕ) : A9 (famD a b) = AD a b := by
  unfold A9
  have hten : 9 * famD a b ^ 2 + 9 = 10 * AD a b := famD_A_closed a b
  rw [hten]
  exact Nat.mul_div_right (AD a b) (by decide : 0 < 10)

theorem rise_famC_sq (a : ℕ) : Rise (famC a ^ 2) := by
  have h9 : (famC a)^2 % 10 = 9 := famC_sq_mod10 a
  rw [rise_units9_iff_digit_sum_A9 _ h9]
  rw [A9_famC]
  exact famC_A_digit_sum a

theorem rise_famD_sq (a b : ℕ) : Rise (famD a b ^ 2) := by
  have h9 : (famD a b)^2 % 10 = 9 := famD_sq_mod10 a b
  rw [rise_units9_iff_digit_sum_A9 _ h9]
  rw [A9_famD]
  exact AD_digit_sum a b

end OMA.R_mo_461569_R2.H1Units9Core


namespace OMA.R_mo_461569_R2_H1_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461569_R2.H1 := by
  intro h1 h2 h3 h4 m hm hm0 hrise
  have hmten : m ^ 2 / 10 ≠ 0 := by
    have hsq : 100 ≤ m ^ 2 := by nlinarith
    omega
  rcases OMA.R_mo_461569_R2.H1Extra.square_units_cases m hmten hm0 hrise with h4 | h5 | h6 | h9
  · rcases OMA.R_mo_461569_R2.H1U4.units4_dichotomy m h4 hrise with rfl | ⟨P, Q, hP, hQ, heq⟩
    · omega
    · exact absurd heq (h1 m P Q hm hP hQ)
  · rcases OMA.R_mo_461569_R2.H1W5.units5_reduction_of_dioph h2 hmten hm0 h5 hrise with hm15 | ⟨k, hk⟩
    · omega
    · rw [hk]
      exact OMA.R_mo_461569_R2.H1Aux.famB_sorted k
  · rcases OMA.R_mo_461569_R2.H1Units6.units6_classification_of_remaining h3.1 h3.2 m hmten h6 hrise with
      ⟨a, ha⟩ | rfl | rfl | rfl | rfl
    · rw [ha]
      exact OMA.R_mo_461569_R2.H1Aux.famA_sorted a
    · omega
    · omega
    · omega
    · omega
  · exact h4 m hm hm0 h9 hrise

end OMA.R_mo_461569_R2_H1_R1
