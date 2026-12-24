import OMAReductions.R_mo_17058_R2

/-!
# Factorials in Pascal's triangle, after the symmetry and central cases

The strict lower half is settled for every factorial index m ≤ 10000, with no
bound on the row. For larger m, the two remaining questions concern a square
and a prime-power obstruction inside a short interval, respectively. Both
implications are proved, so neither new question strengthens the conjecture.

For k ≥ 3 the power inequalities allow at most k candidate row numbers for
each (m,k). Kummer's carry formula puts a multiple of p^v in the k consecutive
factors for every prime power p^v exactly dividing m!. Conversely those
congruences make the falling factorial a multiple of m!, and the power
interval has width less than m!, forcing equality.
-/

-- Credit: @AlbertYe2

namespace OMA.R_mo_17058_R2_H2_R1

/-- The triangular column. -/
def H1 : Prop :=
  ∀ m x : ℕ, 10000 < m → x ^ 2 ≠ 8 * m.factorial + 1

/-- A missing prime power among k consecutive factors in each candidate window. -/
def H2 : Prop :=
  ∀ m k n : ℕ, 10000 < m → 3 ≤ k → k < Nat.log 2 m →
    2 ^ (m - (Nat.log 2 m + 1)) ≤ n →
    (n + 1 - k) ^ k ≤ k.factorial * m.factorial → k.factorial * m.factorial ≤ n ^ k →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ k ≤ n % (p ^ m.factorial.factorization p)

/-- Kummer bounds the exponent of 2 by the logarithm of the row.
Legendre gives the lower bound by counting the binary digits of m. -/
theorem row_bound {n k m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    (hc : n.choose k = m.factorial) : 2 ^ (m - (m.log2 + 1)) ≤ n := by
  have h := Nat.pow_factorization_choose_le (p := 2) (k := k) hn
  rw [hc] at h
  have hs := List.sum_le_card_nsmul (Nat.digits 2 m) 1 fun x hx =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hx)
  rw [Nat.length_digits 2 m (by decide) hm, smul_eq_mul, mul_one] at hs
  have hl := Nat.sub_one_mul_factorization_factorial (n := m) Nat.prime_two
  rw [Nat.log2_eq_log_two]
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) h

theorem lower_choose {n k r : ℕ} (hr : r ≤ k) (hkn : 2 * k ≤ n) :
    (n + 1 - r) ^ r ≤ r.factorial * n.choose k := by
  have h : n.choose r ≤ n.choose k := by
    induction hr using Nat.decreasingInduction with
    | self => rfl
    | of_succ i hi ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega : i < n / 2)).trans ih
  calc
    _ ≤ n.descFactorial r := Nat.pow_sub_le_descFactorial n r
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose n r
    _ ≤ _ := Nat.mul_le_mul_left _ h

/- Pair i+1 with m-i. Each pair is bounded by a². In the first and last
eighths one saves another factor of two for each pair. -/
open Finset in
theorem paired_bound {m a : ℕ} (ha : m < 2 * a) :
    m.factorial ^ 2 * 2 ^ (2 * (m / 8)) ≤ (a ^ 2) ^ m := by
  let f := fun i : ℕ => (i + 1) * (m - i)
  let w := fun i : ℕ => if i < m / 8 then 2 else 1
  have hw : ∏ i ∈ range m, w i = 2 ^ (m / 8) := by
    conv_lhs =>
      arg 1
      rw [show m = m / 8 + (m - m / 8) by omega]
    rw [prod_range_add]
    have h1 : ∏ i ∈ range (m / 8), w i = ∏ _i ∈ range (m / 8), (2 : ℕ) :=
      prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
    have h2 : ∏ i ∈ range (m - m / 8), w (m / 8 + i) = 1 :=
      prod_eq_one fun i _ => if_neg (by omega)
    rw [h1, h2, mul_one, prod_const, card_range]
  have hf : ∏ i ∈ range m, f i = m.factorial ^ 2 := by
    unfold f
    rw [prod_mul_distrib, prod_range_add_one_eq_factorial, sq]
    congr 1
    calc
      _ = ∏ i ∈ range m, (m - 1 - i + 1) :=
        prod_congr rfl fun i hi => by have := mem_range.mp hi; omega
      _ = _ := (prod_range_reflect (fun i => i + 1) m).trans (prod_range_add_one_eq_factorial m)
  have hprod : ∀ i ∈ range m, f i * (w i * w (m - 1 - i)) ≤ a ^ 2 := by
    intro i hi
    have hi' := mem_range.mp hi
    have hsum : i + 1 + (m-i) ≤ 2 * a := by omega
    unfold w f
    split_ifs with hl hr hr
    · omega
    · have hu : 4 * (i+1) ≤ a := by omega
      nlinarith [Nat.mul_le_mul hu (show m-i ≤ 2*a by omega)]
    · have hu : 4 * (m-i) ≤ a := by omega
      nlinarith [Nat.mul_le_mul (show i+1 ≤ 2*a by omega) hu]
    · nlinarith [four_mul_le_sq_add (i+1) (m-i),
        Nat.pow_le_pow_left hsum 2]
  have hfin := prod_le_prod (fun i _ => Nat.zero_le _) hprod
  rw [prod_mul_distrib, hf, prod_mul_distrib, prod_range_reflect, hw,
    prod_const, card_range, ← pow_add, ← two_mul] at hfin
  exact hfin

theorem log_room (r : ℕ) (hr : 11 ≤ r) :
    8 * ((r - 1) * r + (r + 2) * r) < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ, Nat.add_sub_cancel]
    have he : r - 1 + 1 = r := by omega
    nlinarith [congrArg (fun a => a * r) he, Nat.mul_le_mul hr hr]

/-- No solution lies in or beyond column floor(log₂ m) in the lower half
once the saving in the paired factorial estimate dominates the quadratic loss. -/
theorem column_bound {n k m : ℕ} (hm : 2048 ≤ m) (hkn : 2 * k ≤ n)
    (hc : n.choose k = m.factorial) : k < Nat.log 2 m := by
  let r := Nat.log 2 m
  have hr : 11 ≤ r := Nat.le_log_of_pow_le (by decide) hm
  have hhi : m < 2 * 2 ^ r := by
    simpa only [pow_succ, Nat.mul_comm _ 2] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hlo : 2 ^ r ≤ m := Nat.pow_log_le_self _ (by omega)
  have hroom := lt_of_lt_of_le (log_room r hr) hlo
  have hsave : m.factorial * 2 ^ (m/8) ≤ 2 ^ (r*m) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, Nat.mul_comm (m/8) 2, pow_mul 2 r m, ← pow_mul, Nat.mul_comm m 2,
      pow_mul (2 ^ r) 2 m]
    exact paired_bound hhi
  by_contra! hrk
  change r ≤ k at hrk
  have hrm : r + 2 ≤ m := by nlinarith [Nat.le_mul_of_pos_right (r+2) (by omega : 0 < r)]
  have hn : 2 ^ (m-r-2) ≤ n + 1 - r := by
    have hg := row_bound (by omega) (by omega) hc
    rw [Nat.log2_eq_log_two, show m - (Nat.log 2 m + 1) = (m-r-2)+1 by change m - (r+1) = _; omega,
        pow_succ] at hg
    omega
  have hrp : r ≤ 2 ^ (r-1) := by
    have := Nat.lt_two_pow_self (n := r - 1)
    omega
  have hfac : r.factorial ≤ 2 ^ ((r-1)*r) :=
    (Nat.factorial_le_pow _).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hrp _)
  have hchoose := lower_choose hrk hkn
  rw [hc] at hchoose
  have he : 2 ^ ((m-r-2)*r + m/8) ≤ 2 ^ ((r-1)*r + r*m) := by
    rw [pow_add, pow_mul, pow_add _ ((r-1)*r)]
    calc
      _ ≤ (r.factorial * m.factorial) * 2 ^ (m/8) :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hn _).trans hchoose)
      _ = _ := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul hfac hsave
  have he' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hh : (r - 1) * r + (r + 2) * r < m/8 := by
    have hprev := log_room r hr
    have hround : 8 ∣ 2 ^ r := pow_dvd_pow 2 (show 3 ≤ r by omega)
    obtain ⟨b,hb⟩ := hround
    omega
  nlinarith [congrArg (fun a => a * r) (show m-r-2 + (r+2) = m by omega)]

open Finset

/-- A binomial coefficient divisible by p^v puts a multiple of that
prime power among the k consecutive numerator factors. -/
theorem prime_window {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hkn : k ≤ n) :
    n % (p ^ (n.choose k).factorization p) < k := by
  let v := (n.choose k).factorization p
  by_contra! h
  have hv : v ≠ 0 := by
    intro he
    change k ≤ n % (p ^ v) at h
    rw [he, pow_zero, Nat.mod_one] at h
    omega
  have hs : {i ∈ Ico 1 (Nat.log p n + 1) |
      p ^ i ≤ k % p ^ i + (n - k) % p ^ i} ⊆ Ico 1 v := by
    intro i hi
    obtain ⟨hi, hcarry⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨(mem_Ico.mp hi).1, ?_⟩
    by_contra! hvi
    have hrem : k ≤ n % p ^ i := by
      change k ≤ n % p ^ v at h
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hvi)] at h
      exact h.trans (Nat.mod_le _ _)
    have hkpi := hrem.trans_lt (Nat.mod_lt n (pow_pos hp.pos i))
    have hmod : n % p ^ i = (k % p ^ i + (n - k) % p ^ i) % p ^ i := by
      rw [← Nat.add_mod, Nat.add_sub_of_le hkn]
    rw [Nat.mod_eq_sub_mod hcarry] at hmod
    have hlt := Nat.mod_lt (n-k) (pow_pos hp.pos i)
    rw [Nat.mod_eq_of_lt hkpi] at hmod
    have hle := Nat.mod_le (k + (n-k) % p^i - p^i) (p^i)
    omega
  have hcard := card_le_card hs
  rw [← Nat.factorization_choose hp hkn (Nat.lt_add_one _), Nat.card_Ico] at hcard
  change v ≤ v - 1 at hcard
  omega

theorem factor_dvd {n k j : ℕ} (hj : j < k) : n-j ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact dvd_mul_of_dvd_right (ih h) _
    · rw [h]
      exact dvd_mul_right _ _

theorem factorial_divides_of_windows {n k m : ℕ}
    (hw : ∀ p : ℕ, p.Prime → p ≤ m → n % p ^ (m.factorial.factorization p) < k) :
    m.factorial ∣ n.descFactorial k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  by_cases he : e = 0
  · rw [he, pow_zero]; exact one_dvd _
  have hpm := hp.dvd_factorial.mp ((dvd_pow_self p he).trans hpe)
  have hpow := pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization m.factorial_ne_zero).mp hpe)
  exact hpow.trans ((Nat.dvd_sub_mod n).trans (factor_dvd (hw p hp hpm)))

theorem pow_width (x y k : ℕ) (hx : x ≤ y) :
    y ^ k ≤ x ^ k + k * (y-x) * y ^ (k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; simp; omega
    have h1 := Nat.mul_le_mul_right y ih
    have h2 := Nat.mul_le_mul_left (y-x) (Nat.pow_le_pow_left hx k)
    rw [add_mul, mul_assoc (k * _), ← pow_succ y (k-1), Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
    rw [Nat.add_sub_cancel, pow_succ x, pow_succ y]
    have hy : x + (y-x) = y := Nat.add_sub_of_le hx
    nlinarith only [h1, h2, congrArg (fun t => x^k * t) hy]

/-- Two multiples of d at distance less than d agree. -/
theorem congruent_in_short_interval {a b d x y : ℕ} (ha : d ∣ a) (hb : d ∣ b)
    (h1 : x ≤ a) (h2 : a ≤ y) (h3 : x ≤ b) (h4 : b ≤ y) (hxy : y < x + d) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub ha hb)
    omega

/-- The power window is narrower than the spacing of multiples of m!. -/
theorem window_width {n k m : ℕ} (hk : 0 < k) (hkn : 2 * k < n)
    (hsize : 2 ^ k * k ^ 2 * k.factorial < n)
    (hlo : (n+1-k)^k ≤ k.factorial * m.factorial) :
    n ^ k < (n + 1 - k) ^ k + m.factorial := by
  have htwice := Nat.pow_le_pow_left (by omega : n ≤ 2 * (n+1-k)) k
  rw [mul_pow] at htwice
  have hu : n^k ≤ 2^k * (k.factorial * m.factorial) :=
    htwice.trans (Nat.mul_le_mul_left _ hlo)
  have hpow : n ^ (k-1) * n = n ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hs := Nat.mul_lt_mul_of_pos_left hsize (pow_pos (by omega : 0 < n) (k-1))
  rw [hpow] at hs
  have hlt : k^2 * n ^ (k-1) < m.factorial := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k * k.factorial)
    calc
      _ = n^(k-1) * (2^k * k^2 * k.factorial) := by ring
      _ < n^k := hs
      _ ≤ _ := by rw [mul_assoc]; exact hu
  have hco : k * (n-(n+1-k)) ≤ k^2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hlt' := lt_of_le_of_lt (Nat.mul_le_mul_right (n^(k-1)) hco) hlt
  exact (pow_width (n+1-k) n k (by omega)).trans_lt (Nat.add_lt_add_left hlt' _)

/-- In the indicated range the prime tests are sufficient as well as necessary. -/
theorem of_windows {n k m : ℕ} (hk : 0 < k) (hkn : 2 * k < n)
    (hsize : 2 ^ k * k ^ 2 * k.factorial < n)
    (hlo : (n+1-k)^k ≤ k.factorial * m.factorial) (hhi : k.factorial * m.factorial ≤ n^k)
    (hw : ∀ p : ℕ, p.Prime → p ≤ m → n % p ^ (m.factorial.factorization p) < k) :
    n.choose k = m.factorial := by
  have he := congruent_in_short_interval (factorial_divides_of_windows hw)
    (dvd_mul_left m.factorial k.factorial) (Nat.pow_sub_le_descFactorial n k)
    (Nat.descFactorial_le_pow n k) hlo hhi (window_width hk hkn hsize hlo)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  exact Nat.eq_of_mul_eq_mul_left k.factorial_pos he

theorem window_size {n k m : ℕ} (hm : 10000 < m) (hk : 3 ≤ k)
    (hlog : k < Nat.log 2 m) (hrow : 2 ^ (m - (Nat.log 2 m + 1)) ≤ n) :
    2 ^ k * k ^ 2 * k.factorial < n ∧ 2 * k < n := by
  let r := Nat.log 2 m
  change k < r at hlog
  have hr : 11 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega : 2048 ≤ m)
  have hroom := (log_room r hr).trans_le (Nat.pow_log_le_self _ (by omega : m ≠ 0))
  have he : r + r * (r+2) < m - (r+1) := by
    suffices h : r + r * (r+2) + (r+1) < m by omega
    nlinarith [Nat.le_mul_of_pos_right (r + 2) (by omega : 0 < r)]
  have hkr : k ≤ 2 ^ r := hlog.le.trans Nat.lt_two_pow_self.le
  have hfac : k ^ 2 * k.factorial ≤ (2 ^ r) ^ (r+2) := by
    calc
      _ ≤ k ^ 2 * k ^ k := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
      _ = k ^ (k+2) := by rw [pow_add, mul_comm]
      _ ≤ _ := (Nat.pow_le_pow_left hkr _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have hs : 2 ^ k * k ^ 2 * k.factorial < n := by
    rw [mul_assoc]
    calc
      _ ≤ 2 ^ r * (2 ^ r) ^ (r+2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlog.le) hfac
      _ = 2 ^ (r + r * (r+2)) := by rw [pow_add 2 r (r * (r+2)), pow_mul]
      _ < 2 ^ (m - (r+1)) := Nat.pow_lt_pow_right (by decide) he
      _ ≤ n := hrow
  refine ⟨hs, lt_of_le_of_lt ?_ hs⟩
  have ht : 2 ≤ 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  exact (Nat.mul_le_mul ht (by nlinarith : k ≤ k ^ 2)).trans
    (Nat.le_mul_of_pos_right _ k.factorial_pos)

/-- The square equation produces an actual triangular factorial. -/
theorem triangular_of_square {m x : ℕ} (hm : 10000 < m)
    (he : x ^ 2 = 8 * m.factorial + 1) :
    ∃ n : ℕ, 16 < n ∧ n.choose 2 = m.factorial := by
  have hlarge : 720 ≤ m.factorial :=
    (show 720 ≤ Nat.factorial 6 by decide).trans (Nat.factorial_le (by omega))
  rcases Nat.even_or_odd x with ⟨t,ht⟩ | ⟨t,ht⟩
  · have : 4 * t ^ 2 = 8 * m.factorial + 1 := by rw [← he, ht]; ring
    omega
  · have heq : t * (t+1) = 2 * m.factorial := by nlinarith
    have ht' : 16 < t + 1 := by
      by_contra! hh
      have := Nat.mul_le_mul (show t ≤ 15 by omega) hh
      omega
    refine ⟨t+1, ht', ?_⟩
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm, heq, Nat.mul_div_cancel_left _ (by decide)]

/-- A solution of the parent problem would also settle both residual questions. -/
theorem converse (h : OMA.R_mo_17058_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro m x hm he
    obtain ⟨n,hn,hc⟩ := triangular_of_square hm he
    have := h n 2 m (by decide) (by omega) hc
    simp only [Prod.mk.injEq] at this
    omega
  · intro m k n hm hk hlog hrow hlo hhi
    by_contra! hw
    obtain ⟨hs,hn⟩ := window_size hm hk hlog hrow
    have hc := of_windows (by omega : 0 < k) hn hs hlo hhi hw
    have hh := h n k m (by omega) hn hc
    simp only [Prod.mk.injEq] at hh
    have hmin : 32 ≤ n := by
      have hp : 2 ^ 3 * 3 ^ 2 * 1 ≤ 2 ^ k * k ^ 2 * k.factorial :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
          (Nat.pow_le_pow_left hk _)) k.factorial_pos
      omega
    omega

theorem large_case (h1 : H1) (h2 : H2) {n k m : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < n)
    (hc : n.choose k = m.factorial) (hm : 10000 < m) : False := by
  have hprod : n.descFactorial k = k.factorial * m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, hc]
  by_cases hk2 : k = 2
  · subst k
    apply h1 m (2*n-1) hm
    have he : (n-1) * n = 2 * m.factorial := by
      simpa [Nat.descFactorial_succ, Nat.factorial] using hprod
    have ht : 2*n-1+1 = 2*n := by omega
    have hu : n-1+1 = n := by omega
    nlinarith [congrArg (· ^ 2) ht, congrArg (· * n) hu]
  have hr := row_bound (by omega) (by omega) hc
  rw [Nat.log2_eq_log_two] at hr
  have hlog := column_bound (by omega) hkn.le hc
  have hlo := Nat.pow_sub_le_descFactorial n k
  have hhi := Nat.descFactorial_le_pow n k
  rw [hprod] at hlo hhi
  obtain ⟨p,hp,_,hmiss⟩ := h2 m k n hm (by omega) hlog hr hlo hhi
  have hw := prime_window hp (by omega : 0 < k) (by omega : k ≤ n)
  rw [hc] at hw
  exact Nat.not_lt_of_ge hmiss hw

/-- The interval for each (m,k) contains at most k possible row numbers. -/
theorem candidate_diameter {n n' k A : ℕ} (hk : 0 < k)
    (hl : (n+1-k)^k ≤ A) (hu : A ≤ n'^k) : n < n' + k := by
  have := (Nat.pow_le_pow_iff_left hk.ne').mp (hl.trans hu)
  omega

theorem small (n k m : ℕ) (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hc : n.choose k = m.factorial) (hm : m ≤ 8) :
    (n, k) = (4, 2) ∨ (n, k) = (10, 3) ∨ (n, k) = (16, 2) := by
  have hfac : m.factorial ≤ 40320 := by
    calc
      m.factorial ≤ Nat.factorial 8 := Nat.factorial_le hm
      _ = 40320 := by norm_num
  have hchoose : n.choose k ≤ 40320 := hc ▸ hfac
  have hklt : k < 12 := by
    by_contra! h
    have hu := (lower_choose h hkn).trans (Nat.mul_le_mul_left _ hchoose)
    have ht := (Nat.pow_le_pow_left (by omega : 13 ≤ n+1-12) 12).trans hu
    exact (by decide : ¬ (13 : ℕ)^12 ≤ (12 : ℕ).factorial * 40320) ht
  have hn285 : n < 285 := by
    by_contra! h
    have hu := (lower_choose hk hkn).trans (Nat.mul_le_mul_left _ hchoose)
    have ht := (Nat.pow_le_pow_left (by omega : 284 ≤ n+1-2) 2).trans hu
    exact (by decide : ¬ (284 : ℕ)^2 ≤ (2 : ℕ).factorial * 40320) ht
  have hdesc : n.descFactorial k = k.factorial * m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, hc]
  have hfinite :
      (List.range 285).all (fun n' =>
        (List.range 12).all (fun k' =>
          (List.range 9).all (fun m' =>
            decide (2 ≤ k' → 2 * k' ≤ n' →
              n'.descFactorial k' = k'.factorial * m'.factorial →
              (n', k') = (4, 2) ∨ (n', k') = (10, 3) ∨ (n', k') = (16, 2))))) = true := by
    decide +kernel
  have hnmem : n ∈ List.range 285 := List.mem_range.mpr (by omega)
  have hkmem : k ∈ List.range 12 := List.mem_range.mpr (by omega)
  have hmmem : m ∈ List.range 9 := List.mem_range.mpr (by omega)
  have hcheck := (List.all_eq_true.mp hfinite n hnmem)
  have hcheck := (List.all_eq_true.mp hcheck k hkmem)
  have hcheck := (List.all_eq_true.mp hcheck m hmmem)
  exact (of_decide_eq_true hcheck) (by omega) hkn hdesc

/- A bracketing certificate for each column.  The iteration proposes the
    consecutive arguments, and only their strictly checked inequalities matter. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem exclusion (m : ℕ) (hm : 9 ≤ m) (hu : m ≤ 10000) :
    (12 : ℕ).factorial * m.factorial < (2 ^ (m - (m.log2 + 1)) + 1 - 12) ^ 12 ∧
    ∀ k : ℕ, 2 ≤ k → k < 12 → ∃ t : ℕ, t.descFactorial k < k.factorial * m.factorial ∧
      k.factorial * m.factorial < (t+1).descFactorial k := by
  let test := fun (m : ℕ) =>
    let f := m.factorial
    let lower : ℕ := 2 ^ (m - (m.log2 + 1))
    decide ((12 : ℕ).factorial * f < (lower + 1 - 12) ^ 12) &&
    (List.range 10).all fun i =>
      let k := i + 2
      let a := k.factorial * f
      -- A binary search seeds integer Newton iteration for the kth root of a.
      -- No correctness assertion about this approximation is used.
      let ell := Nat.rec (motive := fun _ => ℕ) 0 (fun j b =>
        let t := b + 2 ^ (16 - j)
        if a < 2 ^ t then b else t) 17
      let seed := 2 ^ ((ell + k) / k)
      let r := Nat.repeat (fun x => ((k-1) * x + a / (x ^ (k-1))) / k) 27 seed
      let x := r + (k-1)/2
      let gap := fun t : ℕ => decide (t.descFactorial k < a) &&
        decide (a < (t+1).descFactorial k)
      gap x || gap (x+1)

  -- Separate kernel checks bound the live memory used by the computation.
  have allBlocks : ∀ b : ℕ, b < 200 →
      ((List.range 50).all fun i => test (max 9 (50*b + i + 1))) = true := by
    intro b hb
    interval_cases b <;> unfold test <;> decide +kernel
  have hb := allBlocks ((m-1)/50) (by omega)
  have hv := List.all_eq_true.mp hb ((m-1)%50) (List.mem_range.mpr (by omega))
  rw [show max 9 (50*((m-1)/50) + (m-1)%50 + 1) = m by omega] at hv
  unfold test at hv
  obtain ⟨hbig,hg⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨of_decide_eq_true hbig, ?_⟩
  intro k hk hku
  have h := List.all_eq_true.mp hg (k-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at h
  rcases Bool.or_eq_true_iff.mp h with h | h <;>
    exact ⟨_, of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,
              of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩

theorem no_middle_factors {n k m : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (hc : n.choose k = m.factorial) (hm : 9 ≤ m) (hu : m ≤ 10000) : False := by
  obtain ⟨hbig,hg⟩ := exclusion m hm hu
  have hklt : k < 12 := by
    by_contra! h
    have hn := row_bound (by omega) (by omega) hc
    have h1 := lower_choose h hkn
    rw [hc] at h1
    exact (not_lt.mpr ((Nat.pow_le_pow_left (by omega :
      2 ^ (m - (m.log2 + 1)) + 1 - 12 ≤ n + 1 - 12) 12).trans h1)) hbig
  obtain ⟨t,hl,hh⟩ := hg k hk hklt
  have he : n.descFactorial k = k.factorial * m.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, hc]
  rw [← he] at hl hh
  rcases le_or_gt n t with h | h
  · exact (not_lt.mpr (Nat.descFactorial_le k h)) hl
  · exact (not_lt.mpr (Nat.descFactorial_le k h)) hh

/-- Any higher factorial occurs only in a row of at least 3009 decimal digits. -/
theorem row_floor {n k m : ℕ} (hn : 0 < n)
    (hc : n.choose k = m.factorial) (hm : 10000 < m) : 2 ^ 9995 ≤ n := by
  have hp := Nat.pow_factorization_choose_le (p := 2) (k := k) hn
  rw [hc] at hp
  have hfa := Nat.factorization_le_factorization_of_dvd_right (a := 2)
    (Nat.factorial_dvd_factorial (show 10001 ≤ m from hm))
    (Nat.factorial_ne_zero _) m.factorial_ne_zero
  have hv := Nat.sub_one_mul_factorization_factorial (n := 10001) Nat.prime_two
  have hs : (Nat.digits 2 10001).sum = 6 := by decide +kernel
  rw [hs] at hv
  have hge : 9995 ≤ m.factorial.factorization 2 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hge) hp

/-- Unconditional classification through 10000!, or below row 2^9995, in both halves. -/
theorem finite_classification (n k m : ℕ) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hc : n.choose k = m.factorial) (hbound : m ≤ 10000 ∨ n < 2 ^ 9995) :
    (n, k) ∈ ({(4, 2), (10, 3), (10, 7), (16, 2), (16, 14)} : Set (ℕ × ℕ)) := by
  have hu : m ≤ 10000 := by
    by_contra! h
    exact (not_lt.mpr (row_floor (by omega) hc h)) (hbound.resolve_left (by omega))
  let j := min k (n-k)
  have hj : 2 ≤ j := by unfold j; omega
  have hjn : 2*j ≤ n := by unfold j; omega
  have hc' : n.choose j = m.factorial := by
    unfold j
    rcases le_total k (n-k) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h, Nat.choose_symm (by omega : k ≤ n), hc]
  have hm : m ≤ 8 := by
    by_contra! h
    exact no_middle_factors hj hjn hc' h hu
  have := small n j m hj hjn hc' hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this ⊢
  unfold j at this
  omega

theorem main : H1 → H2 → OMA.R_mo_17058_R2.H2 := by
  intro h1 h2 n k m hk hkn hc
  rcases le_or_gt m 10000 with hm | hm
  · have := finite_classification n k m hk (by omega) hc (.inl hm)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this ⊢
    omega
  · exact (large_case h1 h2 hk hkn hc hm).elim

end OMA.R_mo_17058_R2_H2_R1
