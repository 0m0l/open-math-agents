import OMAReductions.R_oeis_a140454_R1
import Mathlib

-- Step oeis-a140454.R1.H2: a 4 = 259, a 5 = 1595, a 6 = 10548, where a n counts the primes p < 10^n with p^2 - 2 prime.

/-!
No certificate per prime. For `30 L ≤ n < (30 L)^2`, `n` is prime exactly when
`gcd (M mod n, n) = 1`, where `M` is 30 times the product of all numbers below `30 L` that are
coprime to 30: every prime below `30 L` divides `M`, and `M` is a product of numbers below `n`.
The kernel builds `M` once per check by a balanced product (for `L = 33334` it has about
5 million bits) and then needs one big-number remainder and one small gcd for each prime `p`,
instead of a trial division up to `10^6`. The count over `[0, 10^6)` is cut into dyadic blocks,
each checked by `decide +kernel` and kept as a `PLift` definition; the block counts are added
up by `stepA` and `stepB`.
-/

namespace OMA.P_oeis_a140454_R1_H2

/-- Product of the eight numbers in `[30k, 30k+30)` that are coprime to 30. -/
def leaf (k : ℕ) : ℕ :=
  (30*k+1)*(30*k+7)*(30*k+11)*(30*k+13)*(30*k+17)*(30*k+19)*(30*k+23)*(30*k+29)

/-- Balanced product of `leaf k` for `lo ≤ k < lo + 2^d`. -/
def pr : ℕ → ℕ → ℕ
  | 0, lo => leaf lo
  | d+1, lo => pr d lo * pr d (lo + Nat.pow 2 d)

/-- Total length of a list of dyadic blocks. -/
def tot : List ℕ → ℕ
  | [] => 0
  | d :: ds => Nat.pow 2 d + tot ds

/-- Product of `leaf k` for `lo ≤ k < lo + tot ds`. -/
def prl : List ℕ → ℕ → ℕ
  | [], _ => 1
  | d :: ds, lo => pr d lo * prl ds (lo + Nat.pow 2 d)

theorem leaf_dvd (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) : q ∣ leaf (q / 30) := by
  have h2 : q % 2 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : q % 5 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr : q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨ q % 30 = 17 ∨ q % 30 = 19 ∨
      q % 30 = 23 ∨ q % 30 = 29 := by
    have m2 : q % 30 % 2 = q % 2 := Nat.mod_mod_of_dvd q (by norm_num)
    have m3 : q % 30 % 3 = q % 3 := Nat.mod_mod_of_dvd q (by norm_num)
    have m5 : q % 30 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by norm_num)
    have hlt : q % 30 < 30 := Nat.mod_lt q (by norm_num)
    rw [← m2] at h2
    rw [← m3] at h3
    rw [← m5] at h5
    generalize q % 30 = r at h2 h3 h5 hlt
    interval_cases r <;> omega
  unfold leaf
  rcases hr with h | h | h | h | h | h | h | h
  · have hd : q ∣ 30*(q/30)+1 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+7 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+11 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+13 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+17 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+19 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+23 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)
  · have hd : q ∣ 30*(q/30)+29 := ⟨1, by omega⟩
    repeat (first | exact hd | exact Dvd.dvd.mul_left hd _ | apply Dvd.dvd.mul_right)

theorem le_of_dvd_leaf (q k : ℕ) (hq : q.Prime) (h : q ∣ leaf k) : q ≤ 30*k+29 := by
  unfold leaf at h
  simp only [hq.dvd_mul] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;>
    have := Nat.le_of_dvd (by omega) h <;> omega

theorem pow_s (d : ℕ) : Nat.pow 2 (d+1) = Nat.pow 2 d + Nat.pow 2 d := by
  show 2 ^ (d+1) = 2 ^ d + 2 ^ d
  rw [pow_succ]; omega

theorem pr_dvd : ∀ d lo k, lo ≤ k → k < lo + Nat.pow 2 d → leaf k ∣ pr d lo
  | 0, lo, k, h1, h2 => by
    have h3 : Nat.pow 2 0 = 1 := rfl
    have : k = lo := by omega
    subst this
    exact dvd_rfl
  | d+1, lo, k, h1, h2 => by
    rw [pow_s] at h2
    show leaf k ∣ pr d lo * pr d (lo + Nat.pow 2 d)
    by_cases h : k < lo + Nat.pow 2 d
    · exact Dvd.dvd.mul_right (pr_dvd d lo k h1 h) _
    · exact Dvd.dvd.mul_left (pr_dvd d (lo + Nat.pow 2 d) k (by omega) (by omega)) _

theorem pr_prime (q : ℕ) (hq : q.Prime) :
    ∀ d lo, q ∣ pr d lo → ∃ k, k < lo + Nat.pow 2 d ∧ q ∣ leaf k
  | 0, lo, h => ⟨lo, by have h3 : Nat.pow 2 0 = 1 := rfl; omega, h⟩
  | d+1, lo, h => by
    have h' : q ∣ pr d lo * pr d (lo + Nat.pow 2 d) := h
    rw [pow_s]
    rcases hq.dvd_mul.mp h' with h1 | h1
    · obtain ⟨k, hk, hd⟩ := pr_prime q hq d lo h1
      exact ⟨k, by omega, hd⟩
    · obtain ⟨k, hk, hd⟩ := pr_prime q hq d _ h1
      exact ⟨k, by omega, hd⟩

theorem prl_dvd : ∀ ds lo k, lo ≤ k → k < lo + tot ds → leaf k ∣ prl ds lo
  | [], lo, k, h1, h2 => by
    have h3 : tot [] = 0 := rfl
    omega
  | d :: ds, lo, k, h1, h2 => by
    have e : tot (d :: ds) = Nat.pow 2 d + tot ds := rfl
    show leaf k ∣ pr d lo * prl ds (lo + Nat.pow 2 d)
    by_cases h : k < lo + Nat.pow 2 d
    · exact Dvd.dvd.mul_right (pr_dvd d lo k h1 h) _
    · exact Dvd.dvd.mul_left (prl_dvd ds (lo + Nat.pow 2 d) k (by omega) (by omega)) _

theorem prl_prime (q : ℕ) (hq : q.Prime) :
    ∀ ds lo, q ∣ prl ds lo → ∃ k, k < lo + tot ds ∧ q ∣ leaf k
  | [], lo, h => by
    have h1 : q ∣ 1 := h
    have := Nat.le_of_dvd one_pos h1
    have := hq.two_le
    omega
  | d :: ds, lo, h => by
    have e : tot (d :: ds) = Nat.pow 2 d + tot ds := rfl
    have h' : q ∣ pr d lo * prl ds (lo + Nat.pow 2 d) := h
    rcases hq.dvd_mul.mp h' with h1 | h1
    · obtain ⟨k, hk, hd⟩ := pr_prime q hq d lo h1
      exact ⟨k, by omega, hd⟩
    · obtain ⟨k, hk, hd⟩ := prl_prime q hq ds _ h1
      exact ⟨k, by omega, hd⟩

/-- For `30 L ≤ n < (30 L)^2`, `n` is prime exactly when it is coprime to `30 * prl ds 0`
(`L = tot ds`): that number is a product of numbers below `30 L` and every prime below `30 L`
divides it. -/
theorem prime_iff (ds : List ℕ) (n : ℕ) (h30 : 30 < n) (hlo : 30 * tot ds ≤ n)
    (hhi : n < (30 * tot ds) * (30 * tot ds)) :
    decide (Nat.gcd ((30 * prl ds 0) % n) n = 1) = true ↔ n.Prime := by
  have hg : Nat.gcd ((30 * prl ds 0) % n) n = Nat.gcd n (30 * prl ds 0) := (Nat.gcd_rec n _).symm
  rw [decide_eq_true_eq, hg]
  constructor
  · intro hc
    by_contra hnp
    obtain ⟨q, hq, hqd, hsq⟩ : ∃ q, q.Prime ∧ q ∣ n ∧ q * q ≤ n := by
      refine ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, ?_⟩
      have := Nat.minFac_sq_le_self (by omega) hnp
      rwa [sq] at this
    have hqlt : q < 30 * tot ds := by
      by_contra hge
      have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      omega
    have hqM : q ∣ 30 * prl ds 0 := by
      by_cases h7 : 7 ≤ q
      · exact Dvd.dvd.mul_left
          ((leaf_dvd q hq h7).trans (prl_dvd ds 0 (q/30) (Nat.zero_le _) (by omega))) _
      · have h7' : q < 7 := by omega
        interval_cases q
        · exact absurd hq (by norm_num)
        · exact absurd hq (by norm_num)
        · exact Dvd.dvd.mul_right (show 2 ∣ 30 by norm_num) _
        · exact Dvd.dvd.mul_right (show 3 ∣ 30 by norm_num) _
        · exact absurd hq (by norm_num)
        · exact Dvd.dvd.mul_right (show 5 ∣ 30 by norm_num) _
        · exact absurd hq (by norm_num)
    have h1 := Nat.dvd_gcd hqd hqM
    rw [hc] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  · intro hp
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · obtain ⟨k, hk, hkd⟩ := prl_prime n hp ds 0 h
      have := le_of_dvd_leaf n k hp hkd
      omega

/-- The Boolean test: `p` and `p * p - 2` are coprime to `M1` and `M2`. -/
def tst (M1 M2 p : ℕ) : Bool :=
  decide (Nat.gcd (M1 % p) p = 1) && decide (Nat.gcd (M2 % (p*p-2)) (p*p-2) = 1)

theorem tst_iff (ds1 ds2 : List ℕ) (p : ℕ) (a1 : 30 < p) (a2 : 30 * tot ds1 ≤ p)
    (a3 : p < (30 * tot ds1) * (30 * tot ds1)) (b1 : 30 < p*p-2) (b2 : 30 * tot ds2 ≤ p*p-2)
    (b3 : p*p-2 < (30 * tot ds2) * (30 * tot ds2)) :
    tst (30 * prl ds1 0) (30 * prl ds2 0) p = true ↔ (p.Prime ∧ (p^2-2).Prime) := by
  unfold tst
  rw [Bool.and_eq_true, prime_iff ds1 p a1 a2 a3, prime_iff ds2 _ b1 b2 b3, sq]

/-- Count of `tst` over `[lo, lo + 2^d)` by binary splitting. -/
def cb (M1 M2 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => bif tst M1 M2 lo then 1 else 0
  | d+1, lo => cb M1 M2 d lo + cb M1 M2 d (lo + Nat.pow 2 d)

/-- Count of `tst` over `[lo, lo + tot ds)`. -/
def cl (M1 M2 : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, lo => cb M1 M2 d lo + cl M1 M2 ds (lo + Nat.pow 2 d)

/-- The count of the statement on an interval. -/
def C (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ (p^2-2).Prime)).card

theorem C_split (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : C a c = C a b + C b c := by
  unfold C
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

theorem C_self (a : ℕ) : C a a = 0 := by
  unfold C
  rw [Finset.Ico_self]; rfl

theorem cb_spec (M1 M2 : ℕ) : ∀ d lo,
    (∀ p, lo ≤ p → p < lo + Nat.pow 2 d → (tst M1 M2 p = true ↔ (p.Prime ∧ (p^2-2).Prime))) →
    cb M1 M2 d lo = C lo (lo + Nat.pow 2 d)
  | 0, lo, H => by
    have h := H lo le_rfl (by have h3 : Nat.pow 2 0 = 1 := rfl; omega)
    show (bif tst M1 M2 lo then 1 else 0) = C lo (lo + 1)
    unfold C
    rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases hP : (lo.Prime ∧ (lo^2-2).Prime)
    · rw [if_pos hP, h.mpr hP]; rfl
    · have hf : tst M1 M2 lo = false := by
        cases hb : tst M1 M2 lo
        · rfl
        · exact absurd (h.mp hb) hP
      rw [if_neg hP, hf]; rfl
  | d+1, lo, H => by
    have e := pow_s d
    show cb M1 M2 d lo + cb M1 M2 d (lo + Nat.pow 2 d) = _
    rw [cb_spec M1 M2 d lo (fun p h1 h2 => H p h1 (by omega)),
      cb_spec M1 M2 d (lo + Nat.pow 2 d) (fun p h1 h2 => H p (by omega) (by omega)),
      C_split lo (lo + Nat.pow 2 d) (lo + Nat.pow 2 (d+1)) (by omega) (by omega)]
    have e2 : lo + Nat.pow 2 d + Nat.pow 2 d = lo + Nat.pow 2 (d+1) := by omega
    rw [e2]

theorem cl_spec (M1 M2 : ℕ) : ∀ ds lo,
    (∀ p, lo ≤ p → p < lo + tot ds → (tst M1 M2 p = true ↔ (p.Prime ∧ (p^2-2).Prime))) →
    cl M1 M2 ds lo = C lo (lo + tot ds)
  | [], lo, _ => by
    show 0 = C lo (lo + 0)
    rw [Nat.add_zero, C_self]
  | d :: ds, lo, H => by
    have e : tot (d :: ds) = Nat.pow 2 d + tot ds := rfl
    show cb M1 M2 d lo + cl M1 M2 ds (lo + Nat.pow 2 d) = _
    rw [cb_spec M1 M2 d lo (fun p h1 h2 => H p h1 (by omega)),
      cl_spec M1 M2 ds (lo + Nat.pow 2 d) (fun p h1 h2 => H p (by omega) (by omega)),
      C_split lo (lo + Nat.pow 2 d) (lo + tot (d :: ds)) (by omega) (by omega)]
    have e2 : lo + Nat.pow 2 d + tot ds = lo + tot (d :: ds) := by omega
    rw [e2]

/-- Moduli for `64 ≤ p < 1024`: primes below 60 and below 1050. -/
def MA1 : ℕ := 30 * prl [1] 0
def MA2 : ℕ := 30 * prl [5, 1, 0] 0
/-- Moduli for `1024 ≤ p < 10^6`: primes below 1020 and below 1000020. -/
def MB1 : ℕ := 30 * prl [5, 1] 0
def MB2 : ℕ := 30 * prl [15, 9, 5, 4, 2, 1] 0

theorem tA (p : ℕ) (h1 : 64 ≤ p) (h2 : p < 1024) :
    tst MA1 MA2 p = true ↔ (p.Prime ∧ (p^2-2).Prime) := by
  have e1 : tot [1] = 2 := rfl
  have e2 : tot [5, 1, 0] = 35 := rfl
  have hl : 64 * 64 ≤ p * p := Nat.mul_le_mul h1 h1
  have hu : p * p ≤ 1023 * 1023 := Nat.mul_le_mul (by omega) (by omega)
  exact tst_iff [1] [5, 1, 0] p (by omega) (by omega) (by rw [e1]; omega) (by omega) (by omega)
    (by rw [e2]; omega)

theorem tB (p : ℕ) (h1 : 1024 ≤ p) (h2 : p < 1000000) :
    tst MB1 MB2 p = true ↔ (p.Prime ∧ (p^2-2).Prime) := by
  have e1 : tot [5, 1] = 34 := rfl
  have e2 : tot [15, 9, 5, 4, 2, 1] = 33334 := rfl
  have hl : 1024 * 1024 ≤ p * p := Nat.mul_le_mul h1 h1
  have hu : p * p ≤ 999999 * 999999 := Nat.mul_le_mul (by omega) (by omega)
  exact tst_iff [5, 1] [15, 9, 5, 4, 2, 1] p (by omega) (by omega) (by rw [e1]; omega) (by omega)
    (by omega) (by rw [e2]; omega)

theorem stepA (ds : List ℕ) (x y s v t : ℕ) (hx : 64 ≤ x) (hy : x + tot ds = y) (hy2 : y ≤ 1024)
    (h0 : C 0 x = s) (hv : cl MA1 MA2 ds x = v) (ht : s + v = t) : C 0 y = t := by
  rw [C_split 0 x y (Nat.zero_le _) (by omega), h0, ← hy,
    ← cl_spec MA1 MA2 ds x (fun p h1 h2 => tA p (by omega) (by omega)), hv, ht]

theorem stepB (ds : List ℕ) (x y s v t : ℕ) (hx : 1024 ≤ x) (hy : x + tot ds = y)
    (hy2 : y ≤ 1000000) (h0 : C 0 x = s) (hv : cl MB1 MB2 ds x = v) (ht : s + v = t) :
    C 0 y = t := by
  rw [C_split 0 x y (Nat.zero_le _) (by omega), h0, ← hy,
    ← cl_spec MB1 MB2 ds x (fun p h1 h2 => tB p (by omega) (by omega)), hv, ht]

theorem C_yes (x s : ℕ) (h0 : C 0 x = s) (hP : x.Prime ∧ (x^2-2).Prime) : C 0 (x+1) = s+1 := by
  rw [C_split 0 x (x+1) (Nat.zero_le _) (Nat.le_succ _), h0]
  unfold C
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_pos hP]; rfl

theorem C_no (x s : ℕ) (h0 : C 0 x = s) (hP : ¬ (x.Prime ∧ (x^2-2).Prime)) : C 0 (x+1) = s := by
  rw [C_split 0 x (x+1) (Nat.zero_le _) (Nat.le_succ _), h0]
  unfold C
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton, if_neg hP]; rfl

theorem a_eq (n : ℕ) : OMA.S_oeis_a140454.a n = C 0 (10 ^ n) := by
  unfold OMA.S_oeis_a140454.a C
  rw [Finset.range_eq_Ico]

theorem s0 : C 0 64 = 11 := by
  have h0 : C 0 0 = 0 := C_self 0
  have h1 : C 0 1 = 0 := C_no 0 0 h0 (by norm_num)
  have h2 : C 0 2 = 0 := C_no 1 0 h1 (by norm_num)
  have h3 : C 0 3 = 1 := C_yes 2 0 h2 (by norm_num)
  have h4 : C 0 4 = 2 := C_yes 3 1 h3 (by norm_num)
  have h5 : C 0 5 = 2 := C_no 4 2 h4 (by norm_num)
  have h6 : C 0 6 = 3 := C_yes 5 2 h5 (by norm_num)
  have h7 : C 0 7 = 3 := C_no 6 3 h6 (by norm_num)
  have h8 : C 0 8 = 4 := C_yes 7 3 h7 (by norm_num)
  have h9 : C 0 9 = 4 := C_no 8 4 h8 (by norm_num)
  have h10 : C 0 10 = 4 := C_no 9 4 h9 (by norm_num)
  have h11 : C 0 11 = 4 := C_no 10 4 h10 (by norm_num)
  have h12 : C 0 12 = 4 := C_no 11 4 h11 (by norm_num)
  have h13 : C 0 13 = 4 := C_no 12 4 h12 (by norm_num)
  have h14 : C 0 14 = 5 := C_yes 13 4 h13 (by norm_num)
  have h15 : C 0 15 = 5 := C_no 14 5 h14 (by norm_num)
  have h16 : C 0 16 = 5 := C_no 15 5 h15 (by norm_num)
  have h17 : C 0 17 = 5 := C_no 16 5 h16 (by norm_num)
  have h18 : C 0 18 = 5 := C_no 17 5 h17 (by norm_num)
  have h19 : C 0 19 = 5 := C_no 18 5 h18 (by norm_num)
  have h20 : C 0 20 = 6 := C_yes 19 5 h19 (by norm_num)
  have h21 : C 0 21 = 6 := C_no 20 6 h20 (by norm_num)
  have h22 : C 0 22 = 6 := C_no 21 6 h21 (by norm_num)
  have h23 : C 0 23 = 6 := C_no 22 6 h22 (by norm_num)
  have h24 : C 0 24 = 6 := C_no 23 6 h23 (by norm_num)
  have h25 : C 0 25 = 6 := C_no 24 6 h24 (by norm_num)
  have h26 : C 0 26 = 6 := C_no 25 6 h25 (by norm_num)
  have h27 : C 0 27 = 6 := C_no 26 6 h26 (by norm_num)
  have h28 : C 0 28 = 6 := C_no 27 6 h27 (by norm_num)
  have h29 : C 0 29 = 6 := C_no 28 6 h28 (by norm_num)
  have h30 : C 0 30 = 7 := C_yes 29 6 h29 (by norm_num)
  have h31 : C 0 31 = 7 := C_no 30 7 h30 (by norm_num)
  have h32 : C 0 32 = 7 := C_no 31 7 h31 (by norm_num)
  have h33 : C 0 33 = 7 := C_no 32 7 h32 (by norm_num)
  have h34 : C 0 34 = 7 := C_no 33 7 h33 (by norm_num)
  have h35 : C 0 35 = 7 := C_no 34 7 h34 (by norm_num)
  have h36 : C 0 36 = 7 := C_no 35 7 h35 (by norm_num)
  have h37 : C 0 37 = 7 := C_no 36 7 h36 (by norm_num)
  have h38 : C 0 38 = 8 := C_yes 37 7 h37 (by norm_num)
  have h39 : C 0 39 = 8 := C_no 38 8 h38 (by norm_num)
  have h40 : C 0 40 = 8 := C_no 39 8 h39 (by norm_num)
  have h41 : C 0 41 = 8 := C_no 40 8 h40 (by norm_num)
  have h42 : C 0 42 = 8 := C_no 41 8 h41 (by norm_num)
  have h43 : C 0 43 = 8 := C_no 42 8 h42 (by norm_num)
  have h44 : C 0 44 = 9 := C_yes 43 8 h43 (by norm_num)
  have h45 : C 0 45 = 9 := C_no 44 9 h44 (by norm_num)
  have h46 : C 0 46 = 9 := C_no 45 9 h45 (by norm_num)
  have h47 : C 0 47 = 9 := C_no 46 9 h46 (by norm_num)
  have h48 : C 0 48 = 10 := C_yes 47 9 h47 (by norm_num)
  have h49 : C 0 49 = 10 := C_no 48 10 h48 (by norm_num)
  have h50 : C 0 50 = 10 := C_no 49 10 h49 (by norm_num)
  have h51 : C 0 51 = 10 := C_no 50 10 h50 (by norm_num)
  have h52 : C 0 52 = 10 := C_no 51 10 h51 (by norm_num)
  have h53 : C 0 53 = 10 := C_no 52 10 h52 (by norm_num)
  have h54 : C 0 54 = 10 := C_no 53 10 h53 (by norm_num)
  have h55 : C 0 55 = 10 := C_no 54 10 h54 (by norm_num)
  have h56 : C 0 56 = 10 := C_no 55 10 h55 (by norm_num)
  have h57 : C 0 57 = 10 := C_no 56 10 h56 (by norm_num)
  have h58 : C 0 58 = 10 := C_no 57 10 h57 (by norm_num)
  have h59 : C 0 59 = 10 := C_no 58 10 h58 (by norm_num)
  have h60 : C 0 60 = 10 := C_no 59 10 h59 (by norm_num)
  have h61 : C 0 61 = 10 := C_no 60 10 h60 (by norm_num)
  have h62 : C 0 62 = 11 := C_yes 61 10 h61 (by norm_num)
  have h63 : C 0 63 = 11 := C_no 62 11 h62 (by norm_num)
  have h64 : C 0 64 = 11 := C_no 63 11 h63 (by norm_num)
  exact h64

set_option maxHeartbeats 0 in
def c1 : PLift (cl MA1 MA2 [9, 8, 7, 6] 64 = 43) := ⟨by decide +kernel⟩

theorem s1 : C 0 1024 = 54 :=
  stepA [9, 8, 7, 6] 64 1024 11 43 54 (by decide) rfl (by decide) s0 c1.down rfl

set_option maxHeartbeats 0 in
def c2 : PLift (cl MB1 MB2 [13, 9, 8, 4] 1024 = 205) := ⟨by decide +kernel⟩

theorem s2 : C 0 10000 = 259 :=
  stepB [13, 9, 8, 4] 1024 10000 54 205 259 (by decide) rfl (by decide) s1 c2.down rfl

theorem r4 : C 0 10000 = 259 := s2

set_option maxHeartbeats 0 in
def c3 : PLift (cl MB1 MB2 [15] 10000 = 572) := ⟨by decide +kernel⟩

theorem s3 : C 0 42768 = 831 :=
  stepB [15] 10000 42768 259 572 831 (by decide) rfl (by decide) s2 c3.down rfl

set_option maxHeartbeats 0 in
def c4 : PLift (cl MB1 MB2 [15] 42768 = 450) := ⟨by decide +kernel⟩

theorem s4 : C 0 75536 = 1281 :=
  stepB [15] 42768 75536 831 450 1281 (by decide) rfl (by decide) s3 c4.down rfl

set_option maxHeartbeats 0 in
def c5 : PLift (cl MB1 MB2 [14, 12, 11, 10, 9, 8, 7, 4] 75536 = 314) := ⟨by decide +kernel⟩

theorem s5 : C 0 100000 = 1595 :=
  stepB [14, 12, 11, 10, 9, 8, 7, 4] 75536 100000 1281 314 1595 (by decide) rfl (by decide) s4 c5.down rfl

theorem r5 : C 0 100000 = 1595 := s5

set_option maxHeartbeats 0 in
def c6 : PLift (cl MB1 MB2 [15] 100000 = 407) := ⟨by decide +kernel⟩

theorem s6 : C 0 132768 = 2002 :=
  stepB [15] 100000 132768 1595 407 2002 (by decide) rfl (by decide) s5 c6.down rfl

set_option maxHeartbeats 0 in
def c7 : PLift (cl MB1 MB2 [15] 132768 = 417) := ⟨by decide +kernel⟩

theorem s7 : C 0 165536 = 2419 :=
  stepB [15] 132768 165536 2002 417 2419 (by decide) rfl (by decide) s6 c7.down rfl

set_option maxHeartbeats 0 in
def c8 : PLift (cl MB1 MB2 [15] 165536 = 359) := ⟨by decide +kernel⟩

theorem s8 : C 0 198304 = 2778 :=
  stepB [15] 165536 198304 2419 359 2778 (by decide) rfl (by decide) s7 c8.down rfl

set_option maxHeartbeats 0 in
def c9 : PLift (cl MB1 MB2 [15] 198304 = 386) := ⟨by decide +kernel⟩

theorem s9 : C 0 231072 = 3164 :=
  stepB [15] 198304 231072 2778 386 3164 (by decide) rfl (by decide) s8 c9.down rfl

set_option maxHeartbeats 0 in
def c10 : PLift (cl MB1 MB2 [15] 231072 = 358) := ⟨by decide +kernel⟩

theorem s10 : C 0 263840 = 3522 :=
  stepB [15] 231072 263840 3164 358 3522 (by decide) rfl (by decide) s9 c10.down rfl

set_option maxHeartbeats 0 in
def c11 : PLift (cl MB1 MB2 [15] 263840 = 332) := ⟨by decide +kernel⟩

theorem s11 : C 0 296608 = 3854 :=
  stepB [15] 263840 296608 3522 332 3854 (by decide) rfl (by decide) s10 c11.down rfl

set_option maxHeartbeats 0 in
def c12 : PLift (cl MB1 MB2 [15] 296608 = 360) := ⟨by decide +kernel⟩

theorem s12 : C 0 329376 = 4214 :=
  stepB [15] 296608 329376 3854 360 4214 (by decide) rfl (by decide) s11 c12.down rfl

set_option maxHeartbeats 0 in
def c13 : PLift (cl MB1 MB2 [15] 329376 = 322) := ⟨by decide +kernel⟩

theorem s13 : C 0 362144 = 4536 :=
  stepB [15] 329376 362144 4214 322 4536 (by decide) rfl (by decide) s12 c13.down rfl

set_option maxHeartbeats 0 in
def c14 : PLift (cl MB1 MB2 [15] 362144 = 336) := ⟨by decide +kernel⟩

theorem s14 : C 0 394912 = 4872 :=
  stepB [15] 362144 394912 4536 336 4872 (by decide) rfl (by decide) s13 c14.down rfl

set_option maxHeartbeats 0 in
def c15 : PLift (cl MB1 MB2 [15] 394912 = 332) := ⟨by decide +kernel⟩

theorem s15 : C 0 427680 = 5204 :=
  stepB [15] 394912 427680 4872 332 5204 (by decide) rfl (by decide) s14 c15.down rfl

set_option maxHeartbeats 0 in
def c16 : PLift (cl MB1 MB2 [15] 427680 = 355) := ⟨by decide +kernel⟩

theorem s16 : C 0 460448 = 5559 :=
  stepB [15] 427680 460448 5204 355 5559 (by decide) rfl (by decide) s15 c16.down rfl

set_option maxHeartbeats 0 in
def c17 : PLift (cl MB1 MB2 [15] 460448 = 345) := ⟨by decide +kernel⟩

theorem s17 : C 0 493216 = 5904 :=
  stepB [15] 460448 493216 5559 345 5904 (by decide) rfl (by decide) s16 c17.down rfl

set_option maxHeartbeats 0 in
def c18 : PLift (cl MB1 MB2 [15] 493216 = 320) := ⟨by decide +kernel⟩

theorem s18 : C 0 525984 = 6224 :=
  stepB [15] 493216 525984 5904 320 6224 (by decide) rfl (by decide) s17 c18.down rfl

set_option maxHeartbeats 0 in
def c19 : PLift (cl MB1 MB2 [15] 525984 = 287) := ⟨by decide +kernel⟩

theorem s19 : C 0 558752 = 6511 :=
  stepB [15] 525984 558752 6224 287 6511 (by decide) rfl (by decide) s18 c19.down rfl

set_option maxHeartbeats 0 in
def c20 : PLift (cl MB1 MB2 [15] 558752 = 317) := ⟨by decide +kernel⟩

theorem s20 : C 0 591520 = 6828 :=
  stepB [15] 558752 591520 6511 317 6828 (by decide) rfl (by decide) s19 c20.down rfl

set_option maxHeartbeats 0 in
def c21 : PLift (cl MB1 MB2 [15] 591520 = 306) := ⟨by decide +kernel⟩

theorem s21 : C 0 624288 = 7134 :=
  stepB [15] 591520 624288 6828 306 7134 (by decide) rfl (by decide) s20 c21.down rfl

set_option maxHeartbeats 0 in
def c22 : PLift (cl MB1 MB2 [15] 624288 = 299) := ⟨by decide +kernel⟩

theorem s22 : C 0 657056 = 7433 :=
  stepB [15] 624288 657056 7134 299 7433 (by decide) rfl (by decide) s21 c22.down rfl

set_option maxHeartbeats 0 in
def c23 : PLift (cl MB1 MB2 [15] 657056 = 294) := ⟨by decide +kernel⟩

theorem s23 : C 0 689824 = 7727 :=
  stepB [15] 657056 689824 7433 294 7727 (by decide) rfl (by decide) s22 c23.down rfl

set_option maxHeartbeats 0 in
def c24 : PLift (cl MB1 MB2 [15] 689824 = 322) := ⟨by decide +kernel⟩

theorem s24 : C 0 722592 = 8049 :=
  stepB [15] 689824 722592 7727 322 8049 (by decide) rfl (by decide) s23 c24.down rfl

set_option maxHeartbeats 0 in
def c25 : PLift (cl MB1 MB2 [15] 722592 = 303) := ⟨by decide +kernel⟩

theorem s25 : C 0 755360 = 8352 :=
  stepB [15] 722592 755360 8049 303 8352 (by decide) rfl (by decide) s24 c25.down rfl

set_option maxHeartbeats 0 in
def c26 : PLift (cl MB1 MB2 [15] 755360 = 284) := ⟨by decide +kernel⟩

theorem s26 : C 0 788128 = 8636 :=
  stepB [15] 755360 788128 8352 284 8636 (by decide) rfl (by decide) s25 c26.down rfl

set_option maxHeartbeats 0 in
def c27 : PLift (cl MB1 MB2 [15] 788128 = 318) := ⟨by decide +kernel⟩

theorem s27 : C 0 820896 = 8954 :=
  stepB [15] 788128 820896 8636 318 8954 (by decide) rfl (by decide) s26 c27.down rfl

set_option maxHeartbeats 0 in
def c28 : PLift (cl MB1 MB2 [15] 820896 = 307) := ⟨by decide +kernel⟩

theorem s28 : C 0 853664 = 9261 :=
  stepB [15] 820896 853664 8954 307 9261 (by decide) rfl (by decide) s27 c28.down rfl

set_option maxHeartbeats 0 in
def c29 : PLift (cl MB1 MB2 [15] 853664 = 309) := ⟨by decide +kernel⟩

theorem s29 : C 0 886432 = 9570 :=
  stepB [15] 853664 886432 9261 309 9570 (by decide) rfl (by decide) s28 c29.down rfl

set_option maxHeartbeats 0 in
def c30 : PLift (cl MB1 MB2 [15] 886432 = 274) := ⟨by decide +kernel⟩

theorem s30 : C 0 919200 = 9844 :=
  stepB [15] 886432 919200 9570 274 9844 (by decide) rfl (by decide) s29 c30.down rfl

set_option maxHeartbeats 0 in
def c31 : PLift (cl MB1 MB2 [15] 919200 = 293) := ⟨by decide +kernel⟩

theorem s31 : C 0 951968 = 10137 :=
  stepB [15] 919200 951968 9844 293 10137 (by decide) rfl (by decide) s30 c31.down rfl

set_option maxHeartbeats 0 in
def c32 : PLift (cl MB1 MB2 [15] 951968 = 288) := ⟨by decide +kernel⟩

theorem s32 : C 0 984736 = 10425 :=
  stepB [15] 951968 984736 10137 288 10425 (by decide) rfl (by decide) s31 c32.down rfl

set_option maxHeartbeats 0 in
def c33 : PLift (cl MB1 MB2 [13, 12, 11, 9, 8, 7, 5] 984736 = 123) := ⟨by decide +kernel⟩

theorem s33 : C 0 1000000 = 10548 :=
  stepB [13, 12, 11, 9, 8, 7, 5] 984736 1000000 10425 123 10548 (by decide) rfl (by decide) s32 c33.down rfl

theorem r6 : C 0 1000000 = 10548 := s33

end OMA.P_oeis_a140454_R1_H2

theorem OMA.solution : OMA.R_oeis_a140454_R1.H2 := by
  open OMA.P_oeis_a140454_R1_H2 in
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq]; exact r4
  · rw [a_eq]; exact r5
  · rw [a_eq]; exact r6
