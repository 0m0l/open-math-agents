import OMAReductions.R_oeis_a092938_R2
import Mathlib

-- Step oeis-a092938.R2.H3: every prime q with 3 < q <= 10^6 has a prime p < q with 2q - p prime.

/-!
A verified search. `noDivL n PL` is trial division of n by the primes below 1423: it holds for every
prime n (`noDivL_of_prime`), and for 2 <= n < 1423^2 it implies that n is prime (`prime_of_noDivL`;
`cov_all` checks that every m with 2 <= m < 1423 has a divisor in the list, so the least prime factor
of n is in the list). `ok q` says that q fails the trial division (so q is not prime) or that some p in
the list `SP` of 76 small primes (the largest is 601) has p < q and 2q - p passing the trial division.
From 1423 on the trial division is replaced by one gcd with `PP`, the product of the list (`isPg`,
`prime_of_isPg`, `isPg_of_prime`), and `okF` is `ok` with that test. The kernel evaluates `ok q` for
4 <= q < 1423 and `okF q` for 1423 <= q <= 10^6 in 51 blocks (`decide +kernel`).
-/

namespace A092938Fin


/-- primes below 1423 -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409]

/-- small primes p used as witnesses -/
def SP : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 331, 337, 347, 349, 367, 373, 379, 389, 397, 409, 523, 601]

def bad1 (n d : ℕ) : Bool := Nat.ble n d || !(Nat.beq (Nat.mod n d) 0)

/-- no d in the list with d < n divides n -/
def noDivL (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: t => bad1 n d && noDivL n t

/-- q fails the trial division, or some p in SP below q has 2q - p passing it -/
def ok (q : ℕ) : Bool :=
  !(noDivL q PL) || SP.any (fun p => Nat.ble (p + 1) q && noDivL (2 * q - p) PL)

def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ok (a + n) && allOk a n

/-- the product of the primes below 1423 -/
def PP : ℕ := 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330

def prodL : List ℕ → ℕ
  | [] => 1
  | d :: t => Nat.mul d (prodL t)

/-- for 1423 <= n < 1423^2: n is prime exactly when it is coprime to PP -/
def isPg (n : ℕ) : Bool := Nat.beq (Nat.gcd n PP) 1

def okF (q : ℕ) : Bool := !(isPg q) || SP.any (fun p => isPg (2 * q - p))

def allOkF (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okF (a + n) && allOkF a n


theorem bad1_iff (n d : ℕ) : bad1 n d = true ↔ (n ≤ d ∨ n % d ≠ 0) := by
  unfold bad1
  by_cases h1 : n ≤ d
  · rw [Nat.ble_eq_true_of_le h1]
    simp [h1]
  · have e1 : Nat.ble n d = false := by
      rw [← Bool.not_eq_true]
      intro h
      exact h1 (Nat.le_of_ble_eq_true h)
    rw [e1]
    by_cases h2 : n % d = 0
    · have e2 : Nat.beq (Nat.mod n d) 0 = true := by
        rw [Nat.beq_eq]
        exact h2
      rw [e2]
      simp [h1, h2]
    · have e2 : Nat.beq (Nat.mod n d) 0 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]
        exact h2
      rw [e2]
      simp [h2]

theorem noDivL_mem {n : ℕ} (L : List ℕ) (h : noDivL n L = true) (d : ℕ) (hd : d ∈ L) :
    n ≤ d ∨ n % d ≠ 0 := by
  induction L with
  | nil => simp at hd
  | cons e t ih =>
    rw [noDivL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with h1 | h1
    · rw [h1]
      exact (bad1_iff n e).mp h.1
    · exact ih h.2 h1

theorem noDivL_of_prime {q : ℕ} (hq : q.Prime) (L : List ℕ) (hL : ∀ d ∈ L, 2 ≤ d) :
    noDivL q L = true := by
  induction L with
  | nil => rfl
  | cons e t ih =>
    rw [noDivL, Bool.and_eq_true]
    refine ⟨(bad1_iff q e).mpr ?_, ih (fun d hd => hL d (List.mem_cons.mpr (Or.inr hd)))⟩
    by_contra hc
    rw [not_or, not_le, not_not] at hc
    have h2 := hL e (List.mem_cons.mpr (Or.inl rfl))
    have h3 := hq.eq_one_or_self_of_dvd e (Nat.dvd_of_mod_eq_zero hc.2)
    omega

theorem PL_chk : PL.all (fun d => Nat.ble 2 d && Nat.ble d 1422 && Nat.beq (Nat.mod PP d) 0) = true := by decide +kernel

theorem PL_ge2 : ∀ d ∈ PL, 2 ≤ d := by
  intro d hd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact Nat.le_of_ble_eq_true h.1.1

theorem PL_lt : ∀ d ∈ PL, d < 1423 := by
  intro d hd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have := Nat.le_of_ble_eq_true h.1.2
  omega

theorem PL_dvd : ∀ d ∈ PL, d ∣ PP := by
  intro d hd
  have h := List.all_eq_true.mp PL_chk d hd
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  exact Nat.dvd_of_mod_eq_zero h.2

theorem PP_eq : prodL PL = PP := by decide +kernel

theorem dvd_prodL {q : ℕ} (hq : q.Prime) (L : List ℕ) (h : q ∣ prodL L) : ∃ a ∈ L, q ∣ a := by
  induction L with
  | nil =>
    have h1 : q ∣ 1 := h
    have := hq.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega
  | cons e t ih =>
    have h1 : q ∣ e * prodL t := h
    rcases (Nat.Prime.dvd_mul hq).mp h1 with h2 | h2
    · exact ⟨e, List.mem_cons.mpr (Or.inl rfl), h2⟩
    · obtain ⟨a, ha, hqa⟩ := ih h2
      exact ⟨a, List.mem_cons.mpr (Or.inr ha), hqa⟩

theorem cov_all : (List.range 1423).all (fun m => Nat.ble m 1 || PL.any (fun d => Nat.beq (Nat.mod m d) 0)) = true := by
  decide +kernel

theorem cov (m : ℕ) (h1 : m < 1423) (h2 : 2 ≤ m) : ∃ d ∈ PL, m % d = 0 := by
  have h := List.all_eq_true.mp cov_all m (List.mem_range.mpr h1)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := Nat.le_of_ble_eq_true h
    omega
  · obtain ⟨d, hd, he⟩ := List.any_eq_true.mp h
    rw [Nat.beq_eq] at he
    exact ⟨d, hd, he⟩

theorem prime_of_noDivL {n : ℕ} (h2 : 2 ≤ n) (hn : n < 2024929) (h : noDivL n PL = true) :
    n.Prime := by
  by_contra hnp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [pow_two] at hsq
  have hm2 := hm.two_le
  have hlt : n.minFac < 1423 := by
    by_contra hc
    have h5 : 1423 ≤ n.minFac := by omega
    have h6 : 1423 * 1423 ≤ n.minFac * n.minFac := Nat.mul_le_mul h5 h5
    omega
  have hmn : n.minFac < n := by
    have h7 : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hm2
    omega
  obtain ⟨d, hdPL, hdm⟩ := cov n.minFac hlt hm2
  have hd2 := PL_ge2 d hdPL
  have hdeq : d = n.minFac := by
    rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h8 | h8 <;> omega
  rcases noDivL_mem PL h d hdPL with h3 | h3
  · omega
  · apply h3
    rw [hdeq]
    exact Nat.mod_eq_zero_of_dvd hdvd

theorem isPg_of_prime {q : ℕ} (hq : q.Prime) (h1 : 1423 ≤ q) : isPg q = true := by
  unfold isPg
  rw [Nat.beq_eq]
  have hc : Nat.Coprime q PP := by
    rw [Nat.Prime.coprime_iff_not_dvd hq, ← PP_eq]
    intro hd
    obtain ⟨a, ha, hqa⟩ := dvd_prodL hq PL hd
    have h2 := PL_ge2 a ha
    have h3 := PL_lt a ha
    have h4 := Nat.le_of_dvd (by omega) hqa
    omega
  exact hc

theorem prime_of_isPg {n : ℕ} (h1 : 1423 ≤ n) (hn : n < 2024929) (h : isPg n = true) :
    n.Prime := by
  unfold isPg at h
  rw [Nat.beq_eq] at h
  by_contra hnp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  rw [pow_two] at hsq
  have hm2 := hm.two_le
  have hlt : n.minFac < 1423 := by
    by_contra hc
    have h5 : 1423 ≤ n.minFac := by omega
    have h6 : 1423 * 1423 ≤ n.minFac * n.minFac := Nat.mul_le_mul h5 h5
    omega
  obtain ⟨d, hdPL, hdm⟩ := cov n.minFac hlt hm2
  have hd2 := PL_ge2 d hdPL
  have hdeq : d = n.minFac := by
    rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h8 | h8 <;> omega
  have h9 : n.minFac ∣ Nat.gcd n PP := Nat.dvd_gcd hdvd (hdeq ▸ PL_dvd d hdPL)
  rw [h] at h9
  have := Nat.le_of_dvd (by omega) h9
  omega

theorem SP_chk : SP.all (fun p => Nat.ble 2 p && Nat.ble p 1000 && noDivL p PL) = true := by
  decide +kernel

theorem SP_prime (p : ℕ) (hp : p ∈ SP) : p.Prime := by
  have h := List.all_eq_true.mp SP_chk p hp
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1.1
  have h2 := Nat.le_of_ble_eq_true h.1.2
  exact prime_of_noDivL h1 (by omega) h.2

theorem ok_spec {q : ℕ} (h : ok q = true) (hq : q.Prime) (hle : q ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  unfold ok at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [noDivL_of_prime hq PL PL_ge2] at h
    exact absurd h (by decide)
  · obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp h
    rw [Bool.and_eq_true] at hpq
    have hlt : p + 1 ≤ q := Nat.le_of_ble_eq_true hpq.1
    exact ⟨p, SP_prime p hp, hlt, prime_of_noDivL (by omega) (by omega) hpq.2⟩

theorem okF_spec {q : ℕ} (h : okF q = true) (hq : q.Prime) (h1 : 1423 ≤ q) (hle : q ≤ 1000000) :
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime := by
  unfold okF at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [isPg_of_prime hq h1] at h
    exact absurd h (by decide)
  · obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp h
    have hs := List.all_eq_true.mp SP_chk p hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    have h2 := Nat.le_of_ble_eq_true hs.1.2
    exact ⟨p, SP_prime p hp, by omega, prime_of_isPg (by omega) (by omega) hpq⟩

theorem allOkF_spec (a n : ℕ) (h : allOkF a n = true) (q : ℕ) (h1 : a ≤ q) (h2 : q < a + n) :
    okF q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allOkF, Bool.and_eq_true] at h
    by_cases hq : q = a + n
    · rw [hq]
      exact h.1
    · exact ih h.2 (by omega)

/-- the claim of the step for one q -/
def Good (q : ℕ) : Prop :=
  q.Prime → q ≤ 1000000 → ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime

theorem extendF (a L : ℕ) (ha : 1423 ≤ a) (h : allOkF a L = true)
    (prev : ∀ q : ℕ, 4 ≤ q → q < a → Good q) : ∀ q : ℕ, 4 ≤ q → q < a + L → Good q := by
  intro q h4 hq
  by_cases hqa : q < a
  · exact prev q h4 hqa
  · exact fun hp hle => okF_spec (allOkF_spec a L h q (by omega) hq) hp (by omega) hle

theorem allOk_spec (a n : ℕ) (h : allOk a n = true) (q : ℕ) (h1 : a ≤ q) (h2 : q < a + n) :
    ok q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allOk, Bool.and_eq_true] at h
    by_cases hq : q = a + n
    · rw [hq]
      exact h.1
    · exact ih h.2 (by omega)

theorem extend (a L : ℕ) (h : allOk a L = true) (prev : ∀ q : ℕ, 4 ≤ q → q < a → Good q) :
    ∀ q : ℕ, 4 ≤ q → q < a + L → Good q := by
  intro q h4 hq
  by_cases hqa : q < a
  · exact prev q h4 hqa
  · exact fun hp hle => ok_spec (allOk_spec a L h q (by omega) hq) hp hle

theorem all0 : ∀ q : ℕ, 4 ≤ q → q < 4 → Good q := by
  intro q h1 h2
  omega


theorem c0 : allOk 4 1419 = true := by decide +kernel
theorem all1 : ∀ q : ℕ, 4 ≤ q → q < 1423 → Good q := extend 4 1419 c0 all0

theorem c1 : allOkF 1423 20000 = true := by decide +kernel
theorem all2 : ∀ q : ℕ, 4 ≤ q → q < 21423 → Good q := extendF 1423 20000 (by omega) c1 all1

theorem c2 : allOkF 21423 20000 = true := by decide +kernel
theorem all3 : ∀ q : ℕ, 4 ≤ q → q < 41423 → Good q := extendF 21423 20000 (by omega) c2 all2

theorem c3 : allOkF 41423 20000 = true := by decide +kernel
theorem all4 : ∀ q : ℕ, 4 ≤ q → q < 61423 → Good q := extendF 41423 20000 (by omega) c3 all3

theorem c4 : allOkF 61423 20000 = true := by decide +kernel
theorem all5 : ∀ q : ℕ, 4 ≤ q → q < 81423 → Good q := extendF 61423 20000 (by omega) c4 all4

theorem c5 : allOkF 81423 20000 = true := by decide +kernel
theorem all6 : ∀ q : ℕ, 4 ≤ q → q < 101423 → Good q := extendF 81423 20000 (by omega) c5 all5

theorem c6 : allOkF 101423 20000 = true := by decide +kernel
theorem all7 : ∀ q : ℕ, 4 ≤ q → q < 121423 → Good q := extendF 101423 20000 (by omega) c6 all6

theorem c7 : allOkF 121423 20000 = true := by decide +kernel
theorem all8 : ∀ q : ℕ, 4 ≤ q → q < 141423 → Good q := extendF 121423 20000 (by omega) c7 all7

theorem c8 : allOkF 141423 20000 = true := by decide +kernel
theorem all9 : ∀ q : ℕ, 4 ≤ q → q < 161423 → Good q := extendF 141423 20000 (by omega) c8 all8

theorem c9 : allOkF 161423 20000 = true := by decide +kernel
theorem all10 : ∀ q : ℕ, 4 ≤ q → q < 181423 → Good q := extendF 161423 20000 (by omega) c9 all9

theorem c10 : allOkF 181423 20000 = true := by decide +kernel
theorem all11 : ∀ q : ℕ, 4 ≤ q → q < 201423 → Good q := extendF 181423 20000 (by omega) c10 all10

theorem c11 : allOkF 201423 20000 = true := by decide +kernel
theorem all12 : ∀ q : ℕ, 4 ≤ q → q < 221423 → Good q := extendF 201423 20000 (by omega) c11 all11

theorem c12 : allOkF 221423 20000 = true := by decide +kernel
theorem all13 : ∀ q : ℕ, 4 ≤ q → q < 241423 → Good q := extendF 221423 20000 (by omega) c12 all12

theorem c13 : allOkF 241423 20000 = true := by decide +kernel
theorem all14 : ∀ q : ℕ, 4 ≤ q → q < 261423 → Good q := extendF 241423 20000 (by omega) c13 all13

theorem c14 : allOkF 261423 20000 = true := by decide +kernel
theorem all15 : ∀ q : ℕ, 4 ≤ q → q < 281423 → Good q := extendF 261423 20000 (by omega) c14 all14

theorem c15 : allOkF 281423 20000 = true := by decide +kernel
theorem all16 : ∀ q : ℕ, 4 ≤ q → q < 301423 → Good q := extendF 281423 20000 (by omega) c15 all15

theorem c16 : allOkF 301423 20000 = true := by decide +kernel
theorem all17 : ∀ q : ℕ, 4 ≤ q → q < 321423 → Good q := extendF 301423 20000 (by omega) c16 all16

theorem c17 : allOkF 321423 20000 = true := by decide +kernel
theorem all18 : ∀ q : ℕ, 4 ≤ q → q < 341423 → Good q := extendF 321423 20000 (by omega) c17 all17

theorem c18 : allOkF 341423 20000 = true := by decide +kernel
theorem all19 : ∀ q : ℕ, 4 ≤ q → q < 361423 → Good q := extendF 341423 20000 (by omega) c18 all18

theorem c19 : allOkF 361423 20000 = true := by decide +kernel
theorem all20 : ∀ q : ℕ, 4 ≤ q → q < 381423 → Good q := extendF 361423 20000 (by omega) c19 all19

theorem c20 : allOkF 381423 20000 = true := by decide +kernel
theorem all21 : ∀ q : ℕ, 4 ≤ q → q < 401423 → Good q := extendF 381423 20000 (by omega) c20 all20

theorem c21 : allOkF 401423 20000 = true := by decide +kernel
theorem all22 : ∀ q : ℕ, 4 ≤ q → q < 421423 → Good q := extendF 401423 20000 (by omega) c21 all21

theorem c22 : allOkF 421423 20000 = true := by decide +kernel
theorem all23 : ∀ q : ℕ, 4 ≤ q → q < 441423 → Good q := extendF 421423 20000 (by omega) c22 all22

theorem c23 : allOkF 441423 20000 = true := by decide +kernel
theorem all24 : ∀ q : ℕ, 4 ≤ q → q < 461423 → Good q := extendF 441423 20000 (by omega) c23 all23

theorem c24 : allOkF 461423 20000 = true := by decide +kernel
theorem all25 : ∀ q : ℕ, 4 ≤ q → q < 481423 → Good q := extendF 461423 20000 (by omega) c24 all24

theorem c25 : allOkF 481423 20000 = true := by decide +kernel
theorem all26 : ∀ q : ℕ, 4 ≤ q → q < 501423 → Good q := extendF 481423 20000 (by omega) c25 all25

theorem c26 : allOkF 501423 20000 = true := by decide +kernel
theorem all27 : ∀ q : ℕ, 4 ≤ q → q < 521423 → Good q := extendF 501423 20000 (by omega) c26 all26

theorem c27 : allOkF 521423 20000 = true := by decide +kernel
theorem all28 : ∀ q : ℕ, 4 ≤ q → q < 541423 → Good q := extendF 521423 20000 (by omega) c27 all27

theorem c28 : allOkF 541423 20000 = true := by decide +kernel
theorem all29 : ∀ q : ℕ, 4 ≤ q → q < 561423 → Good q := extendF 541423 20000 (by omega) c28 all28

theorem c29 : allOkF 561423 20000 = true := by decide +kernel
theorem all30 : ∀ q : ℕ, 4 ≤ q → q < 581423 → Good q := extendF 561423 20000 (by omega) c29 all29

theorem c30 : allOkF 581423 20000 = true := by decide +kernel
theorem all31 : ∀ q : ℕ, 4 ≤ q → q < 601423 → Good q := extendF 581423 20000 (by omega) c30 all30

theorem c31 : allOkF 601423 20000 = true := by decide +kernel
theorem all32 : ∀ q : ℕ, 4 ≤ q → q < 621423 → Good q := extendF 601423 20000 (by omega) c31 all31

theorem c32 : allOkF 621423 20000 = true := by decide +kernel
theorem all33 : ∀ q : ℕ, 4 ≤ q → q < 641423 → Good q := extendF 621423 20000 (by omega) c32 all32

theorem c33 : allOkF 641423 20000 = true := by decide +kernel
theorem all34 : ∀ q : ℕ, 4 ≤ q → q < 661423 → Good q := extendF 641423 20000 (by omega) c33 all33

theorem c34 : allOkF 661423 20000 = true := by decide +kernel
theorem all35 : ∀ q : ℕ, 4 ≤ q → q < 681423 → Good q := extendF 661423 20000 (by omega) c34 all34

theorem c35 : allOkF 681423 20000 = true := by decide +kernel
theorem all36 : ∀ q : ℕ, 4 ≤ q → q < 701423 → Good q := extendF 681423 20000 (by omega) c35 all35

theorem c36 : allOkF 701423 20000 = true := by decide +kernel
theorem all37 : ∀ q : ℕ, 4 ≤ q → q < 721423 → Good q := extendF 701423 20000 (by omega) c36 all36

theorem c37 : allOkF 721423 20000 = true := by decide +kernel
theorem all38 : ∀ q : ℕ, 4 ≤ q → q < 741423 → Good q := extendF 721423 20000 (by omega) c37 all37

theorem c38 : allOkF 741423 20000 = true := by decide +kernel
theorem all39 : ∀ q : ℕ, 4 ≤ q → q < 761423 → Good q := extendF 741423 20000 (by omega) c38 all38

theorem c39 : allOkF 761423 20000 = true := by decide +kernel
theorem all40 : ∀ q : ℕ, 4 ≤ q → q < 781423 → Good q := extendF 761423 20000 (by omega) c39 all39

theorem c40 : allOkF 781423 20000 = true := by decide +kernel
theorem all41 : ∀ q : ℕ, 4 ≤ q → q < 801423 → Good q := extendF 781423 20000 (by omega) c40 all40

theorem c41 : allOkF 801423 20000 = true := by decide +kernel
theorem all42 : ∀ q : ℕ, 4 ≤ q → q < 821423 → Good q := extendF 801423 20000 (by omega) c41 all41

theorem c42 : allOkF 821423 20000 = true := by decide +kernel
theorem all43 : ∀ q : ℕ, 4 ≤ q → q < 841423 → Good q := extendF 821423 20000 (by omega) c42 all42

theorem c43 : allOkF 841423 20000 = true := by decide +kernel
theorem all44 : ∀ q : ℕ, 4 ≤ q → q < 861423 → Good q := extendF 841423 20000 (by omega) c43 all43

theorem c44 : allOkF 861423 20000 = true := by decide +kernel
theorem all45 : ∀ q : ℕ, 4 ≤ q → q < 881423 → Good q := extendF 861423 20000 (by omega) c44 all44

theorem c45 : allOkF 881423 20000 = true := by decide +kernel
theorem all46 : ∀ q : ℕ, 4 ≤ q → q < 901423 → Good q := extendF 881423 20000 (by omega) c45 all45

theorem c46 : allOkF 901423 20000 = true := by decide +kernel
theorem all47 : ∀ q : ℕ, 4 ≤ q → q < 921423 → Good q := extendF 901423 20000 (by omega) c46 all46

theorem c47 : allOkF 921423 20000 = true := by decide +kernel
theorem all48 : ∀ q : ℕ, 4 ≤ q → q < 941423 → Good q := extendF 921423 20000 (by omega) c47 all47

theorem c48 : allOkF 941423 20000 = true := by decide +kernel
theorem all49 : ∀ q : ℕ, 4 ≤ q → q < 961423 → Good q := extendF 941423 20000 (by omega) c48 all48

theorem c49 : allOkF 961423 20000 = true := by decide +kernel
theorem all50 : ∀ q : ℕ, 4 ≤ q → q < 981423 → Good q := extendF 961423 20000 (by omega) c49 all49

theorem c50 : allOkF 981423 18578 = true := by decide +kernel
theorem all51 : ∀ q : ℕ, 4 ≤ q → q < 1000001 → Good q := extendF 981423 18578 (by omega) c50 all50

theorem main : ∀ q : ℕ, q.Prime → 3 < q → q ≤ 1000000 →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (2 * q - p).Prime :=
  fun q hq h3 hle => all51 q (by omega) (by omega) hq hle

end A092938Fin

theorem OMA.solution : OMA.R_oeis_a092938_R2.H3 := A092938Fin.main
