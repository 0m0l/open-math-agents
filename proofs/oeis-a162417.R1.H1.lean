import OMAReductions.R_oeis_a162417_R1
import Mathlib

-- Proof of oeis-a162417.R1.H1: for 2 ≤ n ≤ 100 the gap from the largest prime below n^2 to
-- the next prime is less than 2n.
-- Credit: @bigdegenenergy
-- Method: a table gives, for each n, the largest prime P below n^2 and the next prime Q.
-- A Boolean checker that the kernel evaluates confirms: P and Q are prime, P < n^2, P < Q,
-- Q - P < 2n, and no number strictly between P and n^2 is prime. Primality below 105^2 is
-- decided by trial division by all m < 105.

namespace OMA.P_oeis_a162417_R1_H1

/-- `nd p c`: no `m` with `2 ≤ m ≤ c` and `m < p` divides `p`. -/
private def nd (p : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => (decide (m + 1 < 2) || decide (p ≤ m + 1) || !(decide (p % (m + 1) = 0))) && nd p m

private theorem nd_sound (p : ℕ) : ∀ c : ℕ, nd p c = true →
    ∀ m, m ≤ c → 2 ≤ m → m < p → p % m ≠ 0
  | 0, _, m, hm, h2, _ => absurd h2 (by omega)
  | c + 1, h, m, hm, h2, hp => by
    have h' : ((decide (c + 1 < 2) || decide (p ≤ c + 1) || !(decide (p % (c + 1) = 0))) &&
        nd p c) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge m (c + 1) with hlt | hge
    · exact nd_sound p c h'.2 m (by omega) h2 hp
    · have hmc : m = c + 1 := by omega
      subst hmc
      have h1 := h'.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at h1
      rcases h1 with (h1 | h1) | h1
      · omega
      · omega
      · exact h1

private theorem nd_complete (p : ℕ) (hp : ∀ m, 2 ≤ m → m < p → p % m ≠ 0) :
    ∀ c : ℕ, nd p c = true
  | 0 => rfl
  | c + 1 => by
    have h' : nd p (c + 1) = ((decide (c + 1 < 2) || decide (p ≤ c + 1) ||
        !(decide (p % (c + 1) = 0))) && nd p c) := rfl
    rw [h', nd_complete p hp c, Bool.and_true]
    by_cases h2 : c + 1 < 2
    · simp [h2]
    · by_cases h3 : p ≤ c + 1
      · simp [h3]
      · have h4 := hp (c + 1) (by omega) (by omega)
        simp [h4]

/-- Trial division by all `m ≤ 104`. This decides primality for `p < 105 ^ 2`. -/
private def isP (p : ℕ) : Bool := decide (2 ≤ p) && nd p 104

private theorem isP_prime {p : ℕ} (hp : p < 11025) (h : isP p = true) : Nat.Prime p := by
  unfold isP at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.2 ⟨h.1, fun m h2 hm hd => ?_⟩
  have hs : Nat.sqrt p < 105 := Nat.sqrt_lt'.2 (by omega)
  have hs2 : Nat.sqrt p < p := Nat.sqrt_lt_self (by omega)
  exact nd_sound p 104 h.2 m (by omega) h2 (by omega) (Nat.mod_eq_zero_of_dvd hd)

private theorem prime_isP {p : ℕ} (h : Nat.Prime p) : isP p = true := by
  unfold isP
  have h' := Nat.prime_def_lt'.1 h
  rw [nd_complete p (fun m h2 hlt hmod => h'.2 m h2 hlt (Nat.dvd_of_mod_eq_zero hmod)) 104,
    Bool.and_true, decide_eq_true_eq]
  exact h'.1

/-- `PT[n]` is the largest prime below `n ^ 2`. -/
private def PT : List ℕ :=
  [
    0, 0, 3, 7, 13, 23, 31, 47, 61, 79, 97, 113, 139, 167, 193, 223, 251, 283, 317, 359, 397,
    439, 479, 523, 571, 619, 673, 727, 773, 839, 887, 953, 1021, 1087, 1153, 1223, 1291, 1367,
    1439, 1511, 1597, 1669, 1759, 1847, 1933, 2017, 2113, 2207, 2297, 2399, 2477, 2593, 2699,
    2803, 2909, 3023, 3121, 3229, 3361, 3469, 3593, 3719, 3833, 3967, 4093, 4219, 4349, 4483,
    4621, 4759, 4889, 5039, 5179, 5323, 5471, 5623, 5749, 5927, 6079, 6229, 6397, 6553, 6719,
    6883, 7043, 7219, 7393, 7561, 7741, 7919, 8093, 8273, 8461, 8647, 8831, 9013, 9209, 9403,
    9601, 9791, 9973]

/-- `QT[n]` is the least prime above `PT[n]`. -/
private def QT : List ℕ :=
  [
    0, 0, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257, 293, 331, 367, 401,
    443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031, 1091, 1163, 1229, 1297, 1373,
    1447, 1523, 1601, 1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309, 2411, 2503, 2609, 2707,
    2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607, 3727, 3847, 3989, 4099, 4229, 4357, 4493,
    4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421, 6563, 6733,
    6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221, 9413,
    9613, 9803, 10007]

private def chk (n : ℕ) : Bool :=
  decide (isP (PT.getD n 0) = true ∧ PT.getD n 0 < n ^ 2 ∧ isP (QT.getD n 0) = true ∧
    QT.getD n 0 < 11025 ∧ PT.getD n 0 < QT.getD n 0 ∧ QT.getD n 0 - PT.getD n 0 < 2 * n ∧
    ∀ i < n ^ 2 - PT.getD n 0 - 1, isP (PT.getD n 0 + 1 + i) = false)

private theorem chk_all : ∀ n < 101, 2 ≤ n → chk n = true := by decide +kernel

end OMA.P_oeis_a162417_R1_H1

open OMA.P_oeis_a162417_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a162417_R1.H1 := by
  intro n p q hn2 hn100 hp hq
  have hc := chk_all n (by omega) hn2
  unfold chk at hc
  rw [decide_eq_true_eq] at hc
  obtain ⟨hP, hPlt, hQ, hQlt, hPQ, hgap, hnone⟩ := hc
  have hsq : n ^ 2 ≤ 10000 := by
    have := Nat.pow_le_pow_left hn100 2
    norm_num at this
    exact this
  have hPp : Nat.Prime (PT.getD n 0) := isP_prime (by omega) hP
  have hQp : Nat.Prime (QT.getD n 0) := isP_prime hQlt hQ
  have h1 : PT.getD n 0 ≤ p :=
    hp.2 (show PT.getD n 0 ∈ {r : ℕ | r.Prime ∧ r < n ^ 2} from ⟨hPp, hPlt⟩)
  have hpm : p.Prime ∧ p < n ^ 2 := hp.1
  have h2 : p ≤ PT.getD n 0 := by
    by_contra hcon
    have hlt : PT.getD n 0 < p := not_le.1 hcon
    have h3 := hnone (p - PT.getD n 0 - 1) (by omega)
    rw [show PT.getD n 0 + 1 + (p - PT.getD n 0 - 1) = p by omega, prime_isP hpm.1] at h3
    exact Bool.noConfusion h3
  have h3 : q ≤ QT.getD n 0 :=
    hq.2 (show QT.getD n 0 ∈ {r : ℕ | r.Prime ∧ p < r} from ⟨hQp, by omega⟩)
  omega
