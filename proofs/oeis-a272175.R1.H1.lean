import OMAReductions.R_oeis_a272175_R1
import Mathlib

open OMA.S_oeis_a272175

/-! Proof of oeis-a272175.R1.H1: for each n ≤ 200 there is k > 0 with
(k^2 + 1) mod (sum of the distinct prime factors of k^2 + 1) = prime(n).

`a272175_PL` lists the first 200 primes; a trial-division walk over every gap shows
`Nat.count Nat.Prime (a272175_PL[i]) = i`, so `pr (i + 1)` is the listed prime. `a272175_CT[i]` gives a
witness k with the prime factorisation of k^2 + 1 (with multiplicity); by uniqueness of
factorisation its prime factors are those of the list, and the kernel checks the residue. -/

/-- `a272175_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a272175_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a272175_trial p fuel (d + 1))

theorem a272175_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a272175_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a272175_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a272175_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test by trial division up to the square root. -/
def a272175_isPrime (p : ℕ) : Bool := 2 ≤ p && a272175_trial p (Nat.sqrt p + 1) 2

theorem a272175_isPrime_iff (p : ℕ) : a272175_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a272175_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a272175_trial_spec p (Nat.sqrt p + 1) 2 (by
    have := Nat.lt_succ_sqrt p
    nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

/-- Over a gap with no prime after the prime `p`, the prime count goes up by one. -/
theorem a272175_count_gap (p : ℕ) (hp : p.Prime) : ∀ g : ℕ, 0 < g → (∀ k, 0 < k → k < g → ¬ (p + k).Prime) →
    Nat.count Nat.Prime (p + g) = Nat.count Nat.Prime p + 1 := by
  intro g
  induction g with
  | zero => intro h; omega
  | succ g ih =>
    intro _ hgap
    rw [← Nat.add_assoc, Nat.count_succ]
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp [hp]
    · rw [ih hg (fun k hk1 hk2 => hgap k hk1 (by omega)), if_neg (hgap g hg (by omega))]

/-- The first 200 primes. -/
def a272175_PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223]

/-- `q` is prime, larger than `p`, and nothing strictly between them is prime. -/
def a272175_gapOK (p q : ℕ) : Bool :=
  decide (p < q) && a272175_isPrime q && (List.range (q - p - 1)).all (fun j => !a272175_isPrime (p + 1 + j))

theorem a272175_chain_ok :
    (List.range 199).all (fun i => a272175_gapOK (a272175_PL.getD i 0) (a272175_PL.getD (i + 1) 0)) = true := by
  decide +kernel

theorem a272175_chain : ∀ i, i < 200 →
    (a272175_PL.getD i 0).Prime ∧ Nat.count Nat.Prime (a272175_PL.getD i 0) = i := by
  intro i
  induction i with
  | zero =>
    intro _
    show Nat.Prime 2 ∧ Nat.count Nat.Prime 2 = 0
    refine ⟨Nat.prime_two, ?_⟩
    simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]
  | succ i ih =>
    intro hi
    obtain ⟨hp, hc⟩ := ih (by omega)
    have hg := List.all_eq_true.1 a272175_chain_ok i (List.mem_range.2 (by omega))
    simp only [a272175_gapOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hg
    obtain ⟨⟨hlt, hq⟩, hgap⟩ := hg
    set p := a272175_PL.getD i 0
    set q := a272175_PL.getD (i + 1) 0
    have hqP : q.Prime := (a272175_isPrime_iff q).1 hq
    refine ⟨hqP, ?_⟩
    have hcount := a272175_count_gap p hp (q - p) (by omega) (fun k hk1 hk2 => by
      have h := hgap (k - 1) (by omega)
      rw [show p + 1 + (k - 1) = p + k by omega] at h
      intro hpk
      rw [(a272175_isPrime_iff (p + k)).2 hpk] at h
      exact Bool.noConfusion h)
    rw [show p + (q - p) = q by omega, hc] at hcount
    exact hcount

theorem a272175_pr (i : ℕ) (hi : i < 200) : pr (i + 1) = a272175_PL.getD i 0 := by
  obtain ⟨hp, hc⟩ := a272175_chain i hi
  have h := Nat.nth_count hp
  rw [hc] at h
  unfold pr
  simpa using h

theorem a272175_primeFactors (n : ℕ) (l : List ℕ) (hprod : l.prod = n) (hpr : ∀ p ∈ l, p.Prime) :
    n.primeFactors = l.toFinset := by
  rw [← Nat.toFinset_factors]
  exact List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hprod hpr).symm

/-- Witness `k` for prime number `i + 1`, with the prime factors of `k^2 + 1` (with multiplicity). -/
def a272175_CT : List (ℕ × List ℕ) := [
  (13, [2, 5, 17]),
  (3, [2, 5]),
  (68, [5, 5, 5, 37]),
  (182, [5, 5, 5, 5, 53]),
  (5, [2, 13]),
  (32, [5, 5, 41]),
  (191, [2, 17, 29, 37]),
  (333, [2, 5, 13, 853]),
  (73, [2, 5, 13, 41]),
  (70, [13, 13, 29]),
  (1068, [5, 5, 5, 5, 5, 5, 73]),
  (132, [5, 5, 17, 41]),
  (507, [2, 5, 5, 53, 97]),
  (173, [2, 5, 41, 73]),
  (774, [197, 3041]),
  (50, [41, 61]),
  (11, [2, 61]),
  (30, [17, 53]),
  (1553, [2, 5, 433, 557]),
  (3990, [29, 37, 37, 401]),
  (338, [5, 73, 313]),
  (2307, [2, 5, 5, 5, 61, 349]),
  (246, [73, 829]),
  (2917, [2, 5, 13, 29, 37, 61]),
  (1228, [5, 17, 113, 157]),
  (80, [37, 173]),
  (14369, [2, 17, 1601, 3793]),
  (76, [53, 109]),
  (114, [41, 317]),
  (1590, [41, 197, 313]),
  (2529, [2, 17, 313, 601]),
  (100, [73, 137]),
  (28, [5, 157]),
  (4952, [5, 37, 41, 53, 61]),
  (82, [5, 5, 269]),
  (659, [2, 17, 53, 241]),
  (948, [5, 17, 97, 109]),
  (7083, [2, 5, 397, 12637]),
  (2190, [569, 8429]),
  (8938, [5, 17, 349, 2693]),
  (19, [2, 181]),
  (489, [2, 13, 17, 541]),
  (11393, [2, 5, 5, 13, 13, 15361]),
  (1968, [5, 5, 13, 17, 701]),
  (2941, [2, 29, 197, 757]),
  (21124, [29, 41, 53, 73, 97]),
  (3549, [2, 17, 61, 6073]),
  (1725, [2, 73, 89, 229]),
  (64, [17, 241]),
  (1382, [5, 5, 241, 317]),
  (2540, [13, 29, 109, 157]),
  (52571, [2, 37, 41, 61, 109, 137]),
  (476, [13, 29, 601]),
  (380, [197, 733]),
  (614, [277, 1361]),
  (18442, [5, 13, 73, 229, 313]),
  (4280, [17, 29, 73, 509]),
  (1723, [2, 5, 29, 29, 353]),
  (1449, [2, 17, 37, 1669]),
  (4060, [89, 89, 2081]),
  (12238, [5, 13, 13, 421, 421]),
  (1084, [13, 13, 17, 409]),
  (1254, [17, 233, 397]),
  (25, [2, 313]),
  (1992, [5, 37, 89, 241]),
  (2410, [13, 17, 41, 641]),
  (5118, [5, 5, 53, 53, 373]),
  (5992, [5, 97, 181, 409]),
  (194, [61, 617]),
  (1542, [5, 13, 157, 233]),
  (8020, [17, 1097, 3449]),
  (3066, [41, 113, 2029]),
  (5111, [2, 53, 281, 877]),
  (6135, [2, 173, 181, 601]),
  (687, [2, 5, 109, 433]),
  (756, [521, 1097]),
  (106, [17, 661]),
  (1902, [5, 29, 61, 409]),
  (856, [89, 8233]),
  (2892, [5, 37, 53, 853]),
  (29, [2, 421]),
  (5270, [13, 53, 173, 233]),
  (1234, [421, 3617]),
  (2448, [5, 29, 37, 1117]),
  (23252, [5, 13, 13, 17, 61, 617]),
  (38303, [2, 5, 13, 41, 409, 673]),
  (10418, [5, 5, 13, 53, 6301]),
  (7259, [2, 13, 181, 11197]),
  (4393, [2, 5, 5, 109, 3541]),
  (2779, [2, 41, 53, 1777]),
  (1258, [5, 113, 2801]),
  (44986, [17, 37, 41, 97, 809]),
  (2451, [2, 41, 61, 1201]),
  (583, [2, 5, 41, 829]),
  (4769, [2, 61, 277, 673]),
  (12145, [2, 41, 41, 73, 601]),
  (11298, [5, 29, 317, 2777]),
  (52, [5, 541]),
  (2253, [2, 5, 97, 5233]),
  (1268, [5, 5, 73, 881]),
  (516, [449, 593]),
  (3648, [5, 13, 13, 15749]),
  (5609, [2, 29, 313, 1733]),
  (1226, [509, 2953]),
  (32512, [5, 53, 73, 101, 541]),
  (2143, [2, 5, 5, 53, 1733]),
  (414, [101, 1697]),
  (3769, [2, 73, 149, 653]),
  (5630, [37, 181, 4733]),
  (45360, [17, 73, 313, 5297]),
  (17684, [17, 4289, 4289]),
  (5478, [5, 13, 13, 17, 2089]),
  (3872, [5, 17, 233, 757]),
  (174922, [5, 101, 197, 457, 673]),
  (647, [2, 5, 41, 1021]),
  (3839, [2, 53, 257, 541]),
  (48490, [101, 313, 74377]),
  (2449, [2, 13, 389, 593]),
  (58, [5, 673]),
  (12376, [173, 593, 1493]),
  (6950, [13, 37, 137, 733]),
  (354, [113, 1109]),
  (897, [2, 5, 17, 4733]),
  (18139, [2, 241, 409, 1669]),
  (4757, [2, 5, 5, 101, 4481]),
  (670, [593, 757]),
  (6404, [13, 1493, 2113]),
  (5042, [5, 701, 7253]),
  (4229, [2, 17, 229, 2297]),
  (8612, [5, 61, 241, 1009]),
  (23170, [349, 409, 3761]),
  (50692, [5, 13, 101, 509, 769]),
  (121872, [5, 37, 173, 389, 1193]),
  (9090, [4621, 17881]),
  (3400, [2797, 4133]),
  (2861, [2, 41, 173, 577]),
  (472, [5, 17, 2621]),
  (8804, [29, 277, 9649]),
  (5594, [73, 401, 1069]),
  (97643, [2, 5, 5, 421, 673, 673]),
  (504, [389, 653]),
  (17744, [17, 41, 197, 2293]),
  (82923, [2, 5, 29, 37, 197, 3253]),
  (8799, [2, 29, 113, 11813]),
  (4942, [5, 29, 389, 433]),
  (4088, [5, 677, 4937]),
  (14938, [5, 73, 101, 6053]),
  (220, [29, 1669]),
  (105303, [2, 5, 1733, 639857]),
  (17347, [2, 5, 13, 37, 73, 857]),
  (1152, [5, 13, 17, 1201]),
  (140, [17, 1153]),
  (2319, [2, 13, 397, 521]),
  (32461, [2, 401, 1013, 1297]),
  (11709, [2, 17, 1297, 3109]),
  (1846, [733, 4649]),
  (4751, [2, 89, 173, 733]),
  (884, [193, 4049]),
  (366, [97, 1381]),
  (290, [37, 2273]),
  (1914, [281, 13037]),
  (8372, [5, 941, 14897]),
  (31233, [2, 5, 17, 41, 173, 809]),
  (16214, [17, 397, 38953]),
  (372, [5, 13, 2129]),
  (640, [149, 2749]),
  (6616, [73, 109, 5501]),
  (5408, [5, 37, 149, 1061]),
  (168, [5, 5, 1129]),
  (31406, [53, 97, 173, 1109]),
  (836, [701, 997]),
  (7895, [2, 113, 389, 709]),
  (1834, [1249, 2693]),
  (6856, [13, 29, 41, 3041]),
  (546, [241, 1237]),
  (15692, [5, 97, 113, 4493]),
  (27294, [193, 1613, 2393]),
  (8557, [2, 5, 5, 5, 173, 1693]),
  (126435, [2, 37, 41, 53, 89, 1117]),
  (390, [89, 1709]),
  (10725, [2, 61, 569, 1657]),
  (21800, [73, 829, 7853]),
  (37130, [53, 73, 349, 1021]),
  (22118, [5, 5, 13, 257, 5857]),
  (790, [281, 2221]),
  (32432, [5, 5, 5, 17, 137, 3613]),
  (4969, [2, 97, 137, 929]),
  (15771, [2, 53, 1373, 1709]),
  (10648, [5, 97, 157, 1489]),
  (1480, [457, 4793]),
  (17307, [2, 5, 5, 5, 809, 1481]),
  (3584, [29, 233, 1901]),
  (3541, [2, 13, 277, 1741]),
  (550, [113, 2677]),
  (5581, [2, 37, 337, 1249]),
  (2725, [2, 13, 89, 3209]),
  (6042, [5, 821, 8893]),
  (3258, [5, 13, 73, 2237]),
  (8844, [17, 2137, 2153]),
  (16546, [293, 449, 2081])
]

def a272175_entryOK (i : ℕ) : Bool :=
  decide (0 < (a272175_CT.getD i (0, [])).1) &&
  decide ((a272175_CT.getD i (0, [])).2.prod = (a272175_CT.getD i (0, [])).1 ^ 2 + 1) &&
  (a272175_CT.getD i (0, [])).2.all a272175_isPrime &&
  decide (((a272175_CT.getD i (0, [])).1 ^ 2 + 1) % (∑ q ∈ (a272175_CT.getD i (0, [])).2.toFinset, q) =
    a272175_PL.getD i 0)

set_option maxRecDepth 100000 in
theorem a272175_cert0 : (List.range' 0 50).all a272175_entryOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a272175_cert1 : (List.range' 50 50).all a272175_entryOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a272175_cert2 : (List.range' 100 50).all a272175_entryOK = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem a272175_cert3 : (List.range' 150 50).all a272175_entryOK = true := by decide +kernel

theorem a272175_entry (i : ℕ) (hi : i < 200) : a272175_entryOK i = true := by
  rcases (show i < 50 ∨ (50 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 150) ∨ (150 ≤ i ∧ i < 200) by omega) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact List.all_eq_true.1 a272175_cert0 i (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.1 a272175_cert1 i (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.1 a272175_cert2 i (by rw [List.mem_range'_1]; omega)
  · exact List.all_eq_true.1 a272175_cert3 i (by rw [List.mem_range'_1]; omega)

theorem OMA.solution : OMA.R_oeis_a272175_R1.H1 := by
  intro n hn hle
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hi : i < 200 := by omega
  have he := a272175_entry i hi
  simp only [a272175_entryOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨hk, hprod⟩, hprime⟩, hmod⟩ := he
  refine ⟨(a272175_CT.getD i (0, [])).1, hk, ?_⟩
  rw [a272175_primeFactors _ _ hprod (fun p hp => (a272175_isPrime_iff p).1 (hprime p hp)),
    a272175_pr i hi]
  exact hmod
