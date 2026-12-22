import OMAReductions.R_oeis_a275412_R1_H2_R1

-- Step oeis-a275412.R1.H2.R1.H1.  Credit: @zhaoyuqi788
-- Inputs: Giovanni Resta's table https://oeis.org/A002961/b002961.txt
-- and the exceptional witness at x = 5186 supplied by @para1lel in
-- reductions/oeis-a275412.R1.H2.R1.lean.  Every input is checked below.

namespace TotientWindow
open ArithmeticFunction

-- If a value below b² has no common factor with b!, it is prime
-- provided it is greater than 1. Use short bounds for small cofactors.
def primeTest (n : ℕ) : Bool :=
  if n ≤ 182 then decide n.Prime
  else
    let b := if n ≤ 182^2 then 182 else 2100
    decide (n ≤ b^2) && (Nat.gcd n b.factorial == 1)

lemma primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hn
    let b := if n ≤ 182^2 then 182 else 2100
    change (decide (n ≤ b^2) && (Nat.gcd n b.factorial == 1)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hc
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hu := (Nat.minFac_sq_le_self (by omega : 0 < n) hc).trans h.1
    have hle : n.minFac ≤ b := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    exact hp.not_dvd_one (h.2 ▸ hd)

def trial (n : ℕ) : List ℕ → ℕ
  | [] => n
  | p :: ps => if n % p == 0 then p else trial n ps

def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
    101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181]

lemma table_correct (p : ℕ) (hp : p < 183) : p ∈ primes ↔ p.Prime := by
  have h : ∀ i : Fin 183, (i : ℕ) ∈ primes ↔ (i : ℕ).Prime := by decide +kernel
  exact h ⟨p,hp⟩

lemma trial_spec (n : ℕ) (ps : List ℕ) (sub : ∀ p ∈ ps, p ∈ primes) :
    ((trial n ps).Prime ∧ trial n ps ∣ n) ∨
    (trial n ps = n ∧ ∀ p ∈ ps, ¬p ∣ n) := by
  induction ps with
  | nil => exact Or.inr ⟨rfl, by simp⟩
  | cons p ps ih =>
    simp only [trial, beq_iff_eq]
    split
    · rename_i he
      have hp := sub p (by simp)
      have hb : p < 183 := by
        have hl : ∀ q ∈ primes, q < 183 := by decide +kernel
        exact hl p hp
      exact Or.inl ⟨(table_correct p hb).mp hp, Nat.dvd_iff_mod_eq_zero.mpr he⟩
    · rename_i he
      rcases ih (fun q hq => sub q (List.mem_cons_of_mem _ hq)) with h | ⟨heq,hnd⟩
      · exact Or.inl h
      · refine Or.inr ⟨heq, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact mt Nat.dvd_iff_mod_eq_zero.mp he
        · exact hnd a ha

def divisor (n : ℕ) := trial n primes

lemma divisor_spec {n : ℕ} (hn : n ≠ 1) (pos : 0 < n) (bound : n ≤ 32864) :
    (divisor n).Prime ∧ divisor n ∣ n := by
  unfold divisor
  rcases trial_spec n primes (fun _ h => h) with h | ⟨h,hd⟩
  · exact h
  · rw [h]
    refine ⟨?_,dvd_refl _⟩
    by_contra bad
    have := (Nat.minFac_sq_le_self pos bad).trans bound
    have hm : n.minFac < 183 := by nlinarith
    exact hd n.minFac ((table_correct _ hm).mpr (Nat.minFac_prime hn)) (Nat.minFac_dvd n)

-- At each step divide off a certified prime factor. The bound n < 2^d
-- ensures we finish in d divisions, regardless of multiplicities.
def evalPhi : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, n =>
    if n == 1 then 1 else
      let p := divisor n
      let q := n / p
      (if q % p == 0 then p else p - 1) * evalPhi d q

lemma evalPhi_eq {d n : ℕ} (hn : 0 < n) (hu : n < 2^d) (bound : n ≤ 32864) :
    evalPhi d n = n.totient := by
  induction d generalizing n with
  | zero => simp at hu; omega
  | succ d ih =>
    by_cases he : n = 1
    · subst n; simp [evalPhi]
    obtain ⟨hp, hd⟩ := divisor_spec he hn bound
    have hp2 := hp.two_le
    have eq := Nat.mul_div_cancel' hd
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    rw [pow_succ] at hu
    have hlt : n / (divisor n) < 2^d := by
      have h := Nat.mul_le_mul_right (n / (divisor n)) hp2
      omega
    simp only [evalPhi, beq_iff_eq, he, if_false, ih hq hlt ((Nat.div_le_self _ _).trans bound)]
    by_cases hm : (divisor n) ∣ n / (divisor n)
    · rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp hm)]
      exact ((Nat.totient_mul_of_prime_of_dvd hp hm).symm.trans (congrArg Nat.totient eq))
    · rw [if_neg (mt Nat.dvd_iff_mod_eq_zero.mpr hm)]
      exact ((Nat.totient_mul_of_prime_of_not_dvd hp hm).symm.trans (congrArg Nat.totient eq))

def hits : List ℕ :=
  [1,3,15,104,164,194,255,495,584,975,2204,2625,2834,3255,3705,
   5186,5187,10604,11715,13365,18315,22935,25545]

def pass (x : ℕ) : Bool :=
  evalPhi 16 x != evalPhi 16 (x+1) || hits.contains x

-- Check a dyadic interval at a time to keep the recursion shallow.
def block : ℕ → ℕ → Bool
  | 0, x => pass x
  | d+1, x => block d x && block d (x + 2^d)

lemma block_sound {d i x : ℕ} (h : block d i = true) (lo : i ≤ x) (hi : x < i + 2^d) :
    pass x = true := by
  induction d generalizing i with
  | zero =>
    have : i = x := by simp at hi; omega
    subst i; exact h
  | succ d ih =>
    rw [block, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hm : x < i + 2^d
    · exact ih h.1 lo hm
    · exact ih h.2 (by omega) (by omega)

lemma joinBlocks {d i j : ℕ} (l : block d i = true) (r : block d j = true)
    (hj : j = i + 2^d) : block (d+1) i = true := by
  subst j
  rw [block, Bool.and_eq_true]
  exact ⟨l, r⟩

set_option maxHeartbeats 2000000 in
lemma firstPart0 : block 10 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart1 : block 10 1025 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart2 : block 10 2049 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart3 : block 10 3073 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart4 : block 10 4097 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart5 : block 10 5121 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart6 : block 10 6145 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma firstPart7 : block 10 7169 = true := by decide +kernel

lemma first : block 13 1 = true :=
  joinBlocks
    (joinBlocks (joinBlocks firstPart0 firstPart1 rfl) (joinBlocks firstPart2 firstPart3 rfl) rfl)
    (joinBlocks (joinBlocks firstPart4 firstPart5 rfl) (joinBlocks firstPart6 firstPart7 rfl) rfl) rfl

set_option maxHeartbeats 2000000 in
lemma secondPart0 : block 10 8193 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart1 : block 10 9217 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart2 : block 10 10241 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart3 : block 10 11265 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart4 : block 10 12289 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart5 : block 10 13313 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart6 : block 10 14337 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma secondPart7 : block 10 15361 = true := by decide +kernel

lemma second : block 13 8193 = true :=
  joinBlocks
    (joinBlocks (joinBlocks secondPart0 secondPart1 rfl) (joinBlocks secondPart2 secondPart3 rfl) rfl)
    (joinBlocks (joinBlocks secondPart4 secondPart5 rfl) (joinBlocks secondPart6 secondPart7 rfl) rfl) rfl

set_option maxHeartbeats 2000000 in
lemma thirdPart0 : block 10 16385 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart1 : block 10 17409 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart2 : block 10 18433 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart3 : block 10 19457 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart4 : block 10 20481 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart5 : block 10 21505 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart6 : block 10 22529 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma thirdPart7 : block 10 23553 = true := by decide +kernel

lemma third : block 13 16385 = true :=
  joinBlocks
    (joinBlocks (joinBlocks thirdPart0 thirdPart1 rfl) (joinBlocks thirdPart2 thirdPart3 rfl) rfl)
    (joinBlocks (joinBlocks thirdPart4 thirdPart5 rfl) (joinBlocks thirdPart6 thirdPart7 rfl) rfl) rfl

set_option maxHeartbeats 2000000 in
lemma fourthPart0 : block 10 24577 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart1 : block 10 25601 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart2 : block 10 26625 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart3 : block 10 27649 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart4 : block 10 28673 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart5 : block 10 29697 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart6 : block 10 30721 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma fourthPart7 : block 10 31745 = true := by decide +kernel

lemma fourth : block 13 24577 = true :=
  joinBlocks
    (joinBlocks (joinBlocks fourthPart0 fourthPart1 rfl) (joinBlocks fourthPart2 fourthPart3 rfl) rfl)
    (joinBlocks (joinBlocks fourthPart4 fourthPart5 rfl) (joinBlocks fourthPart6 fourthPart7 rfl) rfl) rfl

lemma last : block 7 32736 = true := by decide +kernel

lemma cover (x : ℕ) (hx : 0 < x) (hb : x < 32864) (he : x.totient = (x+1).totient) :
    x ∈ hits := by
  have h : pass x = true := by
    by_cases h1 : x < 8193
    · exact block_sound first hx (by omega)
    by_cases h2 : x < 16385
    · exact block_sound second (by omega) (by omega)
    by_cases h3 : x < 24577
    · exact block_sound third (by omega) (by omega)
    by_cases h4 : x < 32769
    · exact block_sound fourth (by omega) (by omega)
    exact block_sound last (by omega) (by omega)
  have h1 := evalPhi_eq (d := 16) hx (by omega) (by omega)
  have h2 := evalPhi_eq (d := 16) (by omega : 0 < x+1) (by omega) (by omega)
  simpa [pass, h1, h2, he] using h

-- A prime-power factorization certificate gives both the original number
-- and its divisor sum.  Coprimality of each power with the suffix is checked.
def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e + p^(e+1)

lemma geom_eq (p e : ℕ) : geom p e = ∑ j ∈ Finset.range (e+1), p^j := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, Finset.sum_range_succ _ (e+1), ih]

def number : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: rest => p^e * number rest

def sumValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: rest => geom p e * sumValue rest

def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e) :: rest => primeTest p && (Nat.gcd (p^e) (number rest) == 1) && valid rest

lemma valid_sigma (l : List (ℕ × ℕ)) (h : valid l = true) :
    sigma 1 (number l) = sumValue l := by
  induction l with
  | nil => exact sigma_one 1
  | cons pe rest ih =>
    rcases pe with ⟨p,e⟩
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    rw [number, sumValue, isMultiplicative_sigma.map_mul_of_coprime h.1.2,
        sigma_one_apply_prime_pow (primeTest_sound h.1.1), ih h.2, geom_eq]

lemma witness (x k : ℕ) (l r : List (ℕ × ℕ))
    (h : 0 < k ∧ number l = k*x ∧ number r = k*x+1 ∧
        valid l = true ∧ valid r = true ∧ sumValue l = sumValue r) :
    ∃ k : ℕ, 0 < k ∧ sigma 1 (k*x) = sigma 1 (k*x+1) := by
  rcases h with ⟨hk,hl,hr,hvl,hvr,eq⟩
  refine ⟨k, hk, ?_⟩
  rw [← hr, ← hl, valid_sigma l hvl, valid_sigma r hvr, eq]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma all_hits {x : ℕ} (h : x ∈ hits) :
    ∃ k : ℕ, 0 < k ∧ sigma 1 (k*x) = sigma 1 (k*x+1) := by
  simp only [hits, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 1 14
      [(2,1), (7,1)]
      [(3,1), (5,1)] (by decide +kernel)
  · exact witness 3 319
      [(3,1), (11,1), (29,1)]
      [(2,1), (479,1)] (by decide +kernel)
  · exact witness 15 179
      [(3,1), (5,1), (179,1)]
      [(2,1), (17,1), (79,1)] (by decide +kernel)
  · exact witness 104 1018921
      [(2,3), (13,1), (71,1), (113,1), (127,1)]
      [(3,1), (5,1), (7,1), (11,1), (23,1), (3989,1)] (by decide +kernel)
  · exact witness 164 128071
      [(2,2), (41,1), (89,1), (1439,1)]
      [(3,1), (5,1), (13,1), (19,1), (5669,1)] (by decide +kernel)
  · exact witness 194 113831
      [(2,1), (89,1), (97,1), (1279,1)]
      [(5,1), (7,1), (11,1), (41,1), (1399,1)] (by decide +kernel)
  · exact witness 255 79
      [(3,1), (5,1), (17,1), (79,1)]
      [(2,1), (7,1), (1439,1)] (by decide +kernel)
  · exact witness 495 27429
      [(3,3), (5,1), (11,1), (41,1), (223,1)]
      [(2,2), (13,1), (17,1), (15359,1)] (by decide +kernel)
  · exact witness 584 128107561
      [(2,3), (73,1), (257,1), (503,1), (991,1)]
      [(3,1), (5,5), (11,1), (19,1), (38183,1)] (by decide +kernel)
  · exact witness 975 34561
      [(3,1), (5,2), (13,1), (17,1), (19,1), (107,1)]
      [(2,4), (53,1), (79,1), (503,1)] (by decide +kernel)
  · exact witness 2204 108046
      [(2,3), (19,1), (29,1), (89,1), (607,1)]
      [(3,3), (5,1), (7,2), (35999,1)] (by decide +kernel)
  · exact witness 2625 3225583
      [(3,1), (5,3), (7,1), (29,1), (111227,1)]
      [(2,4), (103,1), (179,1), (28703,1)] (by decide +kernel)
  · exact witness 2834 2492041
      [(2,1), (13,1), (109,1), (1367,1), (1823,1)]
      [(3,1), (5,1), (71,1), (167,1), (39709,1)] (by decide +kernel)
  · exact witness 3255 1180213
      [(3,1), (5,1), (7,1), (29,1), (31,1), (40697,1)]
      [(2,2), (11,1), (47,1), (1019,1), (1823,1)] (by decide +kernel)
  · exact witness 3705 451
      [(3,1), (5,1), (11,1), (13,1), (19,1), (41,1)]
      [(2,2), (7,1), (83,1), (719,1)] (by decide +kernel)
  · exact witness 5186 2173510891
      [(2,1), (137,1), (139,1), (311,1), (367,1), (2593,1)]
      [(3,1), (11,1), (19,1), (4231,1), (4248971,1)] (by decide +kernel)
  · exact witness 5187 27189
      [(3,4), (7,1), (13,1), (19,2), (53,1)]
      [(2,5), (241,1), (18287,1)] (by decide +kernel)
  · exact witness 10604 65082181
      [(2,2), (11,1), (61,1), (241,1), (659,1), (1619,1)]
      [(3,4), (5,2), (41,1), (59,1), (89,1), (1583,1)] (by decide +kernel)
  · exact witness 11715 911937
      [(3,2), (5,1), (11,1), (13,1), (67,1), (71,1), (349,1)]
      [(2,2), (7,1), (41,1), (47,1), (389,1), (509,1)] (by decide +kernel)
  · exact witness 13365 484711
      [(3,5), (5,1), (11,1), (47,1), (10313,1)]
      [(2,2), (7,1), (701,1), (330047,1)] (by decide +kernel)
  · exact witness 18315 636549
      [(3,3), (5,1), (11,1), (37,1), (212183,1)]
      [(2,3), (31,1), (41,1), (227,1), (5051,1)] (by decide +kernel)
  · exact witness 22935 158673
      [(3,2), (5,1), (11,1), (139,1), (227,1), (233,1)]
      [(2,3), (47,1), (311,1), (31121,1)] (by decide +kernel)
  · exact witness 25545 66965
      [(3,1), (5,2), (13,1), (59,1), (131,1), (227,1)]
      [(2,1), (7,1), (37,1), (43,1), (61,1), (1259,1)] (by decide +kernel)

end TotientWindow

theorem OMA.solution : OMA.R_oeis_a275412_R1_H2_R1.H1 := by
  intro x hx hb he
  exact TotientWindow.all_hits (TotientWindow.cover x hx hb he)
