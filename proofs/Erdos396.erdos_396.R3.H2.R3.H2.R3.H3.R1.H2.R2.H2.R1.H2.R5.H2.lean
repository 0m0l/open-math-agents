import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5
import Mathlib

/-! A descending-product certificate at a square minus one.
The Lucas checker and valuation test are adapted from our width-18
Erdős 727 checker and ultimately from @kumagi (PR 67557), @Salofe
and PR 66186. All prime and carry data below are specific to this witness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10beb9078865617c6cffce58a4e4e0e27a77cc83/reductions/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R3.lean
-/

namespace SquareTen396

-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
private def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

private lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

private lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 80)
    (ha : erdos396_pm p a 80 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 80 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 80 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 80 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 79, 89, 97, 107, 157, 173, 223, 227, 229, 257, 263, 283, 307, 311, 383, 419, 503, 521, 653, 709, 727, 863, 907, 937, 953, 1481, 1669, 1823, 2089, 2161, 2699, 2909, 2999, 3019, 3361, 3407, 4013, 6961, 8969, 9049, 14731, 16519, 17921, 18401, 22921, 26017, 31307, 32099, 37663, 38611, 39217, 45329, 50867, 54577, 76343, 100591, 136711, 141773, 142183, 167863, 304897, 594773, 620827, 899413]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals norm_num

/-- Each row gives a candidate, a Lucas witness, and the factorization of the candidate minus one. -/
private def lucasRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [
    (1673381, 2, [(2, 2), (5, 1), (31, 1), (2699, 1)]),
    (1932947, 2, [(2, 1), (19, 1), (50867, 1)]),
    (2765053, 5, [(2, 2), (3, 2), (89, 1), (863, 1)]),
    (2885299, 7, [(2, 1), (3, 1), (13, 1), (71, 1), (521, 1)]),
    (3048971, 6, [(2, 1), (5, 1), (304897, 1)]),
    (4834223, 5, [(2, 1), (17, 1), (142183, 1)]),
    (6097943, 5, [(2, 1), (3048971, 1)]),
    (8349541, 2, [(2, 2), (3, 1), (5, 1), (31, 1), (67, 2)]),
    (11255203, 2, [(2, 1), (3, 2), (7, 3), (1823, 1)]),
    (11302411, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (107, 1), (503, 1)]),
    (14608999, 3, [(2, 1), (3, 4), (31, 1), (2909, 1)]),
    (15835049, 3, [(2, 3), (31, 1), (67, 1), (953, 1)]),
    (21585913, 5, [(2, 3), (3, 1), (899413, 1)]),
    (22510559, 7, [(2, 1), (7, 1), (41, 1), (39217, 1)]),
    (32636881, 23, [(2, 4), (3, 2), (5, 1), (45329, 1)]),
    (64779067, 2, [(2, 1), (3, 2), (11, 1), (47, 1), (6961, 1)]),
    (69712031, 7, [(2, 1), (5, 1), (43, 1), (223, 1), (727, 1)]),
    (76474501, 2, [(2, 2), (3, 1), (5, 3), (17, 1), (2999, 1)]),
    (144894887, 5, [(2, 1), (37, 1), (61, 1), (32099, 1)]),
    (160312979, 2, [(2, 1), (7, 1), (3361, 1), (3407, 1)]),
    (387396049, 11, [(2, 4), (3, 1), (13, 1), (620827, 1)]),
    (657848173, 2, [(2, 2), (3, 1), (19, 1), (2885299, 1)]),
    (790526249, 3, [(2, 3), (17, 1), (41, 1), (141773, 1)]),
    (790634731, 2, [(2, 1), (3, 1), (5, 1), (157, 1), (167863, 1)]),
    (890077739, 2, [(2, 1), (11, 1), (17, 1), (263, 1), (9049, 1)]),
    (1166023207, 3, [(2, 1), (3, 2), (64779067, 1)]),
    (1383895463, 5, [(2, 1), (17921, 1), (38611, 1)]),
    (1486218299, 2, [(2, 1), (89, 1), (8349541, 1)]),
    (1546141477, 2, [(2, 2), (3, 1), (11, 1), (311, 1), (37663, 1)]),
    (1780155479, 7, [(2, 1), (890077739, 1)]),
    (1921835723, 2, [(2, 1), (37, 1), (41, 1), (43, 1), (14731, 1)]),
    (2223102613, 5, [(2, 2), (3, 1), (67, 1), (2765053, 1)]),
    (5072052929, 3, [(2, 6), (41, 1), (1932947, 1)]),
    (8892410453, 2, [(2, 2), (2223102613, 1)]),
    (15810524981, 2, [(2, 2), (5, 1), (790526249, 1)]),
    (29713937881, 23, [(2, 3), (3, 1), (5, 1), (11, 1), (22510559, 1)]),
    (38436714461, 2, [(2, 2), (5, 1), (1921835723, 1)]),
    (234407341769, 3, [(2, 3), (257, 1), (2089, 1), (54577, 1)]),
    (371260875239, 7, [(2, 1), (11, 1), (17, 1), (1669, 1), (594773, 1)]),
    (468814683539, 2, [(2, 1), (234407341769, 1)]),
    (474738931111, 3, [(2, 1), (3, 1), (5, 1), (227, 1), (69712031, 1)]),
    (2762002356313, 11, [(2, 3), (3, 1), (97, 1), (709, 1), (1673381, 1)]),
    (3262926938081, 3, [(2, 5), (5, 1), (31, 1), (657848173, 1)]),
    (5375392675291, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (71, 1), (76474501, 1)]),
    (33231725177771, 2, [(2, 1), (5, 1), (7, 1), (474738931111, 1)]),
    (51448653299327, 5, [(2, 1), (47, 1), (229, 1), (31307, 1), (76343, 1)]),
    (5052310433407183, 3, [(2, 1), (3, 1), (11, 1), (4834223, 1), (15835049, 1)]),
    (8159097535327441, 11, [(2, 4), (3, 3), (5, 1), (13, 1), (29, 1), (307, 1), (32636881, 1)]),
    (40501860123681317, 3, [(2, 2), (17, 1), (59, 1), (4013, 1), (18401, 1), (136711, 1)]),
    (10894696227721252007, 5, [(2, 1), (3019, 1), (11255203, 1), (160312979, 1)]),
    (38374162633408451081, 6, [(2, 3), (5, 1), (7, 1), (11, 1), (37, 1), (907, 1), (371260875239, 1)]),
    (52895429321527800001, 23, [(2, 6), (3, 6), (5, 5), (7, 5), (21585913, 1)])]

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p^e).prod

private def lucasCheck (known : List ℕ) (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p - 1 < 2 ^ 80 ∧ p - 1 = factorProduct factors ∧
    erdos396_pm p a 80 (p - 1) = 1) &&
  factors.all (fun (q, _) => decide (q ∈ known ∧ erdos396_pm p a 80 ((p - 1) / q) ≠ 1))

private theorem lucasCheck_prime {known : List ℕ} (hk : ∀ p ∈ known, p.Prime)
    {p a : ℕ} {factors : List (ℕ × ℕ)} (h : lucasCheck known p a factors = true) : p.Prime := by
  obtain ⟨conditions, tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, size, factor, full⟩ := of_decide_eq_true conditions
  refine erdos396_lucas p a hp size full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, remainder⟩ := of_decide_eq_true (List.all_eq_true.mp tests (r, e) hr)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hk r mem)).mp (hq.dvd_of_dvd_pow hd)
  exact remainder

private def extendPrimes (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ
  | [] => known
  | (p, a, factors) :: rest =>
    extendPrimes (if lucasCheck known p a factors then p :: known else known) rest

private theorem extendPrimes_prime (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) : ∀ p ∈ extendPrimes known rows, p.Prime := by
  induction rows generalizing known with
  | nil => exact hk
  | cons row rest ih =>
    obtain ⟨p, a, factors⟩ := row
    unfold extendPrimes
    apply ih
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lucasCheck_prime hk ‹_›
      · exact hk q hq
    · exact hk

private def hit (n w : ℕ) (pe : ℕ × ℕ) : Bool :=
  decide (pe.1 ∈ extendPrimes smallPrimes lucasRows ∧ ¬pe.1^(pe.2+1) ∣ w ∧
    pe.2 ≤ ((Finset.Ico 1 (Nat.log pe.1 (n+n)+1)).filter fun j =>
      pe.1^j ≤ n%pe.1^j + n%pe.1^j).card)

private def check (n k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let w := n.descFactorial k
  decide (w = factorProduct fs) && fs.all (hit n w)

private theorem checked {n k : ℕ} {fs : List (ℕ × ℕ)} (hlen : k ≤ n)
    (hs : check n k fs = true) : n.descFactorial k ∣ n.centralBinom := by
  let w := n.descFactorial k
  have nz : 0 < w := Nat.descFactorial_pos.mpr hlen
  obtain ⟨prod_ok, checks⟩ := Bool.and_eq_true_iff.mp hs
  have prod : w = factorProduct fs := of_decide_eq_true prod_ok
  rw [←Nat.factorization_prime_le_iff_dvd nz.ne' (Nat.centralBinom_pos n).ne']
  intro p prime
  by_cases divides : p ∣ w
  · rw [prod] at divides
    obtain ⟨_,mem,dp⟩ := (Prime.dvd_prod_iff prime.prime).mp divides
    obtain ⟨⟨q,e⟩,memq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨known,top,carries⟩ := of_decide_eq_true (List.all_eq_true.mp checks (q,e) memq)
    have qp := extendPrimes_prime lucasRows smallPrimes smallPrimes_prime q known
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime qp).mp (prime.dvd_of_dvd_pow dp)
    have bound : w.factorization p ≤ e := by
      by_contra! high
      exact top ((prime.pow_dvd_iff_le_factorization nz.ne').2 (by omega))
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul n,Nat.factorization_choose' prime (Nat.lt_succ_self _)]
    exact bound.trans carries
  · simp [Nat.factorization_eq_zero_of_not_dvd divides]

private def factors : List (ℕ × ℕ) :=
  [
    (2, 8),
    (3, 4),
    (5, 2),
    (7, 1),
    (11, 2),
    (13, 1),
    (17, 1),
    (19, 1),
    (43, 1),
    (67, 1),
    (73, 1),
    (79, 1),
    (89, 1),
    (173, 1),
    (229, 1),
    (283, 1),
    (383, 1),
    (419, 1),
    (653, 1),
    (937, 1),
    (1481, 1),
    (2161, 1),
    (8969, 1),
    (16519, 1),
    (22921, 1),
    (26017, 1),
    (100591, 1),
    (6097943, 1),
    (11302411, 1),
    (14608999, 1),
    (144894887, 1),
    (387396049, 1),
    (790634731, 1),
    (1166023207, 1),
    (1383895463, 1),
    (1486218299, 1),
    (1546141477, 1),
    (1780155479, 1),
    (5072052929, 1),
    (8892410453, 1),
    (15810524981, 1),
    (29713937881, 1),
    (38436714461, 1),
    (468814683539, 1),
    (2762002356313, 1),
    (3262926938081, 1),
    (5375392675291, 1),
    (33231725177771, 1),
    (51448653299327, 1),
    (5052310433407183, 1),
    (8159097535327441, 1),
    (40501860123681317, 1),
    (10894696227721252007, 1),
    (38374162633408451081, 1),
    (52895429321527800001, 1)]

end SquareTen396

open SquareTen396

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5.H2 := by
  refine ⟨16774259041568484, by decide, ?_⟩
  apply checked (fs := factors) (by decide)
  decide +kernel
