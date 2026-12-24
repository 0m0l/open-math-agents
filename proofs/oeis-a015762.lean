import OMAStatements.S_oeis_a015762

/-!
# A smaller witness for the divisor-sum conjecture in A015762

Raimo33's counterexample and Pratt certificates are the starting point.
Removing its factor 3 gives a 368-digit witness with 37 distinct prime
factors. Its totient divides its fourth-power divisor sum. Its totient
is divisible by 7 and its twelfth-power divisor sum is 3 modulo 7.

We verify primality using the original Lucas certificates and evaluate
both multiplicative functions directly on the list of prime powers.
Dugongue formalized the original conjecture. OpenAI Codex
(gpt-6.2-astra and gpt-6.1-sol) derived and verified this certificate for @follperson.
-/

namespace OMA.DisproofA015762

open ArithmeticFunction

private def powMod (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    unfold powMod
    split_ifs with h0 heven
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      rw [ih (e / 2) hlt]
      have he : e = e / 2 + e / 2 + 1 := by omega
      dsimp only
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m,
          Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2) % m) a m, Nat.mod_mod, ← Nat.mul_mod]

private def prodPow (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun qc => qc.1 ^ qc.2)).prod

def checkSmallPrime (n : ℕ) : Bool :=
  if n ≤ 32 then decide n.Prime else n.gcd (Nat.factorial 32) == 1

theorem checkSmallPrime_iff (n : ℕ) (h : n ≤ 1000) : checkSmallPrime n = true ↔ n.Prime := by
  unfold checkSmallPrime
  split
  · simp
  · rename_i hn
    rw [beq_iff_eq]
    constructor
    · intro hg
      by_contra hc
      have pr := Nat.minFac_prime (by omega : n ≠ 1)
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      have h32 : n.minFac ≤ 32 := by
        by_contra! he
        have z := Nat.pow_le_pow_left (show 33 ≤ n.minFac by omega) 2
        norm_num at z
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial pr.pos h32)
      rw [hg] at hd
      exact pr.not_dvd_one hd
    · intro hp
      exact (hp.coprime_factorial_of_lt (by omega : 32 < n)).gcd_eq_one

private lemma prime_dvd_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ qc ∈ L, qc.1.Prime) → q ∣ prodPow L → ∃ qc ∈ L, q = qc.1
  | [], _, hdvd => by
    simp only [prodPow, List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hq.ne_one
  | qc :: t, hall, hdvd => by
    simp only [prodPow, List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have h1' : q ∣ qc.1 := hq.dvd_of_dvd_pow h1
      have hqp : qc.1.Prime := hall qc (by simp)
      exact ⟨qc, by simp, (Nat.prime_dvd_prime_iff_eq hq hqp).mp h1'⟩
    · obtain ⟨x, hx, heq⟩ := prime_dvd_prodPow hq (fun y hy => hall y (by simp [hy])) h2
      exact ⟨x, by simp [hx], heq⟩

private def checkPrattEntry (verified : List ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let p := e.1
  let a := e.2.1
  let facs := e.2.2
  if facs.isEmpty then
    decide (p < 1000) && checkSmallPrime p
  else
    decide (2 ≤ p) &&
    decide (prodPow facs = p - 1) &&
    facs.all (fun qc => verified.contains qc.1) &&
    decide (powMod a (p - 1) p = 1) &&
    facs.all (fun qc => decide (powMod a ((p - 1) / qc.1) p ≠ 1))

private theorem checkPrattEntry_sound {verified : List ℕ} (hv : ∀ q ∈ verified, q.Prime)
    {e : ℕ × ℕ × List (ℕ × ℕ)} (hc : checkPrattEntry verified e = true) : e.1.Prime := by
  unfold checkPrattEntry at hc
  dsimp only at hc
  split_ifs at hc with hemp
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact (checkSmallPrime_iff _ hc.1.le).mp hc.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hc
    rcases hc with ⟨⟨⟨⟨hp2, hprod⟩, hmem⟩, ha1⟩, hane⟩
    have : NeZero e.1 := ⟨by omega⟩
    have : Fact (1 < e.1) := ⟨by omega⟩
    apply lucas_primality e.1 (e.2.1 : ZMod e.1)
    · have hpow : e.2.1 ^ (e.1 - 1) % e.1 = 1 := by rw [← powMod_eq]; exact ha1
      apply ZMod.val_injective e.1
      rw [← Nat.cast_pow, ZMod.val_natCast, hpow, ZMod.val_one]
    · intro q hq hqdvd
      have hallp : ∀ qc ∈ e.2.2, qc.1.Prime := fun qc hqc => hv qc.1 (hmem qc hqc)
      rw [← hprod] at hqdvd
      obtain ⟨qc, hqc, rfl⟩ := prime_dvd_prodPow hq hallp hqdvd
      have hne : e.2.1 ^ ((e.1 - 1) / qc.1) % e.1 ≠ 1 := by
        rw [← powMod_eq]; exact hane qc hqc
      intro heq
      apply hne
      have hval := congrArg ZMod.val heq
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
      exact hval

private def checkPrattList : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | verified, e :: rest => checkPrattEntry verified e && checkPrattList (e.1 :: verified) rest

private theorem checkPrattList_sound :
    ∀ (verified : List ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      (∀ q ∈ verified, q.Prime) →
      checkPrattList verified L = true →
      ∀ e ∈ L, e.1.Prime
  | _, [], _, _, _, h => by simp at h
  | verified, e :: rest, hv, hc, x, hx => by
    simp only [checkPrattList, Bool.and_eq_true] at hc
    have he : e.1.Prime := checkPrattEntry_sound hv hc.1
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact he
    · apply checkPrattList_sound (e.1 :: verified) rest ?_ hc.2 x hrest
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact he
      · exact hv q hq'

private def prattCert : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2, 0, []),
  (3, 0, []),
  (5, 0, []),
  (7, 0, []),
  (11, 0, []),
  (13, 0, []),
  (17, 0, []),
  (19, 0, []),
  (29, 0, []),
  (31, 0, []),
  (37, 0, []),
  (41, 0, []),
  (43, 0, []),
  (47, 0, []),
  (59, 0, []),
  (71, 0, []),
  (73, 0, []),
  (83, 0, []),
  (89, 0, []),
  (97, 0, []),
  (103, 0, []),
  (127, 0, []),
  (137, 0, []),
  (151, 0, []),
  (179, 0, []),
  (193, 0, []),
  (199, 0, []),
  (223, 0, []),
  (227, 0, []),
  (229, 0, []),
  (233, 0, []),
  (239, 0, []),
  (241, 0, []),
  (257, 0, []),
  (311, 0, []),
  (337, 0, []),
  (349, 0, []),
  (353, 0, []),
  (373, 0, []),
  (421, 0, []),
  (449, 0, []),
  (521, 0, []),
  (557, 0, []),
  (577, 0, []),
  (617, 0, []),
  (673, 0, []),
  (809, 0, []),
  (821, 0, []),
  (881, 0, []),
  (929, 0, []),
  (937, 0, []),
  (947, 0, []),
  (977, 0, []),
  (1093, 5, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (1129, 11, [(2, 3), (3, 1), (47, 1)]),
  (1201, 11, [(2, 4), (3, 1), (5, 2)]),
  (1361, 3, [(2, 4), (5, 1), (17, 1)]),
  (1409, 3, [(2, 7), (11, 1)]),
  (1549, 2, [(2, 2), (3, 2), (43, 1)]),
  (1601, 3, [(2, 6), (5, 2)]),
  (1721, 3, [(2, 3), (5, 1), (43, 1)]),
  (2003, 5, [(2, 1), (7, 1), (11, 1), (13, 1)]),
  (2137, 10, [(2, 3), (3, 1), (89, 1)]),
  (2239, 3, [(2, 1), (3, 1), (373, 1)]),
  (2267, 2, [(2, 1), (11, 1), (103, 1)]),
  (2273, 3, [(2, 5), (71, 1)]),
  (2297, 5, [(2, 3), (7, 1), (41, 1)]),
  (2377, 5, [(2, 3), (3, 3), (11, 1)]),
  (2411, 6, [(2, 1), (5, 1), (241, 1)]),
  (2677, 2, [(2, 2), (3, 1), (223, 1)]),
  (2953, 13, [(2, 3), (3, 2), (41, 1)]),
  (3049, 11, [(2, 3), (3, 1), (127, 1)]),
  (3257, 3, [(2, 3), (11, 1), (37, 1)]),
  (3593, 3, [(2, 3), (449, 1)]),
  (3709, 2, [(2, 2), (3, 2), (103, 1)]),
  (3733, 2, [(2, 2), (3, 1), (311, 1)]),
  (4007, 5, [(2, 1), (2003, 1)]),
  (4211, 6, [(2, 1), (5, 1), (421, 1)]),
  (4457, 3, [(2, 3), (557, 1)]),
  (4547, 2, [(2, 1), (2273, 1)]),
  (5039, 11, [(2, 1), (11, 1), (229, 1)]),
  (5393, 3, [(2, 4), (337, 1)]),
  (5801, 3, [(2, 3), (5, 2), (29, 1)]),
  (5987, 2, [(2, 1), (41, 1), (73, 1)]),
  (6197, 2, [(2, 2), (1549, 1)]),
  (6359, 13, [(2, 1), (11, 1), (17, 2)]),
  (6563, 5, [(2, 1), (17, 1), (193, 1)]),
  (6569, 3, [(2, 3), (821, 1)]),
  (7577, 3, [(2, 3), (947, 1)]),
  (8377, 5, [(2, 3), (3, 1), (349, 1)]),
  (8423, 5, [(2, 1), (4211, 1)]),
  (12377, 6, [(2, 3), (7, 1), (13, 1), (17, 1)]),
  (14009, 3, [(2, 3), (17, 1), (103, 1)]),
  (16063, 5, [(2, 1), (3, 1), (2677, 1)]),
  (19121, 6, [(2, 4), (5, 1), (239, 1)]),
  (19417, 5, [(2, 3), (3, 1), (809, 1)]),
  (21481, 13, [(2, 3), (3, 1), (5, 1), (179, 1)]),
  (21577, 5, [(2, 3), (3, 1), (29, 1), (31, 1)]),
  (28019, 2, [(2, 1), (14009, 1)]),
  (35401, 13, [(2, 3), (3, 1), (5, 2), (59, 1)]),
  (49529, 3, [(2, 3), (41, 1), (151, 1)]),
  (60649, 11, [(2, 3), (3, 1), (7, 1), (19, 2)]),
  (100403, 2, [(2, 1), (17, 1), (2953, 1)]),
  (262261, 2, [(2, 2), (3, 2), (5, 1), (31, 1), (47, 1)]),
  (296579, 2, [(2, 1), (257, 1), (577, 1)]),
  (320561, 3, [(2, 4), (5, 1), (4007, 1)]),
  (332729, 3, [(2, 3), (11, 1), (19, 1), (199, 1)]),
  (347033, 3, [(2, 3), (7, 1), (6197, 1)]),
  (423277, 2, [(2, 2), (3, 1), (7, 1), (5039, 1)]),
  (535013, 2, [(2, 2), (59, 1), (2267, 1)]),
  (1005241, 14, [(2, 3), (3, 1), (5, 1), (8377, 1)]),
  (1095793, 7, [(2, 4), (3, 1), (37, 1), (617, 1)]),
  (1669177, 7, [(2, 3), (3, 2), (97, 1), (239, 1)]),
  (2853577, 5, [(2, 3), (3, 3), (11, 1), (1201, 1)]),
  (2902883, 2, [(2, 1), (41, 1), (35401, 1)]),
  (3156991, 3, [(2, 1), (3, 1), (5, 1), (47, 1), (2239, 1)]),
  (3583681, 21, [(2, 6), (3, 1), (5, 1), (3733, 1)]),
  (4196177, 3, [(2, 4), (262261, 1)]),
  (12840313, 11, [(2, 3), (3, 1), (535013, 1)]),
  (13228861, 6, [(2, 2), (3, 1), (5, 1), (97, 1), (2273, 1)]),
  (18504193, 5, [(2, 9), (3, 1), (7, 1), (1721, 1)]),
  (25112977, 5, [(2, 4), (3, 1), (7, 1), (31, 1), (2411, 1)]),
  (27983723, 2, [(2, 1), (13, 1), (353, 1), (3049, 1)]),
  (29391169, 14, [(2, 6), (3, 1), (47, 1), (3257, 1)]),
  (34376723, 2, [(2, 1), (73, 1), (241, 1), (977, 1)]),
  (36185209, 17, [(2, 3), (3, 1), (179, 1), (8423, 1)]),
  (173083139, 2, [(2, 1), (4457, 1), (19417, 1)]),
  (227303353, 5, [(2, 3), (3, 2), (3156991, 1)]),
  (308167513, 5, [(2, 3), (3, 1), (12840313, 1)]),
  (321690521, 3, [(2, 3), (5, 1), (19, 1), (423277, 1)]),
  (397978739, 6, [(2, 1), (17, 1), (193, 1), (60649, 1)]),
  (463824227, 2, [(2, 1), (17, 1), (41, 1), (332729, 1)]),
  (649743443, 2, [(2, 1), (97, 1), (1409, 1), (2377, 1)]),
  (927294817, 10, [(2, 5), (3, 1), (7, 2), (31, 1), (6359, 1)]),
  (1466738579, 2, [(2, 1), (257, 1), (2853577, 1)]),
  (2043184249, 13, [(2, 3), (3, 2), (7, 1), (1093, 1), (3709, 1)]),
  (3508729187, 2, [(2, 1), (1601, 1), (1095793, 1)]),
  (10252052627, 2, [(2, 1), (353, 1), (673, 1), (21577, 1)]),
  (13695007043, 2, [(2, 1), (41, 1), (521, 1), (320561, 1)]),
  (21929647427, 2, [(2, 1), (6569, 1), (1669177, 1)]),
  (233251277153, 3, [(2, 5), (19, 1), (29, 1), (13228861, 1)]),
  (287817152387, 2, [(2, 1), (41, 1), (97, 1), (36185209, 1)]),
  (309676803587, 2, [(2, 1), (1361, 1), (2297, 1), (49529, 1)]),
  (734233681619, 2, [(2, 1), (937, 1), (1129, 1), (347033, 1)]),
  (1465384904003, 2, [(2, 1), (97, 1), (257, 1), (29391169, 1)]),
  (1700643193763, 2, [(2, 1), (3593, 1), (12377, 1), (19121, 1)]),
  (3058218306467, 2, [(2, 1), (17, 1), (97, 1), (927294817, 1)]),
  (3319755079427, 2, [(2, 1), (449, 1), (881, 1), (4196177, 1)]),
  (14229170259827, 2, [(2, 1), (929, 1), (2137, 1), (3583681, 1)]),
  (14337361547801, 3, [(2, 3), (5, 2), (19, 1), (31, 1), (7577, 1), (16063, 1)]),
  (18341363203859, 6, [(2, 1), (17, 1), (21481, 1), (25112977, 1)]),
  (34054686464339, 2, [(2, 1), (73, 1), (233251277153, 1)]),
  (20128042719094307, 2, [(2, 1), (5393, 1), (5801, 1), (321690521, 1)]),
  (106478506840852019, 2, [(2, 1), (233, 1), (1005241, 1), (227303353, 1)]),
  (467596073224324739, 2, [(2, 1), (41, 1), (18504193, 1), (308167513, 1)]),
  (58587742573370527572899, 2, [(2, 1), (2043184249, 1), (14337361547801, 1)])
]

def verifiedPrimes : List ℕ := prattCert.map Prod.fst

set_option maxHeartbeats 4000000 in
private theorem prattCert_ok : checkPrattList [] prattCert = true := by
  decide +kernel

theorem mem_verifiedPrimes_prime {q : ℕ} (hq : q ∈ verifiedPrimes) : q.Prime := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact checkPrattList_sound [] prattCert (by simp) prattCert_ok e he


end OMA.DisproofA015762

/-! Direct prime-power arithmetic for the counterexample to A015762.
The 38-prime-power counterexample and its original proof are due to @Raimo33.
This module is statement-independent and replaces the original modular assignment
and sorting certificates by exact integer products. -/
namespace SigmaRecord

open ArithmeticFunction

def number (L : List (ℕ × ℕ)) : ℕ := (L.map fun pe => pe.1^pe.2).prod

def phiValue (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun pe => pe.1^(pe.2-1)*(pe.1-1)).prod

def sigmaValue (k : ℕ) (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun pe => ∑ j ∈ Finset.range (pe.2+1), pe.1^(j*k)).prod

lemma coprime_number {pe : ℕ × ℕ} {L : List (ℕ × ℕ)}
    (h : ∀ qe ∈ L, Nat.Coprime pe.1 qe.1) : Nat.Coprime (pe.1^pe.2) (number L) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  obtain ⟨qe,hqe,rfl⟩ := List.mem_map.mp hn
  exact (h qe hqe).pow pe.2 qe.2

theorem totient_eq {L : List (ℕ × ℕ)}
    (hp : ∀ pe ∈ L, pe.1.Prime ∧ 1 ≤ pe.2)
    (hc : L.Pairwise (fun a b => Nat.Coprime a.1 b.1)) :
    Nat.totient (number L) = phiValue L := by
  induction L with
  | nil => simp [number,phiValue]
  | cons pe L ih =>
    have hs := List.pairwise_cons.mp hc
    have hpe := hp pe (by simp)
    have htail : ∀ qe ∈ L, qe.1.Prime ∧ 1 ≤ qe.2 := fun qe hqe => hp qe (by simp [hqe])
    change Nat.totient (pe.1^pe.2 * number L) = _
    rw [Nat.totient_mul (coprime_number hs.1),Nat.totient_prime_pow hpe.1 (by omega),
      ih htail hs.2]
    rfl

theorem sigma_eq (k : ℕ) {L : List (ℕ × ℕ)}
    (hp : ∀ pe ∈ L, pe.1.Prime)
    (hc : L.Pairwise (fun a b => Nat.Coprime a.1 b.1)) :
    ArithmeticFunction.sigma k (number L) = sigmaValue k L := by
  induction L with
  | nil => simp [number,sigmaValue]
  | cons pe L ih =>
    have hs := List.pairwise_cons.mp hc
    have hpe := hp pe (by simp)
    have htail : ∀ qe ∈ L, qe.1.Prime := fun qe hqe => hp qe (by simp [hqe])
    change ArithmeticFunction.sigma k (pe.1^pe.2 * number L) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime_number hs.1),
      sigma_apply_prime_pow hpe,ih htail hs.2]
    rfl

theorem number_pos {L : List (ℕ × ℕ)} (hp : ∀ pe ∈ L, pe.1.Prime) : 1 ≤ number L := by
  induction L with
  | nil => simp [number]
  | cons pe L ih =>
    have hpe := (hp pe (by simp)).pos
    have ht := ih (fun qe hqe => hp qe (by simp [hqe]))
    change 1 ≤ pe.1^pe.2 * number L
    exact Nat.mul_pos (Nat.pow_pos hpe) ht

theorem certificate {L : List (ℕ × ℕ)}
    (hp : ∀ pe ∈ L, pe.1.Prime ∧ 1 ≤ pe.2)
    (hc : L.Pairwise (fun a b => Nat.Coprime a.1 b.1))
    (h4 : phiValue L ∣ sigmaValue 4 L) (h12 : ¬ phiValue L ∣ sigmaValue 12 L) :
    ∃ N : ℕ, 1 ≤ N ∧ Nat.totient N ∣ ArithmeticFunction.sigma 4 N ∧
      ¬ Nat.totient N ∣ ArithmeticFunction.sigma 12 N := by
  have hprime : ∀ pe ∈ L, pe.1.Prime := fun pe hpe => (hp pe hpe).1
  exact ⟨number L,number_pos hprime,
    by simpa only [totient_eq hp hc,sigma_eq 4 hprime hc] using h4,
    by simpa only [totient_eq hp hc,sigma_eq 12 hprime hc] using h12⟩

end SigmaRecord

namespace A015762Record
open OMA.DisproofA015762 SigmaRecord

/-- The original counterexample remains a counterexample after removing its factor 3. -/
def powers : List (ℕ × ℕ) := [
  (2, 2), (43, 1), (83, 1),
  (137, 15), (227, 1), (4547, 1), (5987, 1),
  (6563, 1), (28019, 1), (100403, 1), (296579, 1),
  (2902883, 1), (27983723, 1), (34376723, 1), (173083139, 1),
  (397978739, 1), (463824227, 1), (649743443, 1), (1466738579, 1),
  (3508729187, 1), (10252052627, 1), (13695007043, 1), (21929647427, 1),
  (287817152387, 1), (309676803587, 1), (734233681619, 1), (1465384904003, 1),
  (1700643193763, 1), (3058218306467, 1), (3319755079427, 1), (14229170259827, 1),
  (18341363203859, 1), (34054686464339, 1), (20128042719094307, 1), (106478506840852019, 1),
  (467596073224324739, 1), (58587742573370527572899, 1)]

lemma primes : ∀ pe ∈ powers, pe.1.Prime ∧ 1 ≤ pe.2 := by
  have lookup : powers.all (fun pe => decide (pe.1 ∈ verifiedPrimes ∧ 1 ≤ pe.2)) = true := by
    decide +kernel
  intro pe hpe
  obtain ⟨hp,he⟩ := of_decide_eq_true (List.all_eq_true.mp lookup pe hpe)
  exact ⟨mem_verifiedPrimes_prime hp,he⟩

lemma coprime : powers.Pairwise (fun a b => Nat.Coprime a.1 b.1) := by
  have hc : powers.Pairwise (fun a b => a.1 ≠ b.1) := by decide +kernel
  exact hc.imp_of_mem fun ha hb hab =>
    (Nat.coprime_primes (primes _ ha).1 (primes _ hb).1).mpr hab

end A015762Record

namespace A015762Record
open SigmaRecord

theorem counterexample : ∃ N : ℕ, 1 ≤ N ∧ Nat.totient N ∣ ArithmeticFunction.sigma 4 N ∧
    ¬ Nat.totient N ∣ ArithmeticFunction.sigma 12 N :=
  certificate primes coprime (by decide +kernel) (by decide +kernel)

end A015762Record

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a015762.main) := by
  obtain ⟨n,hpos,h4,h12⟩ := A015762Record.counterexample
  exact fun h => h12 (h n hpos h4 1)
